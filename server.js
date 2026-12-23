const express = require('express');
const multer = require('multer');
const cors = require('cors');
const path = require('path');
const fs = require('fs');
const { v4: uuidv4 } = require('uuid');
const ffmpeg = require('fluent-ffmpeg');
const ffmpegStatic = require('ffmpeg-static');

// Make ffmpeg-static discoverable as the bare `ffmpeg` command used by Baileys.
// fluent-ffmpeg uses the absolute path separately; Baileys launches `ffmpeg` via PATH.
if (ffmpegStatic) {
  const ffmpegDir = path.dirname(ffmpegStatic);
  const currentPath = process.env.PATH || '';
  const pathEntries = currentPath.split(path.delimiter);
  if (!pathEntries.some((entry) => entry.toLowerCase() === ffmpegDir.toLowerCase())) {
    process.env.PATH = `${ffmpegDir}${path.delimiter}${currentPath}`;
  }
}
const ffprobePath = require('ffprobe-static').path;
const rateLimit = require('express-rate-limit');
const ipKeyGenerator = rateLimit.ipKeyGenerator;
const compression = require('compression');
const crypto = require('crypto');
const readline = require('readline');
const { URL } = require('url');
const pino = require('pino');
const qrcode = require('qrcode-terminal');
const {
  default: makeWASocket,
  downloadContentFromMessage,
  useMultiFileAuthState,
  DisconnectReason,
  Browsers,
  fetchLatestBaileysVersion,
  fetchLatestWaWebVersion,
} = require('@whiskeysockets/baileys');
const { Boom } = require('@hapi/boom');
const { enforceInputLimits } = require('./src/server/inputLimits');
const { validateUploadRequest } = require('./src/server/videoTypes');
const { verifyChallenge, isValidSignature, summarizeEvent } = require('./src/server/metaWebhook');
const { isStaleMessage, MessageDeduper, WelcomeThrottle } = require('./src/server/inboundGuards');
const { JobStore } = require('./src/server/jobStore');
const { routeRecipes, collectAvailableAssets } = require('./src/server/processRouting');
const { planRecipeAssets, markLoopingImageInputs } = require('./src/server/assetResolver');
const { rasterizeTextOverlay } = require('./src/server/textRaster');
const tgsRaster = require('./src/server/tgsRaster');
const musicRoutes = require('./src/server/musicRoutes');
const { validateRecipe } = require('./src/server/recipeValidator');
const { planRender, planChunk, chunkCount } = require('./src/server/renderEngine');
const { RequestContext, cleanupRequest, makeLocalObjectDeps, startupSweep, makeSweepDeps } = require('./src/server/cleanup');
const { defaultEncodeSemaphore } = require('./src/server/encodeSemaphore');

// ========================
// PRIORITÉ D'ENCODAGE — PREMIUM / GRATUIT
// ========================
// The existing EncodeSemaphore still enforces the CPU-derived FFmpeg limit.
// This second, request-level gate prioritizes ACTIVE paid subscriptions when
// several complete processing jobs are waiting to enter the encoding phase.
// Tune PROCESSING_JOB_CONCURRENCY for the host's RAM/CPU capacity.
const PROCESSING_JOB_CONCURRENCY = Math.max(
  1,
  Number.parseInt(process.env.PROCESSING_JOB_CONCURRENCY || '2', 10) || 2
);
let activeProcessingJobs = 0;
let processingQueueSequence = 0;
const processingPriorityQueue = [];

function pumpProcessingPriorityQueue() {
  processingPriorityQueue.sort((a, b) =>
    a.priority - b.priority || a.sequence - b.sequence
  );

  while (
    activeProcessingJobs < PROCESSING_JOB_CONCURRENCY &&
    processingPriorityQueue.length
  ) {
    const next = processingPriorityQueue.shift();
    activeProcessingJobs += 1;

    let released = false;
    next.resolve(() => {
      if (released) return;
      released = true;
      activeProcessingJobs = Math.max(0, activeProcessingJobs - 1);
      pumpProcessingPriorityQueue();
    });
  }
}

function acquireProcessingPrioritySlot(isPremium) {
  return new Promise((resolve) => {
    processingPriorityQueue.push({
      // Lower number = higher priority. Equal-priority jobs remain FIFO.
      priority: isPremium ? 0 : 1,
      sequence: processingQueueSequence++,
      resolve,
    });
    pumpProcessingPriorityQueue();
  });
}

const {
  runGatedEncode,
  buildRecipeCommand,
  encodeRecipePlan,
  tightenEncodeOptions,
  FULL_VIDEO_TIMEOUT_MS,
  CHUNK_TIMEOUT_MS,
  RETRY_SIZE_MB,
  MAX_ENCODE_ATTEMPTS,
} = require('./src/server/encodeExec');
const { CLIP_DURATION_LIMIT } = require('./src/shared/constants');
// Load the project's .env explicitly and let it override a stale ADMIN_PASSWORD
// inherited from a previous shell/service environment. This is important on
// Windows where Node may be launched from a terminal that already has an old
// ADMIN_PASSWORD value.
const dotenv = require('dotenv');
const envCandidates = [
  path.resolve(__dirname, '.env'),
  path.resolve(process.cwd(), '.env'),
];
let loadedEnvPath = null;
for (const envPath of envCandidates) {
  if (fs.existsSync(envPath)) {
    const result = dotenv.config({ path: envPath, override: true });
    if (!result.error) loadedEnvPath = envPath;
    break;
  }
}
if (!loadedEnvPath) {
  dotenv.config({ override: true });
}

// ========================
// APP SETUP
// ========================
const app = express();
app.use(compression());

// IMPORTANT: JSON/body parsing must be registered BEFORE any API routes.
// The subscription SoftPay route is declared earlier in this file, so placing
// express.json() only in the later middleware section leaves req.body empty
// for /api/subscription/softpay/order and causes HTTP 400
// "Offre d'abonnement invalide".
// Keep rawBody for signed webhook verification.
app.use(express.json({
  verify: (req, res, buf) => { req.rawBody = buf; },
}));
app.use(express.urlencoded({ extended: false }));

const PORT = process.env.PORT || 3000;
app.set('trust proxy', 1);

// ========================
// LOCAL AUTH + SUBSCRIPTION (3-DAY TRIAL)
// ========================
// Resolve the persistent data directory relative to this server.js, not the
// terminal's current working directory. This prevents the admin panel from
// reading a different empty ./data folder when launched from another location.
const configuredDataDir = String(process.env.DATA_DIR || 'data').trim() || 'data';
const DATA_DIR = path.isAbsolute(configuredDataDir)
  ? path.resolve(configuredDataDir)
  : path.resolve(__dirname, configuredDataDir);
fs.mkdirSync(DATA_DIR, { recursive: true });
const USERS_FILE = path.join(DATA_DIR, 'users.json');
const MAINTENANCE_STATE_FILE = path.join(DATA_DIR, 'maintenance-state.json');
const AUTH_SESSIONS_FILE = path.join(DATA_DIR, 'auth-sessions.json');
const AUTH_CHALLENGES_FILE = path.join(DATA_DIR, 'auth-challenges.json');
const ACCOUNT_LINKS_FILE = path.join(DATA_DIR, 'account-links.json');
const ACCOUNT_LINK_ATTEMPTS_FILE = path.join(DATA_DIR, 'account-link-attempts.json');
const SUBSCRIPTION_ORDERS_FILE = path.join(DATA_DIR, 'subscription-orders.json');
const WHATSAPP_BOT_SESSIONS_FILE = path.join(DATA_DIR, 'whatsapp-bot-sessions.json');
const ADMIN_SESSIONS_FILE = path.join(DATA_DIR, 'admin-sessions.json');
function readJson(file, fallback) { try { return JSON.parse(fs.readFileSync(file, 'utf8')); } catch { return fallback; } }
function writeJson(file, value) { fs.writeFileSync(file, JSON.stringify(value, null, 2)); }
function readAccountLinkAttempts() { return readJson(ACCOUNT_LINK_ATTEMPTS_FILE, {}); }
function writeAccountLinkAttempts(v) { writeJson(ACCOUNT_LINK_ATTEMPTS_FILE, v); }
function readUsers() { return readJson(USERS_FILE, {}); }
function writeUsers(v) { writeJson(USERS_FILE, v); }
function readMaintenanceState() {
  const state = readJson(MAINTENANCE_STATE_FILE, {});
  return { enabled: state.enabled === true, message: String(state.message || '') };
}
function writeMaintenanceState(state) {
  writeJson(MAINTENANCE_STATE_FILE, { enabled: state.enabled === true, message: String(state.message || ''), updatedAt: Date.now() });
}
let maintenanceState = readMaintenanceState();
function readAuthSessions() { return readJson(AUTH_SESSIONS_FILE, {}); }
function writeAuthSessions(v) { writeJson(AUTH_SESSIONS_FILE, v); }
function readAuthChallenges() { return readJson(AUTH_CHALLENGES_FILE, {}); }
function writeAuthChallenges(v) { writeJson(AUTH_CHALLENGES_FILE, v); }
function readAccountLinks() { return readJson(ACCOUNT_LINKS_FILE, {}); }
function writeAccountLinks(v) { writeJson(ACCOUNT_LINKS_FILE, v); }
function readSubscriptionOrders() { return readJson(SUBSCRIPTION_ORDERS_FILE, {}); }
function writeSubscriptionOrders(v) { writeJson(SUBSCRIPTION_ORDERS_FILE, v); }
function readWhatsAppBotSessions() { return readJson(WHATSAPP_BOT_SESSIONS_FILE, {}); }
function writeWhatsAppBotSessions(v) { writeJson(WHATSAPP_BOT_SESSIONS_FILE, v); }
function readAdminSessions() { return readJson(ADMIN_SESSIONS_FILE, {}); }
function writeAdminSessions(v) { writeJson(ADMIN_SESSIONS_FILE, v); }
const TRIAL_DAYS = 3;
const SUBSCRIPTION_DAYS = Number(process.env.SUBSCRIPTION_DAYS || 30);
const AUTH_DEV_MODE = String(process.env.AUTH_DEV_MODE || 'true').toLowerCase() === 'true';
const MOMO_ENABLED = String(process.env.MOMO_ENABLED || 'false').toLowerCase() === 'true';
const MOMO_MONTHLY_AMOUNT_XOF = Number(process.env.MOMO_MONTHLY_AMOUNT_XOF || 0);
const PUBLIC_SITE_URL = String(process.env.PUBLIC_SITE_URL || process.env.APP_URL || '').trim().replace(/\/$/, '');

const SUBSCRIPTION_PLANS = Object.freeze({
  '1m':  { amount: 2000,  days: 30,  label: '1 mois' },
  '6m':  { amount: 10000, days: 180, label: '6 mois' },
  '12m': { amount: 18000, days: 365, label: '12 mois' },
});

function subscriptionPlan(plan) {
  const raw = String(plan || '').trim().toLowerCase();
  if (SUBSCRIPTION_PLANS[raw]) return SUBSCRIPTION_PLANS[raw];

  // Accept the common values that may come from an older frontend build.
  // The canonical keys remain 1m, 6m and 12m.
  const aliases = {
    '1': '1m', '1month': '1m', '1 mois': '1m', '1mois': '1m', '2000': '1m',
    '6': '6m', '6month': '6m', '6 mois': '6m', '6mois': '6m', '10000': '6m',
    '12': '12m', '12month': '12m', '12 mois': '12m', '12mois': '12m', '18000': '12m'
  };
  const key = aliases[raw];
  return key ? SUBSCRIPTION_PLANS[key] : null;
}

function subscriptionBaseUntil(user) {
  const now = Date.now();
  let until = Math.max(Number(user?.subscriptionUntil || 0), now);
  if (Number(user?.trialUntil || 0) > until) until = Number(user.trialUntil);
  const queue = Array.isArray(user?.subscriptionQueue) ? user.subscriptionQueue : [];
  const maxAllowedUntil = now + 5 * 365 * 24 * 60 * 60 * 1000;
  for (const item of queue) {
    const itemEnd = Number(item?.endsAt || 0);
    if (item && item.status === 'PAID' && itemEnd <= maxAllowedUntil) until = Math.max(until, itemEnd);
  }
  return until;
}

function hasPaidSubscription(user) {
  if (user?.subscriptionRevokedAt) return false;
  const now = Date.now();
  return Boolean(
    Number(user?.subscriptionUntil || 0) > now ||
    (Array.isArray(user?.subscriptionQueue) && user.subscriptionQueue.some(item => {
      if (!item || item.status !== 'PAID') return false;
      const startsAt = Number(item.startsAt || 0);
      const endsAt = Number(item.endsAt || 0);
      return startsAt <= now && endsAt > now;
    }))
  );
}


// ========================
// WHATSAPP SALES BOT
// ========================
// The existing Baileys connection is used as the WhatsApp bot transport.
// This keeps the current MIABE STATUS HD number and does not interfere with
// media delivery. The customer only has to message the number, choose an offer,
// confirm, pay, and then receives the personal account link automatically.
const WHATSAPP_BOT_ENABLED = String(process.env.WHATSAPP_BOT_ENABLED || 'true').toLowerCase() === 'true';

function botPhoneKey(phone) {
  return normalizePhone(phone);
}

function getWhatsAppBotSession(phone) {
  const sessions = readWhatsAppBotSessions();
  return sessions[botPhoneKey(phone)] || null;
}

function setWhatsAppBotSession(phone, value) {
  const sessions = readWhatsAppBotSessions();
  const key = botPhoneKey(phone);
  if (!value) delete sessions[key];
  else sessions[key] = { ...value, updatedAt: Date.now() };
  writeWhatsAppBotSessions(sessions);
}

function botOfferText() {
  return '👋 *MIABE STATUS HD*\n\n' +
    '📦 Choisis une offre :\n' +
    '1️⃣ 1 mois — 2 000 FCFA\n' +
    '2️⃣ 6 mois — 10 000 FCFA\n' +
    '3️⃣ 12 mois — 18 000 FCFA\n\n' +
    'Réponds *1*, *2* ou *3*.';
}

function botPlanChoicesText() {
  return '📦 Choisis une offre :\n' +
    '1️⃣ 1 mois — 2 000 FCFA\n' +
    '2️⃣ 6 mois — 10 000 FCFA\n' +
    '3️⃣ 12 mois — 18 000 FCFA\n\n' +
    'Réponds *1*, *2* ou *3*.';
}

function botCanOfferTrial(phone) {
  const cleanPhone = normalizePhone(phone);
  if (!cleanPhone) return false;

  const user = readUsers()[cleanPhone];
  if (!user || user.trialOfferEligible !== true) return false;
  if (user.trialStartedAt || user.trialClaimedAt || user.subscriptionRevokedAt) return false;
  if (Number(user.subscriptionUntil || 0) > Date.now()) return false;
  if (Array.isArray(user.subscriptionQueue) &&
      user.subscriptionQueue.some(item => item && item.status === 'PAID')) return false;

  // Un achat ou une commande antérieure rend également l'essai indisponible.
  const hasPriorOrder = Object.values(readSubscriptionOrders()).some(order =>
    order && normalizePhone(order.phone) === cleanPhone
  );
  return !hasPriorOrder;
}

function botHelpText(phone = '') {
  return '🤖 *COMMANDES*\n\n' +
    '📦 *MENU* : offres\n' +
    '🛒 *ACHETER* : abonnement\n' +
    (botCanOfferTrial(phone) ? '🎁 *ESSAI* : 3 jours gratuits\n' : '') +
    '👤 *MON COMPTE* : statut\n' +
    '📖 *TUTO* : guide photo/vidéo\n' +
    '❓ *AIDE* : commandes';
}

function botTutorialText() {
  return '📖 *TUTO PHOTO/VIDÉO HD*\n\n' +
    '1️⃣ Vérifie ton abonnement.\n' +
    '2️⃣ Envoie le média en *Document* (📎 → Document).\n' +
    '3️⃣ Réponds *OUI* pour une légende, *NON* sinon.\n' +
    '4️⃣ Télécharge le fichier reçu → *Transférer* → *Mon statut* → *Envoyer*.\n\n' +
    '💡 Ne modifie pas le fichier pour garder la qualité.';
}

function botWelcomeText() {
  return '👋 *Bienvenue sur MIABE STATUS HD !*\n\n' +
    'Envoie *MENU* pour les offres ou *TUTO* pour le guide.';
}

function botConfirmationText(planKey) {
  const plan = subscriptionPlan(planKey);
  if (!plan) return botOfferText();
  return `✅ *${plan.label}* — *${plan.amount.toLocaleString('fr-FR')} FCFA*\n\n` +
    'Réponds *OUI* pour continuer ou *NON* pour revenir.';
}

function botPaymentMethodText(planKey) {
  const plan = subscriptionPlan(planKey);
  if (!plan) return botOfferText();
  return `✅ *${plan.label}* — *${plan.amount.toLocaleString('fr-FR')} FCFA*\n` +
    '💳 Paiement :\n' +
    '1️⃣ *MOOV MONEY*\n' +
    '2️⃣ *MIXX BY YAS*\n\n' +
    'Réponds *1* ou *2*.';
}

function botPublicSiteRequest() {
  // The WhatsApp bot has no browser request to inherit the scheme from.
  // getPublicSiteUrl() must therefore use the configured public URL, while
  // still generating plain HTTP for local development (localhost:3000).
  return { protocol: '', headers: {}, get: () => '' };
}

function botFormatDate(timestamp) {
  const value = Number(timestamp || 0);
  if (!value) return '—';
  return new Intl.DateTimeFormat('fr-FR', {
    timeZone: 'Africa/Lome',
    day: '2-digit',
    month: '2-digit',
    year: 'numeric',
  }).format(new Date(value));
}

function phoneHasAccountHistory(phone) {
  const cleanPhone = normalizePhone(phone);
  if (!cleanPhone) return true;
  if (readUsers()[cleanPhone]) return true;
  if (Object.values(readSubscriptionOrders()).some(order => order && normalizePhone(order.phone) === cleanPhone)) return true;
  if (getWhatsAppBotSession(cleanPhone)) return true;
  if (Object.values(readAuthSessions()).some(session => session && normalizePhone(session.phone) === cleanPhone)) return true;
  if (Object.values(readAuthChallenges()).some(challenge => challenge && normalizePhone(challenge.phone) === cleanPhone)) return true;
  if (Object.values(readAccountLinks()).some(link => link && normalizePhone(link.phone) === cleanPhone)) return true;
  return false;
}

function ensureBotUser(phone, userId = '', options = {}) {
  const cleanPhone = normalizePhone(phone);
  if (!cleanPhone) return null;
  const users = readUsers();
  const now = Date.now();
  let user = users[cleanPhone];

  if (!user) {
    user = {
      phone: cleanPhone,
      createdAt: now,
      trialUntil: 0,
      subscriptionUntil: 0,
      trialOfferEligible: options.trialOfferEligible === true,
    };
  }

  if (userId) user.userId = String(userId);
  user.lastWhatsAppBotAt = now;
  users[cleanPhone] = user;
  writeUsers(users);
  return user;
}

function botTrialPromptText() {
  return '👋 *Bienvenue sur MIABE STATUS HD !*\n\n' +
    '🎁 Tu peux demander un *essai gratuit de 3 jours*, réservé aux nouveaux numéros qui n’ont jamais eu de compte ni d’abonnement.\n\n' +
    '👉 Envoie *ESSAI* pour activer tes 3 jours gratuits.\n' +
    'Ou envoie *MENU* pour voir les abonnements payants.';
}

function findBotOrderForPhone(phone) {
  const cleanPhone = normalizePhone(phone);
  const orders = readSubscriptionOrders();
  return Object.values(orders)
    .filter(order =>
      order &&
      normalizePhone(order.phone) === cleanPhone &&
      order.paymentMode === 'WHATSAPP_BOT'
    )
    .sort((a, b) => Number(b.createdAt || 0) - Number(a.createdAt || 0))[0] || null;
}

function findSubscriptionQueueItem(user, orderId) {
  const queue = Array.isArray(user?.subscriptionQueue) ? user.subscriptionQueue : [];
  return queue.find(item => item && item.orderId === orderId) || null;
}

async function createWhatsAppBotPayment(phone, planKey, paymentMethod) {
  const cleanPhone = normalizePhone(phone);
  const plan = subscriptionPlan(planKey);
  if (!plan) throw new Error('Offre d’abonnement invalide.');

  const method = String(paymentMethod || '').toUpperCase();
  if (!['MOOV_MONEY', 'MIXX_BY_YAS'].includes(method)) {
    throw new Error('Moyen de paiement invalide.');
  }

  ensureBotUser(cleanPhone);
  const orderId = `MIABE-BOT-${Date.now().toString(36).toUpperCase()}-${crypto.randomBytes(4).toString('hex').toUpperCase()}`;
  const orders = readSubscriptionOrders();
  orders[orderId] = {
    id: orderId,
    phone: cleanPhone,
    plan: planKey,
    label: plan.label,
    amount: plan.amount,
    days: plan.days,
    status: 'PENDING',
    paymentMode: 'WHATSAPP_MANUAL',
    paymentMethod: method,
    paymentNumber: method === 'MIXX_BY_YAS' ? '72204628' : '96059173',
    createdAt: Date.now(),
    bot: true,
  };
  writeSubscriptionOrders(orders);
  setWhatsAppBotSession(cleanPhone, { state:'PAYMENT_PENDING', plan:planKey, orderId, paymentMethod:method });
  return { order: orders[orderId] };
}


async function sendWhatsAppBotMessage(phone, message) {
  if (!sock || !baileysConnected) throw new Error('Baileys not connected');
  return sendWhatsAppMessage(toJid(phone), message);
}

// ========================
// TERMINAL ANNOUNCEMENTS + MAINTENANCE CONTROLS
// ========================
const consoleRL = readline.createInterface({ input: process.stdin, output: process.stdout });
let consoleMode = 'command';
let pendingBroadcastText = '';
let startupBroadcastPrompted = false;
let broadcastInProgress = false;

function showConsoleHelp() {
  console.log('\n🧰 COMMANDES TERMINAL MIABE');
  console.log('  annonce              Envoyer un message personnalisé aux clients');
  console.log('  maintenance on       Activer la maintenance et prévenir les clients');
  console.log('  maintenance off      Désactiver la maintenance et prévenir les clients');
  console.log('  status               Afficher la connexion et l’état maintenance');
  console.log('  verifier-paiements   Vérifier les commandes en attente');
  console.log('  effacer users        Sauvegarder puis effacer les comptes (confirmation renforcée)');
  console.log('  aide                 Afficher cette aide');
  console.log('');
}

function promptStartupBroadcastOnce() {
  if (startupBroadcastPrompted || !process.stdin.isTTY) return;
  startupBroadcastPrompted = true;
  console.log(`\n📣 Envoyer une notification ${maintenanceState.enabled ? 'de maintenance' : 'de démarrage'} à tous les clients enregistrés ? (o/n)`);
  consoleRL.setPrompt('Envoyer ? [o/n] > ');
  consoleMode = 'startup-confirm';
  consoleRL.prompt();
}

async function broadcastToRegisteredClients(message) {
  if (broadcastInProgress) {
    console.log('⚠️ Un envoi collectif est déjà en cours.');
    return { sent: 0, failed: 0, skipped: true };
  }
  if (!sock || !baileysConnected) {
    console.log('❌ WhatsApp n’est pas connecté. Aucun message envoyé.');
    return { sent: 0, failed: 0, skipped: true };
  }
  const users = readUsers();
  const recipients = [...new Set(Object.keys(users).map(normalizePhone).filter(phone => {
    const digits = String(phone || '').replace(/\D/g, '');
    return digits.length >= 8 && digits.length <= 15;
  }))];
  if (!recipients.length) {
    console.log('ℹ️ Aucun numéro client valide dans data/users.json.');
    return { sent: 0, failed: 0 };
  }

  broadcastInProgress = true;
  let sent = 0;
  let failed = 0;
  console.log(`📣 Envoi en cours à ${recipients.length} client(s), avec une pause de 2 secondes.`);
  try {
    for (const phone of recipients) {
      try {
        await sendWhatsAppBotMessage(phone, message);
        sent++;
        console.log(`✓ Envoyé : ${phone}`);
      } catch (error) {
        failed++;
        console.error(`✗ Échec ${phone} : ${error?.message || error}`);
      }
      // Pacing to avoid a burst of outbound messages.
      await new Promise(resolve => setTimeout(resolve, 2000));
    }
  } finally {
    broadcastInProgress = false;
    console.log(`📊 Envoi terminé : ${sent} envoyé(s), ${failed} échec(s).`);
  }
  return { sent, failed };
}

const PAYMENT_FOLLOWUP_AFTER_MS = Math.max(5, Number(process.env.PAYMENT_FOLLOWUP_AFTER_MINUTES || 30)) * 60 * 1000;
let paymentFollowupCheckRunning = false;

async function checkPendingPaymentFollowups(forceLog = false) {
  if (paymentFollowupCheckRunning) return;
  if (!sock || !baileysConnected) {
    if (forceLog) console.log('WhatsApp non connecté ; vérification reportée.');
    return;
  }
  paymentFollowupCheckRunning = true;
  const now = Date.now();
  let notified = 0;
  let failed = 0;
  try {
    const orders = readSubscriptionOrders();
    let changed = false;
    for (const order of Object.values(orders)) {
      if (!order || order.bot !== true || order.paymentMode !== 'WHATSAPP_MANUAL' || order.status !== 'PENDING') continue;
      if (order.followupNotifiedAt || now - Number(order.createdAt || now) < PAYMENT_FOLLOWUP_AFTER_MS) continue;
      const phone = normalizePhone(order.phone);
      if (!phone) continue;
      const hasReference = /^\d{10}$/.test(String(order.transactionReference || ''));
      const message = hasReference
        ? '⏳ *Paiement toujours en vérification*\n\nNous avons reçu ta référence. La vérification de ton paiement est toujours en cours. Si tu as déjà payé et que ton abonnement ne s’active pas, contacte le support en indiquant ta référence.'
        : '⏳ *Commande toujours en attente*\n\nSi tu as payé, envoie ta référence au format exact : *Ref 1234567890* (10 chiffres). Si tu ne souhaites plus continuer, envoie *ANNULER*.';
      try {
        await sendWhatsAppBotMessage(phone, message);
        order.followupNotifiedAt = now;
        order.followupType = hasReference ? 'REFERENCE_PENDING' : 'REFERENCE_MISSING';
        orders[order.id] = order;
        changed = true;
        notified++;
        console.log(`✓ Rappel paiement envoyé : ${phone} (${hasReference ? 'référence reçue' : 'référence manquante'})`);
      } catch (error) {
        failed++;
        console.warn(`✗ Rappel paiement impossible pour ${phone}:`, error?.message || error);
      }
      await new Promise(resolve => setTimeout(resolve, 1200));
    }
    if (changed) writeSubscriptionOrders(orders);
    if (forceLog || notified || failed) console.log(`📊 Suivi paiements : ${notified} rappel(s), ${failed} échec(s).`);
  } finally {
    paymentFollowupCheckRunning = false;
  }
}

// Vérifie régulièrement les commandes qui n’ont pas abouti, sans rejeter ni annuler automatiquement.
setInterval(() => {
  checkPendingPaymentFollowups(false).catch(error => console.error('Suivi paiements échoué:', error?.message || error));
}, 5 * 60 * 1000);

function askConsoleConfirmation(mode, question) {
  consoleMode = mode;
  console.log(question);
  consoleRL.setPrompt('Confirmer ? [o/n] > ');
  consoleRL.prompt();
}

consoleRL.on('line', (rawLine) => {
  const line = String(rawLine || '').trim();
  const lower = line.toLowerCase();
  const yes = ['o', 'oui', 'y', 'yes'].includes(lower);
  const no = ['n', 'non', 'no'].includes(lower);

  if (consoleMode === 'users-delete-confirm') {
    if (yes) {
      consoleMode = 'users-delete-phrase';
      console.log('⚠️ Dernière étape : tape exactement SUPPRIMER TOUS LES UTILISATEURS pour continuer.');
      consoleRL.setPrompt('Confirmation exacte > ');
    } else {
      consoleMode = 'command';
      consoleRL.setPrompt('MIABE> ');
      console.log('Suppression annulée.');
      consoleRL.prompt();
    }
    return;
  }

  if (consoleMode === 'users-delete-phrase') {
    consoleMode = 'command';
    consoleRL.setPrompt('MIABE> ');
    if (line === 'SUPPRIMER TOUS LES UTILISATEURS') {
      try {
        if (fs.existsSync(USERS_FILE)) {
          const backupPath = `${USERS_FILE}.backup-${new Date().toISOString().replace(/[:.]/g, '-')}`;
          fs.copyFileSync(USERS_FILE, backupPath);
          writeUsers({});
          console.log(`✅ Comptes effacés. Sauvegarde conservée : ${backupPath}`);
          console.log('ℹ️ Les commandes de paiement, sessions et autres fichiers n’ont pas été supprimés.');
        } else {
          writeUsers({});
          console.log('ℹ️ Aucun fichier users.json n’existait ; un fichier vide a été créé.');
        }
      } catch (error) {
        console.error('❌ Suppression impossible :', error.message);
      }
    } else {
      console.log('❌ Texte incorrect. Suppression annulée.');
    }
    consoleRL.prompt();
    return;
  }

  if (consoleMode === 'startup-confirm') {
    consoleMode = 'command';
    consoleRL.setPrompt('MIABE> ');
    if (yes) {
      broadcastToRegisteredClients(maintenanceState.enabled ? (maintenanceState.message || '🛠️ MIABE STATUS HD est en maintenance. Réessaie plus tard.') : '✅ MIABE STATUS HD est démarré et connecté. Le service est disponible.').catch(error => console.error('Annonce démarrage échouée:', error));
    } else {
      console.log('ℹ️ Notification de démarrage ignorée.');
    }
    showConsoleHelp();
    consoleRL.prompt();
    return;
  }

  if (consoleMode === 'broadcast-message') {
    if (!line) {
      console.log('Le message est vide. Tape le texte à envoyer :');
      consoleRL.prompt();
      return;
    }
    pendingBroadcastText = line;
    askConsoleConfirmation('broadcast-confirm', `\n📣 Message à envoyer :\n${pendingBroadcastText}\n\nEnvoyer à tous les clients enregistrés ?`);
    return;
  }

  if (consoleMode === 'broadcast-confirm') {
    consoleMode = 'command';
    consoleRL.setPrompt('MIABE> ');
    if (yes) broadcastToRegisteredClients(pendingBroadcastText).catch(error => console.error('Annonce échouée:', error));
    else console.log('ℹ️ Annonce annulée.');
    pendingBroadcastText = '';
    consoleRL.prompt();
    return;
  }

  if (consoleMode === 'maintenance-on-confirm') {
    consoleMode = 'command';
    consoleRL.setPrompt('MIABE> ');
    if (yes) {
      maintenanceState = { enabled: true, message: '🛠️ MIABE STATUS HD est en maintenance. Réessaie un peu plus tard.' };
      writeMaintenanceState(maintenanceState);
      console.log('🛠️ Mode maintenance ACTIVÉ. Les clients ne peuvent plus utiliser le bot jusqu’à sa désactivation.');
      broadcastToRegisteredClients(maintenanceState.message).catch(error => console.error('Annonce maintenance échouée:', error));
    } else console.log('ℹ️ Activation de la maintenance annulée.');
    consoleRL.prompt();
    return;
  }

  if (consoleMode === 'maintenance-off-confirm') {
    consoleMode = 'command';
    consoleRL.setPrompt('MIABE> ');
    if (yes) {
      maintenanceState = { enabled: false, message: '' };
      writeMaintenanceState(maintenanceState);
      console.log('✅ Mode maintenance DÉSACTIVÉ.');
      broadcastToRegisteredClients('✅ MIABE STATUS HD est de nouveau disponible. Tu peux reprendre tes envois.').catch(error => console.error('Annonce reprise échouée:', error));
    } else console.log('ℹ️ Désactivation de la maintenance annulée.');
    consoleRL.prompt();
    return;
  }

  if (!line) { consoleRL.prompt(); return; }
  if (['aide', 'help', '?'].includes(lower)) {
    showConsoleHelp();
  } else if (['annonce', 'broadcast'].includes(lower)) {
    consoleMode = 'broadcast-message';
    console.log('✍️ Tape le message à envoyer (une seule ligne) :');
    consoleRL.setPrompt('Message > ');
    consoleRL.prompt();
    return;
  } else if (lower === 'maintenance on' || lower === 'maintenance activer') {
    askConsoleConfirmation('maintenance-on-confirm', '⚠️ Activer la maintenance et envoyer un avis à tous les clients ?');
    return;
  } else if (lower === 'maintenance off' || lower === 'maintenance desactiver' || lower === 'maintenance désactiver') {
    askConsoleConfirmation('maintenance-off-confirm', 'Désactiver la maintenance et annoncer la reprise à tous les clients ?');
    return;
  } else if (lower === 'status' || lower === 'statut') {
    console.log(`WhatsApp : ${baileysConnected ? 'connecté' : 'déconnecté'} | Maintenance : ${maintenanceState.enabled ? 'ACTIVÉE' : 'désactivée'} | Envoi collectif : ${broadcastInProgress ? 'en cours' : 'inactif'}`);
  } else if (['effacer users', 'supprimer users', 'effacer utilisateurs'].includes(lower)) {
    askConsoleConfirmation('users-delete-confirm', '⚠️ Cette action va vider data/users.json après création d’une sauvegarde. Les commandes et autres fichiers ne seront pas effacés. Continuer ?');
    return;
  } else if (['verifier-paiements', 'vérifier-paiements', 'paiements en attente'].includes(lower)) {
    checkPendingPaymentFollowups(true).catch(error => console.error('Vérification paiements échouée:', error.message));
  } else {
    console.log('Commande inconnue. Tape « aide » pour la liste.');
  }
  consoleRL.setPrompt('MIABE> ');
  consoleRL.prompt();
});

consoleRL.on('close', () => {
  // The HTTP server remains active if stdin is closed (e.g. a service manager).
});

async function sendWhatsAppBotPaymentLink(phone, _paymentUrl, planKey, orderId = '', paymentMethod = '') {
  const plan = subscriptionPlan(planKey);
  const amount = plan?.amount?.toLocaleString('fr-FR') || '';
  const method = String(paymentMethod || '').toUpperCase();
  const paymentNumber = method === 'MIXX_BY_YAS' ? '72204628' : '96059173';
  const methodLabel = method === 'MIXX_BY_YAS' ? 'MIXX BY YAS' : 'MOOV MONEY';

  await sendWhatsAppBotMessage(phone,
    `✅ Ta commande est bien enregistrée !\n\n` +
    `📦 Offre : *${plan?.label || ''}*\n` +
    `💰 Montant : *${amount} FCFA*\n` +
    `💳 Paiement : *${methodLabel}*\n` +
    `📱 Numéro : *${paymentNumber}*\n` +
    (orderId ? `🧾 Référence : *${orderId}*\n\n` : '\n') +
    `Effectue le paiement de *${amount} FCFA* sur le numéro *${paymentNumber}* via ${methodLabel}.\n\n` +
    'Après le paiement, envoie la référence de transaction composée de 10 chiffres au format : *Ref 1234567890*.'
  );
}


function canonicalWhatsAppAdminPhone(phone) {
  // Compare phone numbers as digits only: +228..., 00228..., and 228... must match.
  return String(phone || '').replace(/\D/g, '').replace(/^00/, '');
}

function getWhatsAppAdminPhones() {
  const configured = [
    process.env.ADMIN_WHATSAPP_NUMBERS || '',
    process.env.ADMIN_WHATSAPP_NUMBER || '',
  ].join(',');
  return [...new Set(configured.split(/[,;\r\n]+/).map(canonicalWhatsAppAdminPhone).filter(Boolean))];
}

function isWhatsAppAdmin(phone) {
  const cleanPhone = canonicalWhatsAppAdminPhone(phone);
  return Boolean(cleanPhone && getWhatsAppAdminPhones().includes(cleanPhone));
}

async function notifyAdminWhatsAppOrder(order) {
  const adminPhones = getWhatsAppAdminPhones();
  if (!adminPhones.length || !order || !/^\d{10}$/.test(String(order.transactionReference || ''))) return false;
  const plan = subscriptionPlan(order.plan);
  const amount = plan?.amount?.toLocaleString('fr-FR') || String(order.amount || '');
  const message =
    '🔔 *COMMANDE MIABE STATUS HD*\n\n' +
    `📱 Numéro émetteur / client : *${normalizePhone(order.phone)}*\n` +
    `📦 Offre : ${plan?.label || order.label || order.plan}\n` +
    `💰 Montant : ${amount} FCFA\n` +
    `💳 Paiement : ${order.paymentMethod === 'MIXX_BY_YAS' ? 'MIXX BY YAS' : 'MOOV MONEY'}\n` +
    `📱 Numéro de paiement : ${order.paymentNumber || '—'}\n` +
    `🧾 Commande : ${order.id}\n` +
    `🔢 Référence de transaction : ${order.transactionReference || 'Pas encore reçue'}\n\n` +
    (order.status === 'ACTIVATED' ? '✅ Cette commande est déjà activée.' :
      '🚨 Vérifie le paiement.\n' +
      `Réponds *YES${order.transactionReference}* pour activer ou *NO${order.transactionReference}* pour refuser.`);
  let sent = false;
  for (const adminPhone of adminPhones) {
    try {
      await sendWhatsAppBotMessage(adminPhone, message);
      sent = true;
    } catch (err) {
      console.warn(`WhatsApp bot: notification admin impossible pour ${adminPhone}:`, err?.message || err);
    }
  }
  return sent;
}

async function handleWhatsAppAdminCommand(phone, text) {
  if (!isWhatsAppAdmin(phone)) return false;
  const cleanPhone = normalizePhone(phone);
  const input = String(text || '').trim();
  const upper = input.toUpperCase().replace(/\s+/g, ' ');
  const send = message => sendWhatsAppBotMessage(cleanPhone, message);
  // Declare the shared regex match before its first use (USERS/LISTE/etc.).
  // A later `let match` put the binding in the temporal dead zone and crashed
  // every admin command that reached the USERS parser.
  let match;
  const help = '🛠️ *ADMIN MIABE*\n' +
    'CMD — aide\n' +
    'LISTE — paiements à traiter\n' +
    'USERS [page] — lister les utilisateurs et abonnements\n' +
    'INFO numéro — détail d’un utilisateur\n' +
    'YESréférence — valider\n' +
    'NOréférence — refuser\n' +
    'OFFnuméro — révoquer';

  if (['CMD', 'AIDE', 'ADMIN AIDE', 'ADMIN HELP', 'ADMIN', 'HELP'].includes(upper)) {
    await send(help); return true;
  }

  // Liste paginée de tous les comptes, avec leur statut et leurs périodes payées futures.
  match = input.match(/^USERS(?:\s+(\d+))?$/i);
  if (match) {
    const users = readUsers();
    const entries = Object.entries(users).sort((a, b) =>
      normalizePhone(a[0]).localeCompare(normalizePhone(b[0]))
    );
    const pageSize = 10;
    const totalPages = Math.max(1, Math.ceil(entries.length / pageSize));
    const page = Math.min(Math.max(1, Number(match[1] || 1)), totalPages);
    const slice = entries.slice((page - 1) * pageSize, page * pageSize);
    if (!entries.length) {
      await send('👥 Aucun utilisateur enregistré.');
      return true;
    }
    const now = Date.now();
    const lines = slice.map(([key, user], index) => {
      const phoneNumber = normalizePhone(user?.phone || key);
      const access = accountAccess(user);
      const queue = Array.isArray(user?.subscriptionQueue) ? user.subscriptionQueue : [];
      const paidFuture = queue.filter(item => item && item.status === 'PAID' && Number(item.endsAt || 0) > now)
        .sort((a, b) => Number(a.startsAt || 0) - Number(b.startsAt || 0));
      const current = paidFuture.find(item => Number(item.startsAt || 0) <= now && Number(item.endsAt || 0) > now);
      const next = paidFuture.find(item => Number(item.startsAt || 0) > now);
      const plan = current?.label || user?.currentPlanLabel || user?.lastManualSubscription?.plan || '—';
      const statusLabel = ({ SUBSCRIBED: 'ACTIF', TRIAL: 'ESSAI', EXPIRED: 'EXPIRÉ', REVOKED: 'RÉVOQUÉ', SIGNED_OUT: 'SANS ACCÈS' })[access.status] || access.status;
      return `${(page - 1) * pageSize + index + 1}. ${phoneNumber}\n   Statut: ${statusLabel}\n   Offre: ${plan}\n   Expire: ${access.until ? botFormatDate(access.until) : '—'}${next ? `\n   Prochain: ${next.label || next.plan} (${botFormatDate(next.startsAt)})` : ''}`;
    });
    await send(`👥 *UTILISATEURS MIABE*\nPage ${page}/${totalPages} · ${entries.length} compte(s)\n\n${lines.join('\n\n')}\n\n${page < totalPages ? `Page suivante: USERS ${page + 1}` : 'Fin de la liste.'}`);
    return true;
  }

  if (['LISTE', 'COMMANDES'].includes(upper)) {
    const orders = Object.values(readSubscriptionOrders())
      .filter(order => order?.bot === true && order.paymentMode === 'WHATSAPP_MANUAL' && /^\d{10}$/.test(String(order.transactionReference || '')) && !['ACTIVATED', 'REJECTED'].includes(order.status))
      .sort((a,b) => Number(a.createdAt || 0) - Number(b.createdAt || 0));
    if (!orders.length) { await send('Aucune commande en attente.'); return true; }
    await send('📋 *EN ATTENTE*\n' + orders.slice(0, 12).map(order =>
      `${normalizePhone(order.phone)} · ${Number(order.amount || 0).toLocaleString('fr-FR')} F\nRéf: ${order.transactionReference}\nYES${order.transactionReference} / NO${order.transactionReference}`
    ).join('\n\n'));
    return true;
  }

  match = input.match(/^(?:COMMANDE)\s+(.+)$/i);
  if (match) {
    const order = readSubscriptionOrders()[match[1].trim()];
    if (!order || order.bot !== true) await send('Commande introuvable.');
    else await send(`${order.id}\nClient: ${normalizePhone(order.phone)}\nOffre: ${order.label || order.plan}\nMontant: ${Number(order.amount || 0).toLocaleString('fr-FR')} F\nRéf: ${order.transactionReference || 'absente'}\nÉtat: ${order.status}`);
    return true;
  }

  // Paiement: format court demandé par l'admin, sans espace ni ID de commande.
  // Accepte aussi YES 1234567890 / NO 1234567890 pour tolérer un espace.
  match = input.match(/^(?:YES|OUI|OK|VALIDER)\s*(\d{10})$/i);
  if (match) {
    const reference = match[1];
    const orders = readSubscriptionOrders();
    const candidates = Object.values(orders).filter(item => item?.bot === true && item.paymentMode === 'WHATSAPP_MANUAL' && String(item.transactionReference || '') === reference);
    if (!candidates.length) { await send('Référence introuvable.'); return true; }
    const pending = candidates.filter(item => !['ACTIVATED', 'PAID', 'REJECTED'].includes(item.status));
    if (pending.length !== 1) { await send(pending.length ? 'Référence liée à plusieurs commandes. Vérifie LISTE.' : 'Commande déjà traitée.'); return true; }
    const order = pending[0]; const orderId = order.id;
    if (['ACTIVATED', 'PAID'].includes(order.status)) { await send('Commande déjà traitée.'); return true; }
    if (!/^\d{10}$/.test(String(order.transactionReference || ''))) { await send('En attente de la référence client.'); return true; }
    if (!readUsers()[normalizePhone(order.phone)]) { await send('Compte client introuvable.'); return true; }
    order.status = 'PAID'; order.paymentVerifiedAt = Date.now(); order.verifiedBy = cleanPhone;
    orders[orderId] = order; writeSubscriptionOrders(orders);
    await finalizeWhatsAppBotPayment(order);
    const refreshed = readSubscriptionOrders();
    if (refreshed[orderId]) { refreshed[orderId].status = 'ACTIVATED'; refreshed[orderId].activatedAt = Date.now(); refreshed[orderId].activatedBy = cleanPhone; writeSubscriptionOrders(refreshed); }
    await send(`✅ Activé: ${orderId}`); return true;
  }

  match = input.match(/^(?:NO|NON|REFUSER)\s*(\d{10})$/i);
  if (match) {
    const reference = match[1]; const orders = readSubscriptionOrders();
    const candidates = Object.values(orders).filter(item => item?.bot === true && item.paymentMode === 'WHATSAPP_MANUAL' && String(item.transactionReference || '') === reference);
    if (!candidates.length) { await send('Référence introuvable.'); return true; }
    const pending = candidates.filter(item => !['ACTIVATED', 'PAID', 'REJECTED'].includes(item.status));
    if (pending.length !== 1) { await send(pending.length ? 'Référence liée à plusieurs commandes. Vérifie LISTE.' : 'Commande déjà traitée.'); return true; }
    const order = pending[0]; const orderId = order.id;
    if (['ACTIVATED', 'PAID'].includes(order.status)) { await send('Déjà payée/activée; refus impossible.'); return true; }
    order.status = 'REJECTED'; order.rejectedAt = Date.now(); order.rejectedBy = cleanPhone; orders[orderId] = order; writeSubscriptionOrders(orders);
    try {
      await sendWhatsAppBotMessage(order.phone,
        '❌ *PAIEMENT / COMMANDE REFUSÉ(E)*\n\n' +
        `Ta commande MIABE STATUS HD pour l’offre *${order.label || order.plan || 'sélectionnée'}* a été refusée par un administrateur.\n` +
        `Référence de transaction : *${order.transactionReference || reference}*\n` +
        (Number(order.amount || 0) ? `Montant déclaré : *${Number(order.amount).toLocaleString('fr-FR')} FCFA*\n` : '') +
        'Si tu as réellement payé, contacte le support et communique cette référence.');
    } catch (err) { console.warn(`Notification de refus impossible pour ${normalizePhone(order.phone)}:`, err?.message || err); }
    await send(`❌ Commande refusée: ${orderId}. Notification client envoyée si WhatsApp est disponible.`); return true;
  }

  match = input.match(/^(?:OFF|REVOQUER|RÉVOQUER|RESILIER|RÉSILIER|ANNULER)\s+([+\d][+\d\s-]{6,})$/i);
  if (match) {
    const clientPhone = normalizePhone(match[1]); const users = readUsers(); const user = users[clientPhone];
    if (!user) { await send(`Compte introuvable: ${clientPhone}`); return true; }
    const now = Date.now();
    const activeUntil = Number(user.subscriptionUntil || 0);
    const paidQueue = Array.isArray(user.subscriptionQueue) ? user.subscriptionQueue.filter(item => item && item.status === 'PAID') : [];
    if (activeUntil <= now && paidQueue.length === 0 && user.subscriptionRevokedAt) { await send('Abonnement déjà révoqué.'); return true; }
    if (activeUntil <= now && paidQueue.length === 0 && !user.trialUntil) { await send('Aucun abonnement actif ou futur à révoquer.'); return true; }
    // Révocation définitive des périodes actuelles et futures : supprimer la file
    // d'abonnements du compte pour qu'un nouvel achat reparte de zéro.
    user.subscriptionQueue = [];
    user.subscriptionUntil = 0; user.trialUntil = 0;
    delete user.currentPlan;
    delete user.currentPlanLabel;
    delete user.nextSubscription;
    user.subscriptionRevokedAt = now; user.subscriptionRevokedBy = cleanPhone;
    user.subscriptionRevocationReason = 'Révocation WhatsApp admin';
    user.subscriptionCanceledAt = now; user.subscriptionCanceledBy = cleanPhone;
    users[clientPhone] = user; writeUsers(users);
    // Annuler aussi les demandes de paiement non encore traitées de ce compte,
    // afin qu'une ancienne référence ne puisse pas réactiver une ancienne commande.
    const clientOrders = readSubscriptionOrders();
    let ordersChanged = false;
    for (const order of Object.values(clientOrders)) {
      if (order && normalizePhone(order.phone) === clientPhone && order.bot === true &&
          !['ACTIVATED', 'REJECTED', 'PAID'].includes(order.status)) {
        order.status = 'REJECTED';
        order.rejectedAt = now;
        order.rejectedBy = cleanPhone;
        order.rejectionReason = 'Compte révoqué par administrateur';
        ordersChanged = true;
      }
    }
    if (ordersChanged) writeSubscriptionOrders(clientOrders);
    try {
      const sessions = readAuthSessions(); let changed = false;
      for (const [token, session] of Object.entries(sessions)) {
        if (session && normalizePhone(session.phone) === clientPhone) { delete sessions[token]; changed = true; }
      }
      if (changed) writeAuthSessions(sessions);
    } catch (err) { console.warn('Session invalidation after WhatsApp revocation failed:', err.message); }
    try {
      await sendWhatsAppBotMessage(clientPhone,
        '⛔ *ABONNEMENT RÉVOQUÉ*\n\n' +
        'Un administrateur a révoqué ton accès à MIABE STATUS HD. Ton abonnement actif et tes périodes payées en attente ont été annulés.\n\n' +
        'Si tu penses qu’il s’agit d’une erreur, contacte le support.');
    } catch (err) { console.warn(`Notification de révocation impossible pour ${clientPhone}:`, err?.message || err); }
    await send(`⛔ Accès révoqué: ${clientPhone}. Notification client envoyée si WhatsApp est disponible.`); return true;
  }

  match = input.match(/^(?:INFO|STATUT)\s+([+\d][+\d\s-]{6,})$/i);
  if (match) {
    const clientPhone = normalizePhone(match[1]); const user = readUsers()[clientPhone];
    if (!user) await send(`Compte introuvable: ${clientPhone}`);
    else {
      const access = accountAccess(user);
      const queue = Array.isArray(user.subscriptionQueue) ? user.subscriptionQueue.filter(x => x && x.status === 'PAID') : [];
      const current = queue.find(x => Number(x.startsAt || 0) <= Date.now() && Number(x.endsAt || 0) > Date.now());
      await send(`Client: ${clientPhone}\nÉtat: ${access.status}\nOffre: ${current?.label || user.currentPlanLabel || '—'}\nExpire: ${access.until ? botFormatDate(access.until) : '—'}`);
    }
    return true;
  }

  match = input.match(/^(?:ON|ACTIVER)\s+([+\d][+\d\s-]{6,})\s+(1m|6m|12m|1|2|3)$/i);
  if (match) {
    const clientPhone = normalizePhone(match[1]);
    const planKey = ({'1':'1m','2':'6m','3':'12m'})[match[2].toLowerCase()] || match[2].toLowerCase();
    const plan = subscriptionPlan(planKey);
    if (!plan) { await send('Formule invalide: 1m, 6m ou 12m.'); return true; }
    ensureBotUser(clientPhone);
    const orderId = `MIABE-ADMIN-${Date.now().toString(36).toUpperCase()}-${crypto.randomBytes(4).toString('hex').toUpperCase()}`;
    const order = { id:orderId, phone:clientPhone, plan:planKey, label:plan.label, amount:plan.amount, days:plan.days, status:'PAID', paymentMode:'ADMIN_MANUAL', paymentMethod:'ADMIN', paymentNumber:'—', transactionReference:'ADMIN-ACTIVATION', createdAt:Date.now(), paymentVerifiedAt:Date.now(), verifiedBy:cleanPhone, bot:true };
    const orders = readSubscriptionOrders(); orders[orderId] = order; writeSubscriptionOrders(orders);
    await finalizeWhatsAppBotPayment(order);
    const refreshed = readSubscriptionOrders(); if (refreshed[orderId]) { refreshed[orderId].status = 'ACTIVATED'; refreshed[orderId].activatedAt = Date.now(); refreshed[orderId].activatedBy = cleanPhone; writeSubscriptionOrders(refreshed); }
    await send(`✅ Activé ${clientPhone}: ${plan.label}`); return true;
  }

  if (/^(?:(?:YES|NO|OUI|OK|VALIDER|NON|REFUSER)\s*\d{10}|CMD|YES|OUI|NO|ADMIN|AIDE|HELP|LISTE|USERS|COMMANDES|COMMANDE|OK|VALIDER|NON|REFUSER|OFF|REVOQUER|RÉVOQUER|RESILIER|RÉSILIER|ANNULER|INFO|STATUT|ON|ACTIVER)\b/i.test(input)) {
    await send('Commande inconnue. Envoie AIDE.'); return true;
  }
  return false;
}

async function finalizeWhatsAppBotPayment(order) {
  const phone = normalizePhone(order.phone);
  const usersBefore = readUsers();
  const beforeUser = usersBefore[phone] || null;
  const beforeAccess = accountAccess(beforeUser);
  const wasActive = beforeAccess.status === 'SUBSCRIBED' && beforeAccess.access === true;
  const previousExpiry = Number(beforeAccess.until || beforeUser?.subscriptionUntil || 0);

  const applied = applyPaidSubscription(order);
  if (!applied) {
    console.error(`WhatsApp bot: impossible d'activer ${order.id} pour ${phone}`);
    return;
  }

  const users = readUsers();
  const user = users[phone];
  const queue = Array.isArray(user?.subscriptionQueue) ? user.subscriptionQueue : [];
  const validPaid = queue.filter(item => item && item.status === 'PAID' && Number(item.endsAt || 0) <= Date.now() + 5 * 365 * 86400000);
  const queueItem = findSubscriptionQueueItem(user, order.id);
  const expiration = Math.max(Number(user?.subscriptionUntil || 0), ...validPaid.map(item => Number(item.endsAt || 0)), Number(queueItem?.endsAt || 0));
  const renewal = wasActive || previousExpiry > Date.now();

  setWhatsAppBotSession(phone, {
    state: 'COMPLETED',
    plan: order.plan,
    orderId: order.id,
    expiresAt: expiration,
  });

  const confirmation = renewal
    ? ('✅ *Réabonnement confirmé !*\n\n' +
       '🎉 Ton nouvel abonnement a été ajouté à celui qui est en cours. La durée a été cumulée automatiquement.\n\n' +
       `📦 Nouvelle formule : ${order.label}\n` +
       `💰 Montant payé : ${Number(order.amount).toLocaleString('fr-FR')} FCFA\n` +
       `📅 Nouvelle date d’expiration : *${botFormatDate(expiration)}*\n\n` +
       'Merci pour ta fidélité !')
    : ('✅ *Paiement confirmé !*\n\n' +
       '🎉 Ton abonnement MIABE STATUS HD est maintenant actif.\n\n' +
       `📦 Formule : ${order.label}\n` +
       `💰 Montant payé : ${Number(order.amount).toLocaleString('fr-FR')} FCFA\n` +
       `📅 Date d’expiration : *${botFormatDate(expiration)}*\n\n` +
       'Merci pour ta confiance !');

  try {
    await sendWhatsAppBotMessage(phone, confirmation);
    console.log(`✓ WhatsApp bot: payment confirmation sent to ${phone} for ${order.id}`);
  } catch (err) {
    console.error(`WhatsApp bot confirmation failed for ${phone}:`, err.message);
  }
}

async function handleWhatsAppSalesBot(phone, text, userId = '', messageMeta = {}) {
  if (!WHATSAPP_BOT_ENABLED) return false;

  const cleanPhone = normalizePhone(phone);
  if (!cleanPhone) return false;

  const normalized = String(text || '').trim().toLowerCase();
  const session = getWhatsAppBotSession(cleanPhone);
  const userBeforeBotMessage = readUsers()[cleanPhone] || null;
  const isNewBotContact = !userBeforeBotMessage?.lastWhatsAppBotAt;
  const isNewNumberEver = !phoneHasAccountHistory(cleanPhone);

  // Do not steal existing activation-code or website-auth messages.
  if (/\bauth-[a-z0-9]{6}\b/i.test(text || '')) return false;
  if (/\bcode\b\s*(?:is)?\s*:?\s*[A-Z0-9]{9}\b/i.test(text || '')) return false;
  if (/\bactivation code[:\s]+[A-Z0-9]{9}\b/i.test(text || '')) return false;
  if (/\b[A-Z0-9]{9}\b/.test(text || '') && String(text).trim() === String(text).trim().toUpperCase()) return false;

  const botUser = ensureBotUser(cleanPhone, userId, { trialOfferEligible: isNewNumberEver });

  // IMPORTANT: a completed WhatsApp conversation must never remain stuck on
  // the old personal-link response after the subscription has expired or has
  // been revoked by the administrator. Re-read the account state on EVERY
  // incoming message so the bot can restart the renewal flow automatically.
  const currentUsers = readUsers();
  const currentUser = currentUsers[cleanPhone] || botUser;
  const currentAccess = accountAccess(currentUser);
  const paidActive = currentAccess.status === 'SUBSCRIBED' && currentAccess.access === true;


  // Consistent cancellation for unfinished purchase steps. Never erase a payment
  // already submitted for admin verification.
  if (['annuler', 'cancel'].includes(normalized) && session && ['CHOOSE_PLAN', 'CONFIRM_PLAN', 'CHOOSE_PAYMENT', 'WAITING_PAYMENT_REFERENCE', 'WAITING_REFERENCE', 'PAYMENT_REFERENCE'].includes(String(session.state || '').toUpperCase())) {
    setWhatsAppBotSession(cleanPhone, null);
    await sendWhatsAppBotMessage(cleanPhone, '✅ Achat annulé. Aucun nouvel abonnement n’a été créé. Envoie *MENU* pour recommencer quand tu veux.');
    return true;
  }
  if (['annuler', 'cancel'].includes(normalized) && session && /PAYMENT_PENDING|WAITING_ADMIN|VERIFYING_PAYMENT/.test(String(session.state || '').toUpperCase())) {
    const referenceAlreadySent = Boolean(session.transactionReference);
    if (referenceAlreadySent) {
      await sendWhatsAppBotMessage(cleanPhone,
        'ℹ️ Référence déjà transmise : vérification en cours. Contacte le support pour toute correction.\n\n' + botHelpText(cleanPhone));
      return true;
    }

    // Avant réception d'une référence, le client peut annuler la commande en attente.
    const orders = readSubscriptionOrders();
    const pendingOrder = session.orderId ? orders[session.orderId] : null;
    if (pendingOrder && !pendingOrder.transactionReference) {
      pendingOrder.status = 'CANCELLED';
      pendingOrder.cancelledAt = Date.now();
      writeSubscriptionOrders(orders);
    }
    setWhatsAppBotSession(cleanPhone, null);
    await sendWhatsAppBotMessage(cleanPhone,
      '✅ Commande annulée. Tu peux recommencer avec *MENU*.\n\n' + botHelpText(cleanPhone));
    return true;
  }

  // If the old session is in a completed state but the account is still active,
  // Continue to use the current account state for subscription bookkeeping;
  // all customer-facing replies now use only MENU and ACHETER as commands.

  // ESSAI is strictly one-time and only available to a phone number with no prior account history.
  if (['essai', 'essai gratuit', 'activer essai', 'activer mon essai'].includes(normalized)) {
    const users = readUsers();
    const user = users[cleanPhone] || botUser;
    if (user.trialOfferEligible !== true || user.trialStartedAt || user.trialClaimedAt || user.subscriptionRevokedAt || Number(user.subscriptionUntil || 0) > Date.now() || (Array.isArray(user.subscriptionQueue) && user.subscriptionQueue.some(item => item && item.status === 'PAID'))) {
      await sendWhatsAppBotMessage(cleanPhone, '❌ *Essai gratuit indisponible.*\n\nCette offre est réservée aux numéros qui n’ont jamais eu de compte ou d’abonnement MIABE STATUS HD. Elle ne peut être activée qu’une seule fois. Envoie *MENU* pour voir les offres payantes.');
      return true;
    }
    const now = Date.now();
    user.trialStartedAt = now;
    user.trialClaimedAt = now;
    user.trialUntil = now + 3 * 24 * 60 * 60 * 1000;
    user.trialOfferEligible = false;
    user.trialActivationSource = 'WHATSAPP_COMMAND';
    users[cleanPhone] = user;
    writeUsers(users);
    setWhatsAppBotSession(cleanPhone, { state: 'TRIAL_ACTIVE', trialUntil: user.trialUntil });
    await sendWhatsAppBotMessage(cleanPhone, '🎉 *Ton essai gratuit de 3 jours est activé !*\n\nTu peux maintenant utiliser MIABE STATUS HD jusqu’au *' + botFormatDate(user.trialUntil) + '* inclus.\n\nEnvoie *TUTO* pour apprendre à envoyer tes photos/vidéos ou *MENU* pour voir les abonnements.');
    return true;
  }

  // Account status command: show the sender their own subscription and current offer.
  if (['mon compte', 'compte', 'abonnement', 'mon abonnement', 'offre', 'mon offre'].includes(normalized)) {
    const users = readUsers();
    const user = users[cleanPhone] || botUser;
    const access = accountAccess(user);
    const now = Date.now();
    const queue = Array.isArray(user.subscriptionQueue) ? user.subscriptionQueue : [];
    const activePaid = queue
      .filter(item => item && item.status === 'PAID' && Number(item.startsAt || 0) <= now && Number(item.endsAt || 0) > now)
      .sort((a, b) => Number(b.endsAt || 0) - Number(a.endsAt || 0))[0];
    const nextPaid = queue
      .filter(item => item && item.status === 'PAID' && Number(item.startsAt || 0) > now && Number(item.endsAt || 0) > now)
      .sort((a, b) => Number(a.startsAt || 0) - Number(b.startsAt || 0))[0];
    let statusLabel = '❌ Aucun abonnement actif';
    if (access.status === 'REVOKED') statusLabel = '⛔ Accès suspendu';
    else if (activePaid || (access.status === 'SUBSCRIBED' && access.access)) statusLabel = '✅ Abonnement actif';
    else if (access.status === 'TRIAL' && access.access) statusLabel = '🆓 Essai gratuit actif';
    else if (nextPaid) statusLabel = '⏳ Abonnement payé, en attente de démarrage';

    const currentOffer = activePaid?.label || (access.status === 'SUBSCRIBED' ? (user.currentPlanLabel || user.subscriptionLabel || 'Abonnement actif') : (access.status === 'TRIAL' && access.access ? 'Essai gratuit' : (nextPaid?.label || 'Aucune offre en cours')));
    const expiry = access.until ? botFormatDate(access.until) : (nextPaid ? `Démarre le ${botFormatDate(nextPaid.startsAt)}` : '—');
    const message = '👤 *MON COMPTE MIABE STATUS HD*\n\n' +
      `📱 Numéro : ${cleanPhone}\n` +
      `📌 Statut : ${statusLabel}\n` +
      `📦 Offre en cours : ${currentOffer}\n` +
      `📅 Expiration : ${expiry}\n\n` +
      (nextPaid && activePaid ? `🔜 Offre suivante : ${nextPaid.label || nextPaid.plan} (dès le ${botFormatDate(nextPaid.startsAt)})\n\n` : '') +
      'Pour renouveler ou changer d’offre, envoie *ACHETER*. Pour revoir les offres, envoie *MENU*.';
    await sendWhatsAppBotMessage(cleanPhone, message);
    return true;
  }

  // Public help and tutorial commands work at any point in the conversation.
  if (['tuto', 'tutoriel', 'guide'].includes(normalized)) {
    await sendWhatsAppBotMessage(cleanPhone, botTutorialText());
    return true;
  }
  if (['aide', 'commandes', 'help', 'start', 'commencer'].includes(normalized)) {
    await sendWhatsAppBotMessage(cleanPhone, botHelpText(cleanPhone));
    return true;
  }

  // Les salutations affichent les commandes, même si un paiement est en attente.
  if (/^(yo|salut|bonjour|bonsoir|coucou|hey|hi|hello|wesh|bjr|bsr)[!. ]*$/i.test(String(text || '').trim())) {
    await sendWhatsAppBotMessage(cleanPhone, botHelpText(cleanPhone));
    return true;
  }

  // MENU displays offers; ACHETER starts the purchase flow.
  if (normalized === 'menu') {
    setWhatsAppBotSession(cleanPhone, { state: 'CHOOSE_PLAN' });
    await sendWhatsAppBotMessage(cleanPhone, botOfferText());
    return true;
  }

  if (WHATSAPP_BOT_BUY_KEYWORDS.has(normalized)) {
    setWhatsAppBotSession(cleanPhone, { state: 'CHOOSE_PLAN' });
    await sendWhatsAppBotMessage(cleanPhone,
      '🛒 *Achat d’abonnement*\n\n' +
      'Choisis la formule souhaitée en répondant par *1*, *2* ou *3*.\n\n' +
      botPlanChoicesText()
    );
    return true;
  }

  // Welcome only on the first inbound contact with the bot. ensureBotUser()
  // records lastWhatsAppBotAt on the first message, so the contact is already
  // recognized immediately; no purchase is required. Later unknown messages
  // receive the command guide instead of repeating the welcome indefinitely.
  if (!session) {
    if (isNewBotContact && botUser?.trialOfferEligible === true) {
      await sendWhatsAppBotMessage(cleanPhone, botTrialPromptText());
    } else if (isNewBotContact) {
      await sendWhatsAppBotMessage(cleanPhone, botWelcomeText());
    } else {
      await sendWhatsAppBotMessage(cleanPhone, botHelpText(cleanPhone));
    }
    return true;
  }

  if (session.state === 'CHOOSE_PLAN') {
    const planKey = normalized === '1' ? '1m' : normalized === '2' ? '6m' : normalized === '3' ? '12m' : null;
    if (!planKey) {
      await sendWhatsAppBotMessage(cleanPhone, 'Réponse non reconnue. Réponds *1*, *2* ou *3*. Écris *ANNULER* pour quitter.\n\n' + botPlanChoicesText());
      return true;
    }

    setWhatsAppBotSession(cleanPhone, { state: 'CHOOSE_PAYMENT', plan: planKey });
    await sendWhatsAppBotMessage(cleanPhone, botPaymentMethodText(planKey));
    return true;
  }

  if (session.state === 'CONFIRM_PLAN') {
    if (['non', 'no', 'annuler', 'cancel'].includes(normalized)) {
      setWhatsAppBotSession(cleanPhone, { state: 'CHOOSE_PLAN' });
      await sendWhatsAppBotMessage(cleanPhone, botPlanChoicesText());
      return true;
    }

    if (!['oui', 'yes', 'ok', 'confirmer', 'confirme', '1'].includes(normalized)) {
      await sendWhatsAppBotMessage(cleanPhone,
        '🤔 Réponse non reconnue.\n\n' +
        '➡️ Pour cette étape : réponds *OUI* pour confirmer l’offre, ou *NON* pour revenir aux offres.\n\n' +
        'Envoie *MENU* pour voir les offres ou *ACHETER* pour reprendre un achat.\n\n' + botHelpText(cleanPhone)
      );
      return true;
    }

    setWhatsAppBotSession(cleanPhone, { state:'CHOOSE_PAYMENT', plan:session.plan });
    await sendWhatsAppBotMessage(cleanPhone, botPaymentMethodText(session.plan));
    return true;
  }

  if (session.state === 'CHOOSE_PAYMENT') {
    if (['non', 'no', 'annuler', 'cancel', 'menu', 'offre', 'offres'].includes(normalized)) {
      setWhatsAppBotSession(cleanPhone, { state: 'CHOOSE_PLAN' });
      await sendWhatsAppBotMessage(cleanPhone, botPlanChoicesText());
      return true;
    }

    const paymentMethod = normalized === '1' || normalized.includes('moov')
      ? 'MOOV_MONEY'
      : normalized === '2' || normalized.includes('mixx') || normalized.includes('yas')
        ? 'MIXX_BY_YAS'
        : null;

    if (!paymentMethod) {
      await sendWhatsAppBotMessage(cleanPhone, 'Réponse non reconnue. Choisis *1* pour *MOOV MONEY* ou *2* pour *MIXX BY YAS*.\n\n' + botHelpText(cleanPhone));
      return true;
    }

    try {
      const result = await createWhatsAppBotPayment(cleanPhone, session.plan, paymentMethod);
      await sendWhatsAppBotPaymentLink(cleanPhone, null, result.order.plan, result.order.id, result.order.paymentMethod);
      // L'admin ne reçoit la commande qu'après réception de la référence de paiement.
    } catch (err) {
      setWhatsAppBotSession(cleanPhone, { state: 'CHOOSE_PAYMENT', plan: session.plan });
      await sendWhatsAppBotMessage(cleanPhone, `Impossible d'enregistrer la commande pour le moment.\n\n${err.message}\n\n` + botPaymentMethodText(session.plan));
    }
    return true;
  }

  if (session.state === 'PAYMENT_PENDING') {
    if (['menu', 'offre', 'offres', 'abonnement', 'acheter', 'restart'].includes(normalized)) {
      setWhatsAppBotSession(cleanPhone, { state: 'CHOOSE_PLAN' });
      await sendWhatsAppBotMessage(cleanPhone, botPlanChoicesText());
      return true;
    }

    const referenceMatch = String(text || '').trim().match(/^ref\s+(\d{10})$/i);
    if (referenceMatch) {
      const orders = readSubscriptionOrders();
      const refOrder = session.orderId ? orders[session.orderId] : null;
      if (!refOrder) {
        await sendWhatsAppBotMessage(cleanPhone, 'Commande introuvable. Envoie MENU pour recommencer.');
        return true;
      }
      refOrder.transactionReference = referenceMatch[1];
      refOrder.referenceReceivedAt = Date.now();
      refOrder.status = refOrder.status === 'ACTIVATED' ? 'ACTIVATED' : 'PENDING';
      writeSubscriptionOrders(orders);
      setWhatsAppBotSession(cleanPhone, { ...session, state: 'PAYMENT_PENDING', transactionReference: referenceMatch[1] });
      await notifyAdminWhatsAppOrder(refOrder);
      await sendWhatsAppBotMessage(cleanPhone, 'Référence reçue. Le paiement sera vérifié avant l’activation de ton abonnement.');
      return true;
    }

    // Toute réponse invalide pendant l'attente de paiement rappelle la syntaxe exacte,
    // propose ANNULER, puis affiche immédiatement les commandes disponibles.
    await sendWhatsAppBotMessage(cleanPhone,
      '⚠️ Pour envoyer ta référence, utilise exactement : *Ref 1234567890* (10 chiffres).\n' +
      'Pour annuler cette commande, envoie *ANNULER*.\n\n' +
      botHelpText(cleanPhone));
    return true;
  }

  if (session.state === 'COMPLETED') {
    await sendWhatsAppBotMessage(cleanPhone, botHelpText(cleanPhone));
    return true;
  }

  setWhatsAppBotSession(cleanPhone, { state: 'CHOOSE_PLAN' });
  await sendWhatsAppBotMessage(cleanPhone, botOfferText());
  return true;
}

const authLimiter = rateLimit({ windowMs: 15 * 60 * 1000, max: 20, standardHeaders: true, legacyHeaders: false });
const AUTH_CODE_TTL_MS = 10 * 60 * 1000;

// ========================
// WHATSAPP SUBSCRIPTION LINK
// ========================
app.post('/api/subscription/whatsapp-link', authLimiter, (req,res) => {
  const user = getAuthUser(req);
  if (!user) return res.status(401).json({ error:'Authentification WhatsApp requise.', authenticationRequired:true });

  const planKey = String(req.body?.plan || '').trim().toLowerCase();
  const plan = subscriptionPlan(planKey);
  if (!plan || !SUBSCRIPTION_PLANS[planKey]) return res.status(400).json({ error:'Offre d’abonnement invalide.' });

  const relayNumber = String(process.env.WHATSAPP_BUSINESS_NUMBER || '').replace(/\D/g, '');
  if (!relayNumber) return res.status(503).json({ error:'Le numéro WhatsApp relais n’est pas configuré.' });

  ensureBotUser(user.phone, user.userId || '');
  const waMessage = `MIABE STATUS HD — ABONNEMENT ${plan.label.toUpperCase()}`;
  const waLink = `https://wa.me/${relayNumber}?text=${encodeURIComponent(waMessage)}`;
  return res.json({ ok:true, plan:planKey, planLabel:plan.label, amount:plan.amount, waLink });
});

// ========================
// SUBSCRIPTION DATE SAFETY
// ========================
// Subscription plans are limited to 12 months. Dates several years in the
// future are treated as corrupted legacy data and are never used as an active
// expiration date.

// ========================
// ADMIN MANUAL SUBSCRIPTIONS
// ========================
// Administration ouverte sur demande du propriétaire : aucun mot de passe requis.
const ADMIN_PASSWORD = String(process.env.ADMIN_PASSWORD ?? '').trim();
if (ADMIN_PASSWORD) {
  console.log(`✓ ADMIN_PASSWORD chargé : panneau admin disponible (source .env: ${loadedEnvPath || 'non détecté'}, longueur ${ADMIN_PASSWORD.length}).`);
} else {
  console.warn('⚠ ADMIN_PASSWORD absent : le panneau admin restera verrouillé jusqu’à sa configuration dans .env.');
}
const ADMIN_SESSION_COOKIE = 'miabe_admin_session';
const ADMIN_SESSION_TTL_MS = 12 * 60 * 60 * 1000;
const adminLoginLimiter = rateLimit({ windowMs: 15 * 60 * 1000, max: 10, standardHeaders: true, legacyHeaders: false });

function adminPasswordMatches(value) {
  if (!ADMIN_PASSWORD) return false;
  const supplied = Buffer.from(String(value ?? '').trim(), 'utf8');
  const expected = Buffer.from(ADMIN_PASSWORD, 'utf8');
  return supplied.length === expected.length && crypto.timingSafeEqual(supplied, expected);
}

function setAdminSessionCookie(req, res, token) {
  const secure = isHttpsRequest(req);
  const cookie = `${ADMIN_SESSION_COOKIE}=${encodeURIComponent(token)}; Max-Age=${Math.floor(ADMIN_SESSION_TTL_MS / 1000)}; Path=/; HttpOnly; SameSite=Strict${secure ? '; Secure' : ''}`;
  if (typeof res.append === 'function') res.append('Set-Cookie', cookie);
  else res.setHeader('Set-Cookie', cookie);
}

function clearAdminSessionCookie(req, res) {
  const secure = isHttpsRequest(req);
  const cookie = `${ADMIN_SESSION_COOKIE}=; Max-Age=0; Path=/; HttpOnly; SameSite=Strict${secure ? '; Secure' : ''}`;
  if (typeof res.append === 'function') res.append('Set-Cookie', cookie);
  else res.setHeader('Set-Cookie', cookie);
}

function getAdminSession(req) {
  if (!ADMIN_PASSWORD) return null;
  const token = parseCookie(req, ADMIN_SESSION_COOKIE);
  if (!token) return null;
  const sessions = readAdminSessions();
  const session = sessions[token];
  if (!session || Number(session.expiresAt || 0) < Date.now()) {
    if (session) { delete sessions[token]; writeAdminSessions(sessions); }
    return null;
  }
  return { token, ...session };
}

function requireAdmin(req, res, next) {
  if (!ADMIN_PASSWORD) {
    return res.status(503).json({ error: 'Panneau admin non configuré : définis ADMIN_PASSWORD dans le fichier .env puis redémarre le serveur.' });
  }
  const session = getAdminSession(req);
  if (!session) {
    clearAdminSessionCookie(req, res);
    return res.status(401).json({ error: 'Session administrateur expirée ou absente. Connecte-toi à nouveau.' });
  }
  req.adminSession = session;
  next();
}

function createAdminSession(req, res) {
  const token = crypto.randomBytes(32).toString('hex');
  const csrfToken = crypto.randomBytes(24).toString('hex');
  const sessions = readAdminSessions();
  const now = Date.now();
  sessions[token] = { createdAt: now, expiresAt: now + ADMIN_SESSION_TTL_MS, csrfToken };
  writeAdminSessions(sessions);
  setAdminSessionCookie(req, res, token);
  return { csrfToken, expiresAt: now + ADMIN_SESSION_TTL_MS };
}

function cleanupAdminSessions() {
  const sessions = readAdminSessions();
  const now = Date.now();
  let changed = false;
  for (const [token, session] of Object.entries(sessions)) {
    if (!session || Number(session.expiresAt || 0) < now) {
      delete sessions[token];
      changed = true;
    }
  }
  if (changed) writeAdminSessions(sessions);
}
function normalizePhone(v) { return String(v || '').replace(/[^0-9+]/g, '').replace(/^00/, '+'); }
function generateAuthCode() {
  const chars = 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789';
  let out=''; for(let i=0;i<5;i++) out += chars[Math.floor(Math.random()*chars.length)];
  return out;
}
function generateWhatsAppAuthCode() {
  const chars = 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789';
  let out=''; for(let i=0;i<6;i++) out += chars[Math.floor(Math.random()*chars.length)];
  return `AUTH-${out}`;
}
function generateToken() { return crypto.randomBytes(32).toString('hex'); }
const ACCOUNT_LINK_TTL_MS = Number(process.env.ACCOUNT_LINK_TTL_DAYS || 365) * 24 * 60 * 60 * 1000;
function hashAccountLinkToken(token) {
  return crypto.createHash('sha256').update(String(token)).digest('hex');
}
function getPublicSiteUrl(req) {
  // The WhatsApp authentication handler does not have the original browser
  // request, so the personal link must come from a stable public URL.
  const configuredRaw = String(
    process.env.PUBLIC_SITE_URL ||
    process.env.APP_URL ||
    (process.env.VERCEL_URL ? `https://${process.env.VERCEL_URL}` : '') ||
    (process.env.RAILWAY_PUBLIC_DOMAIN ? `https://${process.env.RAILWAY_PUBLIC_DOMAIN}` : '') ||
    (process.env.WEBSITE_HOSTNAME ? `https://${process.env.WEBSITE_HOSTNAME}` : '') ||
    ''
  ).trim().replace(/\/$/, '');

  // Never generate a broken host such as `http:///#account=...`.
  // A configured public URL must contain a real hostname.
  if (configuredRaw) {
    try {
      const parsed = new URL(configuredRaw);
      if (parsed.protocol === 'http:' || parsed.protocol === 'https:') {
        // Local MIABE STATUS HD runs on Express HTTP (normally :3000).
        // Never create https://localhost:3000/... links: that produces
        // ERR_SSL_PROTOCOL_ERROR because there is no TLS server locally.
        const localHosts = new Set(['localhost', '127.0.0.1', '::1']);
        if (localHosts.has(parsed.hostname)) {
          parsed.protocol = 'http:';
          return parsed.toString().replace(/\/$/, '');
        }
        return configuredRaw;
      }
    } catch (_) {
      console.warn(`Invalid PUBLIC_SITE_URL/APP_URL ignored: ${configuredRaw}`);
    }
  }

  const forwardedProto = String(req?.headers?.['x-forwarded-proto'] || '').split(',')[0].trim();
  const protocol = forwardedProto || req?.protocol || 'http';
  let host = req?.get ? req.get('host') : '';
  host = String(host || process.env.PUBLIC_HOST || `localhost:${PORT}`).trim();
  if (!host) host = `localhost:${PORT}`;
  return `${protocol}://${host}`;
}
function generateAccountLinkSlug() {
  // Short opaque identifier used only to start the verification flow.
  // It is NOT an authenticated session and is never exposed after the redirect.
  return crypto.randomBytes(7).toString('base64url');
}

function createPersonalAccountLink(phone, req) {
  const cleanPhone = normalizePhone(phone);
  const links = readAccountLinks();
  const now = Date.now();

  // One stable short identifier per WhatsApp number. The identifier only starts
  // a 10-minute WhatsApp verification attempt; it never authenticates by itself.
  let existingHash = null;
  let existingEntry = null;
  for (const [hash, entry] of Object.entries(links)) {
    if (entry && normalizePhone(entry.phone) === cleanPhone) {
      existingHash = hash;
      existingEntry = entry;
      break;
    }
  }

  if (!existingEntry) {
    const slug = generateAccountLinkSlug();
    const hash = hashAccountLinkToken(crypto.randomBytes(32).toString('base64url'));
    links[hash] = {
      phone: cleanPhone,
      slug,
      createdAt: now,
      expiresAt: 0,
    };
    writeAccountLinks(links);
    return `${getPublicSiteUrl(req)}/a/${encodeURIComponent(slug)}`;
  }

  // Migrate every previous personal-link record to a stable short slug.
  if (!existingEntry.slug) existingEntry.slug = generateAccountLinkSlug();
  // Personal account links never expire. Only the verification attempt expires.
  existingEntry.expiresAt = 0;
  existingEntry.phone = cleanPhone;
  links[existingHash] = existingEntry;
  writeAccountLinks(links);

  return `${getPublicSiteUrl(req)}/a/${encodeURIComponent(existingEntry.slug)}`;
}

function getUserFromPersonalAccountSlug(slug) {
  const clean = String(slug || '').trim();
  if (!/^[A-Za-z0-9_-]{6,20}$/.test(clean)) return null;
  const links = readAccountLinks();
  for (const entry of Object.values(links)) {
    if (!entry || String(entry.slug || '') !== clean) continue;
    const users = readUsers();
    return users[normalizePhone(entry.phone)]
      ? { phone: normalizePhone(entry.phone), ...users[normalizePhone(entry.phone)] }
      : null;
  }
  return null;
}

function getUserFromPersonalAccountLink(token) {
  const clean = String(token || '').trim();
  if (!clean) return null;
  const hash = hashAccountLinkToken(clean);
  const links = readAccountLinks();
  const entry = links[hash];

  // BACKWARD COMPATIBILITY: links generated by the older version were
  // deterministic HMAC tokens. If that old hash was migrated/replaced by a
  // newer random token, the original URL must still be accepted as long as
  // the same AUTH_SECRET is still configured. This prevents an already-issued
  // personal link from suddenly becoming unusable after a server update.
  if (!entry) {
    const secret = process.env.AUTH_SECRET || process.env.VISITOR_SECRET || 'change-this-account-link-secret';
    const users = readUsers();
    for (const [phone, legacyUser] of Object.entries(users)) {
      if (!legacyUser) continue;
      const legacyToken = crypto.createHmac('sha256', secret)
        .update(`POWERD-BY-TRESOR:ACCOUNT:${normalizePhone(phone)}`)
        .digest('base64url');
      const legacyHash = hashAccountLinkToken(legacyToken);
      if (legacyHash === hash && legacyToken === clean) {
        return { phone: normalizePhone(phone), ...legacyUser };
      }
    }
    return null;
  }

  if (Number(entry.expiresAt || 0) < Date.now()) {
    delete links[hash];
    writeAccountLinks(links);
    return null;
  }
  // For modern links, require the exact stored token as an additional check.
  // Legacy entries created before this patch have no `token`, so their hash is
  // still sufficient and remains backwards-compatible.
  if (entry.token) {
    const stored = Buffer.from(String(entry.token));
    const supplied = Buffer.from(clean);
    if (stored.length !== supplied.length || !crypto.timingSafeEqual(stored, supplied)) return null;
  }
  const users = readUsers();
  return users[entry.phone] ? { phone: entry.phone, ...users[entry.phone] } : null;
}
const SESSION_COOKIE = 'pbt_session';
const ACCOUNT_LINK_ATTEMPT_COOKIE = 'pbt_account_link_attempt';
const SESSION_TTL_MS = 30 * 24 * 60 * 60 * 1000;
const ACCOUNT_LINK_ATTEMPT_TTL_MS = 10 * 60 * 1000;

function isHttpsRequest(req) {
  const proto = String(req.headers['x-forwarded-proto'] || '').split(',')[0].trim().toLowerCase();
  return req.secure === true || proto === 'https';
}

function parseCookie(req, name) {
  const raw = String(req.headers.cookie || '').split(';').map(v => v.trim()).find(v => v.startsWith(`${name}=`));
  if (!raw) return '';
  try { return decodeURIComponent(raw.slice(name.length + 1)); } catch { return ''; }
}

function setSessionCookie(req, res, token) {
  const secure = isHttpsRequest(req);
  const cookie = `${SESSION_COOKIE}=${encodeURIComponent(token)}; Max-Age=${Math.floor(SESSION_TTL_MS/1000)}; Path=/; HttpOnly; SameSite=Lax${secure ? '; Secure' : ''}`;
  if (typeof res.append === 'function') res.append('Set-Cookie', cookie); else res.setHeader('Set-Cookie', cookie);
}

function clearSessionCookie(req, res) {
  const secure = isHttpsRequest(req);
  const cookie = `${SESSION_COOKIE}=; Max-Age=0; Path=/; HttpOnly; SameSite=Lax${secure ? '; Secure' : ''}`;
  if (typeof res.append === 'function') res.append('Set-Cookie', cookie); else res.setHeader('Set-Cookie', cookie);
}

function setAccountLinkAttemptCookie(req, res, attemptId) {
  const secure = isHttpsRequest(req);
  const cookie = `${ACCOUNT_LINK_ATTEMPT_COOKIE}=${encodeURIComponent(attemptId)}; Max-Age=${Math.floor(ACCOUNT_LINK_ATTEMPT_TTL_MS/1000)}; Path=/; HttpOnly; SameSite=Lax${secure ? '; Secure' : ''}`;
  if (typeof res.append === 'function') res.append('Set-Cookie', cookie); else res.setHeader('Set-Cookie', cookie);
}

function clearAccountLinkAttemptCookie(req, res) {
  const secure = isHttpsRequest(req);
  const cookie = `${ACCOUNT_LINK_ATTEMPT_COOKIE}=; Max-Age=0; Path=/; HttpOnly; SameSite=Lax${secure ? '; Secure' : ''}`;
  if (typeof res.append === 'function') res.append('Set-Cookie', cookie); else res.setHeader('Set-Cookie', cookie);
}

function getPendingAccountLinkAttempt(req) {
  const attemptId = parseCookie(req, ACCOUNT_LINK_ATTEMPT_COOKIE);
  if (!attemptId) return null;
  const attempts = readAccountLinkAttempts();
  const attempt = attempts[attemptId];
  if (!attempt || Number(attempt.expiresAt || 0) < Date.now()) {
    if (attempt) { delete attempts[attemptId]; writeAccountLinkAttempts(attempts); }
    return null;
  }
  return { id: attemptId, ...attempt };
}

function createSessionForUser(req, res, phone) {
  const sessionToken = generateToken();
  const sessions = readAuthSessions();
  sessions[sessionToken] = { phone, createdAt: Date.now(), expiresAt: Date.now() + SESSION_TTL_MS };
  writeAuthSessions(sessions);
  setSessionCookie(req, res, sessionToken);
  return sessionToken;
}

function getAuthUser(req) {
  const cookieToken = parseCookie(req, SESSION_COOKIE);
  const auth = String(req.headers.authorization || '');
  const bearerToken = auth.startsWith('Bearer ') ? auth.slice(7).trim() : '';
  const token = cookieToken || bearerToken;
  if (!token) return null;
  const sessions = readAuthSessions(); const session = sessions[token];
  if (!session || session.expiresAt < Date.now()) { if (session) { delete sessions[token]; writeAuthSessions(sessions); } return null; }
  const users = readUsers(); return users[session.phone] ? { phone: session.phone, ...users[session.phone] } : null;
}
function syncSubscriptionQueue(user) {
  if (!user) return user;

  const now = Date.now();
  const MAX_SUBSCRIPTION_HORIZON_MS = 5 * 365 * 24 * 60 * 60 * 1000;
  const maxAllowedUntil = now + MAX_SUBSCRIPTION_HORIZON_MS;
  const queue = Array.isArray(user.subscriptionQueue) ? user.subscriptionQueue : [];

  let changed = false;
  let activeUntil = Number(user.subscriptionUntil || 0);

  // An administrator revocation is authoritative: never rebuild paid access
  // from queued PAID records after a fraud/security revocation.
  if (user.subscriptionRevokedAt) {
    if (activeUntil !== 0) {
      user.subscriptionUntil = 0;
      activeUntil = 0;
      changed = true;
    }
    if (user.trialUntil && user.trialUntil > now) {
      user.trialUntil = 0;
      changed = true;
    }
  }

  // Reject implausibly distant legacy dates while allowing stacked renewals.
  if (activeUntil > maxAllowedUntil) {
    activeUntil = 0;
    user.subscriptionUntil = 0;
    changed = true;
  }

  for (const item of queue) {
    if (!item || item.status !== 'PAID') continue;

    const startsAt = Number(item.startsAt || 0);
    const endsAt = Number(item.endsAt || 0);

    // Ignore obviously corrupted future entries (for example 2032).
    if (endsAt > maxAllowedUntil) {
      item.status = 'INVALID';
      item.invalidatedAt = now;
      changed = true;
      continue;
    }

    if (startsAt > 0 && startsAt <= now && endsAt > activeUntil) {
      activeUntil = endsAt;
      changed = true;
    }
  }

  if (activeUntil !== Number(user.subscriptionUntil || 0)) {
    user.subscriptionUntil = activeUntil;
    user.subscriptionStartedAt = activeUntil > 0
      ? Number(user.subscriptionStartedAt || now)
      : 0;
    changed = true;
  }

  if (changed && user.phone) {
    const users = readUsers();
    users[normalizePhone(user.phone)] = user;
    writeUsers(users);
  }

  return user;
}

function accountAccess(user) {
  if (!user) return { authenticated:false, access:false, status:'SIGNED_OUT', hasPaidSubscription:false };
  user = syncSubscriptionQueue(user);
  const now=Date.now();
  const revoked = Boolean(user.subscriptionRevokedAt);
  const base = {
    revoked,
    authenticated:true,
    phone:user.phone || null,
    phoneDisplay:formatWhatsAppPhone(user.phone),
    userId:user.userId || null,
    hasPaidSubscription:hasPaidSubscription(user),
    queuedSubscriptions:Array.isArray(user.subscriptionQueue) ? user.subscriptionQueue.filter(x => x && x.status === 'PAID').map(x => ({ plan:x.plan, label:x.label, startsAt:x.startsAt, endsAt:x.endsAt })) : []
  };
  if (revoked) {
    return { ...base, access:false, status:'REVOKED', until:0, expiresAt:0 };
  }
  if (user.subscriptionUntil && user.subscriptionUntil > now) {
    return { ...base, access:true, status:'SUBSCRIBED', until:user.subscriptionUntil, expiresAt:user.subscriptionUntil };
  }
  if (user.trialUntil && user.trialUntil > now) {
    return { ...base, access:true, status:'TRIAL', until:user.trialUntil, expiresAt:user.trialUntil };
  }
  // A paid subscription can be queued after an expired trial/account. It does
  // not grant access before its start date, but the UI still knows a paid plan exists.
  return { ...base, access:false, status:'EXPIRED', until:0, expiresAt:0 };
}

// ========================
// FIRST USE / VISITOR ACCESS
// ========================
// The first processing can happen without website login. A signed visitor id
// stored in a cookie makes that first-use rule server-side instead of relying
// on localStorage alone. After the first successful WhatsApp delivery, the
// visitor is linked to the WhatsApp phone number.
const VISITOR_COOKIE = 'pbt_visitor';
const VISITOR_TTL_MS = 30 * 24 * 60 * 60 * 1000;
const VISITOR_SECRET = process.env.VISITOR_SECRET || process.env.AUTH_SECRET || 'change-this-visitor-secret';

function signVisitorId(id) {
  return crypto.createHmac('sha256', VISITOR_SECRET).update(String(id)).digest('hex');
}

function makeVisitorToken() {
  const id = crypto.randomBytes(18).toString('hex');
  return `${id}.${signVisitorId(id)}`;
}

function readVisitorToken(req) {
  const raw = String(req.headers.cookie || '').split(';').map(v => v.trim()).find(v => v.startsWith(`${VISITOR_COOKIE}=`));
  if (!raw) return null;
  const token = decodeURIComponent(raw.slice(VISITOR_COOKIE.length + 1));
  const dot = token.indexOf('.');
  if (dot <= 0) return null;
  const id = token.slice(0, dot);
  const sig = token.slice(dot + 1);
  const expected = signVisitorId(id);
  if (sig.length !== expected.length) return null;
  if (!crypto.timingSafeEqual(Buffer.from(sig), Buffer.from(expected))) return null;
  return id;
}

function ensureVisitor(req, res) {
  let id = readVisitorToken(req);
  if (!id) {
    const token = makeVisitorToken();
    id = token.slice(0, token.indexOf('.'));
    const cookie = `${VISITOR_COOKIE}=${encodeURIComponent(token)}; Max-Age=${Math.floor(VISITOR_TTL_MS/1000)}; Path=/; HttpOnly; SameSite=Lax${isHttpsRequest(req) ? '; Secure' : ''}`;
    if (typeof res.append === 'function') res.append('Set-Cookie', cookie); else res.setHeader('Set-Cookie', cookie);
  }
  return id;
}

function visitorWasUsed(visitorId) {
  if (!visitorId) return false;
  const users = readUsers();
  return Object.values(users).some(u => u && u.visitorId === visitorId && u.firstUseCompletedAt);
}

function markFirstUseCompleted(visitorId, phone, userId) {
  if (!visitorId || !phone) return;
  const users = readUsers();
  const now = Date.now();
  const cleanPhone = normalizePhone(phone);
  const user = users[cleanPhone] || {
    phone: cleanPhone,
    createdAt: now,
    trialUntil: 0,
    subscriptionUntil: 0,
  };
  if (!user.firstUseCompletedAt) user.firstUseCompletedAt = now;
  // IMPORTANT: the 7-day trial starts only after the separate AUTH message
  // is sent by the user. First video delivery only links the visitor/phone.
  user.visitorId = visitorId;
  if (userId) user.userId = String(userId);
  user.lastWhatsAppUseAt = now;
  users[cleanPhone] = user;
  writeUsers(users);
  return user;
}

function activateTrialForAuth(visitorId, phone, userId) {
  if (!visitorId || !phone) return null;
  const users = readUsers();
  const now = Date.now();
  const cleanPhone = normalizePhone(phone);
  const cleanUserId = userId ? String(userId) : '';

  // Recover accounts created before the LID -> real-phone fix. Older records
  // could have the long LID stored as the phone key. If the same WhatsApp LID
  // is seen again, migrate that existing account to its real phone number so
  // the trial/subscription history is preserved.
  let existingKey = users[cleanPhone] ? cleanPhone : null;
  if (!existingKey && cleanUserId) {
    existingKey = Object.keys(users).find((key) =>
      // Older broken records may have the LID itself as the JSON key and no
      // separate userId field. Match both forms so the old account is migrated.
      String(key) === cleanUserId ||
      String(users[key]?.userId || '') === cleanUserId
    ) || null;
  }

  const user = existingKey
    ? users[existingKey]
    : {
        phone: cleanPhone,
        createdAt: now,
        trialUntil: 0,
        subscriptionUntil: 0,
      };

  if (existingKey && existingKey !== cleanPhone) delete users[existingKey];
  user.phone = cleanPhone;
  if (cleanUserId) user.userId = cleanUserId;
  user.visitorId = visitorId;
  user.authenticatedAt = now;
  // Never restart an existing trial/subscription. Only the first AUTH
  // activation can start the free trial.
  if (!existingKey && !user.subscriptionUntil && !user.trialUntil && !user.trialStartedAt && !user.trialClaimedAt && !user.subscriptionRevokedAt) {
    user.trialUntil = now + TRIAL_DAYS * 86400000;
    user.trialStartedAt = now;
    user.trialClaimedAt = now;
    user.trialOfferEligible = false;
  }

  users[cleanPhone] = user;
  writeUsers(users);
  return user;
}

function processingAccess(req, res) {
  // A valid authenticated session always takes priority. A stale account-link
  // attempt cookie must never block a user who is already logged in.
  const user = getAuthUser(req);
  if (user) {
    const access = accountAccess(user);
    if (!access.access) {
      return { ok:false, status:403, body:{ error:'Votre période d’essai est terminée. Abonnez-vous pour continuer.', subscriptionRequired:true, ...access } };
    }
    return { ok:true, user, access, firstUse:false };
  }

  const pendingLink = getPendingAccountLinkAttempt(req);
  if (pendingLink) {
    return { ok:false, status:401, body:{ error:'Vérification WhatsApp requise pour accéder à cet espace.', authenticationRequired:true } };
  }

  const visitorId = ensureVisitor(req, res);
  if (visitorWasUsed(visitorId)) {
    return { ok:false, status:401, body:{ error:'Connexion requise pour continuer.', authenticationRequired:true } };
  }

  return { ok:true, user:null, access:{ authenticated:false, access:true, status:'FIRST_USE' }, firstUse:true, visitorId };
}

app.post('/api/auth/request-code', authLimiter, (req,res) => {
  const phone=normalizePhone(req.body?.phone);
  if (!/^\+?[1-9]\d{7,14}$/.test(phone)) return res.status(400).json({error:'Numéro de téléphone invalide.'});
  const users=readUsers();
  // Legacy phone/code endpoint is kept only for compatibility. It MUST NOT
  // create or restart a free trial: the WhatsApp AUTH flow below is the only
  // place where the 7-day trial can ever start.
  if (!users[phone]) {
    users[phone]={ phone, createdAt:Date.now(), trialUntil:0, subscriptionUntil:0 };
  }
  users[phone].pendingCode=generateAuthCode(); users[phone].pendingCodeExpiresAt=Date.now()+AUTH_CODE_TTL_MS; writeUsers(users);
  // Development/local mode returns the code so the site can be tested without an SMS/WhatsApp provider.
  const response={ok:true, expiresIn:AUTH_CODE_TTL_MS/1000};
  if(AUTH_DEV_MODE) response.devCode=users[phone].pendingCode;
  res.json(response);
});

app.post('/api/auth/verify-code', authLimiter, (req,res) => {
  const phone=normalizePhone(req.body?.phone), code=String(req.body?.code||'').trim().toUpperCase();
  const users=readUsers(); const user=users[phone];
  if(!user || !user.pendingCode || user.pendingCodeExpiresAt<Date.now() || user.pendingCode!==code) return res.status(401).json({error:'Code invalide ou expiré.'});
  delete user.pendingCode; delete user.pendingCodeExpiresAt; writeUsers(users);
  const token=createSessionForUser(req,res,phone);
  res.json({ok:true,user:{phone},...accountAccess(user)});
});

app.get('/api/auth/me',(req,res)=>{
  res.set('Cache-Control','no-store, no-cache, must-revalidate, proxy-revalidate');
  res.set('Pragma','no-cache');
  res.set('Expires','0');
  const user=getAuthUser(req);
  if (user) return res.json({ phone:user.phone, ...accountAccess(user) });

  const pendingLink = getPendingAccountLinkAttempt(req);
  if (pendingLink) {
    return res.json({ authenticated:false, access:false, status:'ACCOUNT_LINK_VERIFICATION_REQUIRED', authenticationRequired:true });
  }

  const visitorId = ensureVisitor(req, res);
  if (visitorWasUsed(visitorId)) {
    return res.json({ authenticated:false, access:false, status:'AUTH_REQUIRED', authenticationRequired:true });
  }

  return res.json({ authenticated:false, access:true, status:'FIRST_USE' });
});

// Prepare the silent WhatsApp authentication flow. No phone number is entered
// on the website. The backend generates a short AUTH code and opens our relay
// WhatsApp number with that code already written in the message.
app.post('/api/auth/prepare', authLimiter, (req,res) => {
  const pendingLink = getPendingAccountLinkAttempt(req);
  const visitorId = pendingLink?.visitorId || ensureVisitor(req, res);
  const code = generateWhatsAppAuthCode();
  const challengeId = crypto.randomBytes(24).toString('hex');
  const challenges = readAuthChallenges();
  const now = Date.now();

  // Remove stale challenges while we are here.
  for (const [id, c] of Object.entries(challenges)) {
    if (!c || Number(c.expiresAt || 0) < now) delete challenges[id];
  }

  const pollToken = crypto.randomBytes(24).toString('hex');

  challenges[challengeId] = {
    code,
    pollToken,
    visitorId,
    createdAt: now,
    expiresAt: now + AUTH_CODE_TTL_MS,
    status: 'pending',
    expectedPhone: pendingLink?.phone || null,
    accountLinkAttemptId: pendingLink?.id || null,
    phone: null,
    sessionToken: null,
  };
  writeAuthChallenges(challenges);

  const relayNumber = String(process.env.WHATSAPP_BUSINESS_NUMBER || '').replace(/\D/g, '');
  if (!relayNumber) return res.status(503).json({ error:'Le numéro WhatsApp relais n’est pas configuré.' });

  const waMessage = `LE CODE : ${code}\n\nNE PAS MODIFIER CE MESSAGE AVANT DE L'ENVOYER.`;
  const waLink = `https://wa.me/${relayNumber}?text=${encodeURIComponent(waMessage)}`;

  res.json({ ok:true, challengeId, pollToken, waLink, expiresIn:AUTH_CODE_TTL_MS/1000 });
});

app.get('/api/auth/challenge-status',(req,res)=>{
  const challengeId = String(req.query.challenge || '').trim();
  const challenges = readAuthChallenges();
  const challenge = challenges[challengeId];
  if (!challenge || Number(challenge.expiresAt || 0) < Date.now()) {
    if (challenge) { delete challenges[challengeId]; writeAuthChallenges(challenges); }
    return res.status(404).json({ error:'Demande d’authentification expirée.' });
  }

  const pollToken = String(req.query.pollToken || '').trim();
  if (!pollToken || pollToken !== challenge.pollToken) {
    return res.status(403).json({ error:'Demande d’authentification invalide.' });
  }

  if (challenge.status !== 'verified') return res.json({ status:'pending' });

  const users = readUsers();
  const user = challenge.phone ? users[challenge.phone] : null;
  if (!user) return res.json({ status:'pending' });

  // Finalize the browser session only after the polling browser proves the
  // WhatsApp verification succeeded.
  createSessionForUser(req,res,user.phone);
  if (challenge.accountLinkAttemptId) {
    const attempts = readAccountLinkAttempts();
    delete attempts[challenge.accountLinkAttemptId];
    writeAccountLinkAttempts(attempts);
    clearAccountLinkAttemptCookie(req,res);
  }

  return res.json({
    status:'verified',
    phone:user.phone,
    ...accountAccess(user),
  });
});

// PERSONAL ACCOUNT LINK SECURITY
// IMPORTANT: /a/:slug is NEVER an authentication endpoint.
// The slug only identifies which WhatsApp account is requesting access.
// It creates a short-lived, HttpOnly verification attempt in THIS browser.
// A normal authenticated session is created only after the owner sends the
// AUTH-XXXXXX code from the WhatsApp number attached to the link.
app.get('/a/:slug', authLimiter, (req,res) => {
  const slug = String(req.params.slug || '').trim();
  const user = getUserFromPersonalAccountSlug(slug);
  if (!user) return res.status(404).send('Lien personnel invalide.');

  // If this browser is already authenticated as the same account, do not
  // disturb its existing session. The link itself still cannot create one.
  const existingAuth = getAuthUser(req);
  if (existingAuth && normalizePhone(existingAuth.phone) === normalizePhone(user.phone)) {
    res.set('Cache-Control', 'no-store, no-cache, must-revalidate, private');
    return res.redirect(302, '/');
  }

  const attemptId = crypto.randomBytes(24).toString('hex');
  const attempts = readAccountLinkAttempts();
  const now = Date.now();

  // Remove expired attempts so this store cannot grow forever.
  for (const [id, attempt] of Object.entries(attempts)) {
    if (!attempt || Number(attempt.expiresAt || 0) < now) delete attempts[id];
  }

  const visitorId = ensureVisitor(req, res);
  attempts[attemptId] = {
    phone: normalizePhone(user.phone),
    visitorId,
    createdAt: now,
    expiresAt: now + ACCOUNT_LINK_ATTEMPT_TTL_MS,
  };
  writeAccountLinkAttempts(attempts);
  setAccountLinkAttemptCookie(req, res, attemptId);

  res.set('Cache-Control', 'no-store, no-cache, must-revalidate, private');
  return res.redirect(302, '/');
});

// Backward-compatible API endpoint for old #account= links.
// The legacy token is accepted only to START the same WhatsApp verification
// flow. It NEVER creates an authenticated session and NEVER returns a bearer token.
app.get('/api/account-link/exchange', authLimiter, (req,res)=>{
  const token = String(req.query.token || '').trim();
  const user = getUserFromPersonalAccountLink(token);
  if (!user) return res.status(401).json({ error:'Lien personnel invalide ou expiré.' });

  const existingAuth = getAuthUser(req);
  if (existingAuth && normalizePhone(existingAuth.phone) === normalizePhone(user.phone)) {
    return res.json({ ok:true, authenticated:true, phone:user.phone, ...accountAccess(existingAuth) });
  }

  const attemptId = crypto.randomBytes(24).toString('hex');
  const attempts = readAccountLinkAttempts();
  const now = Date.now();
  for (const [id, attempt] of Object.entries(attempts)) {
    if (!attempt || Number(attempt.expiresAt || 0) < now) delete attempts[id];
  }

  const visitorId = ensureVisitor(req, res);
  attempts[attemptId] = {
    phone: normalizePhone(user.phone),
    visitorId,
    createdAt: now,
    expiresAt: now + ACCOUNT_LINK_ATTEMPT_TTL_MS,
  };
  writeAccountLinkAttempts(attempts);
  setAccountLinkAttemptCookie(req, res, attemptId);

  res.set('Cache-Control', 'no-store, no-cache, must-revalidate, private');
  return res.json({
    ok:true,
    authenticated:false,
    requiresWhatsApp:true,
    status:'ACCOUNT_LINK_VERIFICATION_REQUIRED',
    phone:user.phone,
  });
});

app.post('/api/auth/logout', (req,res)=>{
  const token = parseCookie(req, SESSION_COOKIE);
  const auth = String(req.headers.authorization || '');
  const bearer = auth.startsWith('Bearer ') ? auth.slice(7).trim() : '';
  const sessionToken = token || bearer;
  if (sessionToken) {
    const sessions = readAuthSessions();
    if (sessions[sessionToken]) { delete sessions[sessionToken]; writeAuthSessions(sessions); }
  }
  clearSessionCookie(req,res);
  clearAccountLinkAttemptCookie(req,res);
  res.set('Cache-Control','no-store');
  res.json({ ok:true });
});

function applyPaidSubscription(order) {
  const users = readUsers();
  const phone = normalizePhone(order.phone);
  const user = users[phone];
  if (!user) return false;

  const now = Date.now();
  const MAX_SUBSCRIPTION_HORIZON_MS = 5 * 365 * 24 * 60 * 60 * 1000;
  const queue = Array.isArray(user.subscriptionQueue) ? user.subscriptionQueue : [];

  // A paid subscription starts immediately when it is activated.
  // The free trial never delays a paid subscription.
  //
  // Cumulate the new paid period after the latest legitimate paid period,
  // while ignoring obviously corrupted legacy dates far in the future.
  let currentPaidUntil = Number(user.subscriptionUntil || 0);
  if (currentPaidUntil > now + MAX_SUBSCRIPTION_HORIZON_MS) {
    currentPaidUntil = 0;
    user.subscriptionUntil = 0;
  }
  for (const item of queue) {
    if (!item || item.status !== 'PAID' || item.orderId === order.id) continue;
    const itemEnd = Number(item.endsAt || 0);
    if (itemEnd > now && itemEnd <= now + MAX_SUBSCRIPTION_HORIZON_MS) {
      currentPaidUntil = Math.max(currentPaidUntil, itemEnd);
    }
  }

  const startAt = Math.max(now, currentPaidUntil);
  const endsAt = startAt + Number(order.days) * 86400000;

  const existing = queue.find(item => item && item.orderId === order.id);
  if (!existing) {
    queue.push({ orderId:order.id, plan:order.plan, label:order.label, amount:order.amount, days:order.days, status:'PAID', paidAt:now, startsAt:startAt, endsAt });
  }
  user.subscriptionQueue = queue;

  // A new legitimate paid activation starts a fresh subscription cycle.
  // Clear a previous administrator revocation so the renewed account can access
  // the service again. The revocation remains in historical order metadata.
  delete user.subscriptionRevokedAt;
  delete user.subscriptionRevokedBy;
  delete user.subscriptionRevocationReason;
  delete user.subscriptionCanceledAt;
  delete user.subscriptionCanceledBy;

  // Paid access becomes the source of truth immediately. The old trial date
  // is kept only as historical data; it no longer controls the account UI.
  if (startAt <= now) {
    user.subscriptionUntil = endsAt;
    user.subscriptionStartedAt = now;
    user.lastPaidSubscriptionAt = now;
  }

  users[phone] = user;
  writeUsers(users);
  return true;
}




if (!ffmpegStatic) {
  console.error('ffmpeg-static path is null!');
  process.exit(1);
}

console.log('FFmpeg path:', ffmpegStatic);
console.log('FFprobe path:', ffprobePath);
ffmpeg.setFfmpegPath(ffmpegStatic);
ffmpeg.setFfprobePath(ffprobePath);

// ========================
// MIDDLEWARE
// ========================
const allowedOrigins = new Set([
  'http://localhost:3000',
  'http://127.0.0.1:3000',
  // Local-network testing from a phone/tablet. Keep this explicit rather than
  // using '*' so credentialed requests remain restricted to known origins.
  'http://172.20.10.3:3000',
  ...(process.env.FRONTEND_ORIGIN ? process.env.FRONTEND_ORIGIN.split(',').map(s => s.trim()).filter(Boolean) : []),
]);

app.use(cors({
  origin: (origin, callback) => {
    if (!origin || allowedOrigins.has(origin)) return callback(null, true);
    return callback(new Error('CORS origin not allowed'));
  },
  methods: ['GET', 'POST'],
  credentials: true
}));
// ========================
// ADMIN PANEL — served by the existing public/index.html
// ========================
app.get('/admin', (req, res) => {
  res.set('Cache-Control', 'no-store, no-cache, must-revalidate, private');
  res.sendFile(path.join(__dirname, 'public', 'index.html'));
});


app.post('/api/admin/login', adminLoginLimiter, (req, res) => {
  res.set('Cache-Control', 'no-store');
  if (!ADMIN_PASSWORD) {
    return res.status(503).json({ error: 'ADMIN_PASSWORD n’est pas configuré dans le fichier .env. Ajoute un mot de passe administrateur puis redémarre le serveur.' });
  }
  if (!adminPasswordMatches(req.body?.password)) {
    return res.status(401).json({ error: 'Mot de passe administrateur incorrect.' });
  }
  const session = createAdminSession(req, res);
  return res.json({ ok: true, ...session });
});

app.get('/api/admin/session', requireAdmin, (req, res) => {
  res.set('Cache-Control', 'no-store');
  return res.json({ ok: true, csrfToken: req.adminSession.csrfToken, expiresAt: req.adminSession.expiresAt });
});

app.get('/api/admin/user', requireAdmin, (req, res) => {
  const phone = normalizePhone(req.query?.phone);
  if (!/^\+?[1-9]\d{7,14}$/.test(phone)) return res.status(400).json({ error: 'Numéro WhatsApp invalide.' });
  const users = readUsers();
  const user = users[phone] || { phone, createdAt: Date.now(), trialUntil: 0, subscriptionUntil: 0 };
  const access = accountAccess(user);
  const daysRemaining = access.until ? Math.max(0, Math.ceil((Number(access.until) - Date.now()) / 86400000)) : 0;
  const queue = Array.isArray(user.subscriptionQueue) ? user.subscriptionQueue.filter(x => x && x.status === 'PAID') : [];
  const current = queue.filter(x => Number(x.startsAt || 0) <= Date.now() && Number(x.endsAt || 0) > Date.now())
    .sort((a,b) => Number(b.endsAt || 0) - Number(a.endsAt || 0))[0] || null;
  return res.json({
    ok: true,
    user: {
      phone: user.phone,
      userId: user.userId || null,
      status: access.status,
      daysRemaining,
      plan: current?.plan || null,
      planLabel: current?.label || null,
      statusText: access.status === 'SUBSCRIBED'
        ? `Abonnement actif jusqu'au ${new Date(access.until).toLocaleString('fr-FR')}`
        : access.status === 'TRIAL'
          ? `Essai gratuit jusqu'au ${new Date(access.until).toLocaleString('fr-FR')}`
          : 'Aucun accès actif.',
      expiresAt: access.until ? new Date(access.until).toLocaleString('fr-FR') : null,
    }
  });
});

app.post('/api/admin/subscription/activate', requireAdmin, (req, res) => {
  const csrf = String(req.headers['x-miabe-admin-csrf'] || '');
  if (!csrf || csrf !== req.adminSession.csrfToken) return res.status(403).json({ error: 'Requête administrateur invalide.' });

  const phone = normalizePhone(req.body?.phone);
  const planKey = String(req.body?.plan || '').trim().toLowerCase();
  const plan = subscriptionPlan(planKey);
  if (!/^\+?[1-9]\d{7,14}$/.test(phone)) return res.status(400).json({ error: 'Numéro WhatsApp invalide.' });
  if (!plan || !SUBSCRIPTION_PLANS[planKey]) return res.status(400).json({ error: 'Plan d’abonnement invalide.' });

  const users = readUsers();
  // Create a minimal account record when the customer has never authenticated.
  // The normal WhatsApp authentication will reuse this record and will not restart a trial.
  const user = users[phone] || { phone, createdAt: Date.now(), trialUntil: 0, subscriptionUntil: 0 };
  user.phone = phone;
  // A new administrator-approved payment/activation explicitly restores access.
  delete user.subscriptionRevokedAt;
  delete user.subscriptionRevokedBy;
  delete user.subscriptionRevocationReason;

  const now = Date.now();
  const baseUntil = subscriptionBaseUntil(user);
  const startsAt = Math.max(baseUntil, now);
  const endsAt = startsAt + (plan.days * 86400000);
  const manualId = `ADMIN-${now.toString(36).toUpperCase()}-${crypto.randomBytes(4).toString('hex').toUpperCase()}`;

  if (!Array.isArray(user.subscriptionQueue)) user.subscriptionQueue = [];
  user.subscriptionQueue.push({
    id: manualId,
    plan: planKey,
    label: plan.label,
    amount: plan.amount,
    status: 'PAID',
    source: 'MANUAL_ADMIN',
    startsAt,
    endsAt,
    createdAt: now,
  });
  user.subscriptionUntil = Math.max(Number(user.subscriptionUntil || 0), endsAt);
  user.subscriptionStartedAt = Number(user.subscriptionStartedAt || startsAt);
  user.lastManualSubscription = { id: manualId, plan: planKey, amount: plan.amount, startsAt, endsAt, createdAt: now };
  users[phone] = user;
  writeUsers(users);

  const expiresText = new Date(endsAt).toLocaleDateString('fr-FR');
  const personalLink = createPersonalAccountLink(phone, req); // retained for the admin response only
  const hadActiveSubscription = Number(user.subscriptionUntil || 0) > now;
  const whatsappMessage =
    (hadActiveSubscription ? '✅ Réabonnement confirmé !\n\nTon abonnement en cours a été prolongé.\n\n' : '✅ Paiement/activation confirmé !\n\nTon abonnement MIABE STATUS HD est actif.\n\n') +
    `📦 Formule : ${plan.label}\n` +
    `📅 Nouvelle date d’expiration : ${expiresText}\n\n` +
    'Merci pour ta confiance !';
  const whatsappUrl = `https://wa.me/${phone.replace(/\D/g, '')}?text=${encodeURIComponent(whatsappMessage)}`;

  // Send the prepared access directly to the customer's WhatsApp when the bot is online.
  sendWhatsAppMessage(phone, whatsappMessage).then(() => {
    console.log(`✓ Admin subscription message sent to ${phone}`);
  }).catch((err) => {
    console.warn(`Admin WhatsApp send failed for ${phone}: ${err.message}`);
  });

  const access = accountAccess(user);
  return res.json({
    ok: true,
    message: `Offre ${plan.label} activée pour ${phone}.`,
    personalLink,
    whatsappMessage,
    whatsappUrl,
    user: {
      phone: user.phone,
      status: access.status,
      statusText: access.status === 'SUBSCRIBED'
        ? `Abonnement actif jusqu'au ${new Date(access.until).toLocaleString('fr-FR')}`
        : `Offre ${plan.label} préparée — expiration ${expiresText}.`,
      expiresAt: new Date(access.until || endsAt).toLocaleString('fr-FR'),
    }
  });
});

app.post('/api/admin/subscription/cancel', requireAdmin, (req, res) => {
  const csrf = String(req.headers['x-miabe-admin-csrf'] || '');
  if (!csrf || csrf !== req.adminSession.csrfToken) {
    return res.status(403).json({ error: 'Requête administrateur invalide.' });
  }

  const phone = normalizePhone(req.body?.phone);
  const reason = String(req.body?.reason || 'FRAUDE').trim().slice(0, 120) || 'FRAUDE';
  if (!/^\+?[1-9]\d{7,14}$/.test(phone)) {
    return res.status(400).json({ error: 'Numéro WhatsApp invalide.' });
  }

  const users = readUsers();
  const user = users[phone];
  if (!user) return res.status(404).json({ error: 'Compte introuvable.' });

  const now = Date.now();
  const activeUntil = Number(user.subscriptionUntil || 0);
  const paidQueue = Array.isArray(user.subscriptionQueue)
    ? user.subscriptionQueue.filter(item => item && item.status === 'PAID')
    : [];

  if (activeUntil <= now && paidQueue.length === 0) {
    return res.status(409).json({ error: 'Aucun abonnement payant actif à révoquer.' });
  }

  // SECURITY/FRAUD REVOCATION: invalidate every paid queue item, including
  // future queued plans, so nothing can silently reactivate this account later.
  user.subscriptionQueue = Array.isArray(user.subscriptionQueue)
    ? user.subscriptionQueue.map(item => {
        if (!item || item.status !== 'PAID') return item;
        return { ...item, status: 'REVOKED', revokedAt: now, revokedBy: 'ADMIN', revocationReason: reason };
      })
    : [];

  user.subscriptionUntil = 0;
  user.subscriptionRevokedAt = now;
  user.subscriptionRevokedBy = 'ADMIN';
  user.subscriptionRevocationReason = reason;
  user.subscriptionCanceledAt = now;
  user.subscriptionCanceledBy = 'ADMIN';
  users[phone] = user;
  writeUsers(users);

  // Invalidate existing account sessions immediately.
  try {
    const sessions = readAuthSessions();
    let sessionsChanged = false;
    for (const [token, session] of Object.entries(sessions)) {
      if (session && normalizePhone(session.phone) === phone) {
        delete sessions[token];
        sessionsChanged = true;
      }
    }
    if (sessionsChanged) writeAuthSessions(sessions);
  } catch (err) {
    console.warn('Could not invalidate customer sessions after admin revocation:', err.message);
  }

  return res.json({
    ok: true,
    revoked: true,
    message: `Abonnement de ${phone} révoqué immédiatement. L’accès est coupé et les abonnements payés en file sont invalidés.`
  });
});

app.get('/api/admin/orders', requireAdmin, (req, res) => {
  const orders = Object.values(readSubscriptionOrders())
    .filter(order => order && order.bot === true && order.paymentMode === 'WHATSAPP_MANUAL')
    .sort((a,b) => Number(b.createdAt || 0) - Number(a.createdAt || 0))
    .map(order => ({
      id: order.id,
      phone: order.phone,
      plan: order.plan,
      label: order.label,
      amount: order.amount,
      paymentMethod: order.paymentMethod,
      paymentNumber: order.paymentNumber,
      status: order.status,
      createdAt: order.createdAt,
      paymentVerifiedAt: order.paymentVerifiedAt || null,
      activatedAt: order.activatedAt || null
    }));
  res.set('Cache-Control', 'no-store');
  return res.json({ ok:true, orders });
});

app.post('/api/admin/order/activate', requireAdmin, async (req, res) => {
  const csrf = String(req.headers['x-miabe-admin-csrf'] || '');
  if (!csrf || csrf !== req.adminSession.csrfToken) return res.status(403).json({ error: 'Requête administrateur invalide.' });

  const orderId = String(req.body?.orderId || '').trim();
  if (!orderId) return res.status(400).json({ error: 'Référence de commande manquante.' });

  const orders = readSubscriptionOrders();
  const order = orders[orderId];
  if (!order || order.bot !== true) return res.status(404).json({ error: 'Commande introuvable.' });
  if (order.status === 'PAID' || order.status === 'ACTIVATED') return res.status(409).json({ error: 'Cette commande est déjà traitée.' });

  order.paymentVerifiedAt = Date.now();
  order.status = 'PAID';
  orders[orderId] = order;
  writeSubscriptionOrders(orders);

  try {
    await finalizeWhatsAppBotPayment(order);
  } catch (err) {
    console.error(`Admin order activation failed for ${orderId}:`, err);
    return res.status(500).json({ error: `Paiement enregistré, mais l’activation a échoué : ${err.message}` });
  }

  const refreshedOrders = readSubscriptionOrders();
  if (refreshedOrders[orderId]) {
    refreshedOrders[orderId].status = 'ACTIVATED';
    refreshedOrders[orderId].activatedAt = Date.now();
    writeSubscriptionOrders(refreshedOrders);
  }

  return res.json({ ok:true, message:`Commande ${orderId} traitée et abonnement activé. La confirmation d’abonnement a été envoyée au client sur WhatsApp.` });
});

app.get('/api/admin/users', requireAdmin, (req, res) => {
  const users = readUsers();
  const now = Date.now();
  const list = Object.values(users).map(user => {
    const access = accountAccess(user);
    const queue = Array.isArray(user.subscriptionQueue) ? user.subscriptionQueue.filter(x => x && x.status === 'PAID') : [];
    const current = queue.filter(x => Number(x.startsAt||0) <= now && Number(x.endsAt||0) > now).sort((a,b)=>Number(b.endsAt||0)-Number(a.endsAt||0))[0];
    const latest = queue.slice().sort((a,b)=>Number(b.endsAt||0)-Number(a.endsAt||0))[0];
    const item = current || latest || null;
    return {
      phone: user.phone || '',
      status: access.status,
      plan: item?.plan || null,
      planLabel: item?.label || null,
      subscriptionRef: item?.id || null,
      startsAt: item?.startsAt ? new Date(item.startsAt).toLocaleString('fr-FR') : null,
      expiresAt: access.until ? new Date(access.until).toLocaleString('fr-FR') : (item?.endsAt ? new Date(item.endsAt).toLocaleString('fr-FR') : null),
      expiresAtTs: access.until || item?.endsAt || 0,
      daysRemaining: access.until ? Math.max(0, Math.ceil((Number(access.until) - now) / 86400000)) : 0,
      createdAt: user.createdAt ? new Date(user.createdAt).toLocaleString('fr-FR') : null,
      source: item?.source || null
    };
  }).sort((a,b) => {
    const rank={SUBSCRIBED:0,TRIAL:1,EXPIRED:2,SIGNED_OUT:3};
    return (rank[a.status]??9)-(rank[b.status]??9) || String(a.phone).localeCompare(String(b.phone),'fr');
  });
  res.set('Cache-Control','no-store');
  return res.json({ok:true,users:list});
});

app.get('/api/admin/overview', requireAdmin, (req, res) => {
  const users = readUsers();
  const orders = readSubscriptionOrders();
  const now = Date.now();
  let active = 0;
  let trial = 0;
  let expired = 0;
  const plans = { '1m':0, '6m':0, '12m':0 };

  for (const user of Object.values(users)) {
    const access = accountAccess(user);
    if (access.status === 'SUBSCRIBED') active++;
    else if (access.status === 'TRIAL') trial++;
    else if (access.status === 'EXPIRED') expired++;

    const queue = Array.isArray(user.subscriptionQueue) ? user.subscriptionQueue : [];
    const current = queue
      .filter(x => x && x.status === 'PAID' && Number(x.startsAt || 0) <= now && Number(x.endsAt || 0) > now)
      .sort((a,b) => Number(b.endsAt || 0) - Number(a.endsAt || 0))[0];
    if (current?.plan && plans[current.plan] !== undefined) plans[current.plan]++;
  }

  const pendingOrders = Object.values(orders).filter(order =>
    order && order.bot === true &&
    order.paymentMode === 'WHATSAPP_MANUAL' &&
    order.status !== 'PAID' &&
    order.status !== 'ACTIVATED'
  ).length;

  res.set('Cache-Control', 'no-store');
  return res.json({
    ok:true,
    users:Object.keys(users).length,
    active,
    trial,
    expired,
    plans,
    pendingOrders,
    dataDirectory: DATA_DIR,
    usersFileExists: fs.existsSync(USERS_FILE)
  });
});

app.post('/api/admin/logout', requireAdmin, (req, res) => {
  const csrf = String(req.headers['x-miabe-admin-csrf'] || '');
  if (!csrf || csrf !== req.adminSession.csrfToken) {
    return res.status(403).json({ error: 'Requête administrateur invalide.' });
  }
  const sessions = readAdminSessions();
  delete sessions[req.adminSession.token];
  writeAdminSessions(sessions);
  clearAdminSessionCookie(req, res);
  res.set('Cache-Control', 'no-store');
  return res.json({ ok: true });
});


app.use(express.static('public'));
// Serve Bootstrap Icons fonts/CSS for the in-app editor controls.
app.use('/vendor/bootstrap-icons', express.static(path.join(__dirname, 'node_modules/bootstrap-icons/font')));
// Serve @fontsource font CSS + files for the editor's text font picker.
app.use('/vendor/fonts', express.static(path.join(__dirname, 'node_modules/@fontsource')));
// Serve pako (gunzip .tgs) + lottie-web (render animated stickers) for the editor.
app.use('/vendor/pako', express.static(path.join(__dirname, 'node_modules/pako/dist')));
app.use('/vendor/lottie', express.static(path.join(__dirname, 'node_modules/lottie-web/build/player')));

// Mount the music / asset endpoints: GET /api/library (curated royalty-free
// library) and POST /api/music/upload-url + POST /api/music/validate (user
// audio upload path). No streaming-rip/import surface is exposed (Req 8.4).
musicRoutes.register(app);
app.use((req, res, next) => {
  req.on('aborted', () => {
    console.warn(`Request aborted by client: ${req.path}`);
  });
  next();
});

// ========================
// FOLDERS
// ========================
if (!fs.existsSync('uploads')) fs.mkdirSync('uploads', { recursive: true });
if (!fs.existsSync('compressed')) fs.mkdirSync('compressed', { recursive: true });
// Persistent cache for animated .tgs stickers rendered to .webp (Stage 3), so
// built-in stickers are rendered once and reused across requests.
if (!fs.existsSync('tgs-cache')) fs.mkdirSync('tgs-cache', { recursive: true });

// ========================
// LOCAL OBJECT STORAGE (R2-free)
// ========================
const OBJECT_ROOT = path.resolve(process.env.LOCAL_STORAGE_DIR || 'storage/objects');
fs.mkdirSync(OBJECT_ROOT, { recursive: true });

function safeObjectPath(key) {
  const clean = String(key || '').replace(/\\/g, '/').replace(/^\/+/, '');
  const resolved = path.resolve(OBJECT_ROOT, clean);
  if (resolved !== OBJECT_ROOT && !resolved.startsWith(OBJECT_ROOT + path.sep)) {
    throw new Error('Invalid storage key');
  }
  return resolved;
}

function objectUrl(key) {
  return `/api/object/${encodeURIComponent(String(key)).replace(/%2F/g, '/')}`;
}

// Local equivalent of the old R2 cleanup wiring. The rest of the processing
// pipeline keeps its object-key ledger names, but objects live on local disk.
const cleanupDeps = makeLocalObjectDeps({ root: OBJECT_ROOT, fs, logger: console });

/**
 * Collect the R2 object keys of UPLOADED Music_Track / Sticker assets referenced
 * by a recipe. These are non-output assets baked into the single encode, so they
 * are safe to purge once rendering is done; they are registered in the request
 * ledger (cleaned in the request `finally`) AND carried on the session so
 * delivery-time cleanup re-attempts their removal within 60s of delivery (Req
 * 14.2/14.4). Library (server-owned) assets are not uploaded and carry no key,
 * so they are never deleted.
 *
 * @param {Object|null} recipe
 * @returns {string[]}
 */
function collectAssetR2Keys(recipe) {
  const keys = [];
  if (!recipe) return keys;
  const music = recipe.audio && recipe.audio.music;
  if (music) {
    if (music.key) keys.push(String(music.key));
    else if (music.assetRef) keys.push(`music/${music.assetRef}`);
  }
  const stickers = Array.isArray(recipe.stickers) ? recipe.stickers : [];
  for (const sticker of stickers) {
    // Only uploaded stickers carry an R2 key; library stickers are server-owned.
    if (sticker && sticker.key) keys.push(String(sticker.key));
  }
  return keys;
}

// ========================
// SESSION STORAGE
// ========================
const sessions = new Map();
// Ledger of requests currently being processed; used by startup cleanup.
const activeRequests = new Set();
const recentlySentCodes = new Set();
// A send normally finishes in seconds; if a code has been "processing" for
// longer than this, the attempt is considered wedged and a new webhook may
// re-attempt delivery (kept above the per-send timeouts to avoid double-sends).
const PROCESSING_STALE_MS = 300000;

setInterval(async () => {
  const now = Date.now();
  for (const [code, session] of sessions.entries()) {
    if (now - session.createdAt > 300000) {
      for (const file of session.files) {
        try {
          await deleteFromR2(file.fileName);
          console.log(`R2 cleanup: ${file.fileName} deleted`);
        } catch (err) {
          console.error('R2 cleanup error:', err.message);
        }
      }
      sessions.delete(code);
      console.log(`Session expired & R2 cleaned: ${code}`);
    }
  }
}, 60000);

// =======================
// RATE LIMITING
// =======================
// Azure App Service's X-Forwarded-For includes the client PORT
// (e.g. "1.2.3.4:56789"), which express-rate-limit rejects as an invalid IP
// (ERR_ERL_INVALID_IP_ADDRESS) — breaking correct per-IP keying. Normalize to a
// clean IP here so requests are rate-limited by address, not address+port.
function clientIpKey(req) {
  let ip = (req.ip || req.socket?.remoteAddress || 'unknown').trim();
  const v6 = ip.match(/^\[(.+)\]:\d+$/);            // "[::1]:5678" -> "::1"
  if (v6) ip = v6[1];
  else if (/^\d{1,3}(?:\.\d{1,3}){3}:\d+$/.test(ip)) { // "1.2.3.4:5678" -> "1.2.3.4"
    ip = ip.slice(0, ip.lastIndexOf(':'));
  }
  // Run through the library's helper so IPv6 addresses are keyed by subnet
  // (prevents IPv6 users bypassing limits by rotating within their block).
  return ipKeyGenerator ? ipKeyGenerator(ip) : ip;
}

const limiter = rateLimit({
  windowMs: 24 * 60 * 60 * 1000,
  max: 50,
  message: { error: 'Daily limit reached! Try again tomorrow.' },
  standardHeaders: true,
  legacyHeaders: false,
  skip: (req) => req.path === '/api/health',
  keyGenerator: clientIpKey,
  // We normalize the IP ourselves (Azure appends a port), so disable the
  // library's built-in IP validation that would otherwise error on it.
  validate: { ip: false },
});

// ========================
// HELPER FUNCTIONS
// ========================
function generateCode() {
  const chars = 'ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789';
  let code = '';
  for (let i = 0; i < 9; i++) {
    code += chars.charAt(Math.floor(Math.random() * chars.length));
  }
  // Guarantee at least one digit. This lets the inbound parser pick the code out
  // of a natural sentence without ever matching a plain 9-letter English word.
  if (!/[0-9]/.test(code)) {
    const pos = Math.floor(Math.random() * 9);
    code = code.slice(0, pos) + Math.floor(Math.random() * 10) + code.slice(pos + 1);
  }
  return code;
}

function getVideoDuration(filePath, durationHint = null) {
  return new Promise((resolve, reject) => {
    let settled = false;
    const timer = setTimeout(() => {
      if (settled) return;
      settled = true;
      reject(new Error('ffprobe timeout after 30s'));
    }, 30000);

    ffmpeg.ffprobe(filePath, (err, metadata) => {
      if (settled) return;
      clearTimeout(timer);

      if (err) {
        settled = true;
        return reject(err);
      }

      // WebM files created by MediaRecorder (especially photo -> video)
      // can have no duration in format.duration. Try the video stream too.
      const formatDuration = Number(metadata?.format?.duration);
      const videoStream = Array.isArray(metadata?.streams)
        ? metadata.streams.find(s => s && s.codec_type === 'video')
        : null;
      const streamDuration = Number(videoStream?.duration);

      let duration = Number.isFinite(formatDuration) && formatDuration > 0
        ? formatDuration
        : (Number.isFinite(streamDuration) && streamDuration > 0 ? streamDuration : NaN);

      // MediaRecorder WebM files created by the photo tool can contain a bogus
      // ffprobe duration (commonly around 2s). The frontend sends an explicit
      // durationHint based on the selected duration; trust that hint for these
      // generated files instead of the broken container metadata.
      if (Number.isFinite(Number(durationHint)) && Number(durationHint) > 0) {
        duration = Number(durationHint);
      } else if (!Number.isFinite(duration) || duration <= 0) {
        const baseName = path.basename(filePath);
        const match = baseName.match(/POWERD-BY-TRESOR-(\d+(?:\.\d+)?)s\.webm$/i);
        if (match) duration = Number(match[1]);
      }

      if (!Number.isFinite(duration) || duration <= 0) {
        settled = true;
        return reject(new Error('Impossible de déterminer la durée de la vidéo. Le fichier WebM ne contient pas de durée exploitable.'));
      }

      settled = true;
      console.log(`Video duration: ${duration} seconds`);
      resolve(duration);
    });
  });
}

function getVideoDimensions(filePath) {
  return new Promise((resolve, reject) => {
    ffmpeg.ffprobe(filePath, (err, metadata) => {
      if (err) return reject(err);
      const v = metadata.streams.find(s => s.codec_type === 'video');
      const hasAudio = metadata.streams.some(s => s.codec_type === 'audio');
      resolve({ width: v?.width || 1080, height: v?.height || 1920, hasAudio });
    });
  });
}

// Read source color metadata before encoding. iPhone MOV files may be HDR
// (PQ/HLG/BT.2020); tagging them as BT.709 without tone-mapping causes washed
// out or incorrect colors. When available, zscale+tonemap converts HDR to SDR.
let _hdrFilterSupport = null;
function hasHdrToneMapFilters() {
  if (_hdrFilterSupport !== null) return _hdrFilterSupport;
  try {
    const output = require('child_process').execFileSync(ffmpegStatic || 'ffmpeg', ['-hide_banner', '-filters'], {
      encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'], timeout: 10000,
    });
    _hdrFilterSupport = /\bzscale\b/.test(output) && /\btonemap\b/.test(output);
  } catch (_) { _hdrFilterSupport = false; }
  return _hdrFilterSupport;
}

function getVideoColorEncoding(filePath) {
  return new Promise((resolve) => {
    ffmpeg.ffprobe(filePath, (err, metadata) => {
      if (err) return resolve({});
      const v = (metadata?.streams || []).find(s => s && s.codec_type === 'video') || {};
      const transfer = String(v.color_transfer || '').toLowerCase();
      const primaries = String(v.color_primaries || '').toLowerCase();
      const matrix = String(v.color_space || '').toLowerCase();
      const isHdr = ['smpte2084', 'arib-std-b67'].includes(transfer) || primaries === 'bt2020';
      if (isHdr && hasHdrToneMapFilters()) {
        return resolve({
          colorFilter: 'zscale=transfer=linear:npl=100,format=gbrpf32le,tonemap=tonemap=hable:desat=0,zscale=primaries=bt709:transfer=bt709:matrix=bt709:range=limited,format=yuv420p',
          colorPrimaries: 'bt709', colorTransfer: 'bt709', colorSpace: 'bt709', colorRange: 'tv',
          colorNote: `HDR ${primaries || 'unknown'} / ${transfer || 'unknown'} → SDR BT.709 tone-mapped`,
        });
      }
      if (isHdr) {
        // Don't lie in the bitstream metadata when this FFmpeg build lacks the
        // required filters. Preserve source tags; the log makes the limitation visible.
        console.warn('⚠️ HDR source detected but zscale/tonemap filters are unavailable; preserving source color tags.');
        return resolve({
          colorPrimaries: primaries || 'bt2020',
          colorTransfer: transfer || 'smpte2084',
          colorSpace: matrix || 'bt2020nc',
          colorRange: 'tv',
          colorNote: 'HDR detected; tone mapping unavailable in this FFmpeg build',
        });
      }
      // Standardize SDR output consistently. bt470bg is PAL SD, not the right
      // color primaries/matrix for the 1080p/720p BT.709 output this pipeline creates.
      resolve({ colorPrimaries: 'bt709', colorTransfer: 'bt709', colorSpace: 'bt709', colorRange: 'tv', colorNote: 'SDR BT.709' });
    });
  });
}

function sha256File(filePath) {
  return new Promise((resolve, reject) => {
    const hash = crypto.createHash('sha256');
    const stream = fs.createReadStream(filePath);
    stream.on('data', (c) => hash.update(c));
    stream.on('end', () => resolve(hash.digest('hex')));
    stream.on('error', reject);
  });
}

// Convert phone number to Baileys JID
function toJid(numberOrJid) {
  if (!numberOrJid) return null;
  if (numberOrJid.includes('@')) return numberOrJid;
  return `${numberOrJid.replace(/^\+/, '').replace(/\D/g, '')}@s.whatsapp.net`;
}

// Extract phone number from JID
function jidToNumber(jid) {
  // PN JIDs returned by Baileys' LID mapping can be device-scoped
  // (e.g. 22891597856:0@s.whatsapp.net). The :device suffix is not part of
  // the customer's phone number.
  return String(jid || '').split('@')[0].split(':')[0];
}

// WhatsApp can identify a sender with a LID (@lid). In that case the real
// phone number may be exposed as remoteJidAlt or may only be available through
// Baileys' persisted LID mapping. The phone number is the account identity;
// the LID remains the long WhatsApp user ID shown separately in the account.
async function getWhatsAppIdentity(message, sock) {
  const jid = message?.key?.remoteJid || '';
  // senderPn is the direct-message phone-number field used by newer Baileys
  // builds. Prefer it before the generic alternate fields when WhatsApp provides it.
  const alt = message?.key?.senderPn
    || message?.key?.remoteJidAlt
    || message?.key?.participantPn
    || message?.key?.participantAlt
    || '';
  const isLid = jid.endsWith('@lid') || jid.includes('@hosted.lid');

  let phoneJid = (!isLid || alt.endsWith('@s.whatsapp.net') || alt.endsWith('@hosted')) ? alt || jid : '';

  // Prefer the explicit phone JID supplied by the message envelope.
  if (isLid && !phoneJid) {
    try {
      const mapped = await sock?.signalRepository?.lidMapping?.getPNForLID(jid);
      if (mapped) phoneJid = mapped;
    } catch (err) {
      console.warn(`Could not resolve WhatsApp LID ${jid}: ${err.message}`);
    }
  }

  // Some WhatsApp/Baileys envelopes expose the LID -> PN mapping only after
  // processing the message. Try the LID without a device suffix as a second
  // lookup because mapping stores can normalize that form differently.
  if (isLid && !phoneJid && jid.includes(':')) {
    try {
      const bareLid = `${jid.split('@')[0].split(':')[0]}@lid`;
      const mapped = await sock?.signalRepository?.lidMapping?.getPNForLID(bareLid);
      if (mapped) phoneJid = mapped;
    } catch (err) {
      console.warn(`Could not resolve bare WhatsApp LID ${jid}: ${err.message}`);
    }
  }

  // If the mapping is returned as a device-scoped JID, jidToNumber() strips
  // the :device suffix before normalizing the actual phone number.
  const phone = normalizePhone(jidToNumber(phoneJid));
  const userId = isLid ? jidToNumber(jid) : (jidToNumber(jid) || phone.replace(/^\+/, ''));
  return { jid, phone, userId };
}

function formatWhatsAppPhone(phone) {
  const clean = normalizePhone(phone);
  if (!clean) return '—';
  // Togo: +228 91 59 78 56. For other countries, preserve the full E.164
  // number instead of guessing a country-specific grouping.
  if (/^\+228\d{8}$/.test(clean)) {
    return clean.replace(/^(\+228)(\d{2})(\d{2})(\d{2})(\d{2})$/, '$1 $2 $3 $4 $5');
  }
  return clean;
}



// Inbound guards (see src/server/inboundGuards.js for the full rationale).
// These exist because one customer received the welcome reply eight times in a
// minute: history replays looked live, duplicate deliveries were answered twice,
// and there was no per-sender throttle at all.
const messageDeduper = new MessageDeduper();
const welcomeThrottle = new WelcomeThrottle();

// Keep the throttle map from growing unbounded on a long-running process.
setInterval(() => welcomeThrottle.prune(), 10 * 60 * 1000).unref?.();

// ========================
// FFMPEG OPTIONS
// ========================
// Output frame rate handed to ffmpeg's -r. Capping at ~30fps keeps WhatsApp from
// re-encoding the clip at the Status step — it does not pass 60fps through.
// Set FPS_CAP=off to remove the flag and let the source frame rate survive.
const FPS_CAP = process.env.FPS_CAP || '29.97';

// Is a bare `ffmpeg` resolvable on PATH? Baileys needs this (it shells out to
// `ffmpeg` for video thumbnails + metadata); our own encoding uses the
// ffmpeg-static absolute path and does NOT depend on it. Cached after first call.
let _ffmpegOnPath = null;
function ffmpegOnPath() {
  if (_ffmpegOnPath !== null) return _ffmpegOnPath;
  try {
    require('child_process').execFileSync('ffmpeg', ['-version'], {
      stdio: 'ignore',
      timeout: 5000,
    });
    _ffmpegOnPath = true;
  } catch (_) {
    _ffmpegOnPath = false;
  }
  return _ffmpegOnPath;
}

function getOutputOptions(duration, inputHeight = 1920, attempt = 0, enc = {}) {
  console.log(`✓ getOutputOptions called!`);
  // Encode target — defaults reproduce the exact WhatsApp_Spec 1080×1920 output
  // (byte-identical to the legacy path). The optional 60s mode overrides these
  // with a 720×1280 / lower-bitrate profile so a 60s clip still fits under 16MB.
  const W = enc.width || 1080;
  const H = enc.height || 1920;
  const crf = enc.crf != null ? enc.crf : 23;
  const maxrateK = enc.maxrateK != null ? enc.maxrateK : 3800;
  const bufsizeK = enc.bufsizeK != null ? enc.bufsizeK : 5700;
  let vfFilter = `${enc.colorFilter ? enc.colorFilter + ',' : ''}scale=w=${W}:h=${H}:force_original_aspect_ratio=increase,crop=${W}:${H}:(iw-${W})/2:(ih-${H})/2,scale=trunc(iw/2)*2:trunc(ih/2)*2`;
  const base = [
    '-vf', vfFilter,
    '-c:v', 'libx264',
    '-pix_fmt', 'yuv420p',
    '-color_range', enc.colorRange || 'tv',
    '-color_primaries', enc.colorPrimaries || 'bt709',
    '-color_trc', enc.colorTransfer || 'bt709',
    '-colorspace', enc.colorSpace || 'bt709',
    '-crf', String(crf),
    '-maxrate', maxrateK + 'k',
    '-bufsize', bufsizeK + 'k',
    '-g', '250',
    '-profile:v', 'high',
    '-level:v', '4.0',
    '-x264-params', 'sei=0',
    // Frame-rate cap. This was disabled in "fps boosting" (2bbca92) to keep 60fps
    // smoothness, but that removed the guard the earlier comment warned about:
    // WhatsApp struggles with 60 FPS statuses and re-encodes them at the Status
    // step, which destroys the passthrough this whole spec exists to achieve.
    // Modern phones record 1080p60/4K60 by default, so most uploads were hitting it.
    // Set FPS_CAP=off to restore the uncapped behaviour for comparison.
    ...(FPS_CAP === 'off' ? [] : ['-r', FPS_CAP]),
    '-c:a', 'aac',
    '-ar', '44100',
    '-ac', '2',
    '-b:a', '128k',
    '-brand', 'isom',
    '-movflags', '+faststart',
    '-f', 'mp4',
    '-threads', '2',
  ];
  // Attempt 0 is the exact WhatsApp_Spec encode (byte-identical legacy output).
  // Retries (attempt > 0) progressively lower the bitrate so an over-size clip
  // actually shrinks instead of failing the "under 16MB" check forever.
  return tightenEncodeOptions(base, attempt);
}

// Encode profile for the optional "Longer clips — 60s per part" mode: 720×1280
// at ~2 Mbps. At this bitrate 720p looks cleaner than a starved 1080p, and a
// ~59s clip lands comfortably under the 16MB WhatsApp limit.
const LONG_CLIP_ENC = { width: 720, height: 1280, crf: 24, maxrateK: 2200, bufsizeK: 3300 };
const LONG_CLIP_SECONDS = 59; // safety margin under WhatsApp's ~60s ceiling

// ========================
// ENCODE EXECUTION (semaphore-gated, with timeouts + size retry)
// ========================
// The encode-execution helpers (runGatedEncode, buildRecipeCommand,
// encodeRecipePlan) and the timeout / retry constants live in
// ./src/server/encodeExec.js so they can be unit-tested deterministically with
// mocked ffmpeg, a mock semaphore, and a mock fs (no real encoding / real time).
// They are imported at the top of this file and used unchanged below.

async function splitVideo(inputPath, outputDir, duration, chunkDuration = 29, inputHeight = 1920, enc = {}) {
  if (!Number.isFinite(duration) || duration <= 0) {
    throw new Error(`Invalid video duration: ${duration}`);
  }
  const colorEnc = await getVideoColorEncoding(inputPath);
  enc = { ...enc, ...colorEnc };
  console.log(`🎨 Video color handling: ${colorEnc.colorNote || 'BT.709 default'}`);
  const totalChunks = Math.ceil(duration / chunkDuration);
  console.log(`Splitting into ${totalChunks} chunks of ${chunkDuration}s each`);

  const chunks = [];
  for (let i = 0; i < totalChunks; i++) {
    const startTime = i * chunkDuration;
    const chunkFileName = `chunk_${uuidv4()}.mp4`;
    const chunkPath = path.join(outputDir, chunkFileName);
    chunks.push({ index: i, startTime, chunkPath });
  }

  // Semaphore-gated fan-out: every chunk encode acquires a permit from the
  // shared EncodeSemaphore, so simultaneous encodes never exceed the CPU-derived
  // Concurrency_Limit and the rest queue (Req 13.1/13.2). This replaces the old
  // hardcoded BATCH_SIZE ladder + per-batch Promise.all. The ffmpeg command per
  // chunk is unchanged, so skip-path chunk output stays byte-for-byte identical.
  const chunkPaths = await Promise.all(
    chunks.map(async ({ index, startTime, chunkPath }) => {
      let startAttempt = (chunkDuration >= 59) ? 1 : 0;
      for (let attempt = startAttempt; attempt < MAX_ENCODE_ATTEMPTS; attempt++) {
        await runGatedEncode(
          () => ffmpeg(inputPath)
            .setStartTime(startTime)
            .setDuration(chunkDuration)
            .outputOptions(getOutputOptions(chunkDuration, inputHeight, attempt, enc)),
          chunkPath,
          CHUNK_TIMEOUT_MS,
          `Chunk ${index + 1}`
        );

        const sizeMB = fs.statSync(chunkPath).size / (1024 * 1024);
        if (sizeMB <= RETRY_SIZE_MB) {
          console.log(`✓ Chunk ${index + 1}/${totalChunks} done! Size: ${sizeMB.toFixed(2)}MB`);
          return chunkPath;
        }
        console.log(`⚠️ Chunk ${index + 1} failed size check (${sizeMB.toFixed(2)}MB > 15.5MB). Retrying...`);
      }
      throw new Error(`Chunk ${index + 1} could not be compressed under 16MB.`);
    })
  );
  return chunkPaths;
}

async function compressVideo(inputPath, outputPath, knownDuration, inputHeight = 1920, enc = {}) {
  const duration = Number.isFinite(knownDuration) ? knownDuration : await getVideoDuration(inputPath);
  const colorEnc = await getVideoColorEncoding(inputPath);
  enc = { ...enc, ...colorEnc };
  console.log(`🎨 Video color handling: ${colorEnc.colorNote || 'BT.709 default'}`);
  let startAttempt = (duration >= 59) ? 1 : 0;

  for (let attempt = startAttempt; attempt < MAX_ENCODE_ATTEMPTS; attempt++) {
    console.log(`🎬 compressVideo → Attempt ${attempt} | height:${inputHeight}`);
    // Gated through the EncodeSemaphore with the 600s full-video timeout. The
    // ffmpeg command is unchanged, so skip-path output stays byte-for-byte
    // identical to the no-editor flow (Req 1.2/1.4/1.5).
    await runGatedEncode(
      () => ffmpeg(inputPath).outputOptions(getOutputOptions(duration, inputHeight, attempt, enc)),
      outputPath,
      FULL_VIDEO_TIMEOUT_MS,
      `compressVideo attempt ${attempt}`
    );

    const postFFmpegSha = await sha256File(outputPath);
    console.log(`🔬 [HASH] Post-FFmpeg local file: ${postFFmpegSha}`);

    const sizeMB = fs.statSync(outputPath).size / (1024 * 1024);
    const maxOutputSizeMB = Number.isFinite(enc.maxSizeMB) ? enc.maxSizeMB : RETRY_SIZE_MB;
    if (sizeMB <= maxOutputSizeMB) {
      console.log(`✓ Compression successful! Size: ${sizeMB.toFixed(2)}MB (limit ${maxOutputSizeMB.toFixed(1)}MB)`);
      return;
    }
    console.log(`⚠️ Attempt ${attempt} failed size check (${sizeMB.toFixed(2)}MB > ${maxOutputSizeMB.toFixed(1)}MB). Retrying...`);
  }
  throw new Error('Video could not be compressed under 16MB even at 540p resolution.');
}

async function uploadToR2(filePath, fileName) {
  // Kept under the historical function name to minimize changes to the
  // processing pipeline. No network storage is used anymore.
  const target = safeObjectPath(fileName);
  await fs.promises.mkdir(path.dirname(target), { recursive: true });
  await fs.promises.copyFile(filePath, target);
  console.log(`Local object stored: ${fileName}`);
  return target;
}

async function deleteFromR2(fileName) {
  const target = safeObjectPath(fileName);
  await fs.promises.rm(target, { force: true, recursive: true });
}

const R2_ORPHAN_AGE_MS = 30 * 60 * 1000;
const R2_EPHEMERAL_PREFIXES = ['compressed_', 'chunk_', 'uploads/', 'music/'];

async function listR2ObjectsByPrefix(prefix) {
  const dir = safeObjectPath(prefix);
  const out = [];
  async function walk(current, rel) {
    let entries=[];
    try { entries = await fs.promises.readdir(current, { withFileTypes: true }); } catch (e) { if (e.code === 'ENOENT') return; throw e; }
    for (const entry of entries) {
      const abs = path.join(current, entry.name);
      const key = path.relative(OBJECT_ROOT, abs).replace(/\\/g, '/');
      if (entry.isDirectory()) await walk(abs, key + '/');
      else { const st = await fs.promises.stat(abs); out.push({ Key:key, LastModified:st.mtime }); }
    }
  }
  await walk(dir, prefix);
  return out;
}

async function sweepOrphanR2Objects() {
  const tracked = new Set();
  for (const session of sessions.values()) {
    for (const f of (session.files || [])) if (f && f.fileName) tracked.add(f.fileName);
    for (const k of (session.assetKeys || [])) if (k) tracked.add(k);
  }
  const now = Date.now(); let removed=0;
  for (const prefix of R2_EPHEMERAL_PREFIXES) {
    let objects; try { objects=await listR2ObjectsByPrefix(prefix); } catch(e) { console.error(`Local orphan sweep: list "${prefix}" failed: ${e.message}`); continue; }
    for (const obj of objects) {
      if (!obj.Key || tracked.has(obj.Key)) continue;
      if (!(now - new Date(obj.LastModified).getTime() > R2_ORPHAN_AGE_MS)) continue;
      try { await deleteFromR2(obj.Key); removed++; console.log(`🧹 Local orphan removed: ${obj.Key}`); } catch(e) { console.error(`Local orphan delete "${obj.Key}" failed: ${e.message}`); }
    }
  }
  if (removed) console.log(`🧹 Local orphan sweep: removed ${removed} stale object(s).`);
  return removed;
}

// Direct local upload endpoint. It replaces the old Cloudflare Worker PUT.
app.put(/^\/api\/upload\/(.+)$/, express.raw({ type: '*/*', limit: '350mb' }), async (req, res) => {
  try {
    const key = decodeURIComponent(req.params[0]);
    if (!/^uploads\/[A-Za-z0-9._-]+$/.test(key)) return res.status(400).json({ error: 'Invalid upload key.' });
    if (!Buffer.isBuffer(req.body)) return res.status(400).json({ error: 'Empty upload body.' });
    const target = safeObjectPath(key);
    await fs.promises.mkdir(path.dirname(target), { recursive: true });
    await fs.promises.writeFile(target, req.body);
    res.json({ ok: true, key });
  } catch (error) {
    console.error('Local upload error:', error);
    res.status(500).json({ error: error.message });
  }
});

app.get(/^\/api\/object\/(.+)$/, async (req, res) => {
  try {
    const key = decodeURIComponent(req.params[0]);
    const target = safeObjectPath(key);
    if (!fs.existsSync(target)) return res.status(404).end();
    res.sendFile(target);
  } catch { res.status(404).end(); }
});

// ========================
// BAILEYS WHATSAPP TRANSPORT
// ========================
let sock = null;
let baileysConnected = false;
let reconnecting = false;
let reconnectAttempts = 0; // drives exponential backoff so a 403 loop doesn't hammer WhatsApp
// Where the Baileys session is stored. Configurable so it can point at a mounted
// persistent volume on any host (Railway volume, Azure Files, etc.). Default keeps
// the current relative folder so existing deployments are unaffected.
const configuredBaileysAuthDir = String(process.env.BAILEYS_AUTH_DIR || 'baileys_auth').trim() || 'baileys_auth';
const BAILEYS_AUTH_DIR = path.isAbsolute(configuredBaileysAuthDir)
  ? path.resolve(configuredBaileysAuthDir)
  : path.resolve(__dirname, configuredBaileysAuthDir);

// Device footprint = the client type WhatsApp shows for the linked device. We
// persist a randomly chosen footprint alongside the auth so it stays consistent
// across reconnects of the SAME session — but a RESET_BAILEYS re-link (which
// wipes the auth dir) regenerates a NEW random one. So each fresh link presents
// as a different device type, not a repeat of the previously flagged one.
// (Baileys already regenerates the Signal identity keys on re-link, so a re-link
// is cryptographically a new device regardless; this just varies the visible
// device type to match.)
const DEVICE_FOOTPRINT_POOL = [
  Browsers.macOS('Desktop'),
  Browsers.windows('Desktop'),
  Browsers.macOS('Chrome'),
  Browsers.windows('Chrome'),
  Browsers.ubuntu('Chrome'),
  Browsers.macOS('Safari'),
  Browsers.windows('Edge'),
];

function getOrCreateDeviceFootprint(dir) {
  const file = path.join(dir, 'device-footprint.json');
  try {
    if (fs.existsSync(file)) {
      const saved = JSON.parse(fs.readFileSync(file, 'utf8'));
      if (Array.isArray(saved) && saved.length === 3) return saved;
    }
  } catch (e) { /* fall through and pick a fresh one */ }
  const choice = DEVICE_FOOTPRINT_POOL[Math.floor(Math.random() * DEVICE_FOOTPRINT_POOL.length)];
  try {
    if (!fs.existsSync(dir)) fs.mkdirSync(dir, { recursive: true });
    fs.writeFileSync(file, JSON.stringify(choice));
  } catch (e) { /* non-fatal — footprint just won't persist across restarts */ }
  return choice;
}

// Use the version tested/recommended by the installed Baileys release.
// Do NOT prefer fetchLatestWaWebVersion(): it can return a WhatsApp Web
// version ahead of the protocol support bundled in this Baileys release and
// cause an immediate 405 during the Noise/WebSocket handshake.
let cachedWaVersion = null;
let waVersionResolutionDone = false;
async function resolveWaVersion() {
  if (waVersionResolutionDone) return cachedWaVersion;
  waVersionResolutionDone = true;
  try {
    const result = await fetchLatestBaileysVersion();
    if (Array.isArray(result?.version) && result.version.length === 3) {
      cachedWaVersion = result.version;
      console.log(`WA Web version (Baileys recommended): ${cachedWaVersion.join('.')}`);
      if (result.isLatest === false) {
        console.warn('Installed Baileys package is not the latest release; use the version it recommends only after updating the package deliberately.');
      }
      return cachedWaVersion;
    }
    console.warn('Baileys version tracker returned no usable version; using bundled default.');
  } catch (e) {
    console.warn('Could not fetch Baileys recommended WA Web version:', e?.message || e);
  }
  console.warn('Using Baileys bundled WA Web version.');
  return undefined;
}

async function startBaileys() {
  if (reconnecting) return;
  reconnecting = true;

  try {
    const { state, saveCreds } = await useMultiFileAuthState(BAILEYS_AUTH_DIR);
    fs.mkdirSync(BAILEYS_AUTH_DIR, { recursive: true });
    const waVersion = await resolveWaVersion();
    console.log(`Baileys auth directory: ${BAILEYS_AUTH_DIR}`);
    console.log(`WhatsApp credentials registered: ${state?.creds?.registered === true}`);

    const rawSock = makeWASocket({
      auth: state,
      logger: pino({ level: 'silent' }),
      // Use the live WhatsApp Web version so WhatsApp doesn't 405 us for looking
      // outdated. `undefined` means "use Baileys' bundled default" (fetch failed).
      ...(waVersion ? { version: waVersion } : {}),
      // Keep a stable, conventional browser identity. Randomly changing the
      // device fingerprint between fresh links can make troubleshooting and
      // WhatsApp's device validation less predictable.
      browser: Browsers.macOS('Desktop'),
      syncFullHistory: false,
      markOnlineOnConnect: false,
      generateHighQualityLinkPreview: false,
      printQRInTerminal: false,  // QR is rendered manually from connection.update
    });

    // NOTE: baileys-antiban v4.10.0 `wrapSocket().sendMessage()` crashes on every
    // send ("Cannot read properties of undefined (reading 'circuitBreaker')"),
    // which took down all delivery. So we do NOT wrap the socket. Delivery uses
    // the raw socket directly; anti-ban behavior is handled natively below
    // (typing/recording presence, paced outbound sends, reconnect backoff).
    sock = rawSock;

    // Low-level protocol (events, auth, pairing) is bound to the RAW socket —
    // the antiban wrapper only needs to intercept outbound sends, and may not
    // proxy these internals. Outbound sends use the wrapped `sock`.
    rawSock.ev.on('creds.update', saveCreds);

    rawSock.ev.on('connection.update', (update) => {
      const { connection, lastDisconnect, qr } = update;
      // Display the standard WhatsApp QR code in the terminal for device linking.
      if (qr) {
        console.log('WhatsApp sent a QR event — rendering it now.');
        console.log('\n=========================================');
        console.log('  SCANNE CE QR CODE AVEC WHATSAPP');
        console.log('  WhatsApp → Appareils connectés → Connecter un appareil');
        console.log('=========================================\n');
        qrcode.generate(qr, { small: true });
      }
      if (connection === 'close') {
        baileysConnected = false;
        const disconnectError = lastDisconnect?.error;
        const code = disconnectError?.output?.statusCode ?? new Boom(disconnectError)?.output?.statusCode;
        const shouldReconnect = code !== DisconnectReason.loggedOut;
        console.error('WhatsApp disconnect data:', JSON.stringify(disconnectError?.data || {}));
        console.error('\n========== WHATSAPP DISCONNECT DETAILS ==========');
        console.error('Baileys status code:', code);
        console.error('Reconnect planned:', shouldReconnect);
        console.error('Error name:', disconnectError?.name || '(unknown)');
        console.error('Error message:', disconnectError?.message || '(no message)');
        console.error('Error status:', disconnectError?.output?.statusCode ?? '(not provided)');
        console.error('Full disconnect error object:', disconnectError || '(no error object)');
        if (disconnectError?.stack) console.error('Error stack:\n' + disconnectError.stack);
        console.error('================================================\n');
        console.log(`Baileys closed (code ${code}). Reconnect: ${shouldReconnect}`);
        reconnecting = false;
        if (shouldReconnect) {
          reconnectAttempts += 1;
          // If we're not linked yet, reconnecting fast spits out a brand-new
          // pairing code every few seconds — the user can never type one before
          // it changes. So while UNREGISTERED, wait a full minute between tries
          // so ONE code stays on screen long enough to actually enter.
          const isRegistered = rawSock?.authState?.creds?.registered;
          let delay;
          if (!isRegistered) {
            delay = 60000 + randBetween(0, 3000);
            console.log('Not linked yet — waiting for WhatsApp QR authentication. A fresh QR will appear when WhatsApp sends one.');
          } else {
            // Fast recovery for transient drops; mild backoff only if it keeps
            // failing, capped low (15s) so the bot never stays offline long.
            delay = Math.min(15000, 3000 * reconnectAttempts) + randBetween(0, 1500);
          }
          console.log(`Reconnecting in ${Math.round(delay / 1000)}s (attempt ${reconnectAttempts})`);
          setTimeout(() => startBaileys().catch(e => console.error('Reconnect failed:', e)), delay);
        } else {
          console.error('!!! Baileys logged out — set RESET_BAILEYS=true and redeploy to re-link.');
        }
      } else if (connection === 'open') {
        baileysConnected = true;
        reconnecting = false;
        reconnectAttempts = 0; // healthy connection — reset backoff
        console.log('✓ Baileys connected to WhatsApp');
        promptStartupBroadcastOnce();
      }
    });

    // QR linking: Baileys emits the QR string through connection.update.
    // No WHATSAPP_BUSINESS_NUMBER or 8-digit pairing code is required.

    // Keep Baileys' LID -> phone mappings warm whenever WhatsApp exposes one.
    // This is supplementary; direct message fields and signalRepository lookup
    // remain the primary resolution paths.
    rawSock.ev.on('lid-mapping.update', async (update) => {
      try {
        if (!update || typeof update !== 'object') return;
        const pairs = Object.entries(update)
          .map(([lid, pn]) => ({ lid: String(lid), pn: String(pn) }))
          .filter(({ lid, pn }) => lid.includes('@lid') && pn.includes('@s.whatsapp.net'));
        if (pairs.length) {
          await rawSock.signalRepository?.lidMapping?.storeLIDPNMappings?.(pairs);
          console.log(`✓ LID/phone mappings updated: ${pairs.length}`);
        }
      } catch (err) {
        console.warn(`Could not store LID/phone mapping update: ${err.message}`);
      }
    });

    rawSock.ev.on('messages.upsert', async ({ messages, type }) => {
      if (type !== 'notify') return;
      for (const msg of messages) {
        if (!msg.message || msg.key.fromMe) continue;
        const from = msg.key.remoteJid;
        if (!from || from.endsWith('@g.us') || from === 'status@broadcast') continue;
        const identity = await getWhatsAppIdentity(msg, rawSock);
        console.log(`WhatsApp identity resolved: jid=${identity.jid || from} phone=${identity.phone || 'UNRESOLVED'} userId=${identity.userId || '—'} senderPn=${msg.key?.senderPn || '—'} remoteJidAlt=${msg.key?.remoteJidAlt || '—'}`);

        // GUARD 1 — drop history replays. On reconnect/relink Baileys re-emits
        // old messages as type 'notify', so they looked brand new and were
        // answered again.
        const staleness = isStaleMessage(msg.messageTimestamp);
        if (staleness.stale) {
          console.log(`Ignoring stale message from ${jidToNumber(from)} (${staleness.ageSeconds}s old)`);
          continue;
        }

        // GUARD 2 — exact-duplicate suppression. WhatsApp can deliver the same
        // message id more than once; two upsert events for one message would
        // otherwise produce two replies.
        if (messageDeduper.isDuplicate(msg.key.id)) {
          console.log(`Duplicate message id ${msg.key.id} — ignored`);
          continue;
        }

        // Baileys may wrap incoming media in ephemeral/view-once containers.
        // Unwrap those containers before reading captions or downloading bytes.
        let incoming = msg.message;
        for (let depth = 0; depth < 4 && incoming; depth++) {
          const wrapped = incoming.ephemeralMessage?.message
            || incoming.viewOnceMessage?.message
            || incoming.viewOnceMessageV2?.message
            || incoming.documentWithCaptionMessage?.message;
          if (!wrapped) break;
          incoming = wrapped;
        }

        const imageMessage = incoming?.imageMessage || null;
        const videoMessage = incoming?.videoMessage || null;
        const documentMessage = incoming?.documentMessage || null;
        const mediaMessage = imageMessage || videoMessage || documentMessage;
        const mediaMime = String(mediaMessage?.mimetype || '').toLowerCase();
        const mediaType = imageMessage ? 'image'
          : videoMessage ? 'video'
            : documentMessage && mediaMime.startsWith('image/') ? 'image'
              : documentMessage && mediaMime.startsWith('video/') ? 'video'
                : null;
        const text = incoming?.conversation
          || incoming?.extendedTextMessage?.text
          || imageMessage?.caption
          || videoMessage?.caption
          || documentMessage?.caption
          || '';
        const customCaption = String(
          imageMessage?.caption || videoMessage?.caption || documentMessage?.caption || ''
        ).trim().slice(0, 1000);

        // Ignore WhatsApp protocol/receipt/empty payloads. They can appear in
        // logs with no readable text; treating them as an empty user message
        // used to trigger the welcome reply repeatedly after a single "Cc".
        if (!String(text || '').trim() && !mediaMessage) {
          console.log(`Ignoring empty/non-chat WhatsApp payload from ${identity.phone || jidToNumber(from)}`);
          continue;
        }

        let mediaBuffer = null;
        if (mediaMessage && mediaType) {
          try {
            // WhatsApp sends HEIC/HEIF photos as documents on some devices.
            // Baileys must download those using the 'document' content type.
            const downloadType = documentMessage ? 'document' : mediaType;
            const stream = await downloadContentFromMessage(mediaMessage, downloadType);
            const chunks = [];
            let totalBytes = 0;
            const maxBytes = 64 * 1024 * 1024;
            for await (const chunk of stream) {
              totalBytes += chunk.length;
              if (totalBytes > maxBytes) throw new Error('Média trop volumineux (limite WhatsApp : 64 Mo).');
              chunks.push(chunk);
            }
            mediaBuffer = Buffer.concat(chunks);
          } catch (downloadError) {
            console.error('WhatsApp media download failed:', downloadError.message);
            await sendWhatsAppBotMessage(identity.phone || jidToNumber(from),
              '❌ Je n’ai pas pu télécharger ce média. Réessaie avec une photo ou une vidéo de moins de 64 Mo.');
            continue;
          }
        }
        const messageMeta = {
          // This flag is only interpreted as payment proof while the sales-bot
          // session is PAYMENT_PENDING; other images can be processed normally.
          isPaymentProof: Boolean(imageMessage),
          isIncomingImage: Boolean(imageMessage || (documentMessage && mediaType === 'image')),
          isIncomingVideo: Boolean(videoMessage || (documentMessage && mediaType === 'video')),
          mediaBuffer,
          mediaType,
          mimetype: mediaMime,
          customCaption,
          messageId: msg.key?.id || '',
        };
        try {
          await handleIncomingMessage(from, text.trim(), identity, messageMeta);
        } catch (err) {
          console.error('Message handler error:', err.message);
        }
      }
    });
  } catch (err) {
    reconnecting = false;
    console.error('Baileys startup error:', err);
    setTimeout(() => startBaileys().catch(e => console.error('Restart failed:', e)), 5000);
  }
}

// Reject a promise if it doesn't settle within `ms`, so a stalled network call
// (R2 download, Baileys send) can never hang the delivery flow forever. The
// underlying operation is abandoned (its result is ignored) once we time out.
function withTimeout(promise, ms, label) {
  let timer;
  const timeout = new Promise((_, reject) => {
    timer = setTimeout(() => {
      const e = new Error(`${label || 'operation'} timed out after ${Math.round(ms / 1000)}s`);
      e.isTimeout = true;
      reject(e);
    }, ms);
  });
  return Promise.race([promise, timeout]).finally(() => clearTimeout(timer));
}

// Per-send wall-clock limits for WhatsApp delivery (prevents a stuck send from
// stranding a session in `processing`).
const WA_MESSAGE_TIMEOUT_MS = 30000;   // text message send
const WA_DOWNLOAD_TIMEOUT_MS = 120000; // R2 -> buffer download
const WA_VIDEO_SEND_TIMEOUT_MS = 180000; // Baileys video upload+send

// Jitter + human-pacing helpers.
//
// randBetween  : uniform integer in [min,max] (used by the reconnect backoff).
// gaussianDelay: normally-distributed delay that CLUSTERS around `mean` (via the
//                Box–Muller transform), clamped to [min,max]. Real human timing
//                is bell-shaped, not flat — a fixed or uniform gap is easy for
//                WhatsApp to fingerprint as a bot, a Gaussian one is not.
// humanPause   : before a send, show typing/recording presence, hold for a
//                Gaussian pause (~6s), then clear it — mimicking a person
//                composing a reply. Best-effort: presence errors never block the
//                real send. Set HUMANIZE_SENDS=false to disable if you need raw speed.
function randBetween(min, max) { return Math.floor(min + Math.random() * (max - min + 1)); }

function gaussianDelay(mean, stddev, min, max) {
  let u = 0, v = 0;
  while (u === 0) u = Math.random();
  while (v === 0) v = Math.random();
  const z = Math.sqrt(-2 * Math.log(u)) * Math.cos(2 * Math.PI * v);
  return Math.round(Math.min(max, Math.max(min, mean + z * stddev)));
}

const HUMANIZE_SENDS = process.env.HUMANIZE_SENDS !== 'false'; // on by default

async function humanPause(jid, kind = 'text') {
  if (!HUMANIZE_SENDS) return;
  const presence = kind === 'video' ? 'recording' : 'composing';
  try {
    await sock.sendPresenceUpdate('available', jid);
    await sock.sendPresenceUpdate(presence, jid);
  } catch (e) { /* presence is best-effort — never block the actual send */ }
  // Cluster around ~6s: most pauses land ~4–8s, hard-capped to 2.5–11s.
  await new Promise(r => setTimeout(r, gaussianDelay(6000, 1500, 2500, 11000)));
  try { await sock.sendPresenceUpdate('paused', jid); } catch (e) { /* ignore */ }
}

// ========================
// MESSAGE VARIATION (anti-fingerprint)
// Hundreds of chats using the *identical* inbound/outbound text is a strong
// "automated broadcast service" signal. Rotating the phrasing makes each
// conversation look a little different. The inbound code is still parsed by the
// 9-char token fallback regex regardless of the words around it.
// ========================
function pick(arr) { return arr[Math.floor(Math.random() * arr.length)]; }

// Prefilled text for the wa.me link the user taps to message the bot. Each
// keeps the 9-char code as a standalone token so handleIncomingMessage still
// parses it.
// The code is embedded as a natural "order/reference" token. We deliberately
// avoid the word "code" so the message reads like an ordinary customer request.
// Parsing still works: codes are UPPERCASE A-Z0-9, and the parser's third
// pattern is a CASE-SENSITIVE 9-char token match, so it picks out the token
// without matching ordinary lowercase words around it.
const INBOUND_CODE_TEMPLATES = [
  c => `Hey! Just made my video on MIABE STATUS HD — order no. ${c}. Could you send the HD version? `,
  c => `Hi, my reference is ${c}, could you send my compressed video? 😊`,
  c => `Hello! My order number is ${c} — please send my HD status video.`,
  c => `Hi there, ref ${c} — could you send me my video in HD? 🎬`,
  c => `Just finished on MIABE STATUS HD, my reference number ${c}. Please send it over!`,
  c => `Hey, order ${c} — can you send my compressed video please? `,
  c => `Hi! My ref is ${c}, would love my HD video, thank you 😊`,
];
function buildInboundText(code) { return pick(INBOUND_CODE_TEMPLATES)(code); }

// The posting instructions are important, so they stay constant; only the
// surrounding phrasing rotates.
// Posting instructions.
//
// Why the download + re-send detour: forwarding the video straight from this
// chat makes WhatsApp re-encode it at the Status step (you see a loading spinner
// and the result is soft). Saving it and sending it back into the chat makes
// WhatsApp re-upload it with its own full metadata, and forwarding THAT copy to
// Status is instant and keeps full HD. Verified by testing both paths with the
// same file. Baileys cannot attach everything a real WhatsApp client does
// (notably no streamingSidecar), so this is handled in the instructions.
const HD_STEPS =
  '📱 *Comment publier sur ton Statut WhatsApp :*\n' +
  '1. Ouvre la vidéo ou la photo reçue dans WhatsApp.\n' +
  '2. Appuie sur le bouton ↪ *Transférer*.\n' +
  '3. Sélectionne *Mon statut*.\n' +
  '4. Publie directement sur ton Statut.\n\n' +
  '✅ *C’est tout !*\n\n' +
  '⚠️ *Important :* ne rogne pas, ne modifie pas et ne réédite pas la vidéo ou la photo. Transfère simplement le fichier reçu directement vers ton Statut.';

function buildVerifiedMessage(count) {
  const multi = count > 1;
  const openers = [
    '✓ Code confirmé !',
    '✅ Parfait, ton code est confirmé !',
    'Code validé ! ✓',
    'Vérification réussie ! ✅',
  ];
  const closers = [
    'Un instant, tes fichiers arrivent ! 🎬',
    'Envoi en cours… 🎬',
    'Encore un instant, ça arrive ! 🎬',
    'Tes fichiers arrivent ! 🎬',
  ];
  return (
    pick(openers) + '\n\n' +
    `📤 Envoi de ${count} vidéo${multi ? 's' : ''} en cours…\n\n` +
    (multi ? `📱 Ta vidéo a été découpée en ${count} parties pour ton Statut WhatsApp.\n\n` : '') +
    HD_STEPS + '\n\n' +
    pick(closers)
  );
}

const WELCOME_MESSAGES = [
  '👋 Welcome to MIABE STATUS HD! Send your activation code here to receive your optimized HD videos. 🌐',
  'Hey there! 👋 To get your HD video, use the MIABE STATUS HD website and send the activation code here.',
  'Hi! 👋 MIABE STATUS HD prepares videos for WhatsApp Status in HD. 🌐',
];

async function sendWhatsAppMessage(to, message) {
  if (!sock || !baileysConnected) throw new Error('Baileys not connected');
  const jid = toJid(to);
  await humanPause(jid, 'text');
  return await withTimeout(sock.sendMessage(jid, { text: message }), WA_MESSAGE_TIMEOUT_MS, 'WhatsApp message send');
}

// Animate the trailing dots by editing the same WhatsApp message while the photo is processed.
// If the WhatsApp connection/library does not support message edits, processing continues normally.
async function startWhatsAppBotLoadingAnimation(phone, baseText) {
  const jid = toJid(phone);
  const sent = await sendWhatsAppBotMessage(phone, `${baseText}.`);
  let stopped = false;
  const animation = (async () => {
    let dots = 1;
    while (!stopped && sent?.key) {
      await new Promise((resolve) => setTimeout(resolve, 650));
      if (stopped) break;
      dots = (dots % 3) + 1;
      try {
        await withTimeout(
          sock.sendMessage(jid, { text: `${baseText}${'.'.repeat(dots)}`, edit: sent.key }),
          WA_MESSAGE_TIMEOUT_MS,
          'WhatsApp loading message edit'
        );
      } catch (err) {
        // Editing is a visual enhancement only; do not interrupt media conversion.
        console.warn('WhatsApp loading animation edit failed:', err.message || err);
        break;
      }
    }
  })();
  return async () => {
    stopped = true;
    await animation.catch(() => {});
  };
}

/**
 * Probe a video buffer for the metadata WhatsApp expects on a videoMessage.
 *
 * ffprobe needs a real path, so the buffer is written to a short-lived temp file
 * and removed immediately. Failures are non-fatal: we return {} and the send
 * proceeds without metadata rather than dropping the user's video.
 *
 * @param {Buffer} buffer encoded mp4 bytes
 * @returns {Promise<{width?: number, height?: number, seconds?: number}>}
 */
async function probeVideoMeta(buffer) {
  const tmp = path.join('compressed', `meta_${uuidv4()}.mp4`);
  try {
    await fs.promises.writeFile(tmp, buffer);
    const [dims, duration] = await Promise.all([
      getVideoDimensions(tmp),
      getVideoDuration(tmp),
    ]);
    const meta = {};
    if (Number.isFinite(dims?.width) && Number.isFinite(dims?.height)) {
      meta.width = Math.round(dims.width);
      meta.height = Math.round(dims.height);
    }
    if (Number.isFinite(duration) && duration > 0) {
      meta.seconds = Math.round(duration);
    }
    return meta;
  } catch (err) {
    console.warn('Video metadata probe failed (sending without it):', err.message);
    return {};
  } finally {
    await fs.promises.unlink(tmp).catch(() => { });
  }
}

async function sendWhatsAppVideo(to, videoUrl, caption) {
  if (!sock || !baileysConnected) throw new Error('Baileys not connected');
  const jid = toJid(to);

  // Human pacing: show "recording" presence and hold a Gaussian pause before
  // sending (the R2 download below also runs during this window).
  await humanPause(jid, 'video');

  // Download from R2 into a buffer (bounded by a timeout so a stalled fetch
  // can't hang the whole delivery).
  const videoBuffer = await fs.promises.readFile(videoUrl);

  // Baileys does NOT populate video metadata: its message builder computes
  // `seconds` only for audio (mediaType === 'audio'), and backfills width/height
  // from the 32x32 thumbnail probe. So videos ship with no duration and wrong or
  // missing dimensions — unlike a real WhatsApp client, which always sends them.
  // The receiving app then has to DECODE the file to derive them, and once it is
  // decoding it re-encodes, which is what destroys quality when forwarding to
  // Status. Probe the real values and pass them explicitly.
  const meta = await probeVideoMeta(videoBuffer);

  await withTimeout(
    sock.sendMessage(jid, {
      video: videoBuffer,
      ...(typeof caption === 'string' && caption.trim() ? { caption: caption.trim().slice(0, 1000) } : {}),
      mimetype: 'video/mp4',
      ...meta, // width, height, seconds — omitted entirely if the probe failed
    }),
    WA_VIDEO_SEND_TIMEOUT_MS,
    'WhatsApp video send'
  );
  console.log(`Video sent via Baileys! ✓ ${meta.width ? `(${meta.width}x${meta.height}, ${meta.seconds}s)` : '(metadata unavailable)'}`);
}

// ========================
// WHATSAPP DIRECT MEDIA PROCESSING
// ========================
async function makeWhatsAppImageVideo(inputPath, outputPath, addWatermark) {
  const logoPath = path.join(__dirname, 'miabe-logo-dark.png');
  const canOverlayLogo = addWatermark && fs.existsSync(logoPath);
  let command = ffmpeg(inputPath).inputOptions(['-loop 1', '-framerate 30']);
  if (canOverlayLogo) {
    command = command.input(logoPath).complexFilter([
      { filter: 'scale', options: { w: 1080, h: 1920, force_original_aspect_ratio: 'decrease' }, inputs: '0:v', outputs: 'base0' },
      { filter: 'pad', options: { w: 1080, h: 1920, x: '(ow-iw)/2', y: '(oh-ih)/2', color: 'black' }, inputs: 'base0', outputs: 'base' },
      { filter: 'scale', options: { w: 220, h: -1 }, inputs: '1:v', outputs: 'logo0' },
      { filter: 'format', options: 'rgba', inputs: 'logo0', outputs: 'logo1' },
      { filter: 'colorchannelmixer', options: { aa: 0.72 }, inputs: 'logo1', outputs: 'logo' },
      { filter: 'overlay', options: { x: 'W-w-28', y: 'H-h-40', format: 'auto' }, inputs: ['base', 'logo'], outputs: 'outv' },
    ]).outputOptions(['-map [outv]', '-t 10', '-r 30', '-an', '-c:v libx264', '-pix_fmt yuv420p', '-movflags +faststart']);
  } else {
    command = command.videoFilters([
      { filter: 'scale', options: { w: 1080, h: 1920, force_original_aspect_ratio: 'decrease' } },
      { filter: 'pad', options: { w: 1080, h: 1920, x: '(ow-iw)/2', y: '(oh-ih)/2', color: 'black' } },
    ]).outputOptions(['-t 10', '-r 30', '-an', '-c:v libx264', '-pix_fmt yuv420p', '-movflags +faststart']);
  }
  await new Promise((resolve, reject) => {
    command
      .on('end', resolve)
      .on('error', (err) => reject(new Error(`Conversion photo en vidéo: ${err.message}`)))
      .save(outputPath);
  });
}

async function addWhatsAppLogoWatermark(inputPath, outputPath) {
  const logoPath = path.join(__dirname, 'miabe-logo-dark.png');
  if (!fs.existsSync(logoPath)) {
    // Keep the job functional if the optional logo asset was not deployed.
    await fs.promises.copyFile(inputPath, outputPath);
    return;
  }
  await new Promise((resolve, reject) => {
    ffmpeg(inputPath)
      .input(logoPath)
      .complexFilter([
        { filter: 'scale', options: { w: 220, h: -1 }, inputs: '1:v', outputs: 'logo0' },
        { filter: 'format', options: 'rgba', inputs: 'logo0', outputs: 'logo1' },
        { filter: 'colorchannelmixer', options: { aa: 0.72 }, inputs: 'logo1', outputs: 'logo' },
        { filter: 'overlay', options: { x: 'W-w-28', y: 'H-h-40', format: 'auto' }, inputs: ['0:v', 'logo'], outputs: 'outv' },
      ])
      .outputOptions(['-map [outv]', '-map 0:a?', '-c:v libx264', '-preset veryfast', '-crf 20', '-pix_fmt yuv420p', '-c:a aac', '-b:a 128k', '-movflags +faststart'])
      .on('end', resolve)
      .on('error', (err) => reject(new Error(`Ajout du watermark MIABE: ${err.message}`)))
      .save(outputPath);
  });
}

// In-memory per-user media prompt. Buffers are temporary and expire if the user
// leaves the conversation; this prevents abandoned large videos accumulating forever.
const whatsappCaptionFlows = new Map();
const WHATSAPP_MEDIA_FLOW_TTL_MS = Math.max(60_000, Number.parseInt(process.env.WHATSAPP_MEDIA_FLOW_TTL_MS || '600000', 10) || 600000);
const WHATSAPP_BOT_START_KEYWORDS = new Set(['menu']);
const WHATSAPP_BOT_BUY_KEYWORDS = new Set(['acheter']);
const WHATSAPP_GLOBAL_HELP_COMMANDS = new Set(['aide', 'commandes', 'help', 'start', 'commencer', 'tuto', 'tutoriel', 'guide', 'mon compte', 'compte', 'abonnement', 'mon abonnement', 'offre', 'mon offre']);
const WHATSAPP_GLOBAL_RESTART_COMMANDS = new Set(['menu', 'acheter']);

function clearWhatsAppMediaFlow(phone) {
  const flow = whatsappCaptionFlows.get(phone);
  if (!flow) return false;
  // Dropping the map reference releases the potentially large media buffer for GC.
  whatsappCaptionFlows.delete(phone);
  return true;
}

function setWhatsAppMediaFlow(phone, flow) {
  whatsappCaptionFlows.set(phone, { ...flow, createdAt: Date.now(), expiresAt: Date.now() + WHATSAPP_MEDIA_FLOW_TTL_MS });
}

setInterval(() => {
  const now = Date.now();
  for (const [phone, flow] of whatsappCaptionFlows.entries()) {
    if (!flow || Number(flow.expiresAt || (Number(flow.createdAt || 0) + WHATSAPP_MEDIA_FLOW_TTL_MS)) <= now) {
      whatsappCaptionFlows.delete(phone);
      sendWhatsAppBotMessage(phone, '⌛ Étape expirée. Renvoie ta photo/vidéo pour recommencer.').catch(err => console.error('Media-flow expiry notification failed:', err.message));
    }
  }
}, 60_000).unref?.();

async function processIncomingWhatsAppMedia(from, identity, messageMeta = {}) {
  const phone = normalizePhone(identity.phone || jidToNumber(from));
  const user = readUsers()[phone];
  const access = accountAccess(user);
  if (!access.access) return false;

  const buffer = messageMeta.mediaBuffer;
  const mediaType = messageMeta.mediaType;
  if (!Buffer.isBuffer(buffer) || !buffer.length || !['image', 'video'].includes(mediaType)) return false;
  if (buffer.length > 64 * 1024 * 1024) {
    await sendWhatsAppBotMessage(phone, '❌ Ce fichier dépasse la limite de 64 Mo. Envoie un fichier plus léger.');
    return true;
  }

  const workId = uuidv4();
  const inputMime = String(messageMeta.mimetype || '').toLowerCase();
  const inputExt = mediaType === 'image'
    ? (inputMime.includes('heic') ? '.heic' : inputMime.includes('heif') ? '.heif' : inputMime.includes('png') ? '.png' : inputMime.includes('webp') ? '.webp' : '.jpg')
    : (String(messageMeta.mimetype).includes('webm') ? '.webm' : String(messageMeta.mimetype).includes('quicktime') ? '.mov' : '.mp4');
  const inputPath = path.join('uploads', `wa_${workId}${inputExt}`);
  const sourcePath = path.resolve(inputPath);
  const preparedPath = path.resolve('uploads', `wa_prepared_${workId}.mp4`);
  const watermarkedPath = path.resolve('uploads', `wa_watermarked_${workId}.mp4`);
  const outputPath = path.resolve('compressed', `wa_result_${workId}.mp4`);
  const isTrial = access.status === 'TRIAL';
  let duration = 10;
  let stopLoadingAnimation = null;
  try {
    await fs.promises.mkdir(path.dirname(sourcePath), { recursive: true });
    await fs.promises.writeFile(sourcePath, buffer);
    if (mediaType === 'image') {
      stopLoadingAnimation = await startWhatsAppBotLoadingAnimation(
        phone,
        '🖼️ Photo reçue ! Je la transforme en vidéo de 10 secondes'
      );
    } else {
      await sendWhatsAppBotMessage(phone, '🎬 Vidéo reçue ! Je prépare ta vidéo HD…');
    }

    let processInput = sourcePath;
    if (mediaType === 'image') {
      await makeWhatsAppImageVideo(sourcePath, preparedPath, isTrial);
      processInput = preparedPath;
    } else if (isTrial) {
      await addWhatsAppLogoWatermark(sourcePath, watermarkedPath);
      processInput = watermarkedPath;
    }

    duration = await getVideoDuration(processInput, mediaType === 'image' ? 10 : null);
    const dimensions = await getVideoDimensions(processInput);
    const longVideoMode = messageMeta.longVideoMode || null;
    if (mediaType === 'video' && duration > 60 && !longVideoMode) {
      setWhatsAppMediaFlow(phone, {
        state: 'WAITING_LONG_VIDEO_CHOICE',
        messageMeta: { ...messageMeta, longVideoMode: undefined },
      });
      await sendWhatsAppBotMessage(phone,
        `⏱️ Vidéo : ${Math.round(duration)} s. Choisis :\n\n` +
        '*1️⃣ 1080p* — plusieurs parties, meilleure qualité\n' +
        '*2️⃣ 720p* — un seul fichier, qualité réduite\n\n' +
        'Réponds *1* ou *2*. *ANNULER* pour arrêter.'
      );
      return true;
    }

    const caption = String(messageMeta.customCaption || '').trim().slice(0, 1000);
    if (mediaType === 'image' || duration <= 29) {
      await compressVideo(processInput, outputPath, duration, dimensions.height || 1920);
      await sendWhatsAppVideo(from, outputPath, caption);
    } else if (longVideoMode === 'single720') {
      const single720Profile = { ...LONG_CLIP_ENC, maxSizeMB: 63 };
      await compressVideo(processInput, outputPath, duration, dimensions.height || 1920, single720Profile);
      await sendWhatsAppVideo(from, outputPath, caption);
    } else {
      // Default for long videos: split into 29-second parts using the 1080p profile
      // so the user can publish each part as a Status without forced 720p downscaling.
      const parts = await splitVideo(processInput, 'compressed', duration, 29, dimensions.height || 1920, {});
      for (let i = 0; i < parts.length; i++) {
        const partCaption = i === 0
          ? caption
          : `MIABE STATUS HD • Partie ${i + 1}/${parts.length}`;
        await sendWhatsAppVideo(from, parts[i], partCaption);
        await fs.promises.unlink(parts[i]).catch(() => {});
      }
    }
    await sendWhatsAppBotMessage(phone, '✅ Terminé ! Voici ton média HD. Tu peux en envoyer un autre.');
    return true;
  } catch (err) {
    console.error(`WhatsApp media processing failed for ${phone}:`, err.stack || err.message);
    if (['image/heic', 'image/heif'].includes(String(messageMeta.mimetype || '').toLowerCase())) {
      await sendWhatsAppBotMessage(phone, '❌ Photo HEIC illisible. Convertis-la en *JPG* puis renvoie-la. *TUTO* si besoin.');
    } else {
      await sendWhatsAppBotMessage(phone, '❌ Traitement impossible. Essaie une vidéo plus courte ou une image JPG/PNG. *TUTO* si besoin.');
    }
    return true;
  } finally {
    if (stopLoadingAnimation) await stopLoadingAnimation().catch(() => {});
    for (const filePath of [sourcePath, preparedPath, watermarkedPath, outputPath]) {
      await fs.promises.unlink(filePath).catch(() => {});
    }
  }
}

// ========================
// INCOMING MESSAGE HANDLER
// (your old webhook logic, transport-swapped)
// ========================
async function handleIncomingMessage(from, text, identity = {}, messageMeta = {}) {
  const senderPhone = normalizePhone(identity.phone || jidToNumber(from));
  const senderUserId = identity.userId || (from.endsWith('@lid') ? jidToNumber(from) : senderPhone.replace(/^\+/, ''));
  console.log(`Message from ${senderPhone} [ID ${senderUserId}]: ${text}`);

  // IMPORTANT ROUTING ORDER:
  // 1) AUTH code -> website authentication
  // 2) 9-character media code -> video delivery
  // 3) everything else -> subscription sales bot
  // The sales bot must NEVER get first choice on an AUTH/media code, otherwise
  // a valid video code can be mistaken for a subscription conversation.
  const rawIncomingText = String(text || '');
  const hasWebsiteAuthCode = /\bAUTH-[A-Z0-9]{6}\b/i.test(rawIncomingText);
  const hasMediaActivationCode =
       /\bcode\b\s*(?:is)?\s*:?\s*[A-Z0-9]{9}\b/i.test(rawIncomingText)
    || /\bActivation Code[:\s]+[A-Z0-9]{9}\b/i.test(rawIncomingText)
    || /\b[A-Z0-9]{9}\b/.test(rawIncomingText);

  // Route explicit admin commands before code detection. Some generated order IDs
  // can contain 9 alphanumeric characters and must not be mistaken for media codes.
  const looksLikeAdminCommand = /^(?:(?:YES|NO|OUI|OK|VALIDER|NON|REFUSER)\s*\d{10}|CMD|YES|OUI|NO|AIDE|ADMIN|HELP|LISTE|USERS|COMMANDES|COMMANDE|OK|VALIDER|NON|REFUSER|OFF|REVOQUER|RÉVOQUER|RESILIER|RÉSILIER|ANNULER|INFO|STATUT|ON|ACTIVER)\b/i.test(rawIncomingText.trim());
  if (looksLikeAdminCommand || (!hasWebsiteAuthCode && !hasMediaActivationCode)) {
    try {
      const adminHandled = await handleWhatsAppAdminCommand(senderPhone, rawIncomingText);
      if (adminHandled) return;
    } catch (err) {
      console.error(`WhatsApp admin command error for ${senderPhone}:`, err?.stack || err?.message || err);
      try { if (isWhatsAppAdmin(senderPhone)) await sendWhatsAppBotMessage(senderPhone, '❌ Erreur admin. Vérifie les logs du serveur.'); } catch (_) {}
      return;
    }
  }

  // En maintenance, les clients reçoivent le message prévu. Les admins gardent l'accès
  // aux commandes et peuvent désactiver la maintenance depuis WhatsApp ou le terminal.
  if (maintenanceState.enabled && !isWhatsAppAdmin(senderPhone)) {
    const maintenanceMessage = maintenanceState.message || '🛠️ MIABE STATUS HD est en maintenance. Réessaie un peu plus tard.';
    await sendWhatsAppBotMessage(senderPhone, maintenanceMessage);
    return;
  }

  // For videos longer than one minute, let the user choose between maximum-quality
  // 1080p parts or one lower-bitrate 720p file. The media buffer is retained in
  // memory in the flow while the user makes this choice.
  let captionFlow = whatsappCaptionFlows.get(senderPhone);
  const normalizedPublicCommand = rawIncomingText.trim().toLowerCase();

  // Global navigation commands must work even while a caption or long-video choice is pending.
  // MENU/ACHETER intentionally cancel the pending media job to release its buffer; help/account
  // commands keep it pending so the user can return to the question afterwards.
  if (!messageMeta?.mediaBuffer && !hasWebsiteAuthCode && !hasMediaActivationCode) {
    if (['annuler', 'cancel'].includes(normalizedPublicCommand) && captionFlow) {
      clearWhatsAppMediaFlow(senderPhone);
      await sendWhatsAppBotMessage(senderPhone, '✅ Annulé. Renvoie un média ou envoie *MENU*.');
      return;
    }
    if (WHATSAPP_GLOBAL_RESTART_COMMANDS.has(normalizedPublicCommand) && captionFlow) {
      clearWhatsAppMediaFlow(senderPhone);
      await sendWhatsAppBotMessage(senderPhone, 'ℹ️ Étape annulée. Tu peux renvoyer ton média après.');
      captionFlow = null;
    }
    if (['tuto', 'tutoriel', 'guide'].includes(normalizedPublicCommand)) {
      await sendWhatsAppBotMessage(senderPhone, botTutorialText());
      return;
    }
    if (['aide', 'commandes', 'help', 'start', 'commencer'].includes(normalizedPublicCommand)) {
      await sendWhatsAppBotMessage(senderPhone, botHelpText(senderPhone));
      return;
    }
    if (WHATSAPP_GLOBAL_HELP_COMMANDS.has(normalizedPublicCommand)) {
      const botHandled = await handleWhatsAppSalesBot(senderPhone, rawIncomingText, senderUserId, messageMeta);
      if (botHandled) return;
    }
  }

  // If an old pending flow has expired, do not process the user's reply against stale state.
  if (captionFlow && Number(captionFlow.expiresAt || 0) > 0 && captionFlow.expiresAt <= Date.now()) {
    clearWhatsAppMediaFlow(senderPhone);
    await sendWhatsAppBotMessage(senderPhone, '⌛ Étape expirée. Renvoie ta photo/vidéo pour recommencer.');
    return;
  }

  if (captionFlow?.state === 'WAITING_LONG_VIDEO_CHOICE' && !messageMeta?.mediaBuffer && !hasWebsiteAuthCode && !hasMediaActivationCode) {
    const answer = String(text || '').trim().toLowerCase();
    if (['1', 'decouper', 'découper', 'parties', '1080p', 'hd'].includes(answer)) {
      whatsappCaptionFlows.delete(senderPhone);
      await processIncomingWhatsAppMedia(from, identity, { ...captionFlow.messageMeta, longVideoMode: 'split1080' });
      return;
    }
    if (['2', 'unique', 'une seule', 'seule', '720p', 'compresser'].includes(answer)) {
      whatsappCaptionFlows.delete(senderPhone);
      await processIncomingWhatsAppMedia(from, identity, { ...captionFlow.messageMeta, longVideoMode: 'single720' });
      return;
    }
    await sendWhatsAppBotMessage(senderPhone,
      '🤔 Choisis une option en répondant *1* ou *2* :\n\n' +
      '*1* — Découper en plusieurs parties en conservant la meilleure qualité possible en 1080p.\n' +
      '*2* — Recevoir un seul fichier en 720p, avec une compression plus forte.\n\n' +
      '⚠️ Une vidéo unique de plus de 60 secondes peut ne pas être publiable en un seul Statut WhatsApp.'
    );
    return;
  }

  // Once the bot explicitly asks for caption text, treat the next ordinary text as
  // the caption itself (even if it is 'oui', 'non', or '1'). Global commands and
  // ANNULER have already been handled above.
  if (captionFlow?.state === 'WAITING_CAPTION_TEXT' && !messageMeta?.mediaBuffer && !hasWebsiteAuthCode && !hasMediaActivationCode) {
    const customCaption = String(text || '').trim().slice(0, 1000);
    if (!customCaption) {
      await sendWhatsAppBotMessage(senderPhone, 'La légende est vide. Écris une légende ou envoie *ANNULER* pour abandonner.');
      return;
    }
    clearWhatsAppMediaFlow(senderPhone);
    await processIncomingWhatsAppMedia(from, identity, { ...captionFlow.messageMeta, customCaption });
    return;
  }

  // Handle the photo/video caption question before the subscription conversation.
  if (captionFlow && !messageMeta?.mediaBuffer && !hasWebsiteAuthCode && !hasMediaActivationCode) {
    const answer = String(text || '').trim().toLowerCase();
    if (['oui', 'o', 'yes', 'y', '1'].includes(answer)) {
      captionFlow.state = 'WAITING_CAPTION_TEXT';
      setWhatsAppMediaFlow(senderPhone, captionFlow);
      await sendWhatsAppBotMessage(senderPhone, '✍️ Envoie la légende en un message. *ANNULER* pour arrêter.');
      return;
    }
    if (['non', 'n', 'no', '2'].includes(answer)) {
      whatsappCaptionFlows.delete(senderPhone);
      await processIncomingWhatsAppMedia(from, identity, { ...captionFlow.messageMeta, customCaption: '' });
      return;
    }
    await sendWhatsAppBotMessage(senderPhone,
      '🤔 Je n’ai pas compris ta réponse.\n\n' +
      '➡️ Réponds *OUI* pour écrire une légende, ou *NON* pour continuer sans légende.\n' +
      'Toute autre réponse doit être OUI ou NON. Envoie *ANNULER* pour abandonner ou *MENU* pour voir les offres.'
    );
    return;
  }

  // Les médias ne doivent jamais être interprétés comme une réponse textuelle
  // du parcours d'achat (par exemple une référence de paiement manquante).
  // On traite donc le média normalement, même si une commande est en attente,
  // sans effacer ni modifier la session PAYMENT_PENDING.
  if (messageMeta?.mediaBuffer && !hasWebsiteAuthCode && !hasMediaActivationCode) {
    let user = readUsers()[senderPhone];
    if (!user && !phoneHasAccountHistory(senderPhone)) {
      user = ensureBotUser(senderPhone, senderUserId, { trialOfferEligible: true });
      await sendWhatsAppBotMessage(senderPhone, botTrialPromptText());
      return;
    }
    const access = accountAccess(user);
    if (!access.access) {
      await sendWhatsAppBotMessage(senderPhone, '🔒 Active ton essai ou abonnement via *MENU*, puis renvoie ton média.');
      return;
    }
    setWhatsAppMediaFlow(senderPhone, { state: 'ASK_CAPTION_CONFIRMATION', messageMeta: { ...messageMeta, customCaption: '' } });
    await sendWhatsAppBotMessage(senderPhone, '✅ Média reçu ! Ajouter une légende ? Réponds *OUI* ou *NON*.');
    return;
  }

  // SALES BOT handles text messages only, never media payloads.
  if (!messageMeta?.mediaBuffer && !hasWebsiteAuthCode && !hasMediaActivationCode) {
    try {
      const botHandled = await handleWhatsAppSalesBot(senderPhone, text, senderUserId, messageMeta);
      if (botHandled) return;
    } catch (err) {
      console.error(`WhatsApp sales bot error for ${senderPhone}:`, err.message);
    }
  }

  // WEBSITE AUTH FLOW: only the AUTH-XXXXXX token matters. Everything else
  // in the WhatsApp message is ignored, including the explanatory text.
  const authCodeMatch = text?.match(/\bAUTH-[A-Z0-9]{6}\b/i);
  if (authCodeMatch) {
    const authCode = authCodeMatch[0].toUpperCase();
    const challenges = readAuthChallenges();
    const entry = Object.entries(challenges).find(([, c]) =>
      c && c.status === 'pending' && c.code === authCode && Number(c.expiresAt || 0) > Date.now()
    );

    if (!entry) {
      console.log(`Unknown or expired website AUTH code: ${authCode}`);
      try {
        await sendWhatsAppMessage(from,
          '❌ Ce code d’authentification est invalide ou a déjà été utilisé.\n\nRetourne sur MIABE STATUS HD et demande un nouveau code.'
        );
      } catch (err) {
        console.error('Failed invalid AUTH message:', err.message);
      }
      return;
    }

    const [challengeId, challenge] = entry;
    const phone = senderPhone;

    // A personal-link login must be verified by the WhatsApp number that owns
    // the link. A shared URL opened by another person cannot authenticate their browser.
    if (challenge.expectedPhone && normalizePhone(challenge.expectedPhone) !== phone) {
      console.log(`Rejected AUTH for personal-link attempt: expected ${challenge.expectedPhone}, got ${phone}`);
      try {
        await sendWhatsAppMessage(from,
          '❌ Ce code ne correspond pas au numéro WhatsApp associé à ce lien.\n\nUtilise le même numéro WhatsApp que celui associé à ton compte MIABE STATUS HD.'
        );
      } catch (err) {
        console.error('Failed AUTH phone-mismatch message:', err.message);
      }
      return;
    }

    // IMPORTANT: the WhatsApp number is the account identity. Before activating
    // anything, inspect the existing record so a returning user can NEVER receive
    // a second 7-day trial.
    const usersBeforeAuth = readUsers();
    const existingUser = usersBeforeAuth[phone] || null;
    const hadExistingTrial = !!(existingUser && existingUser.trialUntil);
    const hadExistingSubscription = !!(existingUser && existingUser.subscriptionUntil);
    const user = activateTrialForAuth(challenge.visitorId, phone, senderUserId);
    if (!user) return;

    // The authenticated state is now delivered only through an HttpOnly cookie.
    // The browser never receives a reusable session token in JSON/localStorage.
    challenge.sessionToken = null;
    challenge.status = 'verified';
    challenge.phone = user.phone;
    challenge.verifiedAt = Date.now();
    challenges[challengeId] = challenge;
    writeAuthChallenges(challenges);

    const nowAfterAuth = Date.now();
    const remainingTrialDays = user.trialUntil > nowAfterAuth
      ? Math.ceil((user.trialUntil - nowAfterAuth) / 86400000)
      : 0;
    const remainingSubscriptionDays = user.subscriptionUntil > nowAfterAuth
      ? Math.ceil((user.subscriptionUntil - nowAfterAuth) / 86400000)
      : 0;

    console.log(`✓ Website AUTH verified for ${user.phone} — ${existingUser ? 'RETURNING ACCOUNT' : 'NEW ACCOUNT'} — trialUntil=${user.trialUntil}`);

    // Confirmation sent directly to the WhatsApp number that sent AUTH-XXXXXX.
    // Returning users receive their existing remaining time instead of a new trial.
    try {
      const personalAccountLink = createPersonalAccountLink(user.phone, {
        protocol: 'http',
        get: (name) => process.env.PUBLIC_SITE_URL ? '' : (typeof req !== 'undefined' && req?.get ? req.get(name) : ''),
        headers: {},
      });

      let accessMessage;
      if (!existingUser) {
        accessMessage = `🎁 Ton ESSAI GRATUIT de ${TRIAL_DAYS} jours est maintenant actif.`;
      } else if (hadExistingTrial && remainingTrialDays > 0) {
        accessMessage = `🎁 Ton compte a déjà été activé. Il te reste ${remainingTrialDays} jour${remainingTrialDays > 1 ? 's' : ''} de ESSAI GRATUIT.`;
      } else if (hadExistingSubscription && remainingSubscriptionDays > 0) {
        accessMessage = `⭐ Ton abonnement est déjà actif. Il te reste ${remainingSubscriptionDays} jour${remainingSubscriptionDays > 1 ? 's' : ''}.`;
      } else {
        accessMessage = '⏳ Ton ESSAI GRATUIT est déjà terminé. Aucun nouvel ESSAI GRATUIT ne sera créé pour ce numéro.';
      }

      const confirmation =
        '✅ AUTHENTIFICATION RÉUSSIE\n\n' +
        (existingUser
          ? 'Ton compte MIABE STATUS HD a été reconnu.\n'
          : 'Ton compte MIABE STATUS HD a été créé avec succès.\n') +
        accessMessage + '\n\n' +
        '🔐 Voici ton lien personnel pour accéder directement à ton espace compte :\n' +
        personalAccountLink + '\n\n' +
        'Ce lien est permanent et unique à ton compte. Ne le partage pas avec une autre personne.';

      if (!sock || !baileysConnected) throw new Error('Baileys not connected');
      const confirmationJid = toJid(from);
      await withTimeout(
        sock.sendMessage(confirmationJid, { text: confirmation }),
        WA_MESSAGE_TIMEOUT_MS,
        'WhatsApp auth confirmation'
      );
      console.log(`✓ Auth confirmation sent to ${user.phone}`);
    } catch (err) {
      // The website authentication is already valid even if the confirmation
      // message fails. Log it so the transport issue can be diagnosed.
      console.error(`Auth confirmation failed for ${user.phone}:`, err.message);
    }

    return;
  }

  // Extract the 9-char activation code. The auth code above is handled first,
  // so it can never be mistaken for a video delivery code.
  //  1) "code (is/:) XXXXXXXXX" — the natural-sentence prefill (case-insensitive).
  //  2) legacy "Activation Code: XXXXXXXXX" prefill (older links).
  //  3) bare UPPERCASE 9-char token — CASE-SENSITIVE on purpose: codes are always
  //     uppercase A-Z0-9, so this won't grab an ordinary lowercase word that
  //     happens to be 9 letters long (e.g. "reference") when the code is embedded
  //     in a sentence.
  const codeMatch =
       text?.match(/\bcode\b\s*(?:is)?\s*:?\s*([A-Z0-9]{9})\b/i)
    || text?.match(/Activation Code[:\s]+([A-Z0-9]{9})/i)
    || text?.match(/\b([A-Z0-9]{9})\b/);

  if (!codeMatch) {
    // GUARD 3 — one welcome per sender per cooldown window. Someone typing
    // "hi", "hello", "?" in quick succession used to get a reply to every one,
    // which reads as spam and is exactly the behaviour that gets a number
    // reported. Silence is the right response to a repeat non-code message.
    if (!welcomeThrottle.shouldSend(from)) {
      console.log(`Welcome already sent to ${jidToNumber(from)} recently — staying quiet`);
      return;
    }
    welcomeThrottle.markSent(from);
    try {
      await sendWhatsAppMessage(from, pick(WELCOME_MESSAGES));
    } catch (err) {
      console.error('Failed welcome message:', err.message);
      welcomeThrottle.clear(from); // send failed — allow a retry next time
    }
    return;
  }

  const code = codeMatch[1].toUpperCase();

  if (recentlySentCodes.has(code)) {
    console.log(`Duplicate for sent code: ${code} — ignored!`);
    return;
  }

  const session = sessions.get(code);

  if (!session) {
    try {
      await sendWhatsAppMessage(from,
        '✗ Invalid or expired code!' +
        'Please compress your video again at our website.'
      );
    } catch (err) {
      console.error('Failed to send expired message:', err.message);
    }
    return;
  }

  // On the first successful use, this is the point where the website visitor
  // becomes a real account: the WhatsApp sender number is now known. Store the
  // association and start the 7-day trial from this first-use completion.
  if (session.firstUse && session.visitorId) {
    const linkedUser = markFirstUseCompleted(session.visitorId, senderPhone, senderUserId);
    session.authPhone = linkedUser?.phone || senderPhone;
    session.firstUse = false;
    sessions.set(code, session);
    console.log(`✓ First use linked to WhatsApp number ${session.authPhone}`);
  }

  if (session.status === 'sent') {
    console.log(`Duplicate webhook for code: ${code} — ignoring!`);
    return;
  }
  if (session.status === 'processing') {
    // Normally a duplicate webhook (WhatsApp re-delivers the same message a few
    // times); ignore it while a send is genuinely in progress. But if the
    // attempt has been "in progress" longer than any real send could take, treat
    // it as wedged and allow this webhook to re-attempt delivery (self-healing
    // so a stuck send can never permanently block the code).
    const since = session.processingSince || 0;
    if (Date.now() - since < PROCESSING_STALE_MS) {
      console.log(`Duplicate webhook for code: ${code} while processing - ignoring!`);
      return;
    }
    console.log(`Stale processing for code: ${code} (${Math.round((Date.now() - since) / 1000)}s) — re-attempting delivery`);
  }
  if (session.status === 'failed') {
    try {
      await sendWhatsAppMessage(from,
        'Failed to send your video.' +
        'Please compress your video again and try with a new code.'
      );
    } catch (err) {
      console.error('Failed retry message:', err.message);
    }
    return;
  }

  session.status = 'processing';
  session.processingSince = Date.now();
  setDeliveryStatus(code, 'processing');
  sessions.set(code, session);

  try {
    await sendWhatsAppMessage(from, buildVerifiedMessage(session.files.length));
  } catch (err) {
    console.error('Failed code verified message:', err.message);
  }

  const waStartTime = Date.now();
  try {
    for (let i = 0; i < session.files.length; i++) {
      const file = session.files[i];
      const isMultiple = session.files.length > 1;
      const videoSendStart = Date.now();

      // Build caption: user caption on FIRST part only, nothing on subsequent parts
      let videoCaption = '';
      if (i === 0 && typeof session.caption === 'string' && session.caption.trim()) {
        // First video/part — use the exact text entered on the website as the
        // native WhatsApp video caption (not as a separate message).
        videoCaption = session.caption.trim().slice(0, 1000);
        console.log(`📝 Sending WhatsApp caption: ${JSON.stringify(videoCaption)}`);
      }
      // All other parts (i > 0) — no caption at all (empty string)

      await sendWhatsAppVideo(from, file.url, videoCaption);

      console.log(`✓ Video ${i + 1}/${session.files.length} sent (${((Date.now() - videoSendStart) / 1000).toFixed(2)}s)`);
      // Spacing between parts is handled by humanPause() before each send.
    }
    console.log(`✓ All sends completed (${((Date.now() - waStartTime) / 1000).toFixed(2)}s)`);
    session.status = 'sent';
    setDeliveryStatus(code, 'sent');
  } catch (err) {
    // Delivery stalled/failed — but the video was ALREADY processed and is
    // sitting in R2. Do NOT discard it or brick the code: reset to a retryable
    // state and keep the R2 files so the user can simply resend the same code.
    // The session's existing expiry timer still bounds how long the files live.
    session.status = 'pending';
    session.processingSince = 0;
    setDeliveryStatus(code, 'pending');
    sessions.set(code, session);
    console.error('Video send failed:', err.message);
    try {
      await sendWhatsAppMessage(from,
        "Un problème temporaire est survenu lors de l'envoi de votre vidéo. Veuillez renvoyer votre code dans un instant pour réessayer. 🎬"
      );
    } catch (messageErr) {
      console.error('Failed send-failure message:', messageErr.message);
    }
    return; // keep files + existing expiry timer so the retry can deliver
  }

  // SUCCESS only — purge the delivered files and any uploaded music/sticker R2
  // assets (Req 14.2), then schedule session cleanup. (On failure we returned
  // above WITHOUT deleting, so a resend can still find the files.)
  for (const file of session.files) {
    try {
      await deleteFromR2(file.fileName);
      console.log(`R2 deleted after send: ${file.fileName}`);
    } catch (err) {
      console.error('R2 delete error:', err.message);
    }
  }
  if (Array.isArray(session.assetKeys)) {
    for (const assetKey of session.assetKeys) {
      try {
        await deleteFromR2(assetKey);
        console.log(`R2 asset deleted after send: ${assetKey}`);
      } catch (err) {
        console.error('R2 asset delete error:', err.message);
      }
    }
  }

  if (session.expiryTimer) {
    clearTimeout(session.expiryTimer);
    console.log(`Original timer cancelled for: ${code}`);
  }
  const newTimer = setTimeout(() => {
    sessions.delete(code);
    console.log(`Session cleaned after ${session.status}: ${code}`);
  }, 300000);
  session.files = [];
  session.assetKeys = [];
  session.createdAt = Date.now();
  session.expiryTimer = newTimer;
  sessions.set(code, session);

  recentlySentCodes.add(code);
  setTimeout(() => recentlySentCodes.delete(code), 600000);
}

// ========================
// PAYMENT / SUBSCRIPTION CONFIG
// ========================
app.get('/api/subscription/config', (req,res)=>res.json({
  trialDays: TRIAL_DAYS,
  monthlyAmountXof: MOMO_MONTHLY_AMOUNT_XOF,
  momoEnabled: MOMO_ENABLED,
  currency:'XOF',
  provider:'MoMo',
  authenticationRequiredAfterFirstUse:true,
  firstUseRequiresLogin:false
}));

// ========================
// EXPRESS ROUTES
// ========================
app.use((req, res, next) => {
  if (req.path === '/api/process') {
    req.setTimeout(900000);
    res.setTimeout(900000);
  }
  next();
});

app.get('/api/health', (req, res) => {
  // `ffmpegOnPath` matters for delivery quality, not just encoding: Baileys
  // shells out to a BARE `ffmpeg` to build the video thumbnail and derive
  // width/height/duration. Without it, outgoing videoMessages carry no
  // metadata and WhatsApp re-encodes them when forwarded to Status instead of
  // passing them through. Surfaced here so it can be verified, not assumed.
  res.json({
    status: '✓ Server Running!',
    baileys: baileysConnected ? 'connected' : 'disconnected',
    ffmpegOnPath: ffmpegOnPath(),
    fpsCap: FPS_CAP,
  });
});

app.get('/privacy', (req, res) => {
  res.sendFile(path.join(__dirname, 'public', 'privacy.html'));
});

// ========================
// DELIVERY STATUS (FRONTEND POLLING)
// ========================
// Keep the final delivery state independently for a short time so the
// frontend can still detect `sent` even if the main session is cleaned up.
const deliveryStatusCache = new Map();
const DELIVERY_STATUS_TTL_MS = 10 * 60 * 1000;

function setDeliveryStatus(code, status) {
  const key = String(code || '').trim().toUpperCase();
  if (!key) return;
  deliveryStatusCache.set(key, { status, expiresAt: Date.now() + DELIVERY_STATUS_TTL_MS });
  setTimeout(() => {
    const item = deliveryStatusCache.get(key);
    if (item && item.expiresAt <= Date.now()) deliveryStatusCache.delete(key);
  }, DELIVERY_STATUS_TTL_MS + 1000);
}
// The browser polls this endpoint after opening WhatsApp. It is intentionally
// read-only: it only exposes the status of the user's own short-lived activation
// code so the frontend can refresh once delivery has completed.
app.get('/api/delivery-status/:code', (req, res) => {
  const code = String(req.params.code || '').trim().toUpperCase();
  if (!/^[A-Z0-9]{9}$/.test(code)) {
    return res.status(400).json({ status: 'invalid' });
  }

  const cached = deliveryStatusCache.get(code);
  if (cached) {
    if (cached.expiresAt <= Date.now()) {
      deliveryStatusCache.delete(code);
    } else {
      return res.json({ status: cached.status });
    }
  }

  const session = sessions.get(code);
  if (!session) {
    return res.status(404).json({ status: 'not_found' });
  }

  return res.json({
    status: session.status || 'pending'
  });
});

// ========================
// META WEBHOOK (WhatsApp Cloud API / coexistence)
// ========================
// Required by Meta's "Configure Webhooks" production-setup step. Two behaviours:
//   GET  /webhook -> echo hub.challenge when hub.verify_token matches ours.
//   POST /webhook -> accept events and answer 200 fast, or Meta retries.
//
// This endpoint is RECEIVE-ONLY and has NO side effects: it does not send
// messages, touch sessions, or trigger delivery. Message delivery stays on
// Baileys, which is what preserves HD quality. It is intentionally public
// (Meta must reach it unauthenticated), so it is protected by the verify token
// on GET and, when META_APP_SECRET is set, an HMAC signature check on POST.
const WEBHOOK_VERIFY_TOKEN = process.env.WEBHOOK_VERIFY_TOKEN || '';
const META_APP_SECRET = process.env.META_APP_SECRET || '';

app.get('/webhook', (req, res) => {
  const result = verifyChallenge({
    mode: req.query['hub.mode'],
    token: req.query['hub.verify_token'],
    challenge: req.query['hub.challenge'],
  }, WEBHOOK_VERIFY_TOKEN);

  if (!result.ok) {
    console.warn(`Webhook verification refused: ${result.reason}`);
    return res.sendStatus(result.status);
  }
  console.log('✓ Webhook verified by Meta');
  res.status(200).send(result.challenge);
});

app.post('/webhook', (req, res) => {
  if (!isValidSignature(req.rawBody, req.get('x-hub-signature-256'), META_APP_SECRET)) {
    console.warn('Webhook POST rejected: bad X-Hub-Signature-256');
    return res.sendStatus(403);
  }
  // Acknowledge immediately — Meta retries if we are slow.
  res.sendStatus(200);
  try {
    console.log(`📩 Webhook event: ${summarizeEvent(req.body)}`);
  } catch (err) {
    console.error('Webhook logging error:', err.message);
  }
});

app.post('/api/upload-url', limiter, async (req, res) => {
  try {
    const { filename, contentType, fileSize } = req.body;
    const gate = validateUploadRequest({ filename, contentType, fileSize });
    if (!gate.ok) return res.status(gate.status).json({ error: gate.error });
    const ext = path.extname(filename).toLowerCase();
    const key = `uploads/${uuidv4()}${ext}`;
    res.json({ uploadUrl: `${req.protocol}://${req.get('host')}/api/upload/${encodeURIComponent(key)}`, key });
  } catch (error) {
    console.error('Upload URL error:', error);
    res.status(500).json({ error: error.message });
  }
});

// Background job store for /api/process. See src/server/jobStore.js for why.
const jobStore = new JobStore();
setInterval(() => jobStore.sweep(), 5 * 60 * 1000).unref?.();

/**
 * Poll a background job. The client hits this after /api/process hands back a
 * jobId, so a killed connection (Azure's ~240s cap, a backgrounded mobile tab,
 * flaky network) no longer loses the activation code.
 */
app.get('/api/job/:jobId', (req, res) => {
  const job = jobStore.get(req.params.jobId);
  if (!job) {
    return res.status(404).json({ error: 'Job not found or expired. Please compress again.' });
  }
  if (job.status === 'processing') return res.json({ status: 'processing' });
  if (job.status === 'done') return res.json({ status: 'done', ...job.result });
  return res.json({ status: 'error', ...job.error, httpStatus: job.httpStatus });
});

app.post('/api/process', limiter, async (req, res) => {
  // Server-side access gate:
  // - first use: allowed without login;
  // - subsequent use: valid account session required;
  // - expired trial/subscription: processing blocked.
  const accessGate = processingAccess(req, res);
  if (!accessGate.ok) return res.status(accessGate.status).json(accessGate.body);

  let releaseProcessingPrioritySlot = null;

  // Async mode: answer immediately with a jobId and finish the work in the
  // background. The client opts in with `async: true`, so an older cached
  // frontend still gets the original synchronous response and keeps working
  // during the window where Vercel and Azure are on different versions.
  const asyncMode = req.body && req.body.async === true;
  let jobId = null;
  if (asyncMode) {
  // WhatsApp activation flow: no website login is required. The user uploads and
  // processes the video first; the activation code returned below links the
  // already-processed files to the WhatsApp conversation opened by the user.
    jobId = jobStore.create();
    res.status(202).json({ jobId });
  }

  // Routes each of the handler's responses to either the live HTTP response
  // (sync mode) or the job record (async mode), so the logic below is identical
  // in both modes.
  const reply = {
    json: (body) => {
      if (asyncMode) jobStore.resolve(jobId, body);
      else res.json(body);
    },
    status: (code) => ({
      json: (body) => {
        if (asyncMode) jobStore.reject(jobId, code, body);
        else res.status(code).json(body);
      },
    }),
  };

  try {
    const { files } = req.body;

    // Input-limit gate: runs BEFORE any download/encode (Req 1.6, 13.5, 13.6).
    // Added-audio size per video comes from the recipe's Music_Track asset size
    // when present in the request body (forward-compatible with the recipes map).
    const recipes = req.body.recipes || null;
    const gate = enforceInputLimits(files, {
      getAudioBytes: recipes
        ? (file) => {
            const music = file && file.key && recipes[file.key]
              && recipes[file.key].audio && recipes[file.key].audio.music;
            return music ? Number(music.sizeBytes) : undefined;
          }
        : undefined,
    });
    if (!gate.ok) {
      return reply.status(400).json({ error: gate.error, limit: gate.limit });
    }

    // Process only the retained set (first 3 videos in upload order).
    const acceptedFiles = gate.retained;
    const totalSizeMB = acceptedFiles.reduce((sum, f) => sum + f.size, 0) / (1024 * 1024);
    console.log(`📥 Processing ${acceptedFiles.length} file(s) — Total: ${totalSizeMB.toFixed(1)}MB`);

    const activationCode = generateCode();
    const r2Files = [];
    const uploadedKeys = acceptedFiles.map(f => f.key);

    // Per-request artifact ledger. Every download, output, and chunk is
    // registered here so the cleanup wiring (task 10.6) can purge the request
    // from disk and R2 on success or any failure. We populate it now.
    const requestContext = new RequestContext(activationCode);
    // Track this request as in-progress so the Startup_Sweep retains its live
    // temp files; removed in `finally`.
    activeRequests.add(requestContext);

    // Output clips/chunks uploaded to R2 are DELIVERY artifacts: they must
    // survive the request `finally` so handleIncomingMessage can send them, then
    // delete them within 60s of delivery (Req 14.2). They are tracked here
    // (NOT in the cleanup ledger) on success; on ANY failure before delivery
    // hand-off they are added to the ledger so partial outputs are purged too
    // (Req 14.3).
    const outputR2Keys = new Set();
    // Uploaded Music_Track / Sticker R2 asset keys for the whole request. Stored
    // on the session so delivery-time cleanup re-attempts their removal (Req 14.2).
    const assetR2Keys = [];
    // Set true once outputs have been handed to the session for delivery.
    let deliveryHandedOff = false;
    // Set when a Render_Engine failure occurs so its source upload is retained
    // for the no-editor compression flow (Req 15.7).
    let renderFailureSourcePath = null;

    // Route each retained upload to its OWN recipe by upload key (Property 2 /
    // Req 1.3, 1.4). A file without a matching key is routed as skipped
    // (recipe === null → byte-identical legacy path, Req 1.2/1.5).
    const routed = routeRecipes(acceptedFiles, recipes);
    // Optional set of client-validated asset ids (music/sticker uploads that
    // passed the /api/music/validate boundary). Full asset wiring lands later.
    const validatedAssets = req.body.assets;

    try {
      // ---- Phase A: download, probe, route, validate, and PLAN each video. ----
      // No encode (Compression_Pass) is started in this phase, so a recipe that
      // fails validation rejects the whole request before any encode runs
      // (Req 2.7, 3.8).
      const prepared = await Promise.all(
        acceptedFiles.map(async (fileInfo, index) => {
          const { key, originalName, size } = fileInfo;
          const localInputPath = safeObjectPath(key);
          console.log(`📹 [${index + 1}/${acceptedFiles.length}] Processing: ${originalName} (${(size / 1024 / 1024).toFixed(1)}MB)`);
          if (!fs.existsSync(localInputPath)) throw new Error(`Uploaded file not found: ${key}`);
          requestContext.addLocalPath(localInputPath);

          const duration = await getVideoDuration(localInputPath, fileInfo.durationHint);
          const dimensions = await getVideoDimensions(localInputPath);

          // Look up this video's recipe (null => skipped / legacy path).
          const recipe = routed[index] ? routed[index].recipe : null;

          // Register every uploaded Music_Track / Sticker R2 asset referenced by
          // the recipe so the request `finally` purges them (Req 14.4), and carry
          // them onto the session for delivery-time re-attempt (Req 14.2).
          for (const assetKey of collectAssetR2Keys(recipe)) {
            requestContext.addR2Key(assetKey);
            assetR2Keys.push(assetKey);
          }

          if (recipe) {
            // Validate BEFORE any encode. On the first fault, reject with the
            // offending field + permitted bound and start NO Compression_Pass
            // (Req 2.7, 3.8). The downloaded source stays on local disk.
            const availableAssets = collectAvailableAssets(recipe, validatedAssets);
            const validation = validateRecipe(recipe, {
              sourceDuration: duration,
              availableAssets,
            });
            if (!validation.ok) {
              const err = new Error(
                `Recipe validation failed for "${originalName}": ${validation.error.reason}`
              );
              err.isRecipeValidationError = true;
              err.validationError = validation.error;
              err.fileName = originalName;
              throw err;
            }
          }

          // ---- Stage 1: resolve overlay/music asset files for the graph. ----
          // Built-in stickers (/stickers/...) and library audio (/library/...)
          // resolve to local public files; uploaded assets (carrying an R2 key)
          // are downloaded to temp and registered for request cleanup. The
          // resulting map is consumed by planRender via meta.assetPaths.
          let assetPaths;
          if (recipe) {
            const { localPaths, remotes } = planRecipeAssets(recipe, {
              publicDir: path.join(__dirname, 'public'),
              tmpDir: 'uploads',
              genId: uuidv4,
            });
            assetPaths = Object.assign({}, localPaths);
            for (const r of remotes) {
              requestContext.addLocalPath(r.tmpPath);
              const assetSource = safeObjectPath(r.key);
              if (!fs.existsSync(assetSource)) throw new Error(`Uploaded asset not found: ${r.key}`);
              await fs.promises.copyFile(assetSource, r.tmpPath);
              assetPaths[r.ref] = r.tmpPath;
            }

            // ---- Stage 3: convert animated .tgs stickers to alpha .webp. ----
            // ffmpeg can't render Lottie, so each .tgs is rasterized to an
            // animated webp (reusing the Stage 1 webp overlay path). Built-in
            // stickers are cached on disk and rendered once; uploaded ones go to
            // a request temp file. A render failure leaves the .tgs unmapped so
            // only that sticker is dropped — the rest of the edit still renders.
            if (tgsRaster.available()) {
              const stickerList = Array.isArray(recipe.stickers) ? recipe.stickers : [];
              const dropped = [];
              for (const s of stickerList) {
                const ref = s && s.assetRef;
                if (typeof ref !== 'string' || !/\.tgs$/i.test(ref) || !assetPaths[ref]) continue;
                try {
                  const srcTgs = assetPaths[ref];
                  const isStatic = ref.indexOf('/stickers/') === 0 || ref.indexOf('/library/') === 0;
                  if (isStatic) {
                    const cached = path.join('tgs-cache', path.basename(ref).replace(/\.tgs$/i, '') + '.apng');
                    if (!fs.existsSync(cached)) await tgsRaster.renderTgsToApng(srcTgs, cached);
                    assetPaths[ref] = cached;
                  } else {
                    const apngOut = path.join('uploads', `asset_${uuidv4()}.apng`);
                    await tgsRaster.renderTgsToApng(srcTgs, apngOut);
                    requestContext.addLocalPath(apngOut);
                    assetPaths[ref] = apngOut;
                  }
                } catch (tgsErr) {
                  console.warn(`tgs render failed for ${ref}: ${tgsErr.message}`);
                  delete assetPaths[ref];
                  dropped.push(s); // drop just this sticker; keep the rest of the edit
                }
              }
              if (dropped.length) recipe.stickers = stickerList.filter((s) => dropped.indexOf(s) === -1);
            }

            // Drop any overlay/music asset we could NOT resolve to a local file
            // (e.g. an upload that didn't finish, leaving a client-local ref) so
            // a missing input never fails the whole encode — the rest of the
            // edits still render. Mirrors the dev-render harness behaviour.
            if (Array.isArray(recipe.stickers)) {
              recipe.stickers = recipe.stickers.filter((s) => s && assetPaths[s.assetRef]);
            }
            if (recipe.audio && recipe.audio.music && !assetPaths[recipe.audio.music.assetRef]) {
              console.warn(`Dropping unresolved music asset "${recipe.audio.music.assetRef}" for "${originalName}"`);
              recipe.audio.music = null;
            } else if (recipe.audio && recipe.audio.music) {
              console.log(`🎵 Music resolved for "${originalName}": ${recipe.audio.music.assetRef} -> ${assetPaths[recipe.audio.music.assetRef]}`);
            }
          }

          // Rasterize each Text_Overlay to a transparent PNG (Stage 2) and map
          // it by overlay id for the render graph. Files are registered for
          // request cleanup. Skipped when the recipe has no text overlays.
          let textRasterPaths;
          if (recipe && Array.isArray(recipe.textOverlays) && recipe.textOverlays.length) {
            textRasterPaths = {};
            for (const t of recipe.textOverlays) {
              const textPng = path.join('uploads', `text_${uuidv4()}.png`);
              await rasterizeTextOverlay(t, textPng);
              requestContext.addLocalPath(textPng);
              textRasterPaths[t.id] = textPng;
            }
          }

          // Build the single-encode RenderPlan. recipe === null yields the
          // byte-identical legacy plan (Property 1); a recipe folds its edits
          // into one Compression_Pass (Req 2.6, 12.3).
          const plan = planRender(recipe, {
            width: dimensions.width,
            height: dimensions.height,
            duration,
            hasSourceAudio: dimensions.hasAudio !== false,
            key,
            path: localInputPath,
            assetPaths,
            textRasterPaths,
          });
          // Loop animated .webp sticker inputs for the full clip (Stage 1),
          // bounded to the planned output duration so the encode terminates.
          markLoopingImageInputs(plan, Number.isFinite(plan.plannedDuration) ? plan.plannedDuration : duration);

          return { fileInfo, localInputPath, duration, dimensions, recipe, plan };
        })
      );

      // Optional "Longer clips — 60s per part" mode (non-edited path only):
      // split at ~59s and encode 720×1280 so each part still fits under 16MB.
      // Default (off) keeps the byte-identical 1080×1920 / ~29s behavior.
      const longClips = req.body.longClips === true || req.body.longClips === 'true';
      const skipClipLen = longClips ? LONG_CLIP_SECONDS : 29;
      const skipEnc = longClips ? LONG_CLIP_ENC : {};
      if (longClips) console.log('🎚️ Longer-clips mode ON: 720p, ~59s parts');

      // Premium means a currently active paid subscription. An active free
      // trial or a paid plan queued for a future date stays in the normal queue.
      const isPremiumProcessing = accessGate.access?.status === 'SUBSCRIBED';
      releaseProcessingPrioritySlot = await acquireProcessingPrioritySlot(isPremiumProcessing);
      console.log(
        `⏱️ Encoding queue: ${isPremiumProcessing ? 'PREMIUM' : 'NORMAL'} ` +
        `(${activeProcessingJobs}/${PROCESSING_JOB_CONCURRENCY} active; ` +
        `${processingPriorityQueue.length} waiting)`
      );

      // ---- Phase B: encode each prepared video through the EncodeSemaphore. ----
      // Skip/legacy plans (filterComplex === '') run the unchanged
      // compressVideo/splitVideo path so output stays byte-for-byte identical to
      // the no-editor flow. Recipe plans execute the -filter_complex graph from
      // the RenderPlan / per-chunk ChunkRenderPlan. Every ffmpeg invocation is
      // gated by the shared semaphore, so concurrent encodes across all files and
      // chunks never exceed the CPU-derived Concurrency_Limit (Req 13.1/13.2).
      const allGroupResults = await Promise.all(
        prepared.map(async ({ fileInfo, localInputPath, duration, dimensions, recipe, plan }) => {
          let retainSource = false;
          try {
            const isSkip = !plan.filterComplex; // legacy/skip plan
            const plannedDuration = Number.isFinite(plan.plannedDuration)
              ? plan.plannedDuration
              : duration;

            // ----- Skip / legacy path (byte-identical) -----
            if (isSkip) {
              // Longer-clips mode: ~59s parts at 720p (a <=59s video becomes a
              // single 720p part). Default: ~29s parts at full 1080p HD.
              const clipLen = longClips ? LONG_CLIP_SECONDS : 29;
              const enc = longClips ? LONG_CLIP_ENC : {};
              if (duration <= clipLen) {
                const outputFileName = `compressed_${uuidv4()}.mp4`;
                const outputPath = path.join('compressed', outputFileName);
                requestContext.addLocalPath(outputPath);
                await compressVideo(localInputPath, outputPath, duration, dimensions.height, enc);
                const url = await uploadToR2(outputPath, outputFileName);
                // Output is a delivery artifact — tracked separately so the
                // request `finally` does NOT purge it before delivery (Req 14.2).
                outputR2Keys.add(outputFileName);
                await fs.promises.unlink(outputPath).catch(() => { });
                return [{ fileName: outputFileName, url }];
              }
              const chunkPaths = await splitVideo(localInputPath, 'compressed', duration, clipLen, dimensions.height, enc);
              const chunkResults = [];
              for (let i = 0; i < chunkPaths.length; i++) {
                const chunkPath = chunkPaths[i];
                const chunkFileName = path.basename(chunkPath);
                requestContext.addLocalPath(chunkPath);
                const url = await uploadToR2(chunkPath, chunkFileName);
                outputR2Keys.add(chunkFileName);
                await fs.promises.unlink(chunkPath).catch(() => { });
                chunkResults.push({ fileName: chunkFileName, url });
              }
              return chunkResults;
            }

            // ----- Recipe path: execute the filter graph in one encode -----
            // A Render_Engine failure here is surfaced with the specific video
            // identified and its source retained for the no-editor flow (Req
            // 15.6/15.7). Cleanup of partial render artifacts still runs.
            try {
              if (plannedDuration <= CLIP_DURATION_LIMIT) {
                const outputFileName = `compressed_${uuidv4()}.mp4`;
                const outputPath = path.join('compressed', outputFileName);
                requestContext.addLocalPath(outputPath);
                await encodeRecipePlan(plan, outputPath, FULL_VIDEO_TIMEOUT_MS, `Edited video "${fileInfo.originalName}"`);
                const url = await uploadToR2(outputPath, outputFileName);
                outputR2Keys.add(outputFileName);
                await fs.promises.unlink(outputPath).catch(() => { });
                return [{ fileName: outputFileName, url }];
              }

              // Trimmed/edited duration exceeds the clip limit → split into chunks
              // and render overlays in every chunk via planChunk (Req 4.6, 11.x).
              const count = chunkCount(plannedDuration, CLIP_DURATION_LIMIT);
              const indexedResults = await Promise.all(
                Array.from({ length: count }, (_, i) => i).map(async (i) => {
                  const chunkPlan = planChunk(plan, i, CLIP_DURATION_LIMIT);
                  markLoopingImageInputs(chunkPlan, CLIP_DURATION_LIMIT);
                  const chunkFileName = `chunk_${uuidv4()}.mp4`;
                  const chunkPath = path.join('compressed', chunkFileName);
                  requestContext.addLocalPath(chunkPath);
                  await encodeRecipePlan(chunkPlan, chunkPath, CHUNK_TIMEOUT_MS, `Edited chunk ${i + 1} of "${fileInfo.originalName}"`);
                  const url = await uploadToR2(chunkPath, chunkFileName);
                  outputR2Keys.add(chunkFileName);
                  await fs.promises.unlink(chunkPath).catch(() => { });
                  return { index: i, fileName: chunkFileName, url };
                })
              );
              // Preserve chunk order regardless of completion order.
              indexedResults.sort((a, b) => a.index - b.index);
              return indexedResults.map(({ fileName, url }) => ({ fileName, url }));
            } catch (renderErr) {
              // Retain this source upload so the user can still post via the
              // no-editor compression flow (Req 15.7).
              retainSource = true;
              renderFailureSourcePath = localInputPath;
              const err = new Error(
                `Failed to apply edits to "${fileInfo.originalName}": ${renderErr.message}`
              );
              err.isRenderError = true;
              err.fileName = fileInfo.originalName;
              err.cause = renderErr.message;
              throw err;
            }
          } finally {
            // Remove the local source unless it must be retained for the
            // no-editor fallback after a Render_Engine failure (Req 15.7).
            if (!retainSource) {
              await fs.promises.unlink(localInputPath).catch(() => { });
            }
          }
        })
      );

      if (releaseProcessingPrioritySlot) {
        releaseProcessingPrioritySlot();
        releaseProcessingPrioritySlot = null;
      }

      for (const group of allGroupResults) {
        for (const { fileName, url } of group) {
          r2Files.push({ fileName, url });
        }
      }
      console.log(`🎉 All ${r2Files.length} file(s) ready!`);

      const expiryTimer = setTimeout(async () => {
        const session = sessions.get(activationCode);
        if (session) {
          for (const file of session.files) {
            try { await deleteFromR2(file.fileName); } catch (err) { console.error('R2 cleanup:', err.message); }
          }
          sessions.delete(activationCode);
          console.log(`⏰ Session expired: ${activationCode}`);
        }
      }, 300000);

      // Get user caption (optional)
      const userCaption = typeof req.body.caption === 'string' ? req.body.caption.trim().slice(0, 1000) : '';
      console.log(`📝 Caption received: ${userCaption ? JSON.stringify(userCaption) : '(none)'}`);

      setDeliveryStatus(activationCode, 'pending');
      sessions.set(activationCode, {
        files: r2Files,
        assetKeys: assetR2Keys,  // music/sticker R2 assets for delivery-time cleanup (Req 14.2)
        visitorId: accessGate.visitorId || null,
        authPhone: accessGate.user?.phone || null,
        firstUse: accessGate.firstUse === true,
        createdAt: Date.now(),
        status: 'pending',
        expiryTimer: expiryTimer,
        caption: userCaption,  // 🆕 store user's caption
      });
      // Outputs are now owned by the session for delivery; the request `finally`
      // must NOT purge the R2 output clips (Req 14.2).
      deliveryHandedOff = true;

      const cleanNumber = (process.env.WHATSAPP_BUSINESS_NUMBER || '').replace(/\D/g, '');
      const waText = buildInboundText(activationCode);
      const waLink = `https://wa.me/${cleanNumber}?text=${encodeURIComponent(waText)}`;
      reply.json({
        success: true,
        activationCode,
        waLink,
        fileCount: r2Files.length,
        firstUse: accessGate.firstUse === true,
        authenticationRequiredNextUse: accessGate.firstUse === true,
      });

    } catch (processingError) {
      // A recipe that failed validation rejects the request with HTTP 400,
      // naming the offending field and its permitted bound. No Compression_Pass
      // was started (validation runs in Phase A, before any encode) — Req 3.8.
      if (processingError && processingError.isRecipeValidationError) {
        console.warn(`✗ Recipe validation failed: ${processingError.message}`);
        for (const key of uploadedKeys) {
          try { await deleteFromR2(key); } catch (cleanupErr) { console.error(`Failed cleanup ${key}:`, cleanupErr.message); }
        }
        const ve = processingError.validationError || {};
        return reply.status(400).json({
          error: processingError.message,
          field: ve.field,
          bound: ve.bound,
          fileName: processingError.fileName,
        });
      }
      // A Render_Engine failure identifies the specific video and the cause, and
      // leaves that video's source available for the no-editor compression flow
      // (Req 15.6/15.7). Partial render artifacts are purged by the `finally`
      // Cleanup_Process below.
      if (processingError && processingError.isRenderError) {
        console.error(`✗ Render failed: ${processingError.message}`);
        return reply.status(422).json({
          error: processingError.message,
          fileName: processingError.fileName,
          cause: processingError.cause,
        });
      }
      console.error('✗ Processing error, cleaning up R2 uploads...');
      for (const key of uploadedKeys) {
        try { await deleteFromR2(key); } catch (cleanupErr) { console.error(`Failed cleanup ${key}:`, cleanupErr.message); }
      }
      throw processingError;
    } finally {
      if (releaseProcessingPrioritySlot) {
        releaseProcessingPrioritySlot();
        releaseProcessingPrioritySlot = null;
      }

      // Cleanup_Process (Req 14.1/14.3/14.4): purge every registered local path
      // and non-output R2 asset (music/sticker), logging per-item failures and
      // continuing (Req 14.6), then verifying the request prefix is empty in R2.
      //   - On SUCCESS (deliveryHandedOff): the R2 output clips are owned by the
      //     session and are NOT purged here; delivery cleanup removes them later.
      //   - On ANY FAILURE before hand-off: partial output clips already uploaded
      //     to R2 are added to the ledger so nothing leaks (Req 14.3).
      //   - On a Render_Engine failure: the failed video's source is retained for
      //     the no-editor flow (Req 15.7).
      if (!deliveryHandedOff) {
        for (const key of outputR2Keys) {
          requestContext.addR2Key(key);
        }
      }
      if (renderFailureSourcePath) {
        requestContext.localPaths.delete(renderFailureSourcePath);
      }
      try {
        await cleanupRequest(requestContext, cleanupDeps);
      } catch (cleanupErr) {
        console.error(`Cleanup failed for ${activationCode}:`, cleanupErr.message);
      }
      activeRequests.delete(requestContext);
    }
  } catch (error) {
    console.error('✗ Process error:', error);
    reply.status(500).json({ error: error.message });
  }
});

// ========================
// ERROR HANDLER
// ========================
app.use((err, req, res, next) => {
  if (err?.message === 'Request aborted' || err?.code === 'ECONNABORTED' || err?.type === 'request.aborted') {
    console.warn('Client aborted - cleaning up');
    if (!res.headersSent) res.status(499).end();
    return;
  }
  console.error('Unhandled error:', err);
  if (!res.headersSent) res.status(500).json({ error: err.message });
});

// ========================
// START SERVER
// ========================
const server = app.listen(PORT, () => {
  console.log(`
================================
→ MIABE STATUS HD Server Running!
Build: MIABE-BAILEYS-405-FIX-v35
================================
Local: http://localhost:${PORT}
================================
  `);
  // One-time WhatsApp re-link: when RESET_BAILEYS=true, wipe the saved session
  // on boot so Baileys starts fresh and prints a new QR code for the
  // number in WHATSAPP_BUSINESS_NUMBER. Do this ONCE at process start (never on
  // reconnect, which would break an in-progress link). Set RESET_BAILEYS back to
  // false after linking, or every restart will unlink the bot.
  if (process.env.RESET_BAILEYS === 'true') {
    try {
      // Delete the CONTENTS of the auth dir, not the folder itself: on a mounted
      // volume, removing the mount point fails with EBUSY.
      const dir = BAILEYS_AUTH_DIR;
      let removed = 0;
      if (fs.existsSync(dir)) {
        for (const entry of fs.readdirSync(dir)) {
          fs.rmSync(path.join(dir, entry), { recursive: true, force: true });
          removed++;
        }
      }
      console.log(`🔑 RESET_BAILEYS=true → cleared ${removed} saved session file(s). A new WhatsApp QR code will appear below. Set RESET_BAILEYS=false after linking.`);
    } catch (e) {
      console.error('Failed to clear baileys_auth:', e.message);
    }
  }

  // Surface the Baileys media dependency explicitly. Without a bare `ffmpeg` on
  // PATH, Baileys silently ships videoMessages with no thumbnail/dimensions/
  // duration, and WhatsApp re-encodes them at the Status step instead of
  // forwarding them through.
  if (ffmpegOnPath()) {
    console.log('✓ ffmpeg is on PATH — Baileys can attach video thumbnail + metadata.');
  } else {
    console.warn('!!! ffmpeg is NOT on PATH. Baileys cannot build video thumbnails, so sent videos will lack metadata and WhatsApp will re-encode them on Status. Check the Dockerfile symlink.');
  }

  // Start Baileys after Express is up so QR shows in logs
  startBaileys().catch(err => console.error('Baileys startup failed:', err));

  // Startup_Sweep: reclaim disk by deleting orphan temp files in uploads/,
  // compressed/, and assets/ that are not tied to an active in-progress request
  // (Req 14.5). At boot nothing is in-flight, so leftovers from a prior run are
  // removed; live work is retained via the activeRequests ledger set.
  startupSweep(activeRequests, makeSweepDeps({ fs, baseDir: process.cwd() }))
    .then((sweep) => {
      console.log(`🧹 Startup sweep: removed ${sweep.deleted.length} orphan file(s), retained ${sweep.retained.length}.`);
    })
    .catch((err) => console.error('Startup sweep failed:', err.message));

  // R2 orphan sweep: reclaim never-redeemed outputs/inputs/music left in R2 by a
  // prior run that restarted before its in-memory expiry timers fired. Runs once
  // at boot and every 15 minutes thereafter. Only ephemeral prefixes are listed
  // and only objects older than 30 min and not owned by a live session are
  // removed, so in-flight work and permanent assets are never affected.
  sweepOrphanR2Objects().catch((err) => console.error('R2 orphan sweep failed:', err.message));
  setInterval(() => {
    sweepOrphanR2Objects().catch((err) => console.error('R2 orphan sweep failed:', err.message));
  }, 15 * 60 * 1000);
});

server.requestTimeout = 0;
server.headersTimeout = 620000;
server.keepAliveTimeout = 610000;
