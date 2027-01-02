import {
  escapeHtml,
  renderManaCost,
  renderOracleHtml,
  cardColorClass,
  parseDeckListText,
  parseDemoScript,
} from "./mana.js";

/* ==========================================================================
   Application State
   ========================================================================== */
const worker = new Worker(new URL("./worker.js", import.meta.url), { type: "module" });

let nextRpcId = 1;
const pendingRpcs = new Map();

let builtinDecks = [];
let builtinCards = {};
let replaysList = [];
let fullCatalog = null;
let catalogIndex = null; // lowercase name -> card entry
let catalogPromise = null;

let gameState = null;
let selectedOpponentId = null;
let pinnedCard = null;
let consoleHistory = [];
let consoleHistIdx = -1;

// Interactive staging state for multi-step UI prompts
let stagedAttackers = new Map(); // id -> { destArg, exert }
let stagedBlockers = new Map();  // blockerId -> attackerId
let activeBlockerId = null;
let stagedSelection = [];        // array of { id, targetArg, label }
let stagedPiles = new Map();     // cardId -> "top" | "second"
let stagedTimeTravel = new Map(); // cardId -> "add" | "remove" | "skip"

// Playback / AI stepping timer
let autoTimer = null;
let isPlayingAuto = false;
let isBusy = false;

// Setup modal seats state
let setupSeats = [
  { name: "Chandra", deckId: "red", customText: "" },
  { name: "Nissa", deckId: "green", customText: "" },
];

/* ==========================================================================
   Quick Presets
   ========================================================================== */
const PRESETS = [
  {
    id: "red-vs-green",
    title: "Chandra vs. Nissa",
    tag: "Limited · Play vs. AI",
    desc: "Classic Hobbit Welcome Deck duel — Red burn & dragons against Green ramp & elves.",
    pips: ["R", "G"],
    config: {
      mode: "interactive",
      constructed: false,
      visible: true,
      norandom: false,
      seed: "20260807",
      seats: [
        { name: "Chandra", deckId: "red" },
        { name: "Nissa", deckId: "green" },
      ],
    },
  },
  {
    id: "momo-vs-control",
    title: "Azorius Momo vs. 4c Control",
    tag: "Standard · Post-SB",
    desc: "Pilot sideboarded Azorius Momo (Spell Pierce, Spider-Sense, Jace) against matchup-tuned 4c Control AI.",
    pips: ["W", "U", "B", "R"],
    config: {
      mode: "interactive",
      constructed: true,
      visible: true,
      norandom: false,
      seed: "20260807",
      seats: [
        { name: "Momo", deckId: "azorius-momo-vs-4c-control" },
        { name: "Control", deckId: "4c-control-vs-azorius-momo" },
      ],
    },
  },
  {
    id: "control-vs-momo",
    title: "4c Control vs. Azorius Momo",
    tag: "Standard · Post-SB",
    desc: "Pilot sideboarded 4c Control (Day of Judgment, Negate, Strategic Betrayal) against matchup-tuned Momo AI.",
    pips: ["W", "U", "B", "R"],
    config: {
      mode: "interactive",
      constructed: true,
      visible: true,
      norandom: false,
      seed: "42",
      seats: [
        { name: "Control", deckId: "4c-control-vs-azorius-momo" },
        { name: "Momo", deckId: "azorius-momo-vs-4c-control" },
      ],
    },
  },
  {
    id: "white-vs-blue",
    title: "Elspeth vs. Jace",
    tag: "Limited · Play vs. AI",
    desc: "Hobbit White Adventures & lifelink versus Blue flyers, scry, and countermagic.",
    pips: ["W", "U"],
    config: {
      mode: "interactive",
      constructed: false,
      visible: true,
      norandom: false,
      seed: "20260807",
      seats: [
        { name: "Elspeth", deckId: "white" },
        { name: "Jace", deckId: "blue" },
      ],
    },
  },
  {
    id: "three-player",
    title: "3-Player Multiplayer Table",
    tag: "3P Free-for-All",
    desc: "Elspeth (W) vs. Jace (U) vs. Liliana (B) with full CR 800 multiplayer turn order.",
    pips: ["W", "U", "B"],
    config: {
      mode: "interactive",
      constructed: false,
      visible: true,
      norandom: false,
      seed: "20260807",
      seats: [
        { name: "Elspeth", deckId: "white" },
        { name: "Jace", deckId: "blue" },
        { name: "Liliana", deckId: "black" },
      ],
    },
  },
  {
    id: "watch-auto",
    title: "Watch AI vs. AI",
    tag: "Auto Demo · Post-SB",
    desc: "Sit back and watch the Lean 4 engine play sideboarded Azorius Momo vs. 4c Control live in WASM.",
    pips: ["W", "U", "B", "R"],
    config: {
      mode: "auto",
      constructed: true,
      visible: false,
      norandom: false,
      seed: "20260807",
      seats: [
        { name: "Momo", deckId: "azorius-momo-vs-4c-control" },
        { name: "Control", deckId: "4c-control-vs-azorius-momo" },
      ],
    },
  },
];

/* ==========================================================================
   DOM References
   ========================================================================== */
const $ = (id) => document.getElementById(id);

const dom = {
  loadingOverlay: $("loading-overlay"),
  loadingProgress: $("loading-progress"),
  loadingStatus: $("loading-status"),
  rulesBadge: $("rules-badge"),
  turnPill: $("turn-pill"),
  stepDots: $("step-dots"),
  playbackControls: $("playback-controls"),
  btnPlayPause: $("btn-play-pause"),
  btnStepOne: $("btn-step-one"),
  speedSelect: $("speed-select"),
  btnNewGame: $("btn-new-game"),
  btnVisible: $("btn-visible"),
  btnUndo: $("btn-undo"),
  btnScript: $("btn-script"),
  btnOracle: $("btn-oracle"),
  btnToggleSidebar: $("btn-toggle-sidebar"),
  welcomeView: $("welcome-view"),
  welcomePresets: $("welcome-presets"),
  btnWelcomeCustom: $("btn-welcome-custom"),
  btnWelcomeReplays: $("btn-welcome-replays"),
  btnWelcomeOracle: $("btn-welcome-oracle"),
  gameBoard: $("game-board"),
  opponentTabs: $("opponent-tabs"),
  opponentBar: $("opponent-bar"),
  opponentHand: $("opponent-hand-zone"),
  opponentLands: $("opponent-lands"),
  opponentPermanents: $("opponent-permanents"),
  promptPanel: $("prompt-panel"),
  stackPanel: $("stack-panel"),
  stackCount: $("stack-count"),
  stackItems: $("stack-items"),
  playerPermanents: $("player-permanents"),
  playerLands: $("player-lands"),
  playerBar: $("player-bar"),
  playerHand: $("player-hand-zone"),
  sidebar: $("sidebar"),
  sidebarBackdrop: $("sidebar-backdrop"),
  btnCloseSidebar: $("btn-close-sidebar"),
  inspectorPanel: $("inspector-panel"),
  logList: $("log-list"),
  consoleOutput: $("console-output"),
  consoleForm: $("console-form"),
  consoleInput: $("console-input"),
  zonesContent: $("zones-content"),
  toast: $("toast"),
  actionPopover: $("action-popover"),
  // Setup Modal
  setupModal: $("setup-modal"),
  btnCloseSetup: $("btn-close-setup"),
  btnCancelSetup: $("btn-cancel-setup"),
  btnStartGame: $("btn-start-game"),
  optMode: $("opt-mode"),
  optFormat: $("opt-format"),
  optSeed: $("opt-seed"),
  btnRandomSeed: $("btn-random-seed"),
  optDecides: $("opt-decides"),
  optVisible: $("opt-visible"),
  optNorandom: $("opt-norandom"),
  btnAddSeat: $("btn-add-seat"),
  seatsList: $("seats-list"),
  setupError: $("setup-error"),
  replaysList: $("replays-list"),
  catalogSearch: $("catalog-search"),
  catalogCount: $("catalog-count"),
  catalogResults: $("catalog-results"),
  // Script Modal
  scriptModal: $("script-modal"),
  btnCloseScript: $("btn-close-script"),
  scriptTextarea: $("script-textarea"),
  scriptStatus: $("script-status"),
  btnCopyScript: $("btn-copy-script"),
  btnDownloadScript: $("btn-download-script"),
  btnLoadScript: $("btn-load-script"),
  // Oracle Modal
  oracleModal: $("oracle-modal"),
  btnCloseOracle: $("btn-close-oracle"),
  oracleInput: $("oracle-input"),
  btnParseOracle: $("btn-parse-oracle"),
  oracleTiming: $("oracle-timing"),
  oracleResult: $("oracle-result"),
};

/* ==========================================================================
   Web Worker RPC Bridge
   ========================================================================== */
worker.onmessage = (event) => {
  const msg = event.data;
  if (!msg) return;
  if (msg.type === "progress") {
    dom.loadingProgress.style.width = `${msg.percent}%`;
    dom.loadingStatus.textContent = msg.status;
    return;
  }
  if (msg.type === "stdout" || msg.type === "stderr") {
    if (msg.text) appendConsole(msg.text, msg.type === "stderr" ? "err" : "info");
    return;
  }
  const pending = pendingRpcs.get(msg.id);
  if (!pending) return;
  pendingRpcs.delete(msg.id);
  if (msg.ok) pending.resolve({ data: msg.data, elapsedMs: msg.elapsedMs });
  else pending.reject(new Error(msg.error || "Worker error"));
};

worker.onerror = (err) => {
  showToast(`WASM Worker error: ${err.message}`, true);
};

function rpc(action, payload = null) {
  return new Promise((resolve, reject) => {
    const id = nextRpcId++;
    pendingRpcs.set(id, { resolve, reject });
    worker.postMessage({ id, action, payload });
  });
}

async function engineRequest(payload) {
  isBusy = true;
  try {
    const { data, elapsedMs } = await rpc("request", payload);
    return { data, elapsedMs };
  } finally {
    isBusy = false;
  }
}

/* ==========================================================================
   Data Loading (Built-in Decks, Replays, Lazy Full Catalog)
   ========================================================================== */
async function loadStaticData() {
  const [decksRes, replaysRes] = await Promise.all([
    fetch("./data/builtin-decks.json"),
    fetch("./data/replays.json"),
  ]);
  if (!decksRes.ok) throw new Error("Failed to load built-in decks data");
  const decksJson = await decksRes.json();
  builtinDecks = decksJson.decks || [];
  builtinCards = decksJson.cards || {};
  if (replaysRes.ok) {
    const repJson = await replaysRes.json();
    replaysList = repJson.replays || [];
  }
}

async function fetchCatalogJson() {
  if (typeof DecompressionStream !== "undefined") {
    try {
      const gzRes = await fetch("./data/catalog.json.gz");
      if (gzRes.ok && gzRes.body) {
        const ds = new DecompressionStream("gzip");
        const decompressed = gzRes.body.pipeThrough(ds);
        const text = await new Response(decompressed).text();
        return JSON.parse(text);
      }
    } catch {
      // Fall back to uncompressed JSON below
    }
  }
  const res = await fetch("./data/catalog.json");
  if (!res.ok) throw new Error(`Failed to load catalog.json (HTTP ${res.status})`);
  return res.json();
}

async function ensureFullCatalog() {
  if (fullCatalog) return fullCatalog;
  if (!catalogPromise) {
    dom.catalogCount.textContent = "Loading full card catalog…";
    catalogPromise = fetchCatalogJson()
      .then((json) => {
        fullCatalog = json.cards || [];
        catalogIndex = new Map();
        for (const c of fullCatalog) {
          catalogIndex.set(c.name.toLowerCase(), c);
          if (c.combinedName) {
            catalogIndex.set(c.combinedName.toLowerCase(), c);
          }
        }
        dom.catalogCount.textContent = `${fullCatalog.length.toLocaleString()} cards`;
        return fullCatalog;
      })
      .catch((err) => {
        catalogPromise = null;
        dom.catalogCount.textContent = "Catalog unavailable";
        dom.catalogResults.innerHTML = `<div class="form-error" style="grid-column:1/-1">Could not load card catalog: ${escapeHtml(err.message)} <button type="button" class="btn btn-xs" id="btn-retry-catalog" style="margin-left:8px">Retry</button></div>`;
        const retryBtn = dom.catalogResults.querySelector("#btn-retry-catalog");
        if (retryBtn) {
          retryBtn.onclick = () =>
            ensureFullCatalog().then(renderCatalogResults).catch((e) => showToast(e.message, true));
        }
        throw err;
      });
  }
  return catalogPromise;
}

function findBuiltinDeck(deckId) {
  const lower = String(deckId || "").toLowerCase();
  const alias = { w: "white", u: "blue", b: "black", r: "red", g: "green" }[lower] || lower;
  return builtinDecks.find((d) => d.id.toLowerCase() === alias || d.id.toLowerCase() === lower);
}

async function resolveCardNamesToOracle(names) {
  const result = [];
  let missing = [];
  for (const nm of names) {
    if (builtinCards[nm]) {
      result.push(builtinCards[nm]);
    } else {
      missing.push(nm);
      result.push(null);
    }
  }
  if (missing.length > 0) {
    await ensureFullCatalog();
    for (let i = 0; i < names.length; i++) {
      if (result[i] !== null) continue;
      const entry = catalogIndex.get(names[i].toLowerCase());
      if (!entry) {
        return { error: `Unsupported card in deck list: "${names[i]}"` };
      }
      result[i] = entry.oracle;
    }
  }
  return { oracleCards: result };
}

async function resolveSeatForStart(seat) {
  if (seat.deckId === "custom") {
    const parsed = parseDeckListText(seat.customText);
    if (parsed.error) return { error: `${seat.name}: ${parsed.error}` };
    const mainRes = await resolveCardNamesToOracle(parsed.main);
    if (mainRes.error) return { error: `${seat.name}: ${mainRes.error}` };
    const sbRes = parsed.sideboard.length
      ? await resolveCardNamesToOracle(parsed.sideboard)
      : { oracleCards: [] };
    if (sbRes.error) return { error: `${seat.name}: ${sbRes.error}` };
    return {
      name: seat.name,
      deckId: "custom",
      oracleCards: mainRes.oracleCards,
      sideboardOracleCards: sbRes.oracleCards,
    };
  }
  const deck = findBuiltinDeck(seat.deckId);
  if (!deck) return { error: `Unknown deck "${seat.deckId}" for ${seat.name}` };
  const mainRes = await resolveCardNamesToOracle(deck.cards);
  if (mainRes.error) return { error: `${seat.name}: ${mainRes.error}` };
  const sbRes = deck.sideboard && deck.sideboard.length
    ? await resolveCardNamesToOracle(deck.sideboard)
    : { oracleCards: [] };
  if (sbRes.error) return { error: `${seat.name}: ${sbRes.error}` };
  return {
    name: seat.name,
    deckId: deck.id,
    oracleCards: mainRes.oracleCards,
    sideboardOracleCards: sbRes.oracleCards,
  };
}

/* ==========================================================================
   Toast & Console Helpers
   ========================================================================== */
let toastTimer = null;
function showToast(message, isError = false) {
  if (!message) return;
  dom.toast.textContent = message;
  dom.toast.classList.toggle("toast-error", isError);
  dom.toast.classList.remove("hidden");
  clearTimeout(toastTimer);
  toastTimer = setTimeout(() => dom.toast.classList.add("hidden"), isError ? 4600 : 2800);
}

function appendConsole(text, kind = "info") {
  const div = document.createElement("div");
  div.className = `console-line-${kind}`;
  div.textContent = text;
  dom.consoleOutput.appendChild(div);
  dom.consoleOutput.scrollTop = dom.consoleOutput.scrollHeight;
}

function hidePopover() {
  dom.actionPopover.classList.add("hidden");
  dom.actionPopover.innerHTML = "";
}

function clearStaging() {
  stagedAttackers.clear();
  stagedBlockers.clear();
  activeBlockerId = null;
  stagedSelection = [];
  stagedPiles.clear();
  stagedPileOrder = [];
  stagedTimeTravel.clear();
}

/* ==========================================================================
   Game Lifecycle & Auto / Agent Stepping
   ========================================================================== */
function stopAutoLoop() {
  clearTimeout(autoTimer);
  autoTimer = null;
  isPlayingAuto = false;
  updatePlaybackUi();
  if (gameState && gameState.phase === "playing") {
    renderPromptPanel();
  }
}

function updatePlaybackUi() {
  if (!gameState || gameState.phase !== "playing") {
    dom.playbackControls.classList.add("hidden");
    return;
  }
  const showControls =
    gameState.mode === "auto" ||
    gameState.pendingScriptCount > 0 ||
    gameState.awaitingAgent;
  dom.playbackControls.classList.toggle("hidden", !showControls);
  dom.btnPlayPause.textContent = isPlayingAuto ? "⏸ Pause" : "▶ Play";
  dom.btnPlayPause.disabled = !!gameState.over;
  dom.btnStepOne.disabled = !!gameState.over;
}

function getStepDelayMs() {
  const v = parseInt(dom.speedSelect.value, 10);
  return Number.isFinite(v) ? v : 300;
}

async function applyStateResponse(data, fromConsole = false) {
  hidePopover();
  clearStaging();
  if (!data.ok && data.error) {
    showToast(data.error, true);
    if (fromConsole) appendConsole(`! ${data.error}`, "err");
  } else if (data.message && fromConsole) {
    appendConsole(data.message, "info");
  }
  if (data.consoleOutput) {
    appendConsole(data.consoleOutput, "info");
  }
  if (data.textSnapshot) {
    appendConsole(data.textSnapshot, "info");
    switchSidebarTab("console");
  }
  gameState = data;
  renderAll();
  scheduleFollowUpSteps();
}

function scheduleFollowUpSteps() {
  clearTimeout(autoTimer);
  autoTimer = null;
  if (!gameState || gameState.phase !== "playing" || gameState.over) {
    if (isPlayingAuto) {
      isPlayingAuto = false;
      updatePlaybackUi();
    }
    return;
  }

  // If a human auto-step is pending (unique pass/pay/noattack/noblock), run it promptly
  if (gameState.hasAutoStep && gameState.pendingScriptCount === 0) {
    autoTimer = setTimeout(async () => {
      if (isBusy) return;
      const { data } = await engineRequest({ type: "auto_step" });
      await applyStateResponse(data, false);
    }, 60);
    return;
  }

  // In interactive mode, automatically pace AI opponent turns
  if (gameState.mode === "interactive" && gameState.awaitingAgent && gameState.pendingScriptCount === 0) {
    const delay = getStepDelayMs();
    autoTimer = setTimeout(async () => {
      if (isBusy) return;
      const batch = delay === 0 ? 12 : 1;
      const { data } = await engineRequest({ type: "agent_step", count: batch });
      await applyStateResponse(data, false);
    }, delay);
    return;
  }

  // In watch (--auto) mode or replay playback when playing
  if (isPlayingAuto) {
    const delay = getStepDelayMs();
    autoTimer = setTimeout(async () => {
      if (isBusy || !isPlayingAuto) return;
      if (gameState.pendingScriptCount > 0) {
        const batch = delay === 0 ? 25 : 1;
        const { data } = await engineRequest({ type: "replay_step", count: batch });
        await applyStateResponse(data, false);
      } else if (gameState.awaitingAgent) {
        const batch = delay === 0 ? 12 : 1;
        const { data } = await engineRequest({ type: "agent_step", count: batch });
        await applyStateResponse(data, false);
      } else {
        stopAutoLoop();
      }
    }, delay);
  }
}

async function sendCommand(line, fromConsole = false) {
  if (!line || !line.trim()) return;
  hidePopover();
  if (fromConsole) {
    appendConsole(`mtg> ${line}`, "cmd");
  }
  try {
    const { data } = await engineRequest({
      type: "command",
      line: line.trim(),
      autoAdvance: true,
    });
    await applyStateResponse(data, fromConsole);
  } catch (err) {
    showToast(err.message, true);
  }
}

function reportSetupOrToastError(message) {
  if (!message) return;
  showToast(message, true);
  if (dom.setupModal && !dom.setupModal.classList.contains("hidden") && dom.setupError) {
    dom.setupError.textContent = message;
    dom.setupError.classList.remove("hidden");
  }
}

async function startConfiguredGame(config, scriptCommands = [], autoStartPlayback = false) {
  stopAutoLoop();
  try {
    const resolvedPlayers = [];
    for (const s of config.seats) {
      const res = await resolveSeatForStart(s);
      if (res.error) {
        reportSetupOrToastError(res.error);
        return false;
      }
      resolvedPlayers.push(res);
    }

    const payload = {
      type: "start",
      mode: config.mode,
      constructed: !!config.constructed,
      visible: !!config.visible,
      norandom: !!config.norandom,
      seed: String(config.seed || "20260807"),
      players: resolvedPlayers,
      script: scriptCommands,
    };
    if (config.decides !== null && config.decides !== undefined && config.decides !== "") {
      payload.decides = Number(config.decides);
    }

    dom.consoleOutput.innerHTML = "";
    pinnedCard = null;
    selectedOpponentId = null;

    const { data, elapsedMs } = await engineRequest(payload);
    if (!data.ok) {
      reportSetupOrToastError(data.error || "Failed to start game");
      return false;
    }
    appendConsole(`Started ${config.mode} game in ${elapsedMs} ms (WASM).`, "info");
    if (config.mode === "auto" || autoStartPlayback) {
      isPlayingAuto = true;
    }
    await applyStateResponse(data, false);
    return true;
  } catch (err) {
    reportSetupOrToastError(err && err.message ? err.message : String(err));
    return false;
  }
}

async function loadAndStartScript(scriptText, runToEnd = false) {
  const { opts, commands } = parseDemoScript(scriptText);
  const seats = [];
  if (opts.names.length > 0 && opts.names.length === opts.decks.length) {
    for (let i = 0; i < opts.names.length; i++) {
      seats.push({ name: opts.names[i], deckId: opts.decks[i] });
    }
  } else {
    seats.push({ name: "Chandra", deckId: "red" }, { name: "Nissa", deckId: "green" });
  }
  let decides = null;
  if (opts.decidesName) {
    const idx = seats.findIndex((s) => s.name.toLowerCase() === opts.decidesName.toLowerCase());
    if (idx >= 0) decides = idx;
  }
  const ok = await startConfiguredGame(
    {
      mode: opts.mode,
      constructed: opts.constructed,
      visible: opts.visible,
      norandom: opts.norandom,
      seed: opts.seed,
      decides,
      seats,
    },
    commands,
    false
  );
  if (!ok) return false;
  closeAllModals();
  if (runToEnd) {
    const { data, elapsedMs } = await engineRequest({ type: "replay_all" });
    await applyStateResponse(data, true);
    if (data.ok && data.over) {
      showToast(`Script verified complete in ${elapsedMs} ms!`);
    }
  } else {
    showToast(`Loaded script (${commands.length} commands). Use Play or Step to replay.`);
  }
  return true;
}

/* ==========================================================================
   Rendering: Topbar, Tabletop, Cards, Prompts, Inspector, Sidebar
   ========================================================================== */
function renderAll() {
  if (!gameState || gameState.phase === "empty") {
    dom.welcomeView.classList.remove("hidden");
    dom.gameBoard.classList.add("hidden");
    dom.turnPill.textContent = "Setup";
    dom.btnUndo.disabled = true;
    updatePlaybackUi();
    return;
  }

  dom.welcomeView.classList.add("hidden");
  dom.gameBoard.classList.remove("hidden");
  dom.btnUndo.disabled = !gameState.canUndo;
  dom.btnVisible.textContent = gameState.playerView ? "👁 Player" : "👁 Full";
  dom.btnVisible.title = gameState.playerView
    ? "Player view active (opponent hand hidden) — click for Full View"
    : "Full view active (all hands visible) — click for Player View";
  dom.btnVisible.classList.toggle("btn-active", !!gameState.playerView);
  updatePlaybackUi();

  // Pregame phase (choose_decider or choose_first)
  if (gameState.phase !== "playing") {
    dom.turnPill.textContent = "Pregame · CR 103.1";
    for (const el of dom.stepDots.querySelectorAll(".step-pip")) {
      el.classList.remove("active");
    }
    dom.opponentTabs.classList.add("hidden");
    dom.opponentBar.innerHTML = "";
    dom.opponentHand.innerHTML = "";
    dom.opponentLands.innerHTML = "";
    dom.opponentPermanents.innerHTML = "";
    dom.playerPermanents.innerHTML = "";
    dom.playerLands.innerHTML = "";
    dom.playerBar.innerHTML = "";
    dom.playerHand.innerHTML = "";
    dom.stackPanel.classList.add("hidden");
    renderPromptPanel();
    return;
  }

  // Turn & Step Rail
  if (gameState.openingHandsPending) {
    dom.turnPill.textContent = "Opening Hands";
  } else {
    const activeName = gameState.players[gameState.activePlayer]?.name || "";
    dom.turnPill.textContent = `Turn ${gameState.turnNumber} · ${activeName}`;
  }
  for (const el of dom.stepDots.querySelectorAll(".step-pip")) {
    const isAct = !gameState.openingHandsPending && el.dataset.step === gameState.step;
    el.classList.toggle("active", isAct);
    if (isAct) el.scrollIntoView({ block: "nearest", inline: "nearest" });
  }

  // Determine bottom (self) seat and top (opponent) seat
  const players = gameState.players || [];
  let selfIdx = 0;
  if (gameState.mode === "multiplayer" && gameState.playerView && gameState.actor !== null) {
    selfIdx = gameState.actor;
  }
  const selfPlayer = players[selfIdx] || players[0];
  const opponents = players.filter((p) => p.id !== selfPlayer.id);
  if (selectedOpponentId === null || !opponents.some((o) => o.id === selectedOpponentId)) {
    selectedOpponentId = opponents[0] ? opponents[0].id : null;
  }
  const oppPlayer = opponents.find((o) => o.id === selectedOpponentId) || opponents[0];

  // Multiplayer Opponent Tabs
  if (opponents.length > 1) {
    dom.opponentTabs.classList.remove("hidden");
    dom.opponentTabs.innerHTML = opponents
      .map(
        (o) => `
      <button type="button" class="opp-tab ${o.id === oppPlayer.id ? "active" : ""} ${o.lost ? "lost" : ""}" data-opp-id="${o.id}">
        <span>${escapeHtml(o.name)}</span>
        <strong class="mono">${o.life}</strong>
        ${o.isActor ? `<span class="hud-badge">Acting</span>` : ""}
      </button>`
      )
      .join("");
  } else {
    dom.opponentTabs.classList.add("hidden");
    dom.opponentTabs.innerHTML = "";
  }

  // Render Opponent & Self HUDs, Hands, Battlefields
  if (oppPlayer) {
    renderPlayerHud(dom.opponentBar, oppPlayer, false);
    renderHand(dom.opponentHand, oppPlayer.hand || [], false);
    renderBattlefield(dom.opponentPermanents, dom.opponentLands, oppPlayer.battlefield || [], true);
  }
  if (selfPlayer) {
    renderPlayerHud(dom.playerBar, selfPlayer, true);
    renderHand(dom.playerHand, selfPlayer.hand || [], true);
    renderBattlefield(dom.playerPermanents, dom.playerLands, selfPlayer.battlefield || [], false);
  }

  renderStack();
  renderPromptPanel();
  renderLog();
  renderZonesTab();
  if (pinnedCard && pinnedCard.id !== null && pinnedCard.id !== undefined) {
    const refreshed = findCardInState(gameState, pinnedCard.id);
    if (refreshed && !refreshed.hidden) pinnedCard = refreshed;
  }
  renderInspector(pinnedCard);
}

function findCardInState(st, objId) {
  if (!st || st.phase !== "playing") return null;
  for (const pl of st.players || []) {
    for (const z of [pl.battlefield, pl.hand, pl.graveyard]) {
      for (const c of z || []) {
        if (c.id === objId) return c;
      }
    }
  }
  for (const z of [st.stack, st.exile, st.command]) {
    for (const c of z || []) {
      if (c.id === objId) return c;
    }
  }
  return null;
}

function renderPlayerHud(container, pl, isSelf) {
  const prompt = gameState.prompt || {};
  const isTargetable =
    (prompt.kind === "choose_targets" || prompt.kind === "proliferate") &&
    prompt.humanTurn &&
    (prompt.candidates || []).some((c) => c.id === null && c.label === pl.name);
  const isSelectedPlayer =
    prompt.kind === "proliferate" &&
    stagedSelection.some((s) => s.id === null && s.label === pl.name);

  container.className = [
    "player-hud",
    isSelf ? "self-hud" : "opponent-hud",
    pl.isActive ? "is-active" : "",
    pl.isActor ? "is-actor" : "",
    isTargetable ? "is-targetable" : "",
  ]
    .filter(Boolean)
    .join(" ");

  const badges = [];
  if (pl.lost) badges.push(`<span class="hud-badge lost">Lost</span>`);
  else {
    if (pl.isActive) badges.push(`<span class="hud-badge">Active</span>`);
    if (pl.hasPriority) badges.push(`<span class="hud-badge priority">Priority</span>`);
    else if (pl.isActor) badges.push(`<span class="hud-badge priority">To Act</span>`);
  }
  if (pl.isMonarch) badges.push(`<span class="hud-badge">Monarch</span>`);
  if (pl.hasInitiative) badges.push(`<span class="hud-badge">Initiative</span>`);
  if (pl.citysBlessing) badges.push(`<span class="hud-badge">City's Blessing</span>`);
  if (pl.poison > 0) badges.push(`<span class="hud-badge lost">Poison ${pl.poison}</span>`);
  if (pl.speed !== null && pl.speed !== undefined) badges.push(`<span class="hud-badge">Speed ${pl.speed}</span>`);

  const mp = pl.manaPool || {};
  const manaPips = [];
  for (const sym of ["W", "U", "B", "R", "G", "C"]) {
    const n = mp[sym] || 0;
    for (let k = 0; k < Math.min(n, 8); k++) {
      manaPips.push(`<span class="mana-pip mana-${sym}">${sym}</span>`);
    }
    if (n > 8) manaPips.push(`<span class="mono">+${n - 8}</span>`);
  }

  const ownedExile = (gameState.exile || []).filter((e) => e.owner === pl.id);
  const exileCount = ownedExile.length;
  const gyPlayableCount =
    prompt.humanTurn ? (pl.graveyard || []).filter((c) => (c.actions || []).length > 0).length : 0;
  const exilePlayableCount =
    prompt.humanTurn ? ownedExile.filter((c) => (c.actions || []).length > 0).length : 0;
  const targetSub = isTargetable
    ? prompt.kind === "proliferate"
      ? isSelectedPlayer
        ? " · Proliferating ✓"
        : " · Click to proliferate"
      : " · Click to target player"
    : "";

  container.innerHTML = `
    <div class="hud-identity">
      <div class="life-badge ${pl.life <= 5 ? "low" : ""}" title="Life total">${pl.life}</div>
      <div class="hud-name-block">
        <div class="hud-name-row">
          <span class="hud-name">${escapeHtml(pl.name)}</span>
          ${badges.join("")}
        </div>
        <span class="hud-sub">${escapeHtml(pl.deckId || "")}${targetSub}</span>
      </div>
    </div>
    <div class="hud-stats">
      ${manaPips.length ? `<div class="mana-pool-display" title="Mana Pool">${manaPips.join("")}</div>` : ""}
      <button type="button" class="zone-chip" data-open-zones="true" title="Library">Lib <strong>${pl.libraryCount}</strong></button>
      <button type="button" class="zone-chip" data-open-zones="true" title="Hand">Hand <strong>${pl.handCount}</strong></button>
      <button type="button" class="zone-chip ${gyPlayableCount > 0 ? "has-playable" : ""}" data-open-zones="true" title="${gyPlayableCount > 0 ? `${gyPlayableCount} playable card(s) in Graveyard` : "Inspect Graveyard"}">GY <strong>${pl.graveyardCount}</strong>${gyPlayableCount > 0 ? " ★" : ""}</button>
      ${exileCount > 0 ? `<button type="button" class="zone-chip ${exilePlayableCount > 0 ? "has-playable" : ""}" data-open-zones="true" title="${exilePlayableCount > 0 ? `${exilePlayableCount} playable card(s) in Exile` : "Inspect Exile"}">Exile <strong>${exileCount}</strong>${exilePlayableCount > 0 ? " ★" : ""}</button>` : ""}
    </div>
  `;

  if (isTargetable) {
    container.onclick = (e) => {
      if (e.target.closest("button")) return;
      const cand = (prompt.candidates || []).find((c) => c.id === null && c.label === pl.name);
      if (cand) handleTargetCandidateClick(cand);
    };
  } else {
    container.onclick = null;
  }
}

function getCardInteractiveState(card) {
  const prompt = gameState?.prompt || {};
  const result = { playable: false, selectable: false, selected: false, hint: "" };
  if (!prompt.humanTurn || card.hidden) return result;

  if (prompt.kind === "choose_targets" || prompt.kind === "proliferate") {
    const match = (prompt.candidates || []).find((c) => c.id === card.id);
    if (match) {
      result.selectable = true;
      result.selected = stagedSelection.some((s) => s.targetArg === match.targetArg);
      result.hint =
        prompt.kind === "proliferate"
          ? result.selected
            ? "Proliferating ✓"
            : "Click to proliferate"
          : result.selected
          ? "Targeted ✓"
          : "Click to target";
    }
    return result;
  }

  if (prompt.kind === "declare_attackers") {
    const match = (prompt.attackers || []).find((a) => a.id === card.id);
    if (match) {
      result.selectable = true;
      result.selected = stagedAttackers.has(card.id);
      const info = stagedAttackers.get(card.id);
      result.hint = result.selected
        ? info && info.exert
          ? "Attacking + Exert ⚔"
          : "Attacking ⚔"
        : match.mustAttack
        ? "Must attack"
        : "Click to attack";
    }
    return result;
  }

  if (prompt.kind === "declare_blockers") {
    const blk = (prompt.blockers || []).find((b) => b.id === card.id);
    if (blk) {
      result.selectable = true;
      result.selected = activeBlockerId === card.id || stagedBlockers.has(card.id);
      result.hint =
        activeBlockerId === card.id
          ? "Pick attacker →"
          : stagedBlockers.has(card.id)
          ? `Blocking #${stagedBlockers.get(card.id)}`
          : "Click to block";
      return result;
    }
    if (activeBlockerId !== null) {
      const activeBlk = (prompt.blockers || []).find((b) => b.id === activeBlockerId);
      if (activeBlk && (activeBlk.legalAttackers || []).includes(card.id)) {
        result.selectable = true;
        result.hint = "Click to block this";
      }
    }
    return result;
  }

  if (
    prompt.kind === "put_on_bottom" ||
    prompt.kind === "object_choice" ||
    prompt.kind === "library_search" ||
    prompt.kind === "choose_legend"
  ) {
    const match = (prompt.candidates || []).find((c) => c.id === card.id);
    if (match) {
      result.selectable = true;
      result.selected = stagedSelection.some((s) => s.id === card.id);
      result.hint = result.selected ? "Selected ✓" : "Click to select";
    }
    return result;
  }

  if (Array.isArray(card.actions) && card.actions.length > 0) {
    result.playable = true;
    result.hint = card.actions.length === 1 ? card.actions[0].label : `${card.actions.length} actions…`;
  }
  return result;
}

function buildCardElement(card, layout) {
  const el = document.createElement("div");
  if (card.hidden) {
    el.className = "mtg-card frame-hidden";
    el.innerHTML = `<div class="card-back-sigil" aria-hidden="true">◈</div>`;
    return el;
  }

  const state = getCardInteractiveState(card);
  const classes = [
    "mtg-card",
    cardColorClass(card),
    layout === "land" ? "card-land" : "",
    layout === "hand" ? "card-hand" : "",
    card.tapped ? "tapped" : "",
    card.attacking ? "attacking" : "",
    card.blocking && card.blocking.length ? "blocking" : "",
    state.playable ? "playable" : "",
    state.selectable ? "selectable" : "",
    state.selected ? "selected" : "",
  ].filter(Boolean);
  el.className = classes.join(" ");
  el.dataset.objId = String(card.id);

  const tags = [];
  if (card.attacking) {
    tags.push(`<span class="card-tag tag-combat">⚔ ${escapeHtml(card.attackTarget || "Attacking")}${card.blocked ? " (Blocked)" : ""}</span>`);
  }
  if (card.blocking && card.blocking.length) {
    tags.push(`<span class="card-tag tag-block">🛡 Blocking</span>`);
  }
  if (card.summoningSickness && card.isCreature && !card.attacking) {
    tags.push(`<span class="card-tag tag-sick">Sick</span>`);
  }
  if (card.damage > 0) {
    tags.push(`<span class="card-tag tag-damage">${card.damage} dmg</span>`);
  }
  for (const c of card.counters || []) {
    tags.push(`<span class="card-tag tag-counter">${escapeHtml(c.kind)} ×${c.count}</span>`);
  }
  if (layout !== "land") {
    for (const kw of (card.keywords || []).slice(0, 3)) {
      tags.push(`<span class="card-tag">${renderOracleHtml(kw)}</span>`);
    }
  }
  if (card.attachedTo !== null && card.attachedTo !== undefined) {
    tags.push(`<span class="card-tag">↳ #${card.attachedTo}</span>`);
  }
  if (card.linkedExile && card.linkedExile.length) {
    tags.push(`<span class="card-tag">Exiling ${card.linkedExile.length}</span>`);
  }
  if (card.revealedInHand) {
    tags.push(`<span class="card-tag">Revealed</span>`);
  }

  let statBadge = "";
  if (card.pt) {
    statBadge = `<span class="card-pt ${card.damage > 0 ? "damaged" : ""}">${escapeHtml(card.pt)}</span>`;
  } else if (card.loyalty !== null && card.loyalty !== undefined) {
    statBadge = `<span class="card-pt">⬡ ${card.loyalty}</span>`;
  } else if (card.defense !== null && card.defense !== undefined) {
    statBadge = `<span class="card-pt">⛨ ${card.defense}</span>`;
  }

  el.innerHTML = `
    <div class="card-top">
      <span class="card-name">${escapeHtml(card.name)}</span>
      ${card.manaCost ? `<span class="card-cost">${renderManaCost(card.manaCost)}</span>` : ""}
    </div>
    ${layout !== "land" ? `<div class="card-type">${escapeHtml(card.typeLine)}</div>` : ""}
    ${tags.length ? `<div class="card-tags">${tags.join("")}</div>` : ""}
    ${state.hint ? `<div class="card-action-hint">${renderOracleHtml(state.hint)}</div>` : ""}
    <div class="card-footer">
      <span class="card-id">${escapeHtml(card.ref)}</span>
      ${statBadge}
    </div>
  `;

  el.addEventListener("mouseenter", () => renderInspector(card));
  el.addEventListener("click", (ev) => {
    ev.stopPropagation();
    pinnedCard = card;
    renderInspector(card);
    handleCardClick(card, el, ev);
  });

  return el;
}

function renderBattlefield(permContainer, landContainer, battlefield, isOpponent) {
  permContainer.innerHTML = "";
  landContainer.innerHTML = "";
  const lands = battlefield.filter((o) => o.isLand && !o.isCreature);
  const perms = battlefield.filter((o) => !(o.isLand && !o.isCreature));

  if (perms.length === 0 && lands.length === 0) {
    permContainer.innerHTML = `<span class="bf-empty">${isOpponent ? "No permanents on opponent's battlefield" : "Your battlefield is empty"}</span>`;
    return;
  }

  for (const p of perms) {
    permContainer.appendChild(buildCardElement(p, "permanent"));
  }
  for (const l of lands) {
    landContainer.appendChild(buildCardElement(l, "land"));
  }
}

function renderHand(container, hand, isSelf) {
  container.innerHTML = "";
  if (!hand.length) {
    if (isSelf) {
      container.innerHTML = `<span class="bf-empty">Hand is empty</span>`;
    }
    return;
  }
  for (const card of hand) {
    container.appendChild(buildCardElement(card, "hand"));
  }
}

function renderStack() {
  const stack = gameState.stack || [];
  if (!stack.length) {
    dom.stackPanel.classList.add("hidden");
    return;
  }
  dom.stackPanel.classList.remove("hidden");
  dom.stackCount.textContent = String(stack.length);
  dom.stackItems.innerHTML = "";
  for (const item of stack) {
    const div = document.createElement("div");
    div.className = "stack-item";
    const targets = item.targets && item.targets.length ? `Targeting: ${item.targets.join(", ")}` : "";
    div.innerHTML = `
      <div class="stack-item-name">
        <span>${escapeHtml(item.name)}</span>
        <span class="card-cost">${renderManaCost(item.manaCost)}</span>
      </div>
      <div class="stack-item-meta">${escapeHtml(item.controllerName)}${item.sourceRef ? ` · from ${escapeHtml(item.sourceRef)}` : ""}</div>
      ${targets ? `<div class="stack-item-meta">${escapeHtml(targets)}</div>` : ""}
    `;
    div.addEventListener("mouseenter", () => renderInspector(item));
    div.addEventListener("click", () => {
      pinnedCard = item;
      renderInspector(item);
      const prompt = gameState.prompt || {};
      if (prompt.kind === "choose_targets" && prompt.humanTurn) {
        const cand = (prompt.candidates || []).find((c) => c.id === item.id);
        if (cand) handleTargetCandidateClick(cand);
      }
    });
    dom.stackItems.appendChild(div);
  }
}

/* ==========================================================================
   Interactive Prompt Panel (Handles Every MTG Decision Cleanly)
   ========================================================================== */
function renderPromptPanel() {
  const prompt = gameState.prompt || {};
  const panel = dom.promptPanel;
  panel.classList.toggle("needs-input", !!prompt.humanTurn && !gameState.over);

  const parts = [];
  const badgeHtml =
    gameState.pendingScriptCount > 0
      ? escapeHtml(`Replay: ${gameState.pendingScriptCount} left`)
      : gameState.mode === "auto" && !isPlayingAuto && !gameState.over
      ? escapeHtml(`Paused · ${gameState.autoStepCount} steps`)
      : gameState.awaitingAgent
      ? escapeHtml(`AI Thinking (${gameState.actorName || "Agent"})…`)
      : prompt.pendingCost
      ? `Cost: ${renderOracleHtml(prompt.pendingCost)}`
      : gameState.mode === "auto"
      ? escapeHtml(`Auto · ${gameState.autoStepCount} steps`)
      : "";

  parts.push(`
    <div class="prompt-top">
      <span class="prompt-title">${escapeHtml(prompt.title || gameState.header || "Ready")}</span>
      ${badgeHtml ? `<span class="prompt-badge">${badgeHtml}</span>` : ""}
    </div>
  `);

  if (prompt.text && prompt.kind !== "priority") {
    parts.push(`<pre class="prompt-detail">${renderOracleHtml(prompt.text)}</pre>`);
  }

  panel.innerHTML = parts.join("");

  // Script replay bar when script commands are queued
  if (gameState.pendingScriptCount > 0 && !gameState.over) {
    const row = document.createElement("div");
    row.className = "prompt-actions";
    row.innerHTML = `
      <button type="button" class="btn btn-sm btn-primary" id="btn-replay-step">Step Script (1)</button>
      <button type="button" class="btn btn-sm" id="btn-replay-10">Step 10</button>
      <button type="button" class="btn btn-sm" id="btn-replay-all">Run to End (--check)</button>
    `;
    panel.appendChild(row);
    row.querySelector("#btn-replay-step").onclick = async () => {
      const { data } = await engineRequest({ type: "replay_step", count: 1 });
      await applyStateResponse(data, false);
    };
    row.querySelector("#btn-replay-10").onclick = async () => {
      const { data } = await engineRequest({ type: "replay_step", count: 10 });
      await applyStateResponse(data, false);
    };
    row.querySelector("#btn-replay-all").onclick = async () => {
      const { data, elapsedMs } = await engineRequest({ type: "replay_all" });
      await applyStateResponse(data, true);
      if (data.ok && data.over) showToast(`Replay complete in ${elapsedMs} ms!`);
    };
    return;
  }

  // Interactive Declare Attackers builder
  if (prompt.kind === "declare_attackers" && prompt.humanTurn) {
    renderAttackersControls(panel, prompt);
    return;
  }

  // Interactive Declare Blockers builder
  if (prompt.kind === "declare_blockers" && prompt.humanTurn) {
    renderBlockersControls(panel, prompt);
    return;
  }

  // Interactive Scry / Surveil / Fateseal pile sorter
  if ((prompt.kind === "scry" || prompt.kind === "surveil" || prompt.kind === "fateseal") && prompt.humanTurn && (prompt.lookCards || []).length > 0) {
    renderPileSorter(panel, prompt);
    return;
  }

  // Interactive Time Travel 3-way builder (+1 / Skip / -1 time counter)
  if (prompt.kind === "time_travel" && prompt.humanTurn && (prompt.candidates || []).length > 0) {
    renderTimeTravelControls(panel, prompt);
    return;
  }

  // Interactive Targets / Proliferate / Multi-Select Candidates
  if (prompt.humanTurn && (prompt.candidates || []).length > 0) {
    renderCandidatePicker(panel, prompt);
  }

  // Text entry (card name / creature type / planeswalker type prompts)
  if (prompt.humanTurn && prompt.needsText) {
    renderTextPromptForm(panel, prompt);
  }

  // Numeric entry (choose_x / repeatable_cost / as-enters pay life)
  if (prompt.humanTurn && prompt.needsNumber) {
    const numRow = document.createElement("div");
    numRow.className = "prompt-actions";
    numRow.innerHTML = `
      <input type="number" min="0" value="1" class="input mono" style="width:84px" id="prompt-num-input">
      <button type="button" class="btn btn-sm btn-primary" id="prompt-num-submit">Submit ${escapeHtml(prompt.numberCommandPrefix || "value")}</button>
    `;
    panel.appendChild(numRow);
    numRow.querySelector("#prompt-num-submit").onclick = () => {
      const val = numRow.querySelector("#prompt-num-input").value.trim();
      sendCommand(`${prompt.numberCommandPrefix} ${val}`);
    };
  }

  // Playable Graveyard / Exile / Command Zone actions right on the tabletop (e.g. Flashback, Foretell, Plot, Warp)
  if (prompt.kind === "priority" && prompt.humanTurn) {
    const altItems = [];
    for (const pl of gameState.players || []) {
      for (const c of pl.graveyard || []) {
        for (const act of c.actions || []) {
          altItems.push({ zoneTag: "GY", card: c, act });
        }
      }
    }
    for (const c of gameState.exile || []) {
      for (const act of c.actions || []) {
        altItems.push({ zoneTag: "Exile", card: c, act });
      }
    }
    for (const c of gameState.command || []) {
      for (const act of c.actions || []) {
        altItems.push({ zoneTag: "Cmd", card: c, act });
      }
    }
    if (altItems.length > 0) {
      const altRow = document.createElement("div");
      altRow.className = "alt-zone-actions";
      for (const item of altItems) {
        const btn = document.createElement("button");
        btn.type = "button";
        btn.className = "btn btn-sm btn-accent";
        const cardTitle = item.card.name || item.card.ref || "Card";
        btn.innerHTML = `<span class="alt-zone-tag">${escapeHtml(item.zoneTag)}</span> ${renderOracleHtml(item.act.label)} · <strong>${escapeHtml(cardTitle)}</strong>`;
        btn.addEventListener("mouseenter", () => renderInspector(item.card));
        btn.onclick = () => {
          pinnedCard = item.card;
          renderInspector(item.card);
          sendCommand(item.act.command);
        };
        altRow.appendChild(btn);
      }
      panel.appendChild(altRow);
    }
  }

  // Quick action buttons
  const qacts = prompt.quickActions || [];
  if (qacts.length > 0) {
    const row = document.createElement("div");
    row.className = "prompt-actions";
    for (const act of qacts) {
      const btn = document.createElement("button");
      btn.type = "button";
      const cls =
        act.style === "primary"
          ? "btn btn-sm btn-primary"
          : act.style === "danger"
          ? "btn btn-sm btn-danger"
          : act.style === "accent"
          ? "btn btn-sm btn-accent"
          : "btn btn-sm";
      btn.className = cls;
      btn.innerHTML = renderOracleHtml(act.label);
      btn.onclick = () => sendCommand(act.command);
      row.appendChild(btn);
    }
    if (prompt.kind === "priority" && prompt.humanTurn) {
      const concedeBtn = document.createElement("button");
      concedeBtn.type = "button";
      concedeBtn.className = "btn btn-sm btn-danger";
      concedeBtn.textContent = "Concede";
      concedeBtn.onclick = () => sendCommand("concede");
      row.appendChild(concedeBtn);
    }
    panel.appendChild(row);
  }
}

function renderTextPromptForm(panel, prompt) {
  const prefix = prompt.textCommandPrefix || "name";
  const placeholder = prompt.textPlaceholder || "Enter name…";
  const suggestions = prompt.textSuggestions || [];
  const datalistId = "prompt-name-datalist";

  const form = document.createElement("form");
  form.className = "prompt-text-form";
  form.autocomplete = "off";

  const input = document.createElement("input");
  input.type = "text";
  input.id = "prompt-text-input";
  input.className = "input";
  input.placeholder = placeholder;
  input.setAttribute("list", datalistId);

  const datalist = document.createElement("datalist");
  datalist.id = datalistId;
  const seenOpts = new Set();
  const addOpt = (nm) => {
    if (!nm || seenOpts.has(nm.toLowerCase())) return;
    seenOpts.add(nm.toLowerCase());
    const opt = document.createElement("option");
    opt.value = nm;
    datalist.appendChild(opt);
  };
  for (const s of suggestions) addOpt(s);
  if (prompt.textKind === "card_name") {
    for (const nm of Object.keys(builtinCards)) addOpt(nm);
    if (fullCatalog) {
      for (const c of fullCatalog.slice(0, 600)) addOpt(c.name);
    }
  }

  const submitBtn = document.createElement("button");
  submitBtn.type = "submit";
  submitBtn.className = "btn btn-sm btn-primary";
  submitBtn.textContent = `Submit ${prefix}`;

  form.appendChild(input);
  form.appendChild(datalist);
  form.appendChild(submitBtn);
  form.onsubmit = (ev) => {
    ev.preventDefault();
    const val = input.value.trim();
    if (!val) {
      showToast("Please enter a value before submitting.", true);
      input.focus();
      return;
    }
    sendCommand(`${prefix} ${val}`);
  };
  panel.appendChild(form);

  if (suggestions.length > 0) {
    const sugRow = document.createElement("div");
    sugRow.className = "suggestion-row";
    const lbl = document.createElement("span");
    lbl.className = "suggestion-label";
    lbl.textContent = "In game:";
    sugRow.appendChild(lbl);
    for (const nm of suggestions.slice(0, 12)) {
      const chip = document.createElement("button");
      chip.type = "button";
      chip.className = "btn btn-xs";
      chip.textContent = nm;
      chip.onclick = () => sendCommand(`${prefix} ${nm}`);
      sugRow.appendChild(chip);
    }
    panel.appendChild(sugRow);
  }
}

function renderTimeTravelControls(panel, prompt) {
  const cands = prompt.candidates || [];
  for (const c of cands) {
    if (!stagedTimeTravel.has(c.id)) stagedTimeTravel.set(c.id, "skip");
  }

  const grid = document.createElement("div");
  grid.className = "time-travel-grid";
  for (const c of cands) {
    const choice = stagedTimeTravel.get(c.id) || "skip";
    const box = document.createElement("div");
    box.className = `tt-card ${choice === "add" ? "tt-add" : choice === "remove" ? "tt-remove" : ""}`;
    box.innerHTML = `
      <div class="pile-card-title">${escapeHtml(c.label || c.name)}</div>
      <div class="tt-card-meta">${escapeHtml(c.zone)} · time ×${c.timeCounters}</div>
      <div class="pile-toggle-row">
        <button type="button" class="btn btn-xs ${choice === "remove" ? "btn-danger" : ""}" data-tt="remove" ${c.canRemove ? "" : "disabled"}>−1 Time</button>
        <button type="button" class="btn btn-xs ${choice === "skip" ? "btn-primary" : ""}" data-tt="skip">Skip</button>
        <button type="button" class="btn btn-xs ${choice === "add" ? "btn-primary" : ""}" data-tt="add" ${c.canAdd ? "" : "disabled"}>+1 Time</button>
      </div>
    `;
    for (const btn of box.querySelectorAll("[data-tt]")) {
      btn.onclick = () => {
        stagedTimeTravel.set(c.id, btn.dataset.tt);
        renderPromptPanel();
      };
    }
    grid.appendChild(box);
  }
  panel.appendChild(grid);

  const addIds = cands.filter((c) => stagedTimeTravel.get(c.id) === "add").map((c) => `#${c.id}`);
  const remIds = cands.filter((c) => stagedTimeTravel.get(c.id) === "remove").map((c) => `#${c.id}`);
  const changed = addIds.length + remIds.length;

  const row = document.createElement("div");
  row.className = "prompt-actions";
  const submitBtn = document.createElement("button");
  submitBtn.type = "button";
  submitBtn.className = "btn btn-sm btn-primary";
  submitBtn.textContent = changed > 0 ? `Confirm Time Travel (${changed})` : "Done / None";
  submitBtn.onclick = () => {
    const parts = ["timetravel"];
    if (addIds.length) parts.push("add", ...addIds);
    if (remIds.length) parts.push("remove", ...remIds);
    sendCommand(parts.join(" "));
  };
  row.appendChild(submitBtn);
  panel.appendChild(row);
}

function renderAttackersControls(panel, prompt) {
  const attackers = prompt.attackers || [];
  const dests = prompt.destinations || [];
  const defaultDest = dests[0] ? dests[0].arg : "";

  const picker = document.createElement("div");
  picker.className = "prompt-picker";
  for (const att of attackers) {
    const isSel = stagedAttackers.has(att.id);
    const info = stagedAttackers.get(att.id);

    const group = document.createElement("div");
    group.className = `attacker-chip-group ${isSel ? "selected" : ""}`;

    const chip = document.createElement("button");
    chip.type = "button";
    chip.className = `picker-chip ${isSel ? "selected" : ""}`;
    chip.innerHTML = `<span>${isSel ? "⚔" : "○"} ${escapeHtml(att.name)} (${escapeHtml(att.pt)})</span>`;
    chip.onclick = () => {
      if (stagedAttackers.has(att.id)) stagedAttackers.delete(att.id);
      else stagedAttackers.set(att.id, { destArg: defaultDest, exert: false });
      renderAll();
    };
    group.appendChild(chip);

    if (isSel && dests.length > 1) {
      const sel = document.createElement("select");
      sel.className = "select-xs";
      sel.setAttribute("aria-label", `Attack destination for ${att.name}`);
      for (const d of dests) {
        const opt = document.createElement("option");
        opt.value = d.arg;
        opt.textContent = `→ ${d.label}`;
        if ((info && info.destArg) === d.arg) opt.selected = true;
        sel.appendChild(opt);
      }
      sel.onchange = () => {
        const cur = stagedAttackers.get(att.id);
        if (cur) cur.destArg = sel.value;
      };
      group.appendChild(sel);
    }

    if (isSel && att.canExert) {
      const exBtn = document.createElement("button");
      exBtn.type = "button";
      exBtn.className = `btn btn-xs ${info && info.exert ? "btn-active" : ""}`;
      exBtn.textContent = info && info.exert ? "Exert ✓" : "Exert";
      exBtn.title = `Exert ${att.name} as it attacks`;
      exBtn.onclick = () => {
        const cur = stagedAttackers.get(att.id);
        if (cur) {
          cur.exert = !cur.exert;
          renderAll();
        }
      };
      group.appendChild(exBtn);
    }

    picker.appendChild(group);
  }
  panel.appendChild(picker);

  const row = document.createElement("div");
  row.className = "prompt-actions";

  const confirmBtn = document.createElement("button");
  confirmBtn.type = "button";
  confirmBtn.className = "btn btn-sm btn-primary";
  const exertCount = [...stagedAttackers.values()].filter((v) => v.exert).length;
  confirmBtn.textContent =
    stagedAttackers.size > 0
      ? `Attack with Selected (${stagedAttackers.size}${exertCount > 0 ? `, ${exertCount} exert` : ""})`
      : `Attack with All (${attackers.length})`;
  confirmBtn.onclick = () => {
    if (stagedAttackers.size === 0) {
      sendCommand("attack");
      return;
    }
    const tokens = ["attack"];
    const exertIds = [];
    for (const [id, info] of stagedAttackers.entries()) {
      tokens.push(`#${id}`);
      if (dests.length > 1 && info.destArg) {
        tokens.push(info.destArg);
      }
      if (info.exert) {
        exertIds.push(`#${id}`);
      }
    }
    if (exertIds.length > 0) {
      tokens.push("exert", ...exertIds);
    }
    sendCommand(tokens.join(" "));
  };
  row.appendChild(confirmBtn);

  const noAtkBtn = document.createElement("button");
  noAtkBtn.type = "button";
  noAtkBtn.className = "btn btn-sm";
  noAtkBtn.textContent = "No Attackers";
  noAtkBtn.onclick = () => sendCommand("noattack");
  row.appendChild(noAtkBtn);

  panel.appendChild(row);
}

function renderBlockersControls(panel, prompt) {
  const blockers = prompt.blockers || [];
  const atts = prompt.attackersToBlock || [];
  const infoLine = document.createElement("div");
  infoLine.className = "muted";
  infoLine.style.fontSize = "12px";
  if (activeBlockerId !== null) {
    const b = blockers.find((x) => x.id === activeBlockerId);
    infoLine.textContent = `Select an attacking creature for ${b ? b.name : `#${activeBlockerId}`} to block.`;
  } else {
    infoLine.textContent =
      stagedBlockers.size > 0
        ? `${stagedBlockers.size} blocker(s) assigned. Click more blockers or confirm.`
        : "Click one of your untapped creatures, then click an attacker to pair them — or use Auto-Block / No Blockers.";
  }
  panel.appendChild(infoLine);

  if (stagedBlockers.size > 0) {
    const pairs = document.createElement("div");
    pairs.className = "prompt-picker";
    for (const [bid, aid] of stagedBlockers.entries()) {
      const b = blockers.find((x) => x.id === bid);
      const a = atts.find((x) => x.id === aid);
      const chip = document.createElement("button");
      chip.type = "button";
      chip.className = "picker-chip selected";
      chip.textContent = `${b ? b.name : `#${bid}`} 🛡 ${a ? a.name : `#${aid}`} ×`;
      chip.onclick = () => {
        stagedBlockers.delete(bid);
        renderAll();
      };
      pairs.appendChild(chip);
    }
    panel.appendChild(pairs);
  }

  const row = document.createElement("div");
  row.className = "prompt-actions";
  if (stagedBlockers.size > 0) {
    const confirmBtn = document.createElement("button");
    confirmBtn.type = "button";
    confirmBtn.className = "btn btn-sm btn-primary";
    confirmBtn.textContent = `Confirm Blockers (${stagedBlockers.size})`;
    confirmBtn.onclick = () => {
      const tokens = ["block"];
      for (const [bid, aid] of stagedBlockers.entries()) {
        tokens.push(`#${bid}`, `#${aid}`);
      }
      sendCommand(tokens.join(" "));
    };
    row.appendChild(confirmBtn);
  }
  for (const act of prompt.quickActions || []) {
    const btn = document.createElement("button");
    btn.type = "button";
    btn.className = act.style === "primary" && stagedBlockers.size === 0 ? "btn btn-sm btn-primary" : "btn btn-sm";
    btn.textContent = act.label;
    btn.onclick = () => sendCommand(act.command);
    row.appendChild(btn);
  }
  panel.appendChild(row);
}

let stagedPileOrder = []; // card ids in chosen order

function renderPileSorter(panel, prompt) {
  const cards = prompt.lookCards || [];
  const secondLabel = prompt.secondPile === "graveyard" ? "Graveyard" : "Bottom";
  const secondKw = prompt.secondPile || "bottom";

  if (
    stagedPileOrder.length !== cards.length ||
    !cards.every((c) => stagedPileOrder.includes(c.id))
  ) {
    stagedPileOrder = cards.map((c) => c.id);
  }
  for (const c of cards) {
    if (!stagedPiles.has(c.id)) stagedPiles.set(c.id, "top");
  }
  const byId = new Map(cards.map((c) => [c.id, c]));
  const ordered = stagedPileOrder.map((id) => byId.get(id)).filter(Boolean);

  const grid = document.createElement("div");
  grid.className = "pile-sorter";
  ordered.forEach((c, idx) => {
    const dest = stagedPiles.get(c.id) || "top";
    const box = document.createElement("div");
    box.className = "pile-card";
    box.innerHTML = `
      <div class="pile-card-title">${escapeHtml(c.name)}</div>
      <div class="card-type">${escapeHtml(c.typeLine)} ${renderManaCost(c.manaCost)}</div>
      <div class="pile-toggle-row">
        <button type="button" class="btn btn-xs ${dest === "top" ? "btn-primary" : ""}" data-dest="top">Top</button>
        <button type="button" class="btn btn-xs ${dest === "second" ? "btn-danger" : ""}" data-dest="second">${secondLabel}</button>
        ${ordered.length > 1 ? `<button type="button" class="btn btn-xs" data-move="-1" ${idx === 0 ? "disabled" : ""} title="Move earlier">←</button><button type="button" class="btn btn-xs" data-move="1" ${idx === ordered.length - 1 ? "disabled" : ""} title="Move later">→</button>` : ""}
      </div>
    `;
    box.addEventListener("mouseenter", () => renderInspector(c));
    box.querySelector('[data-dest="top"]').onclick = () => {
      stagedPiles.set(c.id, "top");
      renderPromptPanel();
    };
    box.querySelector('[data-dest="second"]').onclick = () => {
      stagedPiles.set(c.id, "second");
      renderPromptPanel();
    };
    for (const mv of box.querySelectorAll("[data-move]")) {
      mv.onclick = () => {
        const delta = Number(mv.dataset.move);
        const nextIdx = idx + delta;
        if (nextIdx >= 0 && nextIdx < stagedPileOrder.length) {
          const tmp = stagedPileOrder[idx];
          stagedPileOrder[idx] = stagedPileOrder[nextIdx];
          stagedPileOrder[nextIdx] = tmp;
          renderPromptPanel();
        }
      };
    }
    grid.appendChild(box);
  });
  panel.appendChild(grid);

  const row = document.createElement("div");
  row.className = "prompt-actions";
  const submitBtn = document.createElement("button");
  submitBtn.type = "button";
  submitBtn.className = "btn btn-sm btn-primary";
  submitBtn.textContent = `Confirm ${prompt.pileCommand}`;
  submitBtn.onclick = () => {
    const topIds = ordered.filter((c) => stagedPiles.get(c.id) === "top").map((c) => `#${c.id}`);
    const secIds = ordered.filter((c) => stagedPiles.get(c.id) === "second").map((c) => `#${c.id}`);
    const parts = [prompt.pileCommand];
    if (topIds.length) parts.push("top", ...topIds);
    if (secIds.length) parts.push(secondKw, ...secIds);
    sendCommand(parts.join(" "));
  };
  row.appendChild(submitBtn);
  panel.appendChild(row);
}

function renderCandidatePicker(panel, prompt) {
  const cands = prompt.candidates || [];
  const maxSel = prompt.maxSelect ?? 1;
  const minSel = prompt.minSelect ?? 1;
  const isSingleImmediate =
    maxSel === 1 && !prompt.isDivided && (prompt.kind === "choose_targets" || prompt.kind === "choose_legend");

  const picker = document.createElement("div");
  picker.className = "prompt-picker";
  for (const c of cands) {
    const key = c.targetArg ?? String(c.id);
    const isSel = stagedSelection.some((s) => (s.targetArg ?? String(s.id)) === key);
    const chip = document.createElement("button");
    chip.type = "button";
    chip.className = `picker-chip ${isSel ? "selected" : ""}`;
    chip.innerHTML = `<span>${escapeHtml(c.label)}</span>${c.detail ? `<span class="muted">${escapeHtml(c.detail)}</span>` : ""}`;
    chip.onclick = () => {
      if (isSingleImmediate) {
        sendCommand(c.command);
        return;
      }
      const idx = stagedSelection.findIndex((s) => (s.targetArg ?? String(s.id)) === key);
      if (idx >= 0) {
        stagedSelection.splice(idx, 1);
      } else if (stagedSelection.length < maxSel) {
        stagedSelection.push(c);
      }
      if (stagedSelection.length === maxSel && minSel === maxSel && prompt.kind === "put_on_bottom") {
        const prefix = prompt.commandPrefix || "bottom";
        sendCommand(`${prefix} ${stagedSelection.map((s) => `#${s.id}`).join(" ")}`);
        return;
      }
      renderAll();
    };
    picker.appendChild(chip);
  }
  panel.appendChild(picker);

  if (!isSingleImmediate) {
    const row = document.createElement("div");
    row.className = "prompt-actions";
    const confirmBtn = document.createElement("button");
    confirmBtn.type = "button";
    confirmBtn.className = "btn btn-sm btn-primary";
    confirmBtn.disabled = stagedSelection.length < minSel;
    confirmBtn.textContent =
      prompt.kind === "proliferate"
        ? `Proliferate Selected (${stagedSelection.length})`
        : `Confirm Selection (${stagedSelection.length}${minSel === maxSel ? `/${maxSel}` : ""})`;
    confirmBtn.onclick = () => {
      const prefix = prompt.commandPrefix || "choose";
      const args = stagedSelection.map((s) => s.targetArg || `#${s.id}`);
      if (args.length === 0) sendCommand(prompt.emptyCommand || "decline");
      else sendCommand(`${prefix} ${args.join(" ")}`);
    };
    row.appendChild(confirmBtn);
    panel.appendChild(row);
  }
}

/* ==========================================================================
   Card Click Routing & Action Popover
   ========================================================================== */
function handleTargetCandidateClick(cand) {
  const prompt = gameState.prompt || {};
  const maxSel = prompt.maxSelect ?? 1;
  if (prompt.kind === "choose_targets" && maxSel === 1 && !prompt.isDivided) {
    sendCommand(cand.command);
    return;
  }
  const idx = stagedSelection.findIndex((s) => s.targetArg === cand.targetArg);
  if (idx >= 0) stagedSelection.splice(idx, 1);
  else if (stagedSelection.length < maxSel) stagedSelection.push(cand);
  renderAll();
}

function handleCardClick(card, cardEl, ev) {
  const prompt = gameState?.prompt || {};
  if (!prompt.humanTurn) return;

  if (prompt.kind === "choose_targets" || prompt.kind === "proliferate") {
    const cand = (prompt.candidates || []).find((c) => c.id === card.id);
    if (cand) handleTargetCandidateClick(cand);
    return;
  }

  if (prompt.kind === "declare_attackers") {
    const att = (prompt.attackers || []).find((a) => a.id === card.id);
    if (att) {
      const dests = prompt.destinations || [];
      if (stagedAttackers.has(card.id)) stagedAttackers.delete(card.id);
      else stagedAttackers.set(card.id, { destArg: dests[0] ? dests[0].arg : "", exert: false });
      renderAll();
    }
    return;
  }

  if (prompt.kind === "declare_blockers") {
    const blk = (prompt.blockers || []).find((b) => b.id === card.id);
    if (blk) {
      if (activeBlockerId === card.id) {
        activeBlockerId = null;
      } else {
        activeBlockerId = card.id;
      }
      renderAll();
      return;
    }
    if (activeBlockerId !== null) {
      const activeBlk = (prompt.blockers || []).find((b) => b.id === activeBlockerId);
      if (activeBlk && (activeBlk.legalAttackers || []).includes(card.id)) {
        stagedBlockers.set(activeBlockerId, card.id);
        activeBlockerId = null;
        renderAll();
      }
    }
    return;
  }

  if (
    prompt.kind === "put_on_bottom" ||
    prompt.kind === "object_choice" ||
    prompt.kind === "library_search" ||
    prompt.kind === "choose_legend"
  ) {
    const cand = (prompt.candidates || []).find((c) => c.id === card.id);
    if (!cand) return;
    if (prompt.kind === "choose_legend") {
      sendCommand(cand.command);
      return;
    }
    const idx = stagedSelection.findIndex((s) => s.id === card.id);
    const maxSel = prompt.maxSelect || 1;
    const minSel = prompt.minSelect ?? 1;
    if (idx >= 0) stagedSelection.splice(idx, 1);
    else if (stagedSelection.length < maxSel) stagedSelection.push(cand);
    if (stagedSelection.length === maxSel && minSel === maxSel && prompt.kind === "put_on_bottom") {
      sendCommand(`bottom ${stagedSelection.map((s) => `#${s.id}`).join(" ")}`);
      return;
    }
    renderAll();
    return;
  }

  const actions = card.actions || [];
  if (actions.length === 1) {
    if (mobileSidebarQuery.matches && cardEl && cardEl.closest("#sidebar")) {
      setSidebarOpen(false);
    }
    sendCommand(actions[0].command);
  } else if (actions.length > 1) {
    showActionPopover(card, actions, ev.clientX, ev.clientY, !!(cardEl && cardEl.closest("#sidebar")));
  } else if (card.cannotCastReason) {
    showToast(card.cannotCastReason, true);
  }
}

function showActionPopover(card, actions, x, y, closeMobileSidebar = false) {
  const pop = dom.actionPopover;
  pop.innerHTML = `<div class="action-popover-title">${escapeHtml(card.name)} <span class="mono muted">${escapeHtml(card.ref)}</span></div>`;
  for (const act of actions) {
    const btn = document.createElement("button");
    btn.type = "button";
    btn.className = act.style === "primary" ? "btn btn-sm btn-primary" : "btn btn-sm";
    btn.innerHTML = renderOracleHtml(act.label);
    btn.onclick = () => {
      hidePopover();
      if (closeMobileSidebar && mobileSidebarQuery.matches) {
        setSidebarOpen(false);
      }
      sendCommand(act.command);
    };
    pop.appendChild(btn);
  }
  pop.classList.remove("hidden");
  const rect = pop.getBoundingClientRect();
  const left = Math.min(Math.max(10, x + 8), window.innerWidth - rect.width - 12);
  const top = Math.min(Math.max(10, y - 10), window.innerHeight - rect.height - 12);
  pop.style.left = `${left}px`;
  pop.style.top = `${top}px`;
}

/* ==========================================================================
   Sidebar: Inspector, Log, Console, Zones
   ========================================================================== */
function renderInspector(card) {
  if (!card || card.hidden) {
    dom.inspectorPanel.innerHTML = `
      <div class="inspector-empty">
        <span class="inspector-hint">Hover or click any card to inspect its Oracle text &amp; layer-evaluated stats</span>
      </div>`;
    return;
  }
  const metaParts = [];
  if (card.ref) metaParts.push(card.ref);
  if (card.pt) metaParts.push(`P/T ${card.pt}`);
  if (card.damage > 0) metaParts.push(`Damage ${card.damage}`);
  if (card.loyalty !== null && card.loyalty !== undefined) metaParts.push(`Loyalty ${card.loyalty}`);
  if (card.defense !== null && card.defense !== undefined) metaParts.push(`Defense ${card.defense}`);
  if (card.tapped) metaParts.push("Tapped");
  if (card.summoningSickness) metaParts.push("Summoning sickness");
  if (card.faceDown && !card.hidden) {
    metaParts.push(card.zone === "exile" ? "Face-down in exile (visible to you)" : "Face-down");
  }

  dom.inspectorPanel.innerHTML = `
    <div class="insp-card-header">
      <div class="insp-card-name">${escapeHtml(card.name || card.ref || "Card")}</div>
      <div class="card-cost">${renderManaCost(card.manaCost)}</div>
    </div>
    <div class="insp-card-type">${escapeHtml(card.typeLine || "")}</div>
    <div class="insp-oracle">${renderOracleHtml(card.oracleText || card.summaryLine || "")}</div>
    ${metaParts.length ? `<div class="insp-meta-row">${metaParts.map((m) => `<span>${escapeHtml(m)}</span>`).join(" · ")}</div>` : ""}
  `;
}

function renderLog() {
  const lines = gameState.log || [];
  dom.logList.innerHTML = lines
    .map((line) => {
      let cls = "log-entry";
      if (line.startsWith("--- ") || line.startsWith("Turn ")) cls += " log-turn";
      else if (line.includes("attacks") || line.includes("blocks") || line.includes("damage")) cls += " log-combat";
      else if (line.includes("wins") || line.includes("loses the game")) cls += " log-win";
      return `<div class="${cls}">${escapeHtml(line)}</div>`;
    })
    .join("");
  dom.logList.scrollTop = dom.logList.scrollHeight;
}

function renderZonesTab() {
  if (!gameState || gameState.phase !== "playing") {
    dom.zonesContent.innerHTML = `<span class="muted">No active game.</span>`;
    return;
  }
  const sections = [];
  for (const pl of gameState.players || []) {
    sections.push({ title: `${pl.name}'s Graveyard (${pl.graveyard.length})`, cards: pl.graveyard });
  }
  sections.push({ title: `Exile (${(gameState.exile || []).length})`, cards: gameState.exile || [] });
  if ((gameState.command || []).length) {
    sections.push({ title: `Command Zone (${gameState.command.length})`, cards: gameState.command });
  }

  const prompt = gameState.prompt || {};
  dom.zonesContent.innerHTML = "";
  for (const sec of sections) {
    const wrap = document.createElement("div");
    wrap.innerHTML = `<h4 class="zone-group-title">${escapeHtml(sec.title)}</h4>`;
    const list = document.createElement("div");
    list.className = "zone-card-list";
    if (!sec.cards.length) {
      list.innerHTML = `<span class="muted" style="font-size:12px">Empty</span>`;
    } else {
      for (const c of sec.cards) {
        const acts = prompt.humanTurn ? c.actions || [] : [];
        const row = document.createElement("div");
        row.className = `zone-row ${acts.length > 0 ? "playable" : ""}`;
        const rowName = c.name || c.ref || "Card";
        const faceDownTag = c.faceDown && !c.hidden
          ? `<span class="card-tag" style="margin-left:4px">Face-down</span>`
          : "";
        row.innerHTML = `
          <div class="zone-row-main">
            <div>
              <strong>${escapeHtml(rowName)}</strong>
              <span class="mono muted" style="font-size:11px;margin-left:4px">${escapeHtml(c.ref || "")}</span>${faceDownTag}
              ${c.exilePlayClause ? `<div class="muted" style="font-size:11px">${escapeHtml(c.exilePlayClause)}</div>` : ""}
              ${acts.length === 0 && c.cannotCastReason ? `<div class="zone-row-reason">${escapeHtml(c.cannotCastReason)}</div>` : ""}
            </div>
            <div class="card-cost">${renderManaCost(c.manaCost)}</div>
          </div>
        `;
        if (acts.length > 0) {
          const actBar = document.createElement("div");
          actBar.className = "zone-row-actions";
          for (const act of acts) {
            const btn = document.createElement("button");
            btn.type = "button";
            btn.className = act.style === "primary" ? "btn btn-xs btn-primary" : "btn btn-xs btn-accent";
            btn.innerHTML = renderOracleHtml(act.label);
            btn.addEventListener("click", (ev) => {
              ev.stopPropagation();
              pinnedCard = c;
              renderInspector(c);
              if (mobileSidebarQuery.matches) setSidebarOpen(false);
              sendCommand(act.command);
            });
            actBar.appendChild(btn);
          }
          row.appendChild(actBar);
        }
        row.addEventListener("mouseenter", () => renderInspector(c));
        row.addEventListener("click", (ev) => {
          ev.stopPropagation();
          pinnedCard = c;
          renderInspector(c);
          handleCardClick(c, row, ev);
        });
        list.appendChild(row);
      }
    }
    wrap.appendChild(list);
    dom.zonesContent.appendChild(wrap);
  }
}

function switchSidebarTab(tabName) {
  for (const btn of document.querySelectorAll(".sidebar-tab")) {
    const active = btn.dataset.tab === tabName;
    btn.classList.toggle("active", active);
    btn.setAttribute("aria-selected", String(active));
  }
  for (const pane of document.querySelectorAll(".sidebar-pane")) {
    pane.classList.toggle("active", pane.id === `pane-${tabName}`);
  }
}

/* ==========================================================================
   Welcome Presets & Setup Modal
   ========================================================================== */
function renderWelcomePresets() {
  dom.welcomePresets.innerHTML = PRESETS.map(
    (p) => `
    <button type="button" class="preset-card" data-preset-id="${p.id}">
      <div class="preset-header">
        <span class="preset-title">${escapeHtml(p.title)}</span>
        <span class="preset-tag">${escapeHtml(p.tag)}</span>
      </div>
      <div class="preset-desc">${escapeHtml(p.desc)}</div>
      <div class="preset-pips">
        ${p.pips.map((c) => `<span class="mana-pip mana-${c}">${c}</span>`).join("")}
      </div>
    </button>
  `
  ).join("");
}

function openSetupModal(tab = "custom") {
  renderSetupSeats();
  renderReplaysList();
  switchSetupTab(tab);
  dom.setupError.classList.add("hidden");
  dom.setupModal.classList.remove("hidden");
  if (tab === "catalog") {
    ensureFullCatalog().then(renderCatalogResults).catch((e) => showToast(e.message, true));
  }
}

function switchSetupTab(tab) {
  for (const btn of document.querySelectorAll(".modal-tab")) {
    btn.classList.toggle("active", btn.dataset.setupTab === tab);
  }
  for (const pane of document.querySelectorAll(".setup-pane")) {
    pane.classList.toggle("active", pane.id === `setup-pane-${tab}`);
  }
  dom.btnStartGame.classList.toggle("hidden", tab !== "custom");
  if (tab === "catalog") {
    ensureFullCatalog().then(renderCatalogResults).catch((e) => showToast(e.message, true));
  }
}

function buildDeckOptionsHtml(selectedId) {
  const groups = [
    { label: "Hobbit Welcome Decks (40-card Limited)", cat: "welcome" },
    { label: "Standard Constructed Decks (60 + 15 SB)", cat: "standard" },
    { label: "Example Decks (examples/decks/)", cat: "example" },
  ];
  let html = "";
  for (const g of groups) {
    const decks = builtinDecks.filter((d) => d.category === g.cat);
    if (!decks.length) continue;
    html += `<optgroup label="${escapeHtml(g.label)}">`;
    for (const d of decks) {
      html += `<option value="${escapeHtml(d.id)}" ${d.id === selectedId ? "selected" : ""}>${escapeHtml(d.name)} (${d.cardCount})</option>`;
    }
    html += `</optgroup>`;
  }
  html += `<optgroup label="Custom"><option value="custom" ${selectedId === "custom" ? "selected" : ""}>Custom Deck List (paste card names)…</option></optgroup>`;
  return html;
}

function renderSetupSeats() {
  dom.seatsList.innerHTML = "";
  setupSeats.forEach((seat, idx) => {
    const row = document.createElement("div");
    row.className = "seat-row";
    row.innerHTML = `
      <div class="seat-row-top">
        <input type="text" class="input seat-name-input" value="${escapeHtml(seat.name)}" placeholder="Player ${idx + 1}">
        <select class="input seat-deck-select">${buildDeckOptionsHtml(seat.deckId)}</select>
        <button type="button" class="btn btn-sm btn-danger seat-remove-btn" ${setupSeats.length <= 2 ? "disabled" : ""} title="Remove player">×</button>
      </div>
      <div class="seat-custom-box ${seat.deckId === "custom" ? "" : "hidden"}">
        <textarea class="code-textarea seat-custom-text" rows="5" placeholder="4 Lightning Bolt&#10;20 Mountain&#10;# Paste any card names from the supported catalog…">${escapeHtml(seat.customText || "")}</textarea>
      </div>
    `;
    const nameIn = row.querySelector(".seat-name-input");
    const deckSel = row.querySelector(".seat-deck-select");
    const customBox = row.querySelector(".seat-custom-box");
    const customTa = row.querySelector(".seat-custom-text");
    const rmBtn = row.querySelector(".seat-remove-btn");

    nameIn.oninput = () => {
      seat.name = nameIn.value;
      updateDecidesOptions();
    };
    deckSel.onchange = () => {
      seat.deckId = deckSel.value;
      customBox.classList.toggle("hidden", seat.deckId !== "custom");
      const info = findBuiltinDeck(seat.deckId);
      if (info) {
        dom.optFormat.value = info.format === "constructed" ? "constructed" : "limited";
      }
    };
    customTa.oninput = () => {
      seat.customText = customTa.value;
    };
    rmBtn.onclick = () => {
      if (setupSeats.length > 2) {
        setupSeats.splice(idx, 1);
        renderSetupSeats();
      }
    };
    dom.seatsList.appendChild(row);
  });
  updateDecidesOptions();
}

function updateDecidesOptions() {
  const prev = dom.optDecides.value;
  dom.optDecides.innerHTML = `<option value="">Random (CR 103.1)</option>`;
  setupSeats.forEach((s, idx) => {
    const opt = document.createElement("option");
    opt.value = String(idx);
    opt.textContent = s.name || `Player ${idx + 1}`;
    if (prev === String(idx)) opt.selected = true;
    dom.optDecides.appendChild(opt);
  });
}

function renderReplaysList() {
  dom.replaysList.innerHTML = "";
  for (const rep of replaysList) {
    const card = document.createElement("div");
    card.className = "replay-item";
    card.innerHTML = `
      <div class="replay-item-title">${escapeHtml(rep.title)}</div>
      <div class="replay-item-path">${escapeHtml(rep.id)}</div>
      <div class="replay-item-actions">
        <button type="button" class="btn btn-xs btn-primary" data-act="step">Load &amp; Step</button>
        <button type="button" class="btn btn-xs" data-act="run">Run Full (--check)</button>
      </div>
    `;
    card.querySelector('[data-act="step"]').onclick = () => loadAndStartScript(rep.script, false);
    card.querySelector('[data-act="run"]').onclick = () => loadAndStartScript(rep.script, true);
    dom.replaysList.appendChild(card);
  }
}

function renderCatalogResults() {
  if (!fullCatalog) return;
  const q = dom.catalogSearch.value.trim().toLowerCase();
  const matches = [];
  for (const c of fullCatalog) {
    if (
      !q ||
      c.name.toLowerCase().includes(q) ||
      c.typeLine.toLowerCase().includes(q) ||
      c.oracle.toLowerCase().includes(q)
    ) {
      matches.push(c);
      if (matches.length >= 60) break;
    }
  }
  dom.catalogCount.textContent = q
    ? `Showing ${matches.length}${matches.length === 60 ? "+" : ""} of ${fullCatalog.length.toLocaleString()}`
    : `${fullCatalog.length.toLocaleString()} supported cards`;

  dom.catalogResults.innerHTML = matches
    .map(
      (c) => `
    <div class="catalog-item">
      <div class="catalog-item-head">
        <span>${escapeHtml(c.name)}</span>
        <span class="card-cost">${renderManaCost(c.manaCost)}</span>
      </div>
      <div class="catalog-item-type">${escapeHtml(c.typeLine)}${c.pt ? ` · ${escapeHtml(c.pt)}` : ""}</div>
      <div class="catalog-item-oracle">${renderOracleHtml(c.oracle)}</div>
    </div>
  `
    )
    .join("");
}

function closeAllModals() {
  dom.setupModal.classList.add("hidden");
  dom.scriptModal.classList.add("hidden");
  dom.oracleModal.classList.add("hidden");
}

/* ==========================================================================
   Event Wiring & Initialization
   ========================================================================== */
const mobileSidebarQuery = window.matchMedia("(max-width: 820px)");

function setSidebarOpen(open) {
  dom.sidebar.classList.toggle("collapsed", !open);
  const showBackdrop = open && mobileSidebarQuery.matches;
  if (dom.sidebarBackdrop) {
    dom.sidebarBackdrop.classList.toggle("hidden", !showBackdrop);
  }
  dom.btnToggleSidebar.setAttribute("aria-expanded", String(open));
}

function wireEvents() {
  document.addEventListener("click", (ev) => {
    if (!ev.target.closest("#action-popover")) hidePopover();
  });

  // Welcome presets
  dom.welcomePresets.addEventListener("click", (ev) => {
    const btn = ev.target.closest("[data-preset-id]");
    if (!btn) return;
    const preset = PRESETS.find((p) => p.id === btn.dataset.presetId);
    if (preset) startConfiguredGame(preset.config);
  });

  dom.btnWelcomeCustom.onclick = () => openSetupModal("custom");
  dom.btnWelcomeReplays.onclick = () => openSetupModal("replays");
  dom.btnWelcomeOracle.onclick = () => dom.oracleModal.classList.remove("hidden");

  // Opponent tabs (3+ players)
  dom.opponentTabs.addEventListener("click", (ev) => {
    const tab = ev.target.closest("[data-opp-id]");
    if (!tab) return;
    selectedOpponentId = Number(tab.dataset.oppId);
    renderAll();
  });

  // Zone chips jump to Zones tab
  dom.gameBoard.addEventListener("click", (ev) => {
    if (ev.target.closest("[data-open-zones]")) {
      setSidebarOpen(true);
      switchSidebarTab("zones");
    }
  });

  // Topbar controls
  dom.btnNewGame.onclick = () => openSetupModal("custom");
  dom.btnVisible.onclick = async () => {
    if (!gameState || gameState.phase === "empty") return;
    const { data } = await engineRequest({ type: "set_visible", visible: !gameState.playerView });
    await applyStateResponse(data, false);
  };
  dom.btnUndo.onclick = async () => {
    stopAutoLoop();
    const { data } = await engineRequest({ type: "undo" });
    await applyStateResponse(data, false);
  };
  dom.btnToggleSidebar.onclick = () => setSidebarOpen(dom.sidebar.classList.contains("collapsed"));
  if (dom.btnCloseSidebar) {
    dom.btnCloseSidebar.onclick = () => setSidebarOpen(false);
  }
  if (dom.sidebarBackdrop) {
    dom.sidebarBackdrop.onclick = () => setSidebarOpen(false);
  }
  mobileSidebarQuery.addEventListener("change", (ev) => {
    if (ev.matches) setSidebarOpen(false);
    else if (dom.sidebarBackdrop) dom.sidebarBackdrop.classList.add("hidden");
  });

  // Playback controls
  dom.btnPlayPause.onclick = () => {
    if (isPlayingAuto) {
      stopAutoLoop();
    } else {
      isPlayingAuto = true;
      updatePlaybackUi();
      if (gameState && gameState.phase === "playing") {
        renderPromptPanel();
      }
      scheduleFollowUpSteps();
    }
  };
  dom.btnStepOne.onclick = async () => {
    stopAutoLoop();
    if (!gameState || gameState.over) return;
    if (gameState.pendingScriptCount > 0) {
      const { data } = await engineRequest({ type: "replay_step", count: 1 });
      await applyStateResponse(data, false);
    } else if (gameState.awaitingAgent) {
      const { data } = await engineRequest({ type: "agent_step", count: 1 });
      await applyStateResponse(data, false);
    }
  };
  dom.speedSelect.onchange = () => {
    if (isPlayingAuto || (gameState && gameState.awaitingAgent)) {
      scheduleFollowUpSteps();
    }
  };

  // Sidebar tabs
  for (const tabBtn of document.querySelectorAll(".sidebar-tab")) {
    tabBtn.onclick = () => switchSidebarTab(tabBtn.dataset.tab);
  }

  // Console form + command history
  dom.consoleForm.onsubmit = (ev) => {
    ev.preventDefault();
    const line = dom.consoleInput.value.trim();
    if (!line) return;
    consoleHistory.push(line);
    consoleHistIdx = consoleHistory.length;
    dom.consoleInput.value = "";
    sendCommand(line, true);
  };
  dom.consoleInput.addEventListener("keydown", (ev) => {
    if (ev.key === "ArrowUp" && consoleHistory.length) {
      ev.preventDefault();
      consoleHistIdx = Math.max(0, consoleHistIdx - 1);
      dom.consoleInput.value = consoleHistory[consoleHistIdx] || "";
    } else if (ev.key === "ArrowDown" && consoleHistory.length) {
      ev.preventDefault();
      consoleHistIdx = Math.min(consoleHistory.length, consoleHistIdx + 1);
      dom.consoleInput.value = consoleHistory[consoleHistIdx] || "";
    }
  });

  // Setup Modal events
  dom.btnCloseSetup.onclick = closeAllModals;
  dom.btnCancelSetup.onclick = closeAllModals;
  for (const tabBtn of document.querySelectorAll(".modal-tab")) {
    tabBtn.onclick = () => switchSetupTab(tabBtn.dataset.setupTab);
  }
  dom.btnRandomSeed.onclick = () => {
    dom.optSeed.value = String(Math.floor(Math.random() * 900000000) + 1);
  };
  dom.btnAddSeat.onclick = () => {
    const names = ["Elspeth", "Jace", "Liliana", "Chandra", "Nissa", "Ajani"];
    const cols = ["white", "blue", "black", "red", "green"];
    const i = setupSeats.length;
    setupSeats.push({ name: names[i % names.length] + (i >= names.length ? i : ""), deckId: cols[i % cols.length], customText: "" });
    renderSetupSeats();
  };
  dom.btnStartGame.onclick = async () => {
    dom.setupError.classList.add("hidden");
    const ok = await startConfiguredGame({
      mode: dom.optMode.value,
      constructed: dom.optFormat.value === "constructed",
      visible: dom.optVisible.checked,
      norandom: dom.optNorandom.checked,
      seed: dom.optSeed.value.trim() || "20260807",
      decides: dom.optDecides.value,
      seats: setupSeats,
    });
    if (ok) closeAllModals();
  };
  dom.catalogSearch.oninput = () => renderCatalogResults();

  // Script Modal
  dom.btnScript.onclick = () => {
    const lines = [];
    if (gameState) {
      for (const f of gameState.headerFlags || []) lines.push(f);
      for (const c of gameState.recordedCommands || []) lines.push(c);
    }
    dom.scriptTextarea.value = lines.join("\n");
    dom.scriptStatus.classList.add("hidden");
    dom.scriptModal.classList.remove("hidden");
  };
  dom.btnCloseScript.onclick = closeAllModals;
  dom.btnCopyScript.onclick = async () => {
    await navigator.clipboard.writeText(dom.scriptTextarea.value);
    showToast("Session script copied to clipboard.");
  };
  dom.btnDownloadScript.onclick = () => {
    const blob = new Blob([dom.scriptTextarea.value + "\n"], { type: "text/plain;charset=utf-8" });
    const a = document.createElement("a");
    a.href = URL.createObjectURL(blob);
    a.download = "mtg-demo-session.txt";
    a.click();
    URL.revokeObjectURL(a.href);
  };
  dom.btnLoadScript.onclick = () => loadAndStartScript(dom.scriptTextarea.value, false);

  // Oracle Parser Lab Modal
  dom.btnOracle.onclick = () => dom.oracleModal.classList.remove("hidden");
  dom.btnCloseOracle.onclick = closeAllModals;
  dom.btnParseOracle.onclick = async () => {
    dom.oracleResult.classList.add("hidden");
    const { data, elapsedMs } = await engineRequest({
      type: "parse_card",
      oracle: dom.oracleInput.value,
    });
    dom.oracleTiming.textContent = `Parsed in ${elapsedMs} ms (Lean 4 WASM)`;
    dom.oracleResult.classList.remove("hidden");
    if (!data.ok) {
      dom.oracleResult.classList.add("is-error");
      dom.oracleResult.textContent = data.error;
    } else {
      dom.oracleResult.classList.remove("is-error");
      dom.oracleResult.innerHTML = `
        <div class="insp-card-header">
          <div class="insp-card-name">${escapeHtml(data.name)}</div>
          <div class="card-cost">${renderManaCost(data.manaCost)}</div>
        </div>
        <div class="insp-card-type">${escapeHtml(data.typeLine)}${data.pt ? ` · ${escapeHtml(data.pt)}` : ""}</div>
        <div class="insp-oracle">${renderOracleHtml(data.canonicalOracle)}</div>
      `;
    }
  };

  // Close modals and mobile sidebar on Escape or backdrop click
  document.addEventListener("keydown", (ev) => {
    if (ev.key === "Escape") {
      hidePopover();
      closeAllModals();
      if (mobileSidebarQuery.matches) setSidebarOpen(false);
    }
  });
  for (const modal of [dom.setupModal, dom.scriptModal, dom.oracleModal]) {
    modal.addEventListener("click", (ev) => {
      if (ev.target === modal) closeAllModals();
    });
  }
}

async function bootstrap() {
  if (mobileSidebarQuery.matches) {
    setSidebarOpen(false);
  }
  renderWelcomePresets();
  wireEvents();
  try {
    const [, initRes] = await Promise.all([loadStaticData(), rpc("init")]);
    if (initRes?.data?.rulesIdentification) {
      const fullId = initRes.data.rulesIdentification;
      const dateMatch = fullId.match(/\d{4}-\d{2}-\d{2}/);
      dom.rulesBadge.textContent = dateMatch ? `CR ${dateMatch[0]} · WASM` : "Client WASM";
      dom.rulesBadge.title = fullId;
    }
    dom.loadingOverlay.classList.add("fade-out");
    setTimeout(() => dom.loadingOverlay.classList.add("hidden"), 300);
  } catch (err) {
    dom.loadingStatus.textContent = `Failed to initialize: ${err.message}`;
    dom.loadingProgress.style.background = "var(--accent-crimson)";
    showToast(err.message, true);
  }
}

bootstrap();
