// MTG mana symbol rendering & deck/script text parsing helpers.

export function escapeHtml(str) {
  return String(str ?? "")
    .replace(/&/g, "&amp;")
    .replace(/</g, "&lt;")
    .replace(/>/g, "&gt;")
    .replace(/"/g, "&quot;")
    .replace(/'/g, "&#39;");
}

function pipClass(sym) {
  const s = sym.toUpperCase();
  if (s === "W") return "mana-W";
  if (s === "U") return "mana-U";
  if (s === "B") return "mana-B";
  if (s === "R") return "mana-R";
  if (s === "G") return "mana-G";
  if (s === "C") return "mana-C";
  if (s === "T") return "mana-T";
  if (s === "Q") return "mana-Q";
  if (s.includes("/")) return "mana-hybrid";
  return "mana-generic";
}

function pipDisplay(sym) {
  const s = sym.toUpperCase();
  if (s === "T") return "↻";
  if (s === "Q") return "↺";
  return s;
}

/** Render a mana cost string like "{2}{W}{U}" into styled mana pip spans. */
export function renderManaCost(costStr) {
  if (!costStr) return "";
  const matches = [...String(costStr).matchAll(/\{([^}]+)\}/g)];
  if (!matches.length) return escapeHtml(costStr);
  return matches
    .map((m) => {
      const sym = m[1];
      return `<span class="mana-pip ${pipClass(sym)}" title="{${escapeHtml(sym)}}">${escapeHtml(pipDisplay(sym))}</span>`;
    })
    .join("");
}

/** Render Oracle text replacing `{...}` mana/tap symbols with inline pips. */
export function renderOracleHtml(text) {
  if (!text) return "";
  return escapeHtml(text).replace(/\{([^}]+)\}/g, (_, sym) => {
    return `<span class="mana-pip mana-inline ${pipClass(sym)}" title="{${sym}}">${pipDisplay(sym)}</span>`;
  });
}

/** Color identity accent class for a card frame. */
export function cardColorClass(card) {
  if (card.hidden) return "frame-hidden";
  if (card.isLand) return "frame-land";
  const cols = Array.isArray(card.colors) ? card.colors : [];
  if (cols.length > 1) return "frame-multi";
  if (cols.length === 1) return `frame-${cols[0]}`;
  if (card.isArtifact) return "frame-artifact";
  return "frame-colorless";
}

/** Parse a text deck list (`N Card Name`, `Nx Card Name`, `#` comments, `Deck` / `Sideboard`). */
export function parseDeckListText(text) {
  const lines = String(text || "").split(/\r?\n/);
  const main = [];
  const sideboard = [];
  let inSideboard = false;
  for (let i = 0; i < lines.length; i++) {
    const raw = lines[i].trim();
    if (!raw || raw.startsWith("#")) continue;
    const lower = raw.toLowerCase();
    if (lower === "sideboard") {
      inSideboard = true;
      continue;
    }
    if (lower === "deck") {
      inSideboard = false;
      continue;
    }
    const m = raw.match(/^(\d+)(?:[xX])?\s+(.+)$/);
    let count = 1;
    let name = raw;
    if (m) {
      count = parseInt(m[1], 10);
      name = m[2].trim();
    }
    if (!Number.isFinite(count) || count < 1) {
      return { error: `Line ${i + 1}: copy count must be at least 1` };
    }
    const target = inSideboard ? sideboard : main;
    for (let k = 0; k < count; k++) target.push(name);
  }
  if (main.length === 0) {
    return { error: "Deck list is empty" };
  }
  return { main, sideboard };
}

/** Parse an `mtg-demo` script (`--flag ...` header lines + command lines). */
export function parseDemoScript(text) {
  const lines = String(text || "")
    .split(/\r?\n/)
    .map((l) => l.trim())
    .filter((l) => l.length > 0);
  const flagTokens = [];
  const commands = [];
  for (const line of lines) {
    if (line.startsWith("--")) {
      for (const tok of line.split(/\s+/)) {
        if (tok) flagTokens.push(tok);
      }
    } else {
      commands.push(line);
    }
  }
  const opts = {
    mode: "multiplayer",
    constructed: false,
    visible: false,
    norandom: false,
    seed: "20260807",
    decidesName: null,
    names: [],
    decks: [],
  };
  let modeSet = false;
  for (let i = 0; i < flagTokens.length; i++) {
    const t = flagTokens[i];
    if (t === "--auto") { opts.mode = "auto"; modeSet = true; }
    else if (t === "--interactive") { opts.mode = "interactive"; modeSet = true; }
    else if (t === "--multiplayer") { opts.mode = "multiplayer"; modeSet = true; }
    else if (t === "--constructed") opts.constructed = true;
    else if (t === "--visible") opts.visible = true;
    else if (t === "--norandom") opts.norandom = true;
    else if (t === "--check") { if (!modeSet) opts.mode = "multiplayer"; }
    else if (t === "--seed" && i + 1 < flagTokens.length) opts.seed = flagTokens[++i];
    else if (t === "--decides" && i + 1 < flagTokens.length) opts.decidesName = flagTokens[++i];
    else if (t === "--name" && i + 1 < flagTokens.length) opts.names.push(flagTokens[++i]);
    else if (t === "--deck" && i + 1 < flagTokens.length) opts.decks.push(flagTokens[++i]);
    else if (t === "--fuel" && i + 1 < flagTokens.length) i++;
  }
  return { opts, commands };
}
