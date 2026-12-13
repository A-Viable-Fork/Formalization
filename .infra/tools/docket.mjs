// Role: builds a ruling docket (FUNCTIONS.md F23): one HTML page of cards, each a decision held for a person (the
//   question, the text as it stands with links at a commit, the options, the receipts), published as a claude.ai
//   artifact whose `rulings` collection holds the person's choices. A repository keeps its cards and its applied
//   record; the page, the card loader and the card checks are the kit's.
// Contract: node .infra/tools/docket.mjs --cards PATH --out PATH [--applied PATH] [--form plain|threads]
//     [--title T] [--search TEXT] [--name NAME] [--snapshot-key KEY] [--doctype] [--json js|python]
//     [--root DIR] [--commit SHA] [--date YYYY-MM-DD] [--against LIVE.html] [--config FILE]
//   --cards is a file `{ thread, cards: [...] }` (Mise_en_Place's shape), whose cards are written as they are,
//   or a directory of such files, one per thread (The_Race's shape, after A_Thermodynamic_Trap's): files are
//   read in descending name order, and each card takes its file's `thread` when it names none and gets empty
//   `now` and `receipts` when it lacks them. --applied defaults to `applied.json` beside the cards file or
//   directory, and may be absent. The page's data block is `{ repo, generated, items, applied }`: repo is
//   --commit or HEAD of --root (default the working directory), generated is --date or today's local date.
//   --form picks the page: `plain`, the Trap's page at 4eb4ece; `threads`, The_Race's at 588ce75, which adds
//   the thread picker and the `cards` collection threads write to live (kit/templates/docket/, where each
//   template's source and hash are recorded in the repository map). --title (default "Ruling Docket") is the
//   title and heading; --search adds a `claude:search` meta line; --name (default the root's directory name)
//   is the repository named in the footer; --snapshot-key (default "repo") names the repository in each
//   saved ruling's snapshot; --doctype opens the page with `<!DOCTYPE html>`; --json python writes the data
//   block as Python's json.dumps(ensure_ascii=False) would, for a page built until now by a Python script.
//   --config FILE gives any of these as JSON keys (cards, out, applied, form, title, search, name,
//   snapshotKey, doctype, json, root, commit, date, against); a flag given on the command line wins.
//   Exits 1, writing nothing, on a card without id, title, question or options, or a card id used twice;
//   with --against, when a saved copy of the live page holds a card the build lacks. Exit 2 on bad usage.
// Invariant: read-only except --out. The cards are data; their text is the repository's, and the page shows it
//   as written.
import { readFileSync, writeFileSync, existsSync, statSync, readdirSync } from "node:fs";
import { join, dirname, resolve, basename } from "node:path";
import { fileURLToPath } from "node:url";
import { execFileSync } from "node:child_process";

const HERE = dirname(fileURLToPath(import.meta.url));
export const TEMPLATES = join(HERE, "..", "templates", "docket");
export const FORMS = ["plain", "threads"];

const escHtml = (s) => String(s).replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");
const escAttr = (s) => escHtml(s).replace(/"/g, "&quot;");
const escJs = (s) => String(s).replace(/\\/g, "\\\\").replace(/'/g, "\\'").replace(/\n/g, "\\n").replace(/</g, "\\u003c");

// Python's json.dumps(x, ensure_ascii=False): ", " and ": " between items, strings escaped as JSON.stringify
// escapes them (both escape only the quote, the backslash and control characters when ASCII is not forced).
export function pyDumps(v) {
  if (v === null || typeof v !== "object") return JSON.stringify(v);
  if (Array.isArray(v)) return "[" + v.map(pyDumps).join(", ") + "]";
  return "{" + Object.entries(v).map(([k, x]) => JSON.stringify(k) + ": " + pyDumps(x)).join(", ") + "}";
}

const empty = (x) => x === undefined || x === null || x === "" || x === false || x === 0 || (Array.isArray(x) && x.length === 0) || (typeof x === "object" && !Array.isArray(x) && Object.keys(x).length === 0);

/** The cards and the problems with them, from a file (cards as written) or a directory (one file per thread). */
export function loadCards(path) {
  const errors = [];
  if (!existsSync(path)) return { items: [], errors: [`${path}: no such file or directory`], dir: false };
  const dir = statSync(path).isDirectory();
  let items = [];
  if (!dir) {
    const doc = JSON.parse(readFileSync(path, "utf8"));
    if (!doc || !Array.isArray(doc.cards)) return { items: [], errors: [`${path}: expected { thread, cards: [...] }`], dir };
    items = doc.cards;
    for (const c of items) {
      const missing = ["id", "title", "question", "options"].filter((k) => empty(c?.[k]));
      if (missing.length) errors.push(`${basename(path)}: card ${c?.id ?? "?"} lacks ${missing.join(", ")}`);
    }
  } else {
    const files = readdirSync(path).filter((f) => f.endsWith(".json")).sort().reverse();
    for (const f of files) {
      const doc = JSON.parse(readFileSync(join(path, f), "utf8"));
      if (!doc || !Array.isArray(doc.cards)) { errors.push(`${f}: expected { thread, cards: [...] }`); continue; }
      for (const raw of doc.cards) {
        const c = { ...raw };
        c.thread = c.thread || doc.thread;
        if (!c.thread) errors.push(`${f}: card ${c.id ?? "?"} has no thread, and neither has its file`);
        const missing = ["id", "title", "question", "options"].filter((k) => empty(c[k]));
        if (missing.length) errors.push(`${f}: card ${c.id ?? "?"} lacks ${missing.join(", ")}`);
        if (!("now" in c)) c.now = [];
        if (!("receipts" in c)) c.receipts = [];
        items.push(c);
      }
    }
  }
  const seen = new Set(), dup = [];
  for (const c of items) { if (seen.has(c?.id)) dup.push(c.id); seen.add(c?.id); }
  if (dup.length) errors.push("duplicate card ids: " + dup.join(", "));
  return { items, errors, dir };
}

/** The page, as a string. */
export function render({ items, applied = {}, repo, generated, form = "plain", title = "Ruling Docket", search, name, snapshotKey = "repo", doctype = false, json = "js" }) {
  if (!FORMS.includes(form)) throw new Error(`form is one of ${FORMS.join(", ")}`);
  if (!/^[A-Za-z_$][\w$]*$/.test(snapshotKey)) throw new Error("snapshot-key is a JavaScript identifier");
  const fill = (t) => t
    .replace("{{docket:doctype}}", () => (doctype ? "<!DOCTYPE html>\n" : ""))
    .replace("{{docket:head_extra}}", () => (search ? `\n<meta name="claude:search" content="${escAttr(search)}">` : ""))
    .replaceAll("{{docket:title}}", () => escHtml(title))
    .replace("{{docket:snapshot_key}}", () => snapshotKey)
    .replace("{{docket:name}}", () => escJs(name));
  const head = fill(readFileSync(join(TEMPLATES, `${form}-head.html`), "utf8"));
  const tail = fill(readFileSync(join(TEMPLATES, `${form}-tail.html`), "utf8"));
  const data = { repo, generated, items, applied };
  const js = (json === "python" ? pyDumps(data) : JSON.stringify(data)).replace(/</g, "\\u003c");
  return head + '<script type="application/json" id="data">' + js + "</script>" + tail;
}

/** Card ids a saved live page holds that the build lacks. */
export function lostAgainst(live, items) {
  const m = live.match(/<script type="application\/json" id="data">([\s\S]*?)<\/script>/);
  if (!m) throw new Error("the live page has no data block");
  const have = new Set(items.map((i) => i.id));
  return JSON.parse(m[1]).items.map((i) => i.id).filter((id) => !have.has(id));
}

const localDate = () => new Date().toLocaleDateString("en-CA");

export function build(o) {
  const cards = resolve(o.cards);
  const { items, errors } = loadCards(cards);
  if (errors.length) return { ok: false, errors };
  const appliedPath = o.applied ? resolve(o.applied) : join(dirname(cards), "applied.json");
  const applied = existsSync(appliedPath) ? JSON.parse(readFileSync(appliedPath, "utf8")) : {};
  const root = resolve(o.root || ".");
  const repo = o.commit || execFileSync("git", ["-C", root, "rev-parse", "HEAD"], { encoding: "utf8" }).trim();
  if (o.against) {
    const lost = lostAgainst(readFileSync(resolve(o.against), "utf8"), items);
    if (lost.length) return { ok: false, errors: ["the live page has cards this build lacks: " + lost.join(", ")] };
  }
  const page = render({ ...o, items, applied, repo, generated: o.date || localDate(), name: o.name ?? basename(root) });
  return { ok: true, page, items };
}

const FLAGS = { "--cards": "cards", "--out": "out", "--applied": "applied", "--form": "form", "--title": "title", "--search": "search",
  "--name": "name", "--snapshot-key": "snapshotKey", "--json": "json", "--root": "root", "--commit": "commit", "--date": "date", "--against": "against", "--config": "config" };

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const a = process.argv.slice(2), cli = {};
  for (let i = 0; i < a.length; i++) {
    if (a[i] === "--doctype") cli.doctype = true;
    else if (FLAGS[a[i]] && i + 1 < a.length) cli[FLAGS[a[i++]]] = a[i];
    else { console.error(`docket: unknown or incomplete argument ${a[i]}`); process.exit(2); }
  }
  const o = { ...(cli.config ? JSON.parse(readFileSync(resolve(cli.config), "utf8")) : {}), ...cli };
  if (!o.cards || !o.out) { console.error("usage: node .infra/tools/docket.mjs --cards PATH --out PATH [options]; see the header"); process.exit(2); }
  let r;
  try { r = build(o); } catch (e) { console.error(`docket: ${e.message}`); process.exit(2); }
  if (!r.ok) { for (const e of r.errors) console.error(e); process.exit(1); }
  writeFileSync(resolve(o.out), r.page);
  console.log(`${r.items.length} cards -> ${o.out}`);
}
