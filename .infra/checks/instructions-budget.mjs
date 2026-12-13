// Role: the instruction budget (FUNCTIONS.md F22): what a session pays to read before it starts, which is every
//   instruction file the harness loads and every file they import, measured in bytes, lines and an estimate of
//   tokens, and held to a budget where the repository sets one. Taken from Research_OS's role-file budget
//   (src/budget.mjs at 1291ee1), which counts rules for one role file; this counts bytes for the session.
// Contract: config `"instructions-budget": { files = ["CLAUDE.md", "AGENTS.md"], budget: { bytes, tokens, lines },
//   fail = false, depth = 5 }`. Runs unless infra.json sets it to false (kit 0.13.0). Each listed file that
//   exists is read, then each `@path` it imports (outside code spans and fenced blocks, resolved against the
//   importing file's directory, as kit/checks/instructions.mjs reads them), to `depth` hops, each file
//   counted once. The summary is the reading: files, bytes, lines, and tokens estimated as bytes / 4 (a
//   reading, never a measure: a tokenizer's count differs by text and model). Over any budget set is a
//   warning, listing each file's share; with `fail: true` here, or `budget.fail: true` at the top of
//   infra.json, it fails. An import that is missing, or outside the tree (`~/`, an absolute path, `..` past
//   the root), is a warning and is not counted. No budget, no failure: the check then only reads.
// Invariant: read-only.
import { existsSync, statSync } from "node:fs";
import { dirname, join, normalize, isAbsolute, sep } from "node:path";
import { result, readFileSync } from "../lib/core.mjs";
import { imports } from "./instructions.mjs";

export const DEFAULT_FILES = ["CLAUDE.md", "AGENTS.md"];
export const tokensOf = (bytes) => Math.ceil(bytes / 4);

/** Every file a session loads from these roots, in reading order, with what could not be counted. */
export function loaded(root, files = DEFAULT_FILES, depth = 5) {
  const seen = new Set(), out = [], skipped = [];
  const visit = (rel, hops, from) => {
    const p = normalize(rel);
    if (seen.has(p)) return;
    if (isAbsolute(p) || p === ".." || p.startsWith(".." + sep)) { skipped.push(`${from} imports @${rel}, outside the tree: not counted`); return; }
    const abs = join(root, p);
    if (!existsSync(abs) || statSync(abs).isDirectory()) { if (from) skipped.push(`${from} imports @${rel}, which is missing`); return; }
    seen.add(p);
    const buf = readFileSync(abs);
    const text = buf.toString("utf8");
    out.push({ file: p, bytes: buf.length, lines: text.split("\n").length - (text.endsWith("\n") ? 1 : 0), from: from || null });
    if (hops >= depth) { if (imports(text).length) skipped.push(`${p} imports past ${depth} hops: not followed`); return; }
    for (const imp of imports(text)) {
      if (imp.startsWith("~")) { skipped.push(`${p} imports @${imp}, outside the tree: not counted`); continue; }
      visit(join(dirname(p), imp), hops + 1, p);
    }
  };
  for (const f of files) visit(f, 0, null);
  return { files: out, skipped };
}

export default function instructionsBudget(root, cfg = {}, opts = {}) {
  const { files, skipped } = loaded(root, cfg.files || DEFAULT_FILES, cfg.depth ?? 5);
  const bytes = files.reduce((s, f) => s + f.bytes, 0), lines = files.reduce((s, f) => s + f.lines, 0), tokens = tokensOf(bytes);
  const summary = files.length ? `${files.length} files, ${bytes} bytes, ${lines} lines, ~${tokens} tokens` : `no instruction file (${(cfg.files || DEFAULT_FILES).join(", ")})`;
  const b = cfg.budget || {}, over = [];
  if (typeof b.bytes === "number" && bytes > b.bytes) over.push(`${bytes} bytes > ${b.bytes}`);
  if (typeof b.tokens === "number" && tokens > b.tokens) over.push(`~${tokens} tokens > ${b.tokens}`);
  if (typeof b.lines === "number" && lines > b.lines) over.push(`${lines} lines > ${b.lines}`);
  const warnings = [...skipped], fails = [];
  if (over.length) {
    const msg = `over the instruction budget: ${over.join("; ")}. Each file: ${files.map((f) => `${f.file} ${f.bytes} B`).join(", ")}`;
    const fail = cfg.fail === true || opts.config?.budget?.fail === true;
    (fail ? fails : warnings).push(msg);
  }
  const r = result("instructions-budget", fails, summary, warnings);
  r.reading = { files, bytes, lines, tokens };
  return r;
}
