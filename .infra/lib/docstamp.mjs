// Role: anchors, hashes and the stamp lock for the document graph's staleness rule (FUNCTIONS.md F10).
// Contract: anchorText(content, path, frag) returns the text an anchor names: the whole file, or with frag
//   `§Heading` one section, to the next heading of the same or higher level (`§preamble`: the text before
//   the first `## `); Markdown is read as prose, with HTML comments, citations (`[@key]`) and
//   `[needs citation]` marks stripped, so a citation pass does not move it. hash(text) is the first 16 hex
//   of sha256 over whitespace-normalized text. readLock/writeLock read and write `{ dependent: { anchor:
//   hash } }` with sorted keys. After A-Viable-Fork/A_Thermodynamic_Trap scripts/depgraph.py (2026-11-21).
// Invariant: pure apart from readLock and writeLock, which touch only the lock file.
import { createHash } from "node:crypto";
import { existsSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { readFileSync } from "./core.mjs";

const COMMENT = /<!--[\s\S]*?-->/g;
const CITATION = /\s*\[(?:[^[\]]*?@[\w:.-]+[^[\]]*|needs citation)\]/g;
export const prose = (t) => t.replace(COMMENT, "").replace(CITATION, "");
const esc = (s) => s.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");

export function section(text, heading) {
  if (heading === "preamble") return text.split(/^## /m)[0];
  const m = text.match(new RegExp(`^(#+) ${esc(heading)}\\s*$`, "m"));
  if (!m) return null;
  const rest = text.slice(m.index + m[0].length);
  const end = rest.search(new RegExp(`^#{1,${m[1].length}} `, "m"));
  return end < 0 ? rest : rest.slice(0, end);
}

export function split(anchor) {
  const i = anchor.indexOf("#");
  return i < 0 ? [anchor, ""] : [anchor.slice(0, i), anchor.slice(i + 1)];
}

export function anchorText(content, path, frag = "") {
  const md = path.endsWith(".md");
  if (!frag) return md ? prose(content) : content;
  if (frag.startsWith("§")) { const s = section(content, frag.slice(1)); return s == null ? null : md ? prose(s) : s; }
  return null;
}

export const hash = (t) => createHash("sha256").update(t.replace(/\s+/g, " ").trim()).digest("hex").slice(0, 16);

export function anchorHash(root, anchor) {
  const [path, frag] = split(anchor);
  if (!existsSync(join(root, path))) return null;
  const t = anchorText(readFileSync(join(root, path), "utf8"), path, frag);
  return t == null ? null : hash(t);
}

export const readLock = (file) => (existsSync(file) ? JSON.parse(readFileSync(file, "utf8")) : {});
export function writeLock(file, lock) {
  const out = {};
  for (const d of Object.keys(lock).sort()) out[d] = Object.fromEntries(Object.entries(lock[d]).sort(([a], [b]) => (a < b ? -1 : 1)));
  writeFileSync(file, JSON.stringify(out, null, 1) + "\n");
}
