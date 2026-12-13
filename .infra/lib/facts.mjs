// Role: stated facts (FUNCTIONS.md F25): computes the values a repository declares in infra.json, and finds the
//   fact spans, literal statements and dated stamps in its text, for checks/facts.mjs and tools/facts.mjs.
// Contract: a fact spec reads one value from the tree, now or at a commit:
//   { from: PATH, count: REGEX }  the number of matches of REGEX in PATH (flags gm, so ^ and $ are per line);
//   { from: PATH, match: REGEX }  REGEX's first match in PATH: its group 1 if it has one, else the whole match;
//   { files: GLOB }               the number of files git sees that match GLOB.
//   Any spec may add `says`, a regular expression or a list of them, each stating the value in prose (group 1).
//   factValue(root, spec, rev) returns { value } or { missing: why } (the tree no longer holds what the spec
//   reads: a finding) or { error: why } (the spec itself is malformed). A value must be one line without < > " \
//   so that a span can hold it in Markdown and inside a JSON string alike.
//   spans(text) returns every span `<!-- fact:NAME -->VALUE<!-- /fact -->`, or pinned `<!-- fact:NAME@REV -->`,
//   with its line, column and offsets, skipping examples (inside backticks on their line, or a fenced block),
//   and every opening marker left unclosed on its line.
// Invariant: read-only.
import { execFileSync } from "node:child_process";
import { existsSync } from "node:fs";
import { join } from "node:path";
import { glob, readFileSync } from "./core.mjs";

export const SAFE = /^[^\n<>"\\]+$/;
const OPEN = "<!-- fact:";
const SPAN = /<!-- fact:([A-Za-z0-9_.-]+)(?:@([^\s<>]+))? -->([^\n<]*?)<!-- \/fact -->/g;

const git = (root, args) => {
  try { return execFileSync("git", args, { cwd: root, stdio: ["ignore", "pipe", "ignore"], maxBuffer: 1 << 28 }).toString(); }
  catch { return null; }
};
export const isCommit = (root, rev) => /^[0-9a-f]{7,40}$/.test(rev) && git(root, ["cat-file", "-e", `${rev}^{commit}`]) !== null;

function regex(src, flags, what) {
  try { return { re: new RegExp(src, flags) }; } catch (e) { return { error: `${what} is not a regular expression (${e.message})` }; }
}

// The file a spec reads, from the working tree or, with rev, from git at that commit.
function source(root, path, rev) {
  if (rev) { const t = git(root, ["show", `${rev}:${path}`]); return t === null ? { missing: `${path} is absent at ${rev}` } : { text: t }; }
  return existsSync(join(root, path)) ? { text: readFileSync(join(root, path), "utf8") } : { missing: `${path} is missing` };
}

export const saysList = (spec) => (spec.says === undefined ? [] : Array.isArray(spec.says) ? spec.says : [spec.says]);

export function specError(spec) {
  if (!spec || typeof spec !== "object" || Array.isArray(spec)) return "a fact is an object: { from, count } or { from, match } or { files }";
  const kinds = ["count", "match", "files"].filter((k) => spec[k] !== undefined);
  if (kinds.length !== 1) return `give exactly one of count, match or files (found ${kinds.join(", ") || "none"})`;
  if (kinds[0] === "files") { if (typeof spec.files !== "string" || !spec.files) return "files is a glob"; return spec.from !== undefined ? "files takes no from" : null; }
  if (typeof spec.from !== "string" || !spec.from) return `${kinds[0]} needs from, the path it reads`;
  if (typeof spec[kinds[0]] !== "string" || !spec[kinds[0]]) return `${kinds[0]} is a regular expression, as a string`;
  const r = regex(spec[kinds[0]], "gm", kinds[0]);
  if (r.error) return r.error;
  if (spec.says !== undefined) {
    const list = Array.isArray(spec.says) ? spec.says : [spec.says];
    if (!list.length || !list.every((x) => typeof x === "string" && x)) return "says is a regular expression, or a list of them, as strings";
    for (const x of list) { const s = regex(x, "g", "says"); if (s.error) return s.error; }
  }
  return null;
}

export function factValue(root, spec, rev = null) {
  const bad = specError(spec);
  if (bad) return { error: bad };
  let value;
  if (spec.files !== undefined) {
    const list = rev ? git(root, ["ls-tree", "-r", "--name-only", rev]) : git(root, ["ls-files", "-z", "--cached", "--others", "--exclude-standard"]);
    if (list === null) return { missing: `git could not list files${rev ? ` at ${rev}` : ""}` };
    const re = glob(spec.files);
    const files = new Set(list.split(rev ? "\n" : "\0").filter((f) => f && re.test(f) && (rev || existsSync(join(root, f)))));
    value = String(files.size);
  } else {
    const s = source(root, spec.from, rev);
    if (s.missing) return { missing: s.missing };
    if (spec.count !== undefined) value = String([...s.text.matchAll(new RegExp(spec.count, "gm"))].length);
    else {
      const m = s.text.match(new RegExp(spec.match, "m"));
      if (!m) return { missing: `${spec.from} has no match for ${spec.match}` };
      value = m[1] !== undefined ? m[1] : m[0];
    }
  }
  if (!SAFE.test(value)) return { missing: `its value ${JSON.stringify(value)} cannot sit in a span (one line, none of < > " \\)` };
  return { value };
}

// Ranges of a line that sit between backticks, where a span is an example, not a span.
function codeRanges(line) {
  const out = [];
  let i = line.indexOf("`");
  while (i >= 0) { const j = line.indexOf("`", i + 1); if (j < 0) break; out.push([i, j]); i = line.indexOf("`", j + 1); }
  return out;
}

export function spans(text, path = "") {
  const found = [], unclosed = [];
  const md = /\.md$/.test(path);
  let off = 0, fenced = false, n = 0;
  for (const line of text.split("\n")) {
    n++;
    if (md && /^\s*(```|~~~)/.test(line)) { fenced = !fenced; off += line.length + 1; continue; }
    if (!fenced && line.includes(OPEN)) {
      const code = codeRanges(line), inCode = (c) => code.some(([a, b]) => c > a && c < b);
      const covered = [];
      for (const m of line.matchAll(SPAN)) {
        covered.push([m.index, m.index + m[0].length]);
        if (inCode(m.index)) continue;
        const vAt = m.index + m[0].indexOf(" -->") + 4;
        found.push({ name: m[1], rev: m[2] || null, value: m[3], line: n, col: m.index + 1, start: off + vAt, end: off + vAt + m[3].length, from: off + m.index, to: off + m.index + m[0].length });
      }
      let k = line.indexOf(OPEN);
      while (k >= 0) {
        if (!inCode(k) && !covered.some(([a, b]) => k >= a && k < b)) unclosed.push({ line: n, col: k + 1 });
        k = line.indexOf(OPEN, k + 1);
      }
    }
    off += line.length + 1;
  }
  return { found, unclosed };
}

// The text with every span (live or pinned) blanked to spaces, so a literal check never reads inside one.
export function masked(text, found) {
  let out = "", at = 0;
  for (const s of [...found].sort((a, b) => a.from - b.from)) { out += text.slice(at, s.from) + " ".repeat(s.to - s.from); at = s.to; }
  return out + text.slice(at);
}

export const lineCol = (text, i) => { const before = text.slice(0, i); const l = before.split("\n"); return [l.length, l[l.length - 1].length + 1]; };
