// Role: reads GitHub Actions workflows without a YAML dependency, for the local-ci check (FUNCTIONS.md F1).
// Contract: parseYaml(text) returns the document as plain objects, arrays and strings, for the block subset
//   workflows use: mappings, sequences (including `- key: value` items), literal and folded block scalars
//   with chomping, single- and double-quoted scalars, flow sequences of scalars, comments, and plain scalars
//   continued on deeper lines. Scalars stay strings. It throws, naming the line, on what it does not read:
//   tabs in indentation, anchors, aliases, tags, flow mappings other than `{}`, and a second document.
//   steps(workflow) lists each job's steps as { job, index, name, run, uses, if, shell, env, cwd }, with
//   the workflow's, job's and step's `env` merged and `defaults.run` applied.
// Invariant: pure; no file access.

const err = (n, msg) => { throw new Error(`line ${n}: ${msg}`); };
const indentOf = (s) => s.match(/^ */)[0].length;

// Drops a comment: `#` at the start or after a space, outside quotes.
function stripComment(s) {
  let q = null;
  for (let i = 0; i < s.length; i++) {
    const c = s[i];
    if (q) { if (c === q) { if (q === "'" && s[i + 1] === "'") i++; else q = null; } else if (c === "\\" && q === '"') i++; continue; }
    if ((c === '"' || c === "'") && (i === 0 || /[\s\[,:]/.test(s[i - 1]))) q = c;
    else if (c === "#" && (i === 0 || /\s/.test(s[i - 1]))) return s.slice(0, i).trimEnd();
  }
  return s.trimEnd();
}

function unquote(s, n) {
  if (s.startsWith('"')) {
    if (!s.endsWith('"') || s.length < 2) err(n, "unterminated double-quoted scalar");
    return s.slice(1, -1).replace(/\\(["\\\/bfnrt]|u[0-9a-fA-F]{4})/g, (_, e) => ({ b: "\b", f: "\f", n: "\n", r: "\r", t: "\t" }[e] ?? (e[0] === "u" ? String.fromCharCode(parseInt(e.slice(1), 16)) : e)));
  }
  if (s.startsWith("'")) { if (!s.endsWith("'") || s.length < 2) err(n, "unterminated single-quoted scalar"); return s.slice(1, -1).replace(/''/g, "'"); }
  return s;
}

function scalar(s, n) {
  s = s.trim();
  if (/^[&*!]/.test(s)) err(n, "anchors, aliases and tags are not read");
  if (s === "{}") return {};
  if (s.startsWith("{")) err(n, "flow mappings are not read");
  if (s.startsWith("[")) {
    if (!s.endsWith("]")) err(n, "a flow sequence must close on its line");
    const body = s.slice(1, -1).trim(), items = [];
    if (!body) return items;
    let cur = "", q = null;
    for (const c of body) {
      if (q) { cur += c; if (c === q) q = null; continue; }
      if (c === '"' || c === "'") { q = c; cur += c; continue; }
      if (c === "[" || c === "{") err(n, "nested flow collections are not read");
      if (c === ",") { items.push(unquote(cur.trim(), n)); cur = ""; continue; }
      cur += c;
    }
    if (cur.trim()) items.push(unquote(cur.trim(), n));
    return items;
  }
  return unquote(s, n);
}

const KEY = /^("(?:[^"\\]|\\.)*"|'(?:[^']|'')*'|[^\s#'"\-?:][^:]*?|-[^\s:][^:]*?)\s*:(?:\s+(.*))?$/;

export function parseYaml(text) {
  const lines = text.replace(/^﻿/, "").split(/\r?\n/).map((raw, k) => ({ raw, n: k + 1 }));
  for (const l of lines) {
    if (/^\t| \t/.test(l.raw.match(/^[ \t]*/)[0])) err(l.n, "tabs in indentation");
    if (l.raw === "---" && l.n > 1 && lines.slice(0, l.n - 1).some((x) => stripComment(x.raw).trim())) err(l.n, "a second document");
  }
  let i = 0;
  const blank = (l) => stripComment(l.raw).trim() === "" || l.raw === "---";
  const next = () => { while (i < lines.length && blank(lines[i])) i++; return lines[i]; };
  const content = (l) => stripComment(l.raw.slice(indentOf(l.raw)));
  const isItem = (t) => t === "-" || t.startsWith("- ");

  function node(min) {
    const l = next();
    if (!l || indentOf(l.raw) < min) return null;
    return isItem(content(l)) ? seq(indentOf(l.raw)) : map(indentOf(l.raw));
  }

  function block(header, k, n) {
    const m = header.match(/^([|>])([+-]?)(\d?)([+-]?)$/);
    if (!m) err(n, `block scalar header ${header}`);
    const chomp = m[2] || m[4], fold = m[1] === ">";
    const body = [];
    while (i < lines.length && (lines[i].raw.trim() === "" || indentOf(lines[i].raw) > k)) body.push(lines[i++].raw);
    while (body.length && body[body.length - 1].trim() === "" && chomp !== "+") body.pop();
    const first = body.find((x) => x.trim() !== "");
    const at = m[3] ? k + Number(m[3]) : first ? indentOf(first) : k + 1;
    const rows = body.map((x) => x.slice(Math.min(at, indentOf(x))));
    let s;
    if (fold) {
      s = "";
      rows.forEach((r, j) => { s += j === 0 ? r : r === "" ? "\n" : rows[j - 1] === "" || /^\s/.test(r) ? r : " " + r; });
    } else s = rows.join("\n");
    return chomp === "-" ? s : s + (rows.length ? "\n" : "");
  }

  function value(rest, k, n) {
    rest = rest.trim();
    if (/^[|>]/.test(rest)) { i++; return block(rest, k, n); }
    if (rest === "") {
      i++;
      const l = next();
      if (l && indentOf(l.raw) === k && isItem(content(l))) return seq(k);
      return node(k + 1);
    }
    i++;
    let s = rest;
    if (!/^["'\[{]/.test(s)) while (true) { const l = next(); if (!l || indentOf(l.raw) <= k) break; s += " " + content(l).trim(); i++; }
    return scalar(s, n);
  }

  function map(k) {
    const out = {};
    while (true) {
      const l = next();
      if (!l || indentOf(l.raw) !== k) break;
      const t = content(l);
      if (isItem(t)) break;
      const m = t.match(KEY);
      if (!m) err(l.n, `expected a key: ${t.slice(0, 40)}`);
      const key = unquote(m[1], l.n);
      if (key in out) err(l.n, `duplicate key ${key}`);
      out[key] = value(m[2] || "", k, l.n);
    }
    return out;
  }

  function seq(k) {
    const out = [];
    while (true) {
      const l = next();
      if (!l || indentOf(l.raw) !== k) break;
      const t = content(l);
      if (!isItem(t)) break;
      const rest = t === "-" ? "" : t.slice(2);
      if (rest.trim() === "") { i++; out.push(node(k + 1)); continue; }
      const off = k + 2 + (rest.length - rest.trimStart().length);
      if (KEY.test(rest.trimStart()) && !/^["'\[]/.test(rest.trimStart()) || /^("[^"]*"|'[^']*')\s*:(\s|$)/.test(rest.trimStart())) {
        lines[i] = { raw: " ".repeat(off) + rest.trimStart(), n: l.n };
        out.push(map(off));
      } else out.push(value(rest, k, l.n));
    }
    return out;
  }

  const doc = node(0);
  const left = next();
  if (left) err(left.n, "text the reader did not place (check its indentation)");
  return doc;
}

const strs = (o) => Object.fromEntries(Object.entries(o && typeof o === "object" ? o : {}).map(([k, v]) => [k, String(v)]));

/** The steps of every job, in order, with what a local run needs of each. */
export function steps(wf) {
  if (!wf || typeof wf !== "object" || !wf.jobs || typeof wf.jobs !== "object") throw new Error("no jobs");
  const out = [];
  for (const [job, j] of Object.entries(wf.jobs)) {
    const d = { ...(wf.defaults?.run || {}), ...(j?.defaults?.run || {}) };
    (Array.isArray(j?.steps) ? j.steps : []).forEach((s, index) => {
      out.push({ job, jobName: j.name || job, runsOn: String(j["runs-on"] ?? ""), container: j.container !== undefined || j.services !== undefined, matrix: !!j.strategy?.matrix,
        jobIf: j.if ?? null, index, name: s?.name ?? null, run: s?.run ?? null, uses: s?.uses ?? null, if: s?.if ?? null,
        shell: s?.shell ?? d.shell ?? null, cwd: s?.["working-directory"] ?? d["working-directory"] ?? null,
        env: { ...strs(wf.env), ...strs(j?.env), ...strs(s?.env) } });
    });
  }
  return out;
}
