// Role: converts the lock and pin files the repositories already keep into one pin lock (lib/pins.mjs,
//   pins/1), for the pins check. The shapes are those the 2026-12-09 candidates report (section 1.2) lists.
// Contract: `node .infra/tools/pins-convert.mjs [--root DIR] [--owner OWNER] [--repo KEY=owner/name]...
//   [--from PREFIX] [--hash] [--out FILE] INPUT...`, run from the repository root (or --root). Each INPUT
//   is a path relative to the root; its shape is detected from its keys:
//     substrate   the epistack substrate lock (Physics upstream/lock.json, Lineage and Geist
//                 substrate.lock.json, the kit's infra.lock.json): upstream, commit_hash, extraction,
//                 extracted_files, divergences. Copies sit under extraction.vendor_root; --from PREFIX
//                 names the directory they come from upstream (kit/ for infra.lock.json).
//     engine      bg3-mod engine.lock.json: upstream, commit_hash, vendor_root, source_dir, files.
//     pin         Physics upstream/math_map/PIN.json: repo, commit, commit_date, files; copies sit beside it.
//     imports     Philosophy imports/IMPORTS.json: imports [{ path, repo, commit, source, sha256, why }],
//                 one pin per repository and commit; path is the copy, source the path upstream.
//     atlas       Atlas corpora/atlas.lock.json (atlas-lock/1): entries, and each skew as a pin of its own.
//     named       Mise_en_Place pins.json: pins { name: { commit, ... } } and read_only { name: commit };
//                 a name is a repository name under --owner, unless --repo KEY=owner/name says otherwise.
//     upstream    Phone upstream/lock.json: upstreams (hashes of upstream files, no copies) and receipts.
//     pins/1      a lock already converted, merged as it is.
//   Prints the merged lock, or writes it to --out. --hash adds the lock's canonical hash. What a source
//   carries that pins/1 has no field for goes under each pin's extra, unread by the check. Exit 0 on
//   success, 1 when the merged lock breaks the format (the reasons print), 2 on a usage error or an input
//   of no known shape.
// Invariant: reads its inputs and writes only --out; never edits a consumer's existing lock.
import { readFileSync, writeFileSync } from "node:fs";
import { join, dirname, posix, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { FORMAT, validate, lockHash } from "../lib/pins.mjs";

const strip = (o, keys) => Object.fromEntries(Object.entries(o).filter(([k, v]) => !keys.includes(k) && v !== undefined));
const extraOf = (o, used) => { const x = strip(o, used); return Object.keys(x).length ? { extra: x } : {}; };
const dir = (p) => (p ? p.replace(/\/*$/, "/") : "");
const day = (s) => (typeof s === "string" && /^\d{4}-\d{2}-\d{2}/.test(s) ? s.slice(0, 10) : undefined);
const short = (c) => String(c).slice(0, 7);
const repoName = (u) => (u.owner && u.repo ? `${u.owner}/${u.repo}` : String(u.url || "").replace(/^.*github\.com\//, "").replace(/\.git$/, ""));

export function detect(j) {
  if (j.format === FORMAT) return "pins/1";
  if (j.format === "atlas-lock/1") return "atlas";
  if (j.commit_hash && j.extracted_files) return "substrate";
  if (j.commit_hash && j.files && j.vendor_root !== undefined) return "engine";
  if (j.repo && j.commit && j.files && typeof j.files === "object") return "pin";
  if (Array.isArray(j.imports)) return "imports";
  if (Array.isArray(j.upstreams) || Array.isArray(j.receipts)) return "upstream";
  if (j.pins && typeof j.pins === "object" && !Array.isArray(j.pins)) return "named";
  return null;
}

// One input, converted to a list of pins. `at` is the input's path relative to the root.
export function convert(j, at, o = {}) {
  const shape = detect(j);
  const id = (s) => String(s).toLowerCase().replace(/[^a-z0-9_.:-]+/g, "-").replace(/^-+|-+$/g, "");
  switch (shape) {
    case "pins/1": return j.pins;
    case "substrate": {
      const into = dir(j.extraction?.vendor_root ?? j.vendor_root ?? "");
      const from = dir(o.from || "");
      const div = new Map((j.divergences || []).map((d) => [d.file, { change: d.change, rationale: d.rationale }]));
      return [{
        id: id(j.upstream?.repo || "substrate"), repo: repoName(j.upstream || {}), commit: j.commit_hash, date: null,
        ...(day(j.acquisition_date) ? { read: day(j.acquisition_date) } : {}), ...(j.upstream?.url ? { url: j.upstream.url } : {}),
        ...(j.version ? { version: j.version } : {}), ...(j.extraction?.submodule_path ? { submodule: j.extraction.submodule_path } : {}),
        ...(into ? { into } : {}),
        paths: Object.entries(j.extracted_files).map(([p, h]) => ({ path: from + p, copy: into + p, sha256: h, ...(div.has(p) ? { diverges: div.get(p) } : {}) })),
        ...extraOf(j, ["upstream", "commit_hash", "acquisition_date", "version", "extracted_files", "divergences"]),
      }];
    }
    case "engine": {
      const into = dir(j.vendor_root), from = dir(j.source_dir);
      return [{
        id: id(j.upstream?.repo || "engine"), repo: repoName(j.upstream || {}), commit: j.commit_hash, date: null,
        ...(day(j.acquisition_date) ? { read: day(j.acquisition_date) } : {}), ...(j.upstream?.url ? { url: j.upstream.url } : {}), into,
        paths: Object.entries(j.files).map(([p, h]) => ({ path: from + p, copy: into + p, sha256: h })),
        ...extraOf(j, ["upstream", "commit_hash", "acquisition_date", "vendor_root", "source_dir", "files"]),
      }];
    }
    case "pin": {
      const here = dir(posix.dirname(at) === "." ? "" : posix.dirname(at));
      return [{
        id: id(j.repo.split("/").pop()), repo: j.repo, commit: j.commit, date: day(j.commit_date) ?? null,
        paths: Object.entries(j.files).map(([p, h]) => ({ path: p, copy: here + p, sha256: h })),
        ...extraOf(j, ["repo", "commit", "commit_date", "files"]),
      }];
    }
    case "imports": {
      const groups = new Map();
      for (const e of j.imports) { const k = `${e.repo} ${e.commit}`; groups.set(k, [...(groups.get(k) || []), e]); }
      const out = [...groups.values()].map((es) => ({
        id: id(`${es[0].repo.split("/").pop()}-${short(es[0].commit)}`), repo: es[0].repo, commit: es[0].commit, date: null,
        paths: es.map((e) => ({ path: e.source, copy: e.path, sha256: e.sha256, ...(e.why ? { note: e.why } : {}) })),
      }));
      if (j.note && out.length) out[0].extra = { note: j.note };
      return out;
    }
    case "atlas": {
      const ents = j.entries.map((e) => ({ id: id(e.id), repo: e.repo, commit: e.commit, date: e.date, ...(day(j.read) ? { read: day(j.read) } : {}),
        ...(e.role ? { role: e.role } : {}), ...extraOf(e, ["id", "repo", "commit", "date", "role"]) }));
      const skew = (j.skew || []).map((s) => {
        const region = j.entries.find((e) => e.id === s.region);
        return { id: id(`skew-${s.consumer}-${s.region}`), repo: region ? region.repo : s.region, commit: s.commit, date: null,
          extra: { consumer: s.consumer, region: s.region, lock_commit: s.lock_commit, note: s.note } };
      });
      return [...ents, ...skew];
    }
    case "named": {
      const repoOf = (k) => {
        if (o.repos?.[k]) return o.repos[k];
        if (!o.owner) throw new Error(`${at}: "${k}" names no owner; pass --owner OWNER, or --repo ${k}=owner/name`);
        return `${o.owner}/${k}`;
      };
      const out = Object.entries(j.pins).map(([k, p]) => ({ id: id(k), repo: repoOf(k), commit: p.commit, date: day(p.date) ?? null,
        ...(p.role ? { role: p.role } : {}), ...(p.status ? { status: p.status } : {}), ...(p.version ? { version: p.version } : {}),
        ...extraOf(p, ["commit", "date", "role", "status", "version"]) }));
      for (const [k, c] of Object.entries(j.read_only || {})) if (!k.startsWith("_")) out.push({ id: id(`read-only-${k}`), repo: repoOf(k), commit: c, date: null, status: "read only" });
      for (const [k, t] of Object.entries(j.targets || {})) if (!k.startsWith("_") && t !== null) throw new Error(`${at}: target "${k}" has a value of a shape this converter does not know; convert it by hand`);
      return out;
    }
    case "upstream": {
      const ups = (j.upstreams || []).map((u) => ({ id: id(u.name || u.repo), repo: u.repo, commit: u.commit, date: null, ...(day(u.acquired) ? { read: day(u.acquired) } : {}),
        ...(u.branch ? { branch: u.branch } : {}), paths: Object.entries(u.files || {}).map(([p, h]) => ({ path: p, sha256: h })),
        ...extraOf(u, ["name", "repo", "commit", "acquired", "branch", "files"]) }));
      const recs = (j.receipts || []).map((r) => ({ id: id(`receipt-${r.repo.split("/").pop()}-${short(r.commit)}`), repo: r.repo, commit: r.commit, date: day(r.date) ?? null,
        ...extraOf(r, ["repo", "commit", "date"]) }));
      return [...ups, ...recs];
    }
    default: throw Object.assign(new Error(`${at}: no known lock shape (keys: ${Object.keys(j).join(", ")})`), { usage: true });
  }
}

// Inputs merged into one lock; a repeated id takes a suffix.
export function merge(parts, { hash = false } = {}) {
  const seen = new Map();
  const pins = parts.flat().map((p) => { const n = (seen.get(p.id) || 0) + 1; seen.set(p.id, n); return n === 1 ? p : { ...p, id: `${p.id}-${n}` }; });
  const lock = { format: FORMAT, pins };
  if (hash) lock.hash = lockHash(lock);
  return lock;
}

function main(argv) {
  const o = { repos: {} }, inputs = []; let root = process.cwd(), out = null, hash = false;
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === "--root") root = resolve(argv[++i]);
    else if (a === "--owner") o.owner = argv[++i];
    else if (a === "--from") o.from = argv[++i];
    else if (a === "--out") out = argv[++i];
    else if (a === "--hash") hash = true;
    else if (a === "--repo") { const [k, v] = String(argv[++i]).split("="); if (!v) return usage(); o.repos[k] = v; }
    else if (a.startsWith("--")) return usage();
    else inputs.push(a);
  }
  if (!inputs.length) return usage();
  let lock;
  try { lock = merge(inputs.map((f) => convert(JSON.parse(readFileSync(join(root, f), "utf8")), f, o)), { hash }); }
  catch (e) { console.error(e.message); return 2; }
  const { fails, warnings } = validate(lock);
  for (const w of warnings) console.error(`warning: ${w}`);
  for (const f of fails) console.error(`FAIL ${f}`);
  const text = JSON.stringify(lock, null, 2) + "\n";
  if (out) writeFileSync(resolve(root, out), text); else process.stdout.write(text);
  return fails.length ? 1 : 0;
}
function usage() { console.error("usage: node pins-convert.mjs [--root DIR] [--owner OWNER] [--repo KEY=owner/name] [--from PREFIX] [--hash] [--out FILE] INPUT..."); return 2; }

if (process.argv[1] === fileURLToPath(import.meta.url)) process.exitCode = main(process.argv.slice(2));
