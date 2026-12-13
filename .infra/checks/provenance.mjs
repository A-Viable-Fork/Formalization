// Role: keeps landed sources verbatim. Each provenance manifest lists the files beside it with url, fetch
//   date, sha256 and rights; every file in that directory is listed; every hash matches.
// Contract: config `provenance: { manifests: [globs], pace_ms, timeout_ms }` (default `**/PROVENANCE.json`). Manifest shape:
//   `{ files: [{ path, work, url, fetched, sha256, rights }] }`, paths relative to the repository root.
//   --online fetches each distinct url once per run, in order, waiting `pace_ms` (default 800) between
//   fetches and up to `timeout_ms` (default 30000) for each, so a registry's rate limit is not provoked by the
//   check itself. Only a reply of 200 is compared: a hash that differs then is drift ("upstream now differs"),
//   while any other status, a timeout or a network error is a failed fetch ("fetch failed"), reported apart
//   and never as drift. Both are warnings, never a failure or a repair (0.11.0; 0.10.0 fetched every row and
//   read a 429 page's bytes as drift). A hash-only row (`landed: false`) records a source read but not held,
//   because its rights are unstated or forbid a copy: `{ landed: false, work, url, fetched, sha256, rights, reason }`, with no path. Offline it
//   is checked for its fields only; --online fetches the url and compares the hash, warning on drift
//   (FUNCTIONS.md section 5, item 3).
// Invariant: read-only. Generalized from A-Viable-Fork/tutor scripts/check-provenance.mjs (1908c47).
import { readdirSync, existsSync } from "node:fs";
import { dirname, join, posix } from "node:path";
import { listFiles, read, result, sha256, readFileSync } from "../lib/core.mjs";

const REQUIRED = ["path", "work", "url", "fetched", "sha256", "rights"];
const HASH_ONLY = ["work", "url", "fetched", "sha256", "rights", "reason"];
// One fetch per distinct url in a run, paced: returns { status, hash } or { error }.
function fetcher(cfg) {
  const pace = Number.isFinite(cfg.pace_ms) ? cfg.pace_ms : 800, timeout = Number.isFinite(cfg.timeout_ms) ? cfg.timeout_ms : 30000;
  const seen = new Map(); let last = 0;
  return (url) => {
    if (!seen.has(url)) seen.set(url, (async () => {
      const wait = last + pace - Date.now(); if (last && wait > 0) await new Promise((r) => setTimeout(r, wait));
      try {
        const r = await fetch(url, { signal: AbortSignal.timeout(timeout) });
        const body = Buffer.from(await r.arrayBuffer());
        return r.status === 200 ? { status: 200, hash: sha256(body) } : { error: `HTTP ${r.status}` };
      } catch (e) { return { error: e.name === "TimeoutError" ? `no reply in ${timeout} ms` : e.cause?.code || e.message }; }
      finally { last = Date.now(); }
    })());
    return seen.get(url);
  };
}

export default async function provenance(root, cfg = {}, opts = {}) {
  const get = fetcher(cfg), drift = [], failed = [];
  const online = async (url, sha, what, drifted) => {
    const g = await get(url);
    if (g.error) failed.push(`${what}: fetch failed (${g.error}), not compared`);
    else if (g.hash !== sha) drift.push(`${what}: ${drifted}`);
  };
  const manifests = listFiles(root, { ext: /PROVENANCE\.json$/, include: cfg.manifests || ["**/PROVENANCE.json"] });
  const fails = []; let n = 0, h = 0;
  for (const m of manifests) {
    let prov; try { prov = JSON.parse(read(root, m)); } catch (e) { fails.push(`${m}: not JSON (${e.message})`); continue; }
    const dir = posix.dirname(m);
    const listed = new Set((prov.files || []).map((f) => f.path));
    for (const name of readdirSync(join(root, dir))) {
      const p = posix.join(dir, name);
      if (name !== posix.basename(m) && !listed.has(p)) fails.push(`${p}: not listed in ${m}`);
    }
    for (const f of prov.files || []) {
      if (f.landed === false) {
        h++;
        const at = `${m}: ${f.work || "(hash-only entry)"}`;
        for (const k of HASH_ONLY) if (!f[k]) fails.push(`${at} missing ${k}`);
        if (f.path) fails.push(`${at}: a hash-only row holds no file, so it names no path`);
        if (f.sha256 && !/^[0-9a-f]{64}$/.test(f.sha256)) fails.push(`${at}: sha256 is not a hex digest`);
        if (opts.online && f.url) await online(f.url, f.sha256, f.work, "the source now differs from the hash recorded when it was read");
        continue;
      }
      n++;
      for (const k of REQUIRED) if (!f[k]) fails.push(`${m}: ${f.path || "(entry)"} missing ${k}`);
      if (!f.path) continue;
      const fp = join(root, f.path);
      if (!existsSync(fp)) { fails.push(`${f.path}: listed but missing`); continue; }
      if (sha256(readFileSync(fp)) !== f.sha256) fails.push(`${f.path}: hash mismatch (edited after landing?)`);
      if (opts.online && f.url) await online(f.url, f.sha256, f.path, "upstream now differs from the landed copy");
    }
  }
  const net = opts.online ? `; online: ${drift.length} drifted, ${failed.length} fetch(es) failed` : "";
  return result("provenance", fails, `${n} landed sources${h ? `, ${h} read but not landed` : ""} in ${manifests.length} manifest(s)${net}`, [...drift.map((d) => `drift: ${d}`), ...failed]);
}
