// Role: the import check (FUNCTIONS.md F13): derives the import graph of a repository's code from its
//   source text and fails on any edge that crosses a trust boundary the repository declares in infra.json.
//   Generalized from A-Viable-Fork/Atlas tools/check-zones.mjs (its parser), A-Viable-Fork/physics
//   build/check-imports.mjs and A-Viable-Fork/lineage build/check-imports.mjs (their rules), which follow
//   epistack build/check-map.mjs.
// Contract: opt-in, `checks.imports` in infra.json:
//     { "zones": { "<zone>": { "paths": [glob], "imports": [zone] | "*", "builtins": bool, "packages": bool,
//                              "code": bool } },
//       "files": [glob], "exclude": [glob], "unzoned": "fail" | "<zone>", "missing": "fail" | "ignore",
//       "outside": "fail" | "ignore", "computed": "fail" | "ignore" }
//   A file's zone is the first zone, in declaration order, with a path glob that matches it; a directory
//   glob `dir/**` also matches `dir`'s files at any depth. `imports` lists the zones a zone may import by
//   relative path (itself only if listed; "*" any zone). `builtins` (node: and Node's built-in modules) and
//   `packages` (any other bare specifier) say whether the zone may import them; both default true.
//   `code: false` makes any code file in the zone a finding (a data zone). `files` defaults to every .js,
//   .mjs and .cjs file git tracks or sees as untracked and not ignored; `exclude` drops paths (.infra/ is
//   always dropped). `unzoned`: "fail" (default) makes a code file or an import target in no zone a
//   finding; a zone name puts every such path in that zone. `missing` (default "fail"): an import of a
//   relative path that is no file. `outside` (default "fail"): a relative import that leaves the tree, or
//   an absolute or URL specifier. `computed` (default "fail"): an import() or require() whose specifier is
//   not a string literal, so the graph cannot be derived.
//   Findings are `file:line: <zone> imports <target zone> <target>; rule: <zone> may import <list>`.
//   A zone list naming an undeclared zone, or no zones, is an ERROR.
// Invariant: read-only. Edges are read from the text by pattern: a static import or export-from at the
//   start of a statement, and import() or require() with a literal anywhere (a computed one is ignored on a
//   comment line). An import written in
//   a string is read as an edge, so the check errs toward a finding. Each (file, specifier, line) is one
//   edge.
import { builtinModules } from "node:module";
import { existsSync, statSync } from "node:fs";
import { join, posix } from "node:path";
import { listFiles, matcher, result, errored, read } from "../lib/core.mjs";

const CODE = /\.(js|mjs|cjs)$/;
const BUILTINS = new Set(builtinModules);
const lineAt = (src, i) => src.slice(0, i).split("\n").length;
const commentLine = (src, i) => /^\s*(\/\/|\/\*|\*)/.test(src.slice(src.lastIndexOf("\n", i - 1) + 1, i + 1));

// Every import a source names: { spec, line }, with spec null for a computed import() or require().
// After Atlas tools/check-zones.mjs importsOf (read at 191e8e5).
export function importsOf(src) {
  const found = [];
  const statement = /(?:^|[;}])[ \t]*(?:import\s*(?:[\w$*{}\s,]*?\s*\bfrom\s*)?|export\s*(?:\*(?:\s+as\s+[\w$]+)?|\{[\w$\s,]*\})\s*from\s*)(['"])([^'"\n]+)\1/gm;
  for (const m of src.matchAll(statement)) found.push({ spec: m[2], line: lineAt(src, m.index + m[0].search(/import|export/)) });
  for (const m of src.matchAll(/(?<![\w$.])(import|require)\s*\(\s*/g)) {
    const lit = /^(['"`])([^'"`\n$]+)\1\s*[,)]/.exec(src.slice(m.index + m[0].length));
    if (lit) found.push({ spec: lit[2], line: lineAt(src, m.index) });
    else if (!commentLine(src, m.index)) found.push({ spec: null, line: lineAt(src, m.index) });
  }
  return found.sort((a, b) => a.line - b.line);
}

// The zone function from the config: path -> zone name or null.
export function zoner(cfg) {
  const zs = Object.entries(cfg.zones || {}).map(([name, z]) => {
    const pats = (z.paths || []).flatMap((p) => (p.endsWith("/**") ? [p] : [p, `${p}/**`]));
    return [name, matcher(pats)];
  });
  const fallback = cfg.unzoned && cfg.unzoned !== "fail" ? cfg.unzoned : null;
  return (p) => (zs.find(([, m]) => m(p)) || [fallback])[0];
}

export function validate(cfg) {
  const zones = cfg.zones || {};
  const names = Object.keys(zones);
  if (!names.length) return "checks.imports.zones declares no zone";
  for (const [n, z] of Object.entries(zones)) {
    if (!Array.isArray(z.paths)) return `zone ${n}: paths is a list of globs (empty only for the unzoned fallback)`;
    if (!z.paths.length && cfg.unzoned !== n) return `zone ${n}: paths is empty, and it is not the unzoned fallback`;
    const im = z.imports ?? [];
    if (im !== "*" && !(Array.isArray(im) && im.every((x) => names.includes(x)))) return `zone ${n}: imports is "*" or a list of declared zones (${names.join(", ")})`;
  }
  if (cfg.unzoned && cfg.unzoned !== "fail" && !names.includes(cfg.unzoned)) return `unzoned is "fail" or a declared zone, not "${cfg.unzoned}"`;
  for (const k of ["missing", "outside", "computed"]) if (cfg[k] !== undefined && !["fail", "ignore"].includes(cfg[k])) return `${k} is "fail" or "ignore"`;
  return null;
}

// The graph and its findings, for the check and the tests.
export function analyse(root, cfg) {
  const zoneOf = zoner(cfg), Z = cfg.zones;
  const may = (z, t) => Z[z].imports === "*" || (Z[z].imports || []).includes(t);
  const inc = cfg.files ? matcher(cfg.files) : () => true;
  const files = listFiles(root, { ext: CODE, exclude: cfg.exclude || [] }).filter(inc).sort();
  const findings = [];
  let edges = 0, relative = 0;
  const F = (f, l, what, rule) => findings.push(`${f}:${l}: ${what}; rule: ${rule}`);
  const list = (z) => (Z[z].imports === "*" ? "any zone" : (Z[z].imports || []).join(", ") || "nothing");
  for (const f of files) {
    const z = zoneOf(f);
    if (!z) { F(f, 1, "a code file in no zone", "every code file sits in a declared zone"); continue; }
    if (Z[z].code === false) { F(f, 1, `code in ${z}`, `${z} holds no code`); continue; }
    for (const { spec, line } of importsOf(read(root, f))) {
      edges++;
      if (spec === null) { if (cfg.computed !== "ignore") F(f, line, `${z} imports a computed specifier`, "an import names its target as a string literal"); continue; }
      if (spec.startsWith(".")) {
        relative++;
        const target = posix.normalize(posix.join(posix.dirname(f), spec));
        if (target === ".." || target.startsWith("../")) { if (cfg.outside !== "ignore") F(f, line, `${z} imports ${spec}, outside the tree`, "an import names a file inside the tree"); continue; }
        const abs = join(root, target);
        if (cfg.missing !== "ignore" && !(existsSync(abs) && statSync(abs).isFile())) { F(f, line, `${z} imports ${target}, which is no file`, "an import names a file that exists"); continue; }
        const t = zoneOf(target);
        if (!t) F(f, line, `${z} imports ${target}, which sits in no zone`, "every import target sits in a declared zone");
        else if (!may(z, t)) F(f, line, `${z} imports ${t} ${target}`, `${z} may import ${list(z)}`);
        continue;
      }
      if (spec.startsWith("node:") || BUILTINS.has(spec)) { if (Z[z].builtins === false) F(f, line, `${z} imports the built-in ${spec}`, `${z} imports no built-in`); }
      else if (/^[a-z][a-z0-9+.-]*:/i.test(spec) || spec.startsWith("/")) { if (cfg.outside !== "ignore") F(f, line, `${z} imports ${spec}, outside the tree`, "an import names a file inside the tree"); }
      else if (Z[z].packages === false) F(f, line, `${z} imports the package ${spec}`, `${z} imports no package`);
    }
  }
  return { files, edges, relative, findings };
}

export default function imports(root, cfg = {}) {
  const bad = validate(cfg);
  if (bad) return errored("imports", bad);
  const { files, edges, relative, findings } = analyse(root, cfg);
  return result("imports", findings, `${files.length} code files, ${edges} import edges (${relative} relative), ${Object.keys(cfg.zones).length} zones`);
}
