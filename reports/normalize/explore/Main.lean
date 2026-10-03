import Explore
open Formalization.Kernel.Level (Level)

def pick : String → (Level → Level)
  | "pin" => norm0
  | "B" => norm1
  | _ => norm2

def main (args : List String) : IO Unit := do
  match args with
  | ["enum", np, n] => statsEnum np.toNat! n.toNat!
  | ["rand", np, d, c, s] => statsRand np.toNat! d.toNat! c.toNat! s.toNat!
  | ["show", p, np, n, k] => run np.toNat! n.toNat! (pick p) p k.toNat!
  | ["split", np, n] => checkCaseSplit "enum" np.toNat! (n.toNat! + 2) ((enumAll np.toNat! n.toNat!).foldl (· ++ ·) #[])
  | ["splitrand", np, d, c, s] => do
    let mut st := s.toNat!
    let mut ls : Array Level := #[]
    while ls.size < c.toNat! do
      let (l, s2) := genLevel np.toNat! d.toNat! st
      st := s2
      if size l ≤ 198 then ls := ls.push l
    checkCaseSplit "random" np.toNat! 200 ls
  | ["same", np, n] => do
    let ls := (enumAll np.toNat! n.toNat!).foldl (· ++ ·) #[]
    let d := ls.filter (fun l => normalizeP isort l != norm2 l)
    IO.println s!"A vs structural A: levels {ls.size}, differ {d.size}"
  | _ => IO.println "usage"
