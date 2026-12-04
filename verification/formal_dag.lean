import ComparatorChallenges.InfoSetsMod8Solution

/-!
Dependency edges of the formal proofs, read from the proof terms.

For each certified statement `InfoSetsMod8.Formal.<name>`, walk the constants used by its proof, through
every auxiliary declaration defined in a module of the project (`CodingTheoryLib.*`, `ComparatorChallenges.*`), and stop at
another certified statement (a direct edge) or at an axiom of `InfoSetsMod8.Cited` (there are none since run
`20261205-greene`: `Cited.lean` is removed, and no `CITED` lines are printed).
Mathlib is not entered.
A second pass adds the two cited results that the formalisation proves as auxiliary theorems, `greene` and
`numSpanningTrees_eq_N`, to the nodes and prints the direct edges that touch them; they are not certified statements.
Run from `lean/`: `lake env lean ../verification/formal_dag.lean`.
Output lines: `EDGE <user> <used>`, `CITED <user> <axiom>` and, from the second pass, `AUX <user> <used>`.
-/

open Lean Elab Command

def nodeIds : List String :=
  ["thm_1_1", "thm_1_1_sum", "thm_1_1_welldef", "cor_1_2_a", "cor_1_2_b", "cor_1_2_c", "cor_1_2_d",
   "cor_1_2_e", "cor_1_4_i", "cor_1_4_ii", "cor_1_4_iii", "tutte_one_one", "cor_1_5_i", "cor_1_5_ii",
   "cor_1_5_b0", "cor_1_5_b1", "lem_2_1_i", "lem_2_1_ii", "lem_2_1_iii", "lem_2_2_a", "lem_2_2_b", "lem_2_2_c",
   "lem_2_2_d", "lem_2_3_a", "lem_2_3_b", "lem_2_3_c", "lem_2_4", "lem_2_4_beta", "rem_2_5_0", "rem_2_5_1",
   "rem_2_5_2", "rem_2_5_3", "lem_3_1", "rem_3_2_1", "lem_4_1_pre", "lem_4_1_count", "lem_4_1_a", "lem_4_1_b",
   "lem_4_1_c", "lem_4_2", "lem_4_3", "cor_6_1", "cor_6_1_selfdual", "cor_6_2", "cor_6_2_particular",
   "cor_6_3", "cor_6_4", "cutSpace_dim", "cor_6_5_a", "cor_6_5_b", "cor_6_5_c", "rem_7_1", "rem_7_3",
   "rem_7_4"]

/-- Greene's theorem at `(1, i)` and the identity `τ(Γ) = N(C(Γ))` for connected graphs. -/
def auxIds : List String := ["greene", "numSpanningTrees_eq_N"]

def formalName (s : String) : Name := (`InfoSetsMod8.Formal).str s

def usedBy (ci : ConstantInfo) : Array Name :=
  ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants |>.getD #[]) ++ ci.type.getUsedConstants

def collect (env : Environment) (nodes : NameSet) (start : Name) : NameSet × NameSet := Id.run do
  let mut visited : NameSet := {}
  let mut deps : NameSet := {}
  let mut cited : NameSet := {}
  let mut stack : Array Name := #[]
  if let some ci := env.find? start then
    stack := usedBy ci
  let mut fuel := 2000000
  while stack.size > 0 && fuel > 0 do
    fuel := fuel - 1
    let c := stack.back!
    stack := stack.pop
    if visited.contains c || c == start then continue
    visited := visited.insert c
    if nodes.contains c then
      deps := deps.insert c
      continue
    if (`InfoSetsMod8.Cited).isPrefixOf c then
      cited := cited.insert c
      continue
    let inProject := match env.getModuleIdxFor? c with
      | some i => let m := env.header.moduleNames[i.toNat]!
                  (`CodingTheoryLib).isPrefixOf m || (`ComparatorChallenges).isPrefixOf m
      | none => true  -- declared in this file
    if inProject then
      if let some ci := env.find? c then
        stack := stack ++ usedBy ci
  return (deps, cited)

run_cmd do
  let env ← getEnv
  let nodes : NameSet := nodeIds.foldl (fun s n => s.insert (formalName n)) {}
  for n in nodeIds do
    let nm := formalName n
    unless env.contains nm do
      logInfo m!"MISSING {nm}"
      continue
    let (deps, cited) := collect env nodes nm
    for d in deps.toList do
      IO.println s!"EDGE {n} {d.componentsRev.head!}"
    for c in cited.toList do
      IO.println s!"CITED {n} {c}"
  let aux : NameSet := auxIds.foldl (fun s n => s.insert (formalName n)) {}
  let nodes2 : NameSet := auxIds.foldl (fun s n => s.insert (formalName n)) nodes
  for n in nodeIds ++ auxIds do
    let nm := formalName n
    unless env.contains nm do
      logInfo m!"MISSING {nm}"
      continue
    let (deps, _) := collect env nodes2 nm
    for d in deps.toList do
      if aux.contains nm || aux.contains d then
        IO.println s!"AUX {n} {d.componentsRev.head!}"
  IO.println "DONE"
