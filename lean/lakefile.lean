import Lake
open Lake DSL

package InfoSetsMod8 where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "1ea3462986d06c85c98fb18c10082274043405e4"

/-- Every formalised result of the paper, restated and proved (`ComparatorChallenges/InfoSetsMod8Solution.lean`). -/
@[default_target]
lean_lib InfoSetsMod8

/-- Definitions and proofs. -/
lean_lib CodingTheoryLib where
  srcDir := "."

/-- Comparator statements (with `sorry` by design; not built by default), solution and axiom audit. -/
lean_lib ComparatorChallenges where
  srcDir := "."
