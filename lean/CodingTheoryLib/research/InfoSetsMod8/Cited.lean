import CodingTheoryLib.research.InfoSetsMod8.Defs

/-!
# Cited theorems (named axioms)

Results of other papers that the manuscript uses without proof, one axiom per citation. The Comparator suite
`InfoSetsMod8Cited.json` permits exactly these axioms; `#print axioms` shows which statements use them.
-/

namespace InfoSetsMod8

open Finset

namespace Cited

/-- Greene's theorem [Gre76] at `(x, y) = (1, i)`, equation (4) of the paper:
`W_C(1, i) = i^{n-k} (1 - i)^k T_M(i, -i)`. -/
axiom greene {n : ℕ} (C : Code n) :
  W C = Complex.I ^ (n - dim C) * (1 - Complex.I) ^ dim C * tutte C Complex.I (-Complex.I)

/-- The bases of the cycle matroid of a connected graph are its spanning trees [Oxley, Ch. 1]: for a connected
graph, the number of spanning trees equals the number of information sets of the cut space. -/
axiom spanningTrees {v m : ℕ} (ends : Fin m → Fin v × Fin v) (hv : 1 ≤ v) (hconn : Connects ends univ) :
  numSpanningTrees ends = N (cutSpace ends)

end Cited

end InfoSetsMod8
