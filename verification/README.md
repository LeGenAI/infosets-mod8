# Verification receipts and the dependency DAG

* `linux-comparator-20261204-docfix/`: the Comparator run that certifies the 54 statements of the current version: the build and
  comparison log (`linux-run.log`, one `Your solution is okay!` per suite), the SHA-256 hashes of the source files
  before the run (`sources.sha256`), the check that they were unchanged afterwards (`local-sources-after.log`) and the
  exit code. `linux-comparator-20261203-full/` is the earlier run with the same proofs (only docstrings differ).
* `CERTIFICATES.md`: both runs.
* `formal_dag.pdf`: the dependency DAG of the formal proofs (Figure 1 of the paper, also in
  `../figures/figure1_dag.png`).
  `formal_dag.lean` reads the edges off the proof terms (run from `../lean/` after `lake build`:
  `lake env lean ../verification/formal_dag.lean`; output `formal_dag_edges.txt`), and
  `python3 formal_dag_tikz.py 20261204-docfix` draws them into `formal_dag.tex`, checking that the drawn arrows are exactly
  their transitive reduction.
* `check_cited_axioms.py`: numerical check of the two axioms of `Cited.lean`, with the definitions of `Defs.lean`
  (`python3 -I check_cited_axioms.py`; 300 random codes and 239 connected graphs).
