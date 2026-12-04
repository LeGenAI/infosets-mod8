# Comparator logs and the dependency DAG

* `linux-comparator-20261205-header/`: the Comparator run that checks the 54 statements of the current version: the build and
  comparison log (`linux-run.log`, `Your solution is okay!` for the suite), the SHA-256 hashes of the source files
  before the run (`sources.sha256`), the check that they were unchanged afterwards (`local-sources-after.log`) and the
  exit code.
* The other `linux-comparator-*/` folders are earlier runs: `20261205-greene` differs only in a comment of the
  challenge; in `20261205-spanningtrees`, `20261204-docfix` and `20261203-full`, Greene's theorem (and, in the last
  two, the spanning-tree identity) still entered as named axioms.
* `CERTIFICATES.md`: all runs.
* `formal_dag.pdf`: the dependency DAG of the formal proofs (Figure A.1 of the paper).
  `formal_dag.lean` reads the edges off the proof terms (run from `../lean/` after `lake build`:
  `lake env lean ../verification/formal_dag.lean`; output `formal_dag_edges.txt`), and
  `python3 formal_dag_tikz.py 20261205-header` draws them into `formal_dag.tex`, checking that the drawn arrows are exactly
  their transitive reduction.
  The `AUX` lines of `formal_dag_edges.txt` are the edges that touch the two auxiliary theorems, Greene's theorem and
  the spanning-tree identity. `python3 formal_dag_tikz.py --readme OUT.tex` adds them to the figure as two grey boxes;
  this is `../figures/figureA1_dag.png`.
* `check_cited_axioms.py`: numerical check, with the definitions of `Defs.lean`, of the two identities that entered
  earlier runs as named axioms and are now proved (`python3 -I check_cited_axioms.py`; 300 random codes and 239
  connected graphs). Kept as a record.
