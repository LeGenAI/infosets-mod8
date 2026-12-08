# Verification report

Formal verification of the paper *The number of bases of a binary matroid modulo 8 in terms of invariants of its code*
(J.-H. Baek and J.-L. Kim, manuscript, 2026). The Lean sources are in [`lean/`](../lean/).

## Summary

Comparator run `20261205-header` certifies the 54 formal statements of the paper's results. It
used the Lean Comparator with kernel replay, Lean `v4.29.0-rc6` and Mathlib `1ea3462`. The single suite lists all 54
statements with the standard axioms only, and the Comparator printed `Your solution is okay!` at
[line 183](linux-comparator-20261205-header/linux-run.log#L183) of [`linux-comparator-20261205-header/linux-run.log`](linux-comparator-20261205-header/linux-run.log). Run `20261206-v8` replayed the same 24 source files on 2026-12-06 with the same
result ([line 183](linux-comparator-20261206-v8/linux-run.log#L183) of [`linux-comparator-20261206-v8/linux-run.log`](linux-comparator-20261206-v8/linux-run.log)).

| run | suite | statements | permitted axioms | result |
|---|---|---|---|---|
| `20261205-header` | [`InfoSetsMod8.json`](../lean/ComparatorChallenges/InfoSetsMod8.json) | 54 | `propext`, `Classical.choice`, `Quot.sound` | PASS ([line 183](linux-comparator-20261205-header/linux-run.log#L183)) |
| `20261206-v8` | [`InfoSetsMod8.json`](../lean/ComparatorChallenges/InfoSetsMod8.json) | 54 | `propext`, `Classical.choice`, `Quot.sound` | PASS ([line 183](linux-comparator-20261206-v8/linux-run.log#L183)) |

The 24 source files of both runs have the SHA-256 hashes in `sources.sha256` of each run folder, which are the hashes
in `lean/SHA256SUMS` on `main`; `shasum -a 256 -c SHA256SUMS` in `lean/` checks that a copy of `main` has the
certified sources. On the branch `lean-v4.36`, [`lean/SHA256SUMS`](../lean/SHA256SUMS) lists the hashes of that
branch's files, which differ from the certified ones only for `Basic.lean` and `Brown.lean`
([`lean/README.md`](../lean/README.md#branch-lean-v436)).

## `lake build` and the Comparator

`lake build` checks that the sources compile and that the default target contains no `sorry`. The Comparator also
checks that each proved statement coincides with the statement in
[`ComparatorChallenges/InfoSetsMod8Challenge.lean`](../lean/ComparatorChallenges/InfoSetsMod8Challenge.lean), written
separately to follow the paper, and that its proof, replayed in the Lean kernel, uses only the permitted axioms.

## Axioms

All 54 statements depend only on `propext`, `Classical.choice` and `Quot.sound`: see the `#print axioms` output of
[`ComparatorChallenges/InfoSetsMod8Audit.lean`](../lean/ComparatorChallenges/InfoSetsMod8Audit.lean) in the run log,
lines [58](linux-comparator-20261205-header/linux-run.log#L58)-[111](linux-comparator-20261205-header/linux-run.log#L111). The formalisation declares no axiom of its own. Two cited results that are not in
Mathlib are proved along the way: Greene's theorem at `(1, i)` (`Greene.lean`) and the fact that the bases of the cycle
matroid of a connected graph are its spanning trees (`SpanningTrees.lean`). Earlier runs took them as named axioms; see
[`CERTIFICATES.md`](CERTIFICATES.md).

The Lean names follow an earlier numbering of the paper; the table in the [README](../README.md) gives the current
numbers. What is not formalised is listed there under "Formal verification".

## Reproduce

In [`lean/`](../lean/):

```
lake exe cache get
lake build
lake env lean ComparatorChallenges/InfoSetsMod8Audit.lean   # #print axioms of every statement
lake env comparator ComparatorChallenges/InfoSetsMod8.json  # the Comparator suite
```

The Comparator ([leanprover/comparator](https://github.com/leanprover/comparator)) runs on Linux and needs the
`comparator`, `landrun` and `lean4export` binaries; the run logs record their SHA-256 hashes.

## Comparator logs and the dependency DAG

* `linux-comparator-20261205-header/`: the Comparator run that checks the 54 statements of the current version: the build and
  comparison log (`linux-run.log`, `Your solution is okay!` for the suite), the SHA-256 hashes of the source files
  before the run (`sources.sha256`), the check that they were unchanged afterwards (`local-sources-after.log`) and the
  exit code.
* `linux-comparator-20261206-v8/`: a replay of the same 24 source files on 2026-12-06, with the same result.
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
