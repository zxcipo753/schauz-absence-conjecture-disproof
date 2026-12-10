# Disproof of Schauz's conjecture on absence indices and exact online edge coloring of Class 2 graphs

Qian Peng (corresponding author, qianpeng@student.unimelb.edu.au) and Peiwei Wu. December 10, 2026. [Qian Peng's ORCID](https://orcid.org/0009-0009-2486-2485) | [Peiwei Wu's ORCID](https://orcid.org/0009-0008-3096-1669)

A nine-vertex tournament graph has 18 games. If one shore and the apex miss round 1 and the other shore misses round 2, six rounds can accommodate only 17 games. Seven rounds suffice even when the organizer learns who is absent only as each round starts. [Read the manuscript](schauz_absence_conjecture_disproof.pdf)

## Results

- For every positive absence allowance `t` and even degree `d > 2t`, a regular, `d`-vertex-connected graph on `2d + 1` vertices has offline and online absence indices exactly `d + 2t + 1`. For `d > 4t`, the offline lower bound holds with disjoint absence sets at adjacent vertices. These examples disprove Conjecture 2.1 and attain Conjecture 3.2 of [Schauz's paper](https://doi.org/10.1016/j.ejor.2016.04.056).
- For every degree `d >= 2t + 2` and every prescribed minimum girth, both indices attain the same value on connected regular 3-chromatic Class 2 graphs.
- With proper singleton absences, the minimum number of vertex colors that must change to admit a total coloring with `d + 2` colors is determined exactly for the constructed lobes and trees of lobes. This distance is unbounded at each fixed odd degree at least seven. For every fixed chromatic number at least three, uniquely colorable examples also obstruct every optimal vertex partition at this budget. For the regular three-center family, the minimum total palette with three vertex colors is exactly `d + 3` for all even degrees at least 12.

## Reproduce the finite certificates

From the repository root, run the following command with Python 3.8 or later. The verifier uses the standard library, reconstructs its graphs and writes its results in a fixed order.

```sh
OMP_NUM_THREADS=1 python3 -B verification/verify_schauz_absences.py
```

At one absence per player, exhaustive prescription checks establish minimality within the even-degree family for the ordinary and disjoint-absence examples. The two small orientation checks cover all 262,176 subsets of games in the five-edge and eighteen-edge graphs combined. The girth-eight, degree-seven instance has 24,710 vertices and a nine-color total coloring at distance 12. For the three-center graphs the verifier checks the exact distances 1 through 9 at successive even degrees 12 through 28. The general proofs are in the manuscript. [Verifier](verification/verify_schauz_absences.py) | [Finite results](verification/summary.json)

## Lean 4 formalization

The directory [lean/](lean/) contains a 100% unconditional pure-kernel Lean 4 formalization (`leanprover/lean4:v4.35.0`, Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`, 11 modules, 7,714 lines) covering all results of the paper: Theorems 1–3, Lemmas 3.1, 3.2, 4.1, and 5.1, the inequality `chi^t(G) <= chi^t_OL(G)`, and Vizing's edge-color bound in Appendix A. Every exported theorem is locked by definitional `rfl` equality in [Audit.lean](lean/SchauzAbsence/Audit.lean) against the standalone Mathlib-only specification [SpecGate.lean](lean/SchauzAbsence/SpecGate.lean), with zero external hypotheses, zero `sorry`, zero custom axioms, and zero `native_decide`.

To reproduce the full build, `#print axioms` check, and multi-kernel export replay (`leanchecker`, `leanchecker-paranoid`, `leanchecker --fresh`, and `nanoda_bin`):

```sh
python3 lean/check_lean.py --fresh --json-out lean/audit_report.json
```

## Build the paper and check the files

Tectonic compiles the self-contained source, including both TikZ figures and the bibliography. The distributed PDF was built with Tectonic 0.17.0 and the default bundle v33. The first command fixes the PDF timestamp and writes it to the repository root. The second checks the distributed files against their recorded digests.

```sh
SOURCE_DATE_EPOCH=1796860800 tectonic -X compile --outdir . manuscript/schauz_absence_conjecture_disproof.tex
shasum -a 256 -c SHA256SUMS.txt
```

The manifest covers the eight payload files. It is included alongside them in the release archive. The verifier is licensed under MIT. The manuscript, figures, documentation and finite results are licensed under CC BY 4.0. [Source](manuscript/schauz_absence_conjecture_disproof.tex) | [Citation metadata](CITATION.cff) | [License](LICENSE)
