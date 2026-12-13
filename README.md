# Tournament scheduling with absences and the cost of changing vertex colors

**Qian Peng** (corresponding author, qianpeng@student.unimelb.edu.au) and **Peiwei Wu** · Version 2.0.0 · December 14, 2026 · [Qian Peng's ORCID](https://orcid.org/0009-0009-2486-2485) · [Peiwei Wu's ORCID](https://orcid.org/0009-0008-3096-1669)

[Paper (19 pp. PDF)](absence_indices.pdf) · [LaTeX source](manuscript/absence_indices.tex) · [Lean 4 formalization](lean/) · [Release v2.0.0](https://github.com/zxcipo753/schauz-absence-conjecture-disproof/releases/tag/v2.0.0) · [Zenodo (latest / concept DOI)](https://doi.org/10.5281/zenodo.25021198)

> **100% Full-Paper Lean 4.35.0 + Mathlib Quadruple-Kernel Verified (`lake --wfail build`, `leanchecker`, `leanchecker-paranoid`, Rust `nanoda_bin` — 4/4 `PASS_4K`):** Complete zero-hypothesis Lean 4 formalization under [`lean/`](lean/) covering **every numbered Theorem 1–6 (including both odd boundary cases $d \ge 2t+1$ and $d \ge 4t+1$ of Theorem 2), Propositions 4.1 & 7.1, Lemmas 3.1, 3.2, 4.1, 5.1 & 7.1 (with sharpness), Corollary 5.1, the offline–online inequality, and Appendix A** of the 19-page paper (`51` `.lean` files, `17,342` lines, `27` exported zero-hypothesis results, `84/84` audited targets including native Mathlib `rfl` Spec-Gates and `SchauzAbsence.Audit.verified_bundle`, `0 sorry`, `0 admit`, `0` custom axioms, `0 native_decide`, `0 unsafe`, `0` warnings; standard axioms `[propext, Classical.choice, Quot.sound]` only; independently replayed via `leanexport` [`20,998` exported decls], `leanchecker`, `leanchecker-paranoid`, and Rust `nanoda_bin` checking `22,264` declarations with `0` errors).

## Overview

A nine-vertex tournament graph ($G_4$) has 18 games. If one shore and the apex miss round 1 and the other shore misses round 2, six rounds can accommodate at most 17 games, while seven rounds suffice even when absences are revealed adaptively at the start of each round.

- **Dense maximally connected disproof (Theorem 1):** For every $t \ge 1$ and even $d > 2t$, the $d$-regular, $d$-vertex-connected Class 2 graph $G_d$ on $2d+1$ vertices satisfies $\chi^t(G_d) = \chi^t_{\mathrm{OL}}(G_d) = d + 2t + 1 = \chi'(G_d) + 2t$, disproving Conjecture 2.1 and attaining Conjecture 3.2 of [Schauz (2016)](https://doi.org/10.1016/j.ejor.2016.04.056). For $d > 4t$, adjacent vertices have disjoint absence sets.
- **Arbitrary girth and odd boundary degrees (Theorem 2 & Proposition 4.1):** For every $t \ge 1$, $d \ge 2t+1$, and $g \ge 3$, connected $d$-regular 3-chromatic Class 2 graphs of girth at least $g$ attain $\chi^t(G) = \chi^t_{\mathrm{OL}}(G) = d + 2t + 1$, with disjoint absence sets for all $d \ge 4t+1$. At the odd boundary degrees $d = 2t+1$ and $d = 4t+1$, each isolated lobe fits in $d + 2t$ rounds, and the obstruction arises from links joining lobes to centers.
- **Exact repair cost & sharp $d = 4t$ transition (Theorem 4 & Corollary 5.1):** For the canonical three-color absence prescription on any joined lobe graph, a capacitated $b$-matching determines the exact minimum number $\rho_t$ of individual absences that must be moved (or even deleted) to schedule in $d + 2t$ rounds, yielding a sharp transition between $d \le 4t$ ($\rho_t = 0$) and $d > 4t$.
- **Prescribed and typical vertex colorings (Theorems 3 & 5):** At $t = 1$, $\rho_1 = \delta_{d+2}(G, f_0)$ is the exact vertex-edit distance to a $(d+2)$-total coloring. It is unbounded at every fixed odd $d \ge 7$. Moreover, for every fixed $d \ge 5$ and $g \ge 3$, arbitrarily large connected $d$-regular 3-chromatic Class 2 graphs of girth at least $g$ exist on which a uniformly random proper $(d+2)$-vertex coloring requires linearly many changes with exponentially high probability.
- **Uniquely $k$-colorable obstructions & exact attainment (Proposition 7.1, Lemma 7.1, Theorem 6):** For every $k \ge 3$, uniquely $k$-colorable Class 2 families obstruct every optimal vertex partition and force linearly many vertex colors in any $(d+2)$-total coloring. A regular bipartite splitting lemma (Lemma 7.1, proved sharp) yields exact attainment of the matching-capacity edit bound $M$ for the regular three-center family $F_d$ (all even $d \ge 12$, giving $\delta_{d+2} = d/2 - 5$ and minimum 3-vertex-color total palette $d + 3$) and for the grouped $k$-colorable family (all $6 \mid d$ with $d \ge 14(H+1)$), making all $M$ changes on one shore.

## Lean 4 Formalization (100% Full-Paper Zero-Hypothesis Quadruple-Kernel Verified)

The directory [`lean/`](lean/) is a pinned Lean `4.35.0` project (`leanprover/lean4:v4.35.0`, Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`, `51` files, `17,342` lines). Standalone Mathlib-only specifications live in [`SpecGate.lean`](lean/SchauzAbsence/SpecGate.lean), all 27 zero-hypothesis theorem exports live in [`FinalTheorem.lean`](lean/SchauzAbsence/FinalTheorem.lean), and every statement is locked by definitional `rfl` equality in [`Audit.lean`](lean/SchauzAbsence/Audit.lean) and bundled into `SchauzAbsence.Audit.verified_bundle`:

| Paper Result | Lean Export (`SchauzAbsence.FinalTheorem.*`) | Provider Module (`lean/SchauzAbsence/`) | `rfl` Spec-Gate |
| --- | --- | --- | --- |
| Theorem 1 (Dense family $G_d$) | `theorem1` | [DenseFamily.lean](lean/SchauzAbsence/DenseFamily.lean) | `theorem1_rfl` |
| Lemma 3.1 (Kernel-perfect online bound) | `lemma3_1` | [KernelOnline.lean](lean/SchauzAbsence/KernelOnline.lean) | `lemma3_1_rfl` |
| Lemma 3.2 (Apex line-graph orientation) | `lemma3_2` | [KernelOnline.lean](lean/SchauzAbsence/KernelOnline.lean) | `lemma3_2_rfl` |
| Offline $\le$ online inequality | `offline_le_online` | [KernelOnline.lean](lean/SchauzAbsence/KernelOnline.lean) | `offline_le_online_rfl` |
| Lemma 4.1 (High-girth regular bipartite) | `lemma4_1` | [HighGirthBipartite.lean](lean/SchauzAbsence/HighGirthBipartite.lean) | `lemma4_1_rfl` |
| Proposition 4.1 (Joined lobe graphs) | `prop4_1_join` | [Join.lean](lean/SchauzAbsence/Join.lean) | `prop4_1_join_rfl` |
| Theorem 2 (Full range incl. odd boundaries) | `theorem2_full` · `theorem2` | [Boundary.lean](lean/SchauzAbsence/Boundary.lean) · [GirthLobes.lean](lean/SchauzAbsence/GirthLobes.lean) | `theorem2_full_rfl` · `theorem2_rfl` |
| Lemma 5.1 (Matching-capacity edit bound) | `lemma5_1` | [EditDistance.lean](lean/SchauzAbsence/EditDistance.lean) | `lemma5_1_rfl` |
| Theorem 3(a),(b),(c) | `theorem3a` · `theorem3b` · `theorem3c` | [EditDistance.lean](lean/SchauzAbsence/EditDistance.lean) · [UniqueColorable.lean](lean/SchauzAbsence/UniqueColorable.lean) | `theorem3a_rfl` · `theorem3b_rfl` · `theorem3c_rfl` |
| Theorem 4 (Exact repair & deletion cost) | `theorem4_repair` · `theorem4_deletion` · `special_selection` | [Repair.lean](lean/SchauzAbsence/Repair.lean) · [Deletion.lean](lean/SchauzAbsence/Deletion.lean) · [Optimizer.lean](lean/SchauzAbsence/Optimizer.lean) | `theorem4_repair_rfl` · `theorem4_deletion_rfl` · `special_selection_rfl` |
| Corollary 5.1 (Sharp $d = 4t$ transition) | `cor5_1_transition` · `transition_matching` | [Threshold.lean](lean/SchauzAbsence/Threshold.lean) · [Transition.lean](lean/SchauzAbsence/Transition.lean) | `cor5_1_transition_rfl` · `transition_matching_rfl` |
| Theorem 5 (Random proper colorings) | `theorem5_typical` · `typical_count` | [TypicalFamily.lean](lean/SchauzAbsence/TypicalFamily.lean) · [Typical.lean](lean/SchauzAbsence/Typical.lean) | `theorem5_typical_rfl` · `typical_count_rfl` |
| Proposition 7.1 (Vertex-palette bound) | `prop7_1_palette` | [Palette.lean](lean/SchauzAbsence/Palette.lean) | `prop7_1_palette_rfl` |
| Lemma 7.1 & sharpness construction | `lemma7_1_split` · `lemma7_1_sharpness` | [Split.lean](lean/SchauzAbsence/Split.lean) · [Sharpness.lean](lean/SchauzAbsence/Sharpness.lean) | `lemma7_1_split_rfl` · `lemma7_1_sharpness_rfl` |
| Theorem 6 (Lower bound & exact attainment) | `theorem6_sharp` · `theorem6_three` · `theorem6_lower` · `theorem6_grouped_lower` | [Sharp.lean](lean/SchauzAbsence/Sharp.lean) · [ThreeSharp.lean](lean/SchauzAbsence/ThreeSharp.lean) · [EditLower.lean](lean/SchauzAbsence/EditLower.lean) | `theorem6_sharp_rfl` · `theorem6_three_rfl` · `theorem6_lower_rfl` · `theorem6_grouped_lower_rfl` |
| Appendix A (Vizing's bound) | `appendixA` | [Vizing.lean](lean/SchauzAbsence/Vizing.lean) | `appendixA_rfl` |

### Quadruple-Kernel Verification Summary (`PASS_4K`)

| Checker | Scope | Result |
| --- | --- | --- |
| `lake --wfail build SchauzAbsence` (`lean4:v4.35.0`) | All 51 Lean files (17,342 lines, 84 targets) | PASS (0 warnings, 16 s) |
| `leanchecker --from-export` | All 20,998 exported declarations (`leanexport`) | PASS (`Lean default kernel accepts the solution`) |
| `leanchecker-paranoid --from-export` | All 20,998 exported declarations | PASS (`Lean default kernel accepts the solution`) |
| Rust `nanoda_bin` | Independent Rust kernel replay | PASS (`Checked 22264 declarations with no errors`) |

Full audit logs and reports are tracked in [`lean/lean_audit_report.json`](lean/lean_audit_report.json), [`lean/audit.log`](lean/audit.log), [`lean/build.log`](lean/build.log), and [`lean/check_lean.py`](lean/check_lean.py) (complete 6-stage audit elapsed time: `133.1 s`). The standalone proof-export archive `schauz_19pp_export.ndjson.gz` (`25,193,570` bytes, SHA-256 `2cafded6fae6c317aa33acf81a078422089d443f789519ccfe1d122ccd7ff4f3`; uncompressed NDJSON `152,214,166` bytes, SHA-256 `d6d66bcb9e9ff9eb3f9985de77fe24a6523f75f4fb0d8f570462adbf18ed70d3`) is attached to the [GitHub Release v2.0.0](https://github.com/zxcipo753/schauz-absence-conjecture-disproof/releases/tag/v2.0.0).

To run static hygiene checks, rebuild, or replay the full quadruple-kernel audit from `lean/`:

```sh
cd lean
python3 check_lean.py --static-only
lake --wfail build SchauzAbsence
python3 check_lean.py --fresh --json-out replay.json
```

To replay the published proof export directly without rebuilding Lean sources:

```sh
gunzip -k schauz_19pp_export.ndjson.gz
leanchecker --from-export schauz_19pp_export.ndjson
leanchecker-paranoid --from-export schauz_19pp_export.ndjson
```

## Reproduce the finite checks

Both scripts use only the Python 3.8+ standard library (run with assertions enabled from the repository root):

```sh
OMP_NUM_THREADS=1 python3 -B verification/verify_schauz_absences.py
python3 -B verification/check_sharp.py
```

- [`verification/verify_schauz_absences.py`](verification/verify_schauz_absences.py) checks all finite certificates in Table 1 and writes [`verification/summary.json`](verification/summary.json), including exhaustive singleton prescription enumerations on $G_2$ and $G_4$, all $262,176$ line-graph offer subsets combined for $G_2$ and $G_4$, the $24,710$-vertex girth-8 $d=7$ instance, and the $F_d$ certificates for $d = 12, 14, \ldots, 28$.
- [`verification/check_sharp.py`](verification/check_sharp.py) independently implements the Theorem 6 construction for $F_d$ ($d = 12, 14, \ldots, 40$) and for the first admissible grouped degree $6 \mid d \ge 14(H+1)$ at each $3 \le k \le 8$, verifying every total-coloring constraint and exact edit distance $M$.

## Build the paper and check file digests

[`manuscript/absence_indices.tex`](manuscript/absence_indices.tex) is self-contained (including both TikZ figures and bibliography) and compiles with Tectonic 0.17.0 with zero errors, zero warnings, zero overfull boxes, and zero underfull boxes:

```sh
SOURCE_DATE_EPOCH=1797206400 tectonic -X compile --outdir . manuscript/absence_indices.tex
shasum -a 256 -c SHA256SUMS.txt
```

See [`LICENSE`](LICENSE) for licensing terms (CC BY 4.0 for the manuscript, figures, documentation, and finite results; MIT for the Python and Lean verification code).
