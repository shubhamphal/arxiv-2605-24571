# Two-Tone Edge Coloring of Subcubic and Claw-Free Graphs (arXiv:2605.24571)

Lean 4 (`leanprover/lean4:v4.35.0-rc2`, Mathlib4 `v4.35.0-rc2`) formalization and
accompanying AMS LaTeX paper resolving Conjecture 2.1 in full and the claw-free case
of Conjecture 2.2 from Hadeel Al Bazzal, *$t$-tone edge coloring of graphs*
(arXiv:2605.24571v1, May 23, 2026, <https://arxiv.org/abs/2605.24571>), together with
the exact claw-free subcubic dichotomy and the exact connected cubic spectrum
`{6, 7, 8, 9}`. Conjecture 2.2 for general non-claw-free `K_4`-free cubic graphs
remains open.

## Mathematical Summary

For a simple graph `G = (V, E)` and integers `t >= 1` and `k >= 0`, a `t`-tone edge
`k`-coloring of `G` assigns to every edge `e in E` a `t`-element subset of `Fin k`
such that any two edges at line-graph distance `d` (`1 <= d <= t`) share strictly fewer
than `d` colors; the minimum such `k` is the `t`-tone chromatic index `tau'_t(G)`. At
`t = 2`, distinct edges sharing a vertex receive disjoint `2`-sets and distinct edges
joined by a common adjacent edge receive distinct `2`-sets. With self-contained,
computer-free proofs of Brooks's coloring theorem, the Petersen-Schonberger `1`-factor
theorem (via Tutte's `1`-factor criterion), the subcubic case of Shannon's multigraph
edge-coloring theorem, and finite-to-infinite compactness, this repository proves:

1. **Resolution of Conjecture 2.1 and subcubic extensions**: `tau'_2(M) <= 9` for every
   finite loopless multigraph `M` of maximum degree at most `3` (by strong induction on
   `|E(M)|`, diamond and triangle contraction reductions, degree-`2` doubling, a
   Petersen-Schonberger decomposition into a `1`-factor and a triangle-free `2`-factor,
   an `8`-color Brooks coloring of the matching at `2`-factor distance at most `2`, and
   sequential reserve-color assignment along each cycle); `tau'_2(G) <= 9` for every
   finite or infinite subcubic simple graph `G`; and `6 <= tau'_2(G) <= 9` for every
   nonempty cubic simple graph `G`.
2. **Claw-free case of Conjecture 2.2 and exact dichotomy**: `tau'_2(G) <= 8` for every
   finite or infinite claw-free `K_4`-free subcubic simple graph `G` (via diamond
   smoothing and a low/high leader-bit coloring built from a proper `4`-edge-coloring of
   the triangle-contracted subcubic multigraph), yielding `tau'_2(G) = 9 <-> not IsK4Free G`
   for every claw-free subcubic simple graph `G`. Conjecture 2.2 for general
   non-claw-free `K_4`-free cubic graphs remains open.
3. **Exact benchmark evaluations and connected cubic spectrum**: computer-free proofs of
   `tau'_2(K_4) = 9`, `tau'_2(K_4 - e) = 8`, `tau'_2(D_m) = 8` for all cubic claw-free
   `K_4`-free diamond necklaces `D_m` (`m >= 2`), `tau'_2(G_AB) = 8` for the `10`-vertex,
   `15`-edge diamond-free cubic graph `G_AB` of Al Bazzal Figure 2 (communicated by
   Olivier Togni), `tau'_2(Y_3) = 7` for the triangular prism `Y_3`, and
   `tau'_2(K_{3,3}) = tau'_2(Q_3) = tau'_2(Pet) = 6`, establishing that the values of
   `tau'_2(G)` attained by finite connected cubic simple graphs are precisely
   `{6, 7, 8, 9}`, alongside general line-graph equivalence, subgraph monotonicity,
   disjoint-union, degree, matching-multiplicity, and proper-plus-strong subadditivity
   theorems.

## Exported Theorems

All `19` exported theorems live in [`Arxiv260524571.lean`](Arxiv260524571.lean) (`8,550`
lines, `3` public Mathlib imports and `1` private Mathlib import, `25` public definitions
and structures, `19` exported theorems, `305` private helper declarations) and are
cross-checked against [`Challenge.lean`](Challenge.lean) via
[`comparator.json`](comparator.json):

| Theorem | Line | Paper Reference |
| --- | ---: | --- |
| `Arxiv260524571.tToneChromaticIndex_eq_lineGraph` | [`#L439`](Arxiv260524571.lean#L439) | Proposition 2.1(a) |
| `Arxiv260524571.isTwoToneEdgeColoring_iff_lineGraph` | [`#L453`](Arxiv260524571.lean#L453) | Proposition 2.1(b) |
| `Arxiv260524571.twoToneChromaticIndex_eq_lineGraph` | [`#L515`](Arxiv260524571.lean#L515) | Proposition 2.1(b) |
| `Arxiv260524571.twoToneChromaticIndex_mono` | [`#L562`](Arxiv260524571.lean#L562) | Proposition 2.1(c) |
| `Arxiv260524571.twoToneChromaticIndex_disjointUnion` | [`#L577`](Arxiv260524571.lean#L577) | Proposition 2.1(d) |
| `Arxiv260524571.two_mul_maxDegree_le_twoToneChromaticIndex` | [`#L694`](Arxiv260524571.lean#L694) | Proposition 2.2(a) |
| `Arxiv260524571.matching_multiplicity_lower_bound` | [`#L705`](Arxiv260524571.lean#L705) | Proposition 2.2(b) |
| `Arxiv260524571.twoToneChromaticIndex_le_add_of_proper_strong` | [`#L759`](Arxiv260524571.lean#L759) | Proposition 2.2(c) |
| `Arxiv260524571.multigraph_subcubic_twoToneIndex_le_nine` | [`#L5190`](Arxiv260524571.lean#L5190) | Theorem 1.3(a) |
| `Arxiv260524571.subcubic_twoToneChromaticIndex_le_nine` | [`#L5236`](Arxiv260524571.lean#L5236) | Theorem 1.3(b) |
| `Arxiv260524571.conjecture_2_1_cubic_twoToneChromaticIndex_le_nine` | [`#L5244`](Arxiv260524571.lean#L5244) | Theorem 1.3(c) (Conjecture 2.1) |
| `Arxiv260524571.conjecture_2_2_clawFree_k4Free_subcubic_le_eight` | [`#L7441`](Arxiv260524571.lean#L7441) | Theorem 1.4 (claw-free Conjecture 2.2) |
| `Arxiv260524571.completeGraph_four_twoToneChromaticIndex` | [`#L7495`](Arxiv260524571.lean#L7495) | Theorem 1.6(a) |
| `Arxiv260524571.diamondGraph_twoToneChromaticIndex` | [`#L7545`](Arxiv260524571.lean#L7545) | Theorem 1.6(b) |
| `Arxiv260524571.alBazzalFig2Graph_twoToneChromaticIndex` | [`#L7795`](Arxiv260524571.lean#L7795) | Theorem 1.6(d) (Figure 2) |
| `Arxiv260524571.clawFree_subcubic_eq_nine_iff_not_isK4Free` | [`#L7878`](Arxiv260524571.lean#L7878) | Theorem 1.5 |
| `Arxiv260524571.diamondNecklace_twoToneChromaticIndex` | [`#L7905`](Arxiv260524571.lean#L7905) | Theorem 1.6(c) |
| `Arxiv260524571.prismGraph_three_twoToneChromaticIndex` | [`#L8052`](Arxiv260524571.lean#L8052) | Theorem 1.6(e) |
| `Arxiv260524571.cubic_benchmarks_and_spectrum` | [`#L8458`](Arxiv260524571.lean#L8458) | Theorem 1.6(f)-(g) |

Every exported theorem depends only on the standard Lean axioms `propext`,
`Classical.choice`, and `Quot.sound`, with zero `sorry`, zero custom axioms, zero
`decide` or `native_decide`, and zero heartbeat or linter overrides.

## Repository Layout

- `Arxiv260524571.lean` -- self-contained definitions and mechanized proofs.
- `Challenge.lean` and `Solution.lean` -- statement harness and solution entry point for
  [`leanprover/comparator`](https://github.com/leanprover/comparator).
- `comparator.json` -- comparator configuration listing all `19` exported theorems and
  permitted standard axioms (`enable_nanoda: true`).
- `formalization.yaml` -- Palomar `v0.4` metadata and source-to-Lean alignment manifest.
- `paper/arxiv_2605_24571.tex` and `paper/arxiv_2605_24571.pdf` -- self-contained 33-page
  AMS LaTeX exposition and compiled PDF.
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `docbuild/`, `scripts/`, and
  `.github/workflows/` -- Lake build, documentation, source-hygiene, metadata-validation,
  and comparator CI infrastructure.

## Verification

```bash
lake exe cache get
lake build Arxiv260524571 Challenge Solution
python3 scripts/check-lean-sources.py Arxiv260524571.lean Solution.lean
ruby scripts/validate-formalization.rb formalization.yaml
./scripts/verify-comparator.sh
```

## Authors and License

Authored by Shubham Milind Phal and Gemini (Google DeepMind). Released under the
Apache License, Version 2.0; see [`LICENSE`](LICENSE).

## Registry

Prepared for submission via https://submit.palomar-registry.org/.
