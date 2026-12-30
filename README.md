# Sharp Growth Exponents for Graphs with Nonnegative Lin–Lu–Yau Curvature (Lean 4)

Self-contained pure-Mathlib Lean 4 (`v4.35.0`) formalization of Suyu Zhao,
*Sharp Growth Exponents for Graphs with Nonnegative Lin–Lu–Yau Curvature*
([arXiv:2612.33406](https://arxiv.org/abs/2612.33406)).

## Main Results Formalized (`Challenge.lean` / `Solution.lean`)

All 5 theorems are stated verbatim over pure Mathlib types (`SimpleGraph`,
`SimpleGraph.dist`, `Fintype`, `Option`, `Set.ncard`, `Nat.choose`) with zero
custom definitions in `Challenge.lean` and zero unproved curvature axioms:

| Paper Reference | Lean Declaration (`namespace LLYCurvatureGrowth`) |
| --- | --- |
| Equation (2.1) (1-Lipschitz Laplacian comparison from $\kappa_{\mathrm{LLY}} \ge 0$) | `lly_laplacian_comparison` |
| Equation (3.1) (Preliminary uniform sphere/ball bounds $\binom{t+2d}{2d}$, $\binom{r+2d+1}{2d+1}$) | `lly_rough_sphere_and_ball_bounds` |
| Appendix A (Explicit direct ball bound $2M_d(1 + k\binom{r+k}{k})$) | `lly_explicit_direct_ball_bound` |
| Theorem 1.1 (Sharp uniform sphere $O_d((1+t)^{\lfloor d/2\rfloor-1})$ and ball $O_d(R^{\lfloor d/2\rfloor})$ bounds) | `lly_sharp_sphere_and_ball_bounds` |
| Theorem 1.1 (Sharpness: $d$-regular bipartite $\mathbb{Z}^k$ and $\mathbb{Z}^k \square K_2$) | `lly_sharpness_even_and_odd` |

## Proof Architecture

- `LLYCurvatureGrowth/Laplacian.lean`: Graph-distance properties, finite spheres/balls, lazy simple random walk transport couplings, and direct derivation of Equation (2.1).
- `LLYCurvatureGrowth/OrderedTree.lean`: Prefix-excluding lexicographic geodesic-tree order (`lexDiffLT`), stars-and-bars rank counting, Lemma 2.1, and Equation (3.1).
- `LLYCurvatureGrowth/PiecePartition.lean`: Lemma 3.1 partition into $\le M_d$ rooted pieces, Equation (3.2) local vertex inequality, Appendix A explicit ball bound, and Section 4 contracting sphere recurrence yielding Theorem 1.1.
- `LLYCurvatureGrowth/Sharpness.lean`: Explicit $\mathbb{Z}^k$ (even $d$) and $\mathbb{Z}^k \square K_2$ (odd $d$) constructions proving connectivity, $d$-regularity, bipartiteness, $\kappa_{\mathrm{LLY}} \ge 0$ via translation couplings, and binomial sphere/ball lower bounds.

## Verification

- Toolchain: Lean `v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`
- Strict build: `-DwarningAsError=true` with zero `sorry`/`admit`/`native_decide` outside `Challenge.lean`
- Axioms: `[propext, Quot.sound, Classical.choice]`
- Multi-kernel verification: `lake comparator` (`con-ron --verified`, `nanoda_bin`, Lean default kernel)
