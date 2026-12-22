# Lean formalization of the compact paper (variant 02)

Machine-checked proofs, in Lean 4 with Mathlib, of every theorem, lemma, proposition and
corollary in the paper, together with the exact certificates quoted
in its text.

## Build

```sh
cd lean
lake exe cache get   # first time only: downloads prebuilt Mathlib (several GB)
lake build
```

Toolchain: `leanprover/lean4:v4.37.1` (`lean-toolchain`), Mathlib tag `v4.37.1`
(`lakefile.toml`, pinned in `lake-manifest.json`). A successful build has no errors,
warnings or `sorry`. Every result listed below depends only on Lean's standard axioms
`propext`, `Classical.choice` and `Quot.sound`. To check this, run `#print axioms <name>`
after `import FuzzyCloseness`. No proof uses `native_decide`; finite graph facts are checked
with `decide +kernel`.

## Conventions (`FuzzyCloseness/Defs.lean`)

* A graph is a Mathlib `Digraph V` on a finite type with decidable adjacency. Adding an arc
  is `addArc G x y`; the graph `G - x` is `removeVertex G x` (x stays as an isolated vertex).
* `inBall G v t` is the set of vertices with a directed walk of length ≤ t **into** `v`.
  `reach G v t = R_v(t)` excludes `v`. `inDist G u v : ℕ∞` is `⊤` when `u` cannot reach `v`.
* `score G Q g v` is the quantifier-guided OWA: the memberships `g(d(u,v))` of all sources
  `u ≠ v` (with `g(∞) = 0`) are **sorted in descending order** (`Tuple.sort`) and weighted by
  `Q(j/N) − Q((j−1)/N)`, with `N = |V| − 1`. The reach identity is proved from this
  definition rather than assumed.
* A discount `g : ℕ → ℝ` is constrained only on `t ≥ 1` (`IsDiscount`, `DiscretelyConvex`),
  so that `harmonic t = 1/t` fits. A quantifier (`IsQuantifier`) is nondecreasing on [0,1],
  with `Q 0 = 0` and `Q 1 = 1`.
* `powOwa p ξ` is the power-weighted OWA `F_p` of a vector, 0-indexed.

## Paper result → Lean theorem

| Paper | Lean (namespace `FuzzyCloseness`) | File |
|---|---|---|
| Prop. 1 (reach identity) | `reach_identity_finite`, `reach_identity_unreachable`, `reach_identity_infinite`; general cut-off: `score_eq_reach_sum` | `ReachIdentity.lean` |
| §1.2 affine shell reduction | `shell_sum_eq` | `PowerMean.lean` |
| Rank clauses, strict rank, score monotonicity from (strict) gain dominance; `Γ(x) = 0` | `rank_clauses_of_gainDominance`, `strict_rank_of_strictGainDominance`, `score_mono_of_strictGainDominance`, `gain_source_eq_zero` | `Dominance.lean` |
| Lemma 2 (incoming path comparison) | `inDist_addArc_source`, `reach_addArc_source`, `reach_addArc_target_one`, `reach_addArc_of_unreachable`, `path_comparison` | `PathLemma.lean` |
| Thm. 3 (grid-concave gain dominance) | `gain_dominance`, `strict_gain_dominance` | `Dominance.lean` |
| Thm. 4 (finite curvature and tail) | `finite_curvature`, `finite_curvature_strict` (conditions `CondF`, `CondT`, `CondFStrictOne`) | `Dominance.lean` |
| Ratio form after eq. (visual-L) | `condFT_of_ratio`, `condFStrictOne_of_ratio` | `Families.lean` |
| Prop. 5 (family thresholds) | `powQ_strict_dominance`, `Lambda_powQ`, `expQ_gridConcave`, `Lambda_expQ`, `expDiscount_dominance_of_Lambda`, `expDiscount_strict_dominance_of_Lambda`, `harmonic_strict_dominance_of_Lambda`, `mostQ_not_condF` | `Families.lean` |
| Cor. 6 (size-uniform exponential window) | `uniform_exponential_window` | `Families.lean` |
| Midpoint certificate | `midpoint_obstruction` | `Separation.lean` |
| Thm. 7 (two free-sign separations) | `separation_sqrt_harmonic`, `separation_sqrt_halfExp`, `separation_sq_harmonic`, `separation_sq_halfExp` | `Separation.lean` |
| Eqs. (visual-sbp), (visual-andness) and the orness facts | `powOwa_sbp`, `orness_powWeight`, `orness_powWeight_strictAnti`, `orness_powWeight_one`, `orness_powWeight_limits` | `HighPower.lean` |
| Prop. 8 (pairwise high-power order) | `powOwa_tendsto_last`, `powOwa_eventual_sign` | `HighPower.lean` |
| Prop. 9 (low-power hierarchy) | `powOwa_hasSum_Phi`, `powOwa_low_order`, `Phi_separates` | `LowPower.lean` |
| Eq. (visual-logreach) | `score_logReach_expansion` | `LowPower.lean` |
| Prop. 10 (no graph-size-uniform exponent) | `noUniformGraph_stronglyConnected`, `noUniform_score_v1`, `noUniform_score_v2`, `no_uniform_exponent` | `NoUniform.lean` |
| §2.1 seven-vertex reversal, eq. (visual-reversal-scores) | `reversal_scores`, `reversal_example` | `Certificates.lean` |
| §2.2 six-vertex strongly connected tie reversal | `strongGraph_stronglyConnected`, `strong_scores` | `Certificates.lean` |
| §3 three-vertex weak case | `weak_example` | `Certificates.lean` |

`Graph.lean` contains the basic API for balls, walks, stabilization at radius `N`, distances
and arc addition.

## Findings from the formalization

No result of the paper turned out to be false, and every number checked by Lean matched the
paper. The formal proofs show that some hypotheses are stronger than needed:

* **Theorems 3 and 4 do not need `g(t) → 0`.** Both are proved from the finite reach
  identity with a finite cut-off. The paper and the Lean statements now omit this
  hypothesis.
* **Propositions 8 and 9 hold for arbitrary real vectors**, not only for decreasing
  nonnegative ones. The paper now states them this way.
* **The comparison part of Lemma 2 (`path_comparison`) needs neither `x ≠ y` nor a
  missing arc** (hypotheses named `_hxy` and `_hmiss`). This is not in the paper: with an
  existing arc or with `x = y`, no distance changes, so the extra generality adds nothing.
* **The strict ratio criterion needs `a_{1+κ} ≥ 0`.** This always holds for a discount. The
  first Lean statement of `condFStrictOne_of_ratio` omitted the discount hypothesis and was
  false; the theorem now assumes `IsDiscount g`.

## Not formalized

* Descriptive remarks that are not stated as results, for example that the separation graphs
  have three nontrivial weakly connected components, or the remarks after Corollary 6 on
  `Λ_N ≥ p(N−1)^{p−1}` and on the sizes `r²` certifies.
* The rest of the archive of 22 reversal certificates. Only the two certificates printed in
  the text are formalized.
* The Choquet and ordered-median interpretations, and the mapping of power-mean parameters to
  the cited operator. Only the affine reduction `shell_sum_eq` is formalized.
* The computational evidence in §7 (enumerations, sampling, public networks).
