import FuzzyCloseness.Dominance

/-!
# Exact certificates stated in the paper

the paper, §2 (seven-vertex reversal, eq.
`visual-reversal-scores`; six-vertex strongly connected tie reversal) and §3 (three-vertex
weak case after Theorem 3).
-/

open Finset

namespace FuzzyCloseness

/-- The digraph on `Fin n` with the listed arcs. -/
def arcGraph (n : ℕ) (arcs : List (ℕ × ℕ)) : Digraph (Fin n) where
  Adj a b := (a.val, b.val) ∈ arcs

instance (n : ℕ) (arcs : List (ℕ × ℕ)) : DecidableRel (arcGraph n arcs).Adj :=
  fun a b => inferInstanceAs (Decidable ((a.val, b.val) ∈ arcs))

/-- Reach identity with cut-off `N = |V| - 1`. -/
theorem score_eq_card_sum {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (Q : ℝ → ℝ) (hQ0 : Q 0 = 0) (g : ℕ → ℝ) (hg : IsDiscount g) (v : V)
    (hV : 2 ≤ Fintype.card V) :
    score G Q g v =
      ∑ t ∈ Finset.Ico 1 (Fintype.card V - 1),
          drop g t * grid Q (Fintype.card V - 1) (reach G v t) +
        g (Fintype.card V - 1) * grid Q (Fintype.card V - 1) (reach G v (Fintype.card V - 1)) :=
  score_eq_reach_sum G Q hQ0 g hg v _ (by omega) (fun _ hu => inDist_le_card G hu)

theorem expDiscount_isDiscount' {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    IsDiscount (expDiscount δ) where
  nonneg t _ := by unfold expDiscount; positivity
  antitone t _ := by unfold expDiscount; exact pow_le_pow_of_le_one h0 h1 (by omega)

/-! ## Seven-vertex reversal (`Q(r) = r⁴`, `g(t) = 4^{-t}`) -/

/-- Arcs `1→0, 2→1, 3→2, 4→2, 4→3, 5→0, 5→2, 5→4, 6→4`. -/
def reversalArcs : List (ℕ × ℕ) :=
  [(1, 0), (2, 1), (3, 2), (4, 2), (4, 3), (5, 0), (5, 2), (5, 4), (6, 4)]

/-- The seven-vertex graph of §2.1. -/
abbrev reversalGraph : Digraph (Fin 7) := arcGraph 7 reversalArcs

set_option maxRecDepth 100000 in
/-- Reach values used by the certificates. -/
theorem reversal_reach :
    reach reversalGraph 1 1 = 1 ∧
    reach reversalGraph 1 2 = 4 ∧
    reach reversalGraph 1 3 = 5 ∧
    reach reversalGraph 1 4 = 5 ∧
    reach reversalGraph 1 5 = 5 ∧
    reach reversalGraph 1 6 = 5 ∧
    reach reversalGraph 0 1 = 2 ∧
    reach reversalGraph 0 2 = 3 ∧
    reach reversalGraph 0 3 = 5 ∧
    reach reversalGraph 0 4 = 6 ∧
    reach reversalGraph 0 5 = 6 ∧
    reach reversalGraph 0 6 = 6 ∧
    reach (addArc reversalGraph 3 1) 1 1 = 2 ∧
    reach (addArc reversalGraph 3 1) 1 2 = 4 ∧
    reach (addArc reversalGraph 3 1) 1 3 = 5 ∧
    reach (addArc reversalGraph 3 1) 1 4 = 5 ∧
    reach (addArc reversalGraph 3 1) 1 5 = 5 ∧
    reach (addArc reversalGraph 3 1) 1 6 = 5 ∧
    reach (addArc reversalGraph 3 1) 0 1 = 2 ∧
    reach (addArc reversalGraph 3 1) 0 2 = 4 ∧
    reach (addArc reversalGraph 3 1) 0 3 = 5 ∧
    reach (addArc reversalGraph 3 1) 0 4 = 6 ∧
    reach (addArc reversalGraph 3 1) 0 5 = 6 ∧
    reach (addArc reversalGraph 3 1) 0 6 = 6 := by
  decide +kernel

theorem reversal_missing : ¬ reversalGraph.Adj 3 1 := by
  decide

/-- Eq. `visual-reversal-scores`: `331776 C(y) = 5620`, `331776 C'(y) = 6340`,
`331776 C(z) = 4911`, `331776 C'(z) = 7011` with `x = 3`, `y = 1`, `z = 0`. -/
theorem reversal_scores :
    score reversalGraph (fun r => r ^ 4) (expDiscount (1 / 4)) 1 = 5620 / 331776 ∧
    score (addArc reversalGraph 3 1) (fun r => r ^ 4) (expDiscount (1 / 4)) 1 = 6340 / 331776 ∧
    score reversalGraph (fun r => r ^ 4) (expDiscount (1 / 4)) 0 = 4911 / 331776 ∧
    score (addArc reversalGraph 3 1) (fun r => r ^ 4) (expDiscount (1 / 4)) 0 =
      7011 / 331776 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [score_eq_card_sum _ _ (by norm_num) _
      (expDiscount_isDiscount' (by norm_num) (by norm_num)) _ (by simp)] <;>
    simp only [Fintype.card_fin, Nat.reduceSub, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.reduceAdd, reversal_reach, grid, drop, expDiscount] <;>
    norm_num

/-- The reversal: the target leads, improves, and is overtaken. -/
theorem reversal_example :
    score reversalGraph (fun r => r ^ 4) (expDiscount (1 / 4)) 0 <
        score reversalGraph (fun r => r ^ 4) (expDiscount (1 / 4)) 1 ∧
    score reversalGraph (fun r => r ^ 4) (expDiscount (1 / 4)) 1 <
        score (addArc reversalGraph 3 1) (fun r => r ^ 4) (expDiscount (1 / 4)) 1 ∧
    score (addArc reversalGraph 3 1) (fun r => r ^ 4) (expDiscount (1 / 4)) 1 <
        score (addArc reversalGraph 3 1) (fun r => r ^ 4) (expDiscount (1 / 4)) 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := reversal_scores
  rw [h1, h2, h3, h4]
  norm_num

/-! ## Six-vertex strongly connected tie reversal (`Q(r) = r⁴`, `g(t) = 2^{-t}`) -/

/-- Arcs `0→1, 0→5, 1→0, 2→3, 3→2, 3→4, 4→3, 4→5, 5→0, 5→4`. -/
def strongArcs : List (ℕ × ℕ) :=
  [(0, 1), (0, 5), (1, 0), (2, 3), (3, 2), (3, 4), (4, 3), (4, 5), (5, 0), (5, 4)]

abbrev strongGraph : Digraph (Fin 6) := arcGraph 6 strongArcs

set_option maxRecDepth 100000 in
/-- Reach values used by the certificates. -/
theorem strong_reach :
    reach strongGraph 5 1 = 2 ∧
    reach strongGraph 5 2 = 4 ∧
    reach strongGraph 5 3 = 5 ∧
    reach strongGraph 5 4 = 5 ∧
    reach strongGraph 5 5 = 5 ∧
    reach strongGraph 4 1 = 2 ∧
    reach strongGraph 4 2 = 4 ∧
    reach strongGraph 4 3 = 5 ∧
    reach strongGraph 4 4 = 5 ∧
    reach strongGraph 4 5 = 5 ∧
    reach (addArc strongGraph 1 5) 5 1 = 3 ∧
    reach (addArc strongGraph 1 5) 5 2 = 4 ∧
    reach (addArc strongGraph 1 5) 5 3 = 5 ∧
    reach (addArc strongGraph 1 5) 5 4 = 5 ∧
    reach (addArc strongGraph 1 5) 5 5 = 5 ∧
    reach (addArc strongGraph 1 5) 4 1 = 2 ∧
    reach (addArc strongGraph 1 5) 4 2 = 5 ∧
    reach (addArc strongGraph 1 5) 4 3 = 5 ∧
    reach (addArc strongGraph 1 5) 4 4 = 5 ∧
    reach (addArc strongGraph 1 5) 4 5 = 5 := by
  decide +kernel

theorem strongGraph_stronglyConnected (u v : Fin 6) : ∃ t, u ∈ inBall strongGraph v t := by
  have h : ∀ u v : Fin 6, u ∈ inBall strongGraph v 5 := by decide +kernel
  exact ⟨5, h u v⟩

theorem strong_missing : ¬ strongGraph.Adj 1 5 := by
  decide

/-- `C(5) = C(4) = 913/5000`, `C'(5) = 1043/5000 < C'(4) = 641/2500`. -/
theorem strong_scores :
    score strongGraph (fun r => r ^ 4) (expDiscount (1 / 2)) 5 = 913 / 5000 ∧
    score strongGraph (fun r => r ^ 4) (expDiscount (1 / 2)) 4 = 913 / 5000 ∧
    score (addArc strongGraph 1 5) (fun r => r ^ 4) (expDiscount (1 / 2)) 5 = 1043 / 5000 ∧
    score (addArc strongGraph 1 5) (fun r => r ^ 4) (expDiscount (1 / 2)) 4 = 641 / 2500 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [score_eq_card_sum _ _ (by norm_num) _
      (expDiscount_isDiscount' (by norm_num) (by norm_num)) _ (by simp)] <;>
    simp only [Fintype.card_fin, Nat.reduceSub, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.reduceAdd, strong_reach, grid, drop, expDiscount] <;>
    norm_num

/-! ## Three-vertex weak case (`Q(r) = min(2r, 1)`, `g(t) = 2^{-t}`) -/

/-- Vertices `x = 0`, `y = 1`, `z = 2`; arcs `z → y`, `x → z`; the arc `x → y` is added. -/
abbrev weakGraph : Digraph (Fin 3) := arcGraph 3 [(2, 1), (0, 2)]

set_option maxRecDepth 100000 in
/-- Reach values used by the certificates. -/
theorem weak_reach :
    reach weakGraph 0 1 = 0 ∧
    reach weakGraph 0 2 = 0 ∧
    reach weakGraph 1 1 = 1 ∧
    reach weakGraph 1 2 = 2 ∧
    reach weakGraph 2 1 = 1 ∧
    reach weakGraph 2 2 = 1 ∧
    reach (addArc weakGraph 0 1) 0 1 = 0 ∧
    reach (addArc weakGraph 0 1) 0 2 = 0 ∧
    reach (addArc weakGraph 0 1) 1 1 = 2 ∧
    reach (addArc weakGraph 0 1) 1 2 = 2 ∧
    reach (addArc weakGraph 0 1) 2 1 = 1 ∧
    reach (addArc weakGraph 0 1) 2 2 = 1 := by
  decide +kernel

/-- All six scores of the three-vertex weak case. -/
theorem weak_scores :
    score weakGraph (fun r => min (2 * r) 1) (expDiscount (1 / 2)) 0 = 0 ∧
    score weakGraph (fun r => min (2 * r) 1) (expDiscount (1 / 2)) 1 = 1 / 2 ∧
    score weakGraph (fun r => min (2 * r) 1) (expDiscount (1 / 2)) 2 = 1 / 2 ∧
    score (addArc weakGraph 0 1) (fun r => min (2 * r) 1) (expDiscount (1 / 2)) 0 = 0 ∧
    score (addArc weakGraph 0 1) (fun r => min (2 * r) 1) (expDiscount (1 / 2)) 1 = 1 / 2 ∧
    score (addArc weakGraph 0 1) (fun r => min (2 * r) 1) (expDiscount (1 / 2)) 2 = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [score_eq_card_sum _ _ (by norm_num) _ (expDiscount_isDiscount' (by norm_num) (by norm_num))
      _ (by simp)] <;>
    simp only [Fintype.card_fin, Nat.reduceSub, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.reduceAdd, weak_reach, grid, drop, expDiscount] <;>
    norm_num

/-- Gain dominance holds, but neither score monotonicity nor strict rank monotonicity:
both `y` and `z` score `1/2` before and after the addition. -/
theorem weak_example :
    GridConcave (fun r => min (2 * r) 1) 2 ∧
    score weakGraph (fun r => min (2 * r) 1) (expDiscount (1 / 2)) 1 = 1 / 2 ∧
    score weakGraph (fun r => min (2 * r) 1) (expDiscount (1 / 2)) 2 = 1 / 2 ∧
    score (addArc weakGraph 0 1) (fun r => min (2 * r) 1) (expDiscount (1 / 2)) 1 = 1 / 2 ∧
    score (addArc weakGraph 0 1) (fun r => min (2 * r) 1) (expDiscount (1 / 2)) 2 = 1 / 2 ∧
    GainDominance weakGraph 0 1 (fun r => min (2 * r) 1) (expDiscount (1 / 2)) ∧
    ¬ StrictGainDominance weakGraph 0 1 (fun r => min (2 * r) 1) (expDiscount (1 / 2)) := by
  obtain ⟨s0, s1, s2, s0', s1', s2'⟩ := weak_scores
  refine ⟨?_, s1, s2, s1', s2', ?_, ?_⟩
  · intro j hj
    obtain rfl : j = 0 := by omega
    norm_num [grid]
  · intro z hz
    obtain rfl | rfl : z = 0 ∨ z = 2 := by revert z; decide
    · simp only [gain, s0, s0', s1, s1']; norm_num
    · simp only [gain, s2, s2', s1, s1']; norm_num
  · intro h
    have := h 2 (by decide)
    simp only [gain, s2, s2', s1, s1'] at this
    norm_num at this

end FuzzyCloseness
