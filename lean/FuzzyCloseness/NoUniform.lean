import FuzzyCloseness.ReachIdentity

/-!
# Proposition 10 (No graph-size-uniform exponent)

the paper, Proposition `prop:visual-nouniform`. The graph `G_M`
has vertex type `Fin (M + 4)`: `v₁ = 0`, `v₂ = 1`, `v₃ = 2`, `v₄ = 3` and leaves
`ℓ_i = i + 3` for `1 ≤ i ≤ M` (that is, the vertices `4, …, M + 3`).
-/

open Finset Filter Topology

namespace FuzzyCloseness

/-- Adjacency of `G_M`:
`v₂→v₁, v₃→v₂, v₄→v₃, v₁→v₂, v₁→v₄, v₁→ℓ_i, ℓ_i→v₁`. -/
def noUniformAdj (M : ℕ) (a b : Fin (M + 4)) : Prop :=
  (a.val = 1 ∧ b.val = 0) ∨ (a.val = 2 ∧ b.val = 1) ∨ (a.val = 3 ∧ b.val = 2) ∨
    (a.val = 0 ∧ b.val = 1) ∨ (a.val = 0 ∧ b.val = 3) ∨
    (a.val = 0 ∧ 4 ≤ b.val) ∨ (4 ≤ a.val ∧ b.val = 0)

/-- The digraph `G_M`. -/
def noUniformGraph (M : ℕ) : Digraph (Fin (M + 4)) where
  Adj := noUniformAdj M

instance (M : ℕ) : DecidableRel (noUniformGraph M).Adj :=
  fun a b => by unfold noUniformGraph noUniformAdj; infer_instance

/-- Explicit form of the adjacency of `G_M`. -/
theorem nu_adj (M : ℕ) (a b : Fin (M + 4)) : (noUniformGraph M).Adj a b ↔
    ((a.val = 1 ∧ b.val = 0) ∨ (a.val = 2 ∧ b.val = 1) ∨ (a.val = 3 ∧ b.val = 2) ∨
      (a.val = 0 ∧ b.val = 1) ∨ (a.val = 0 ∧ b.val = 3) ∨
      (a.val = 0 ∧ 4 ≤ b.val) ∨ (4 ≤ a.val ∧ b.val = 0)) := Iff.rfl

theorem nu_val_zero (M : ℕ) : ((0 : Fin (M + 4)) : ℕ) = 0 := by simp

theorem nu_val_one (M : ℕ) : ((1 : Fin (M + 4)) : ℕ) = 1 := by simp

/-- Close an adjacency goal of `G_M` between vertices with known indices. -/
macro "nu_adj_tac" : tactic =>
  `(tactic| (simp only [nu_adj, Fin.val_mk, nu_val_zero, nu_val_one, true_and, and_true,
    true_or, or_true] <;> omega))

/-- Concatenation of incoming balls. -/
theorem inBall_trans {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] {u w v : V} {s t : ℕ} (hu : u ∈ inBall G w s)
    (hw : w ∈ inBall G v t) : u ∈ inBall G v (s + t) := by
  induction s generalizing u with
  | zero =>
    rw [mem_inBall_zero] at hu
    subst hu
    simpa using hw
  | succ s ih =>
    rw [show s + 1 + t = (s + t) + 1 by omega, mem_inBall_succ]
    rw [mem_inBall_succ] at hu
    rcases hu with hu | ⟨x, hx, ha⟩
    · exact Or.inl (ih hu)
    · exact Or.inr ⟨x, ih hx, ha⟩

theorem nu_ball_v1_one (M : ℕ) (u : Fin (M + 4)) :
    u ∈ inBall (noUniformGraph M) 0 1 ↔ u.val = 0 ∨ u.val = 1 ∨ 4 ≤ u.val := by
  simp only [mem_inBall_succ, mem_inBall_zero, exists_eq_left]
  simp only [nu_adj, Fin.ext_iff, nu_val_zero, and_true]
  omega

theorem nu_ball_v1_two (M : ℕ) (u : Fin (M + 4)) :
    u ∈ inBall (noUniformGraph M) 0 2 ↔ u.val ≠ 3 := by
  rw [mem_inBall_succ, nu_ball_v1_one]
  constructor
  · rintro (h | ⟨w, hw, ha⟩)
    · omega
    · rw [nu_ball_v1_one] at hw; rw [nu_adj] at ha; omega
  · intro h
    by_cases h' : u.val = 0 ∨ u.val = 1 ∨ 4 ≤ u.val
    · exact Or.inl h'
    · refine Or.inr ⟨⟨1, by omega⟩, (nu_ball_v1_one M _).2 (by simp), ?_⟩
      nu_adj_tac

theorem nu_ball_v1_three (M : ℕ) (u : Fin (M + 4)) :
    u ∈ inBall (noUniformGraph M) 0 3 := by
  rw [mem_inBall_succ, nu_ball_v1_two]
  by_cases h : u.val = 3
  · refine Or.inr ⟨⟨2, by omega⟩, (nu_ball_v1_two M _).2 (by simp), ?_⟩
    nu_adj_tac
  · exact Or.inl h

theorem nu_ball_v2_one (M : ℕ) (u : Fin (M + 4)) :
    u ∈ inBall (noUniformGraph M) 1 1 ↔ u.val ≤ 2 := by
  simp only [mem_inBall_succ, mem_inBall_zero, exists_eq_left]
  simp only [nu_adj, Fin.ext_iff, nu_val_one, and_true]
  omega

theorem nu_ball_v2_two (M : ℕ) (u : Fin (M + 4)) :
    u ∈ inBall (noUniformGraph M) 1 2 := by
  rw [mem_inBall_succ, nu_ball_v2_one]
  by_cases h : u.val ≤ 2
  · exact Or.inl h
  by_cases h3 : u.val = 3
  · refine Or.inr ⟨⟨2, by omega⟩, (nu_ball_v2_one M _).2 (by simp), ?_⟩
    nu_adj_tac
  · refine Or.inr ⟨⟨0, by omega⟩, (nu_ball_v2_one M _).2 (by simp), ?_⟩
    nu_adj_tac

/-- `v₁` reaches every vertex within two steps. -/
theorem nu_zero_mem (M : ℕ) (v : Fin (M + 4)) :
    (0 : Fin (M + 4)) ∈ inBall (noUniformGraph M) v 2 := by
  rw [mem_inBall_succ, mem_inBall_succ, mem_inBall_zero]
  by_cases h0 : v.val = 0
  · exact Or.inl (Or.inl (Fin.ext (by simp [h0])))
  by_cases h2 : v.val = 2
  · refine Or.inr ⟨(⟨3, by omega⟩ : Fin (M + 4)),
      (mem_inBall_succ _).2 (Or.inr ⟨v, (mem_inBall_zero _).2 rfl, ?_⟩), ?_⟩
    · nu_adj_tac
    · nu_adj_tac
  · refine Or.inl (Or.inr ⟨v, (mem_inBall_zero _).2 rfl, ?_⟩)
    nu_adj_tac

theorem nu_card (M : ℕ) : Fintype.card (Fin (M + 4)) - 1 = M + 3 := by simp

theorem nu_reach_v1_one (M : ℕ) : reach (noUniformGraph M) 0 1 = M + 1 := by
  have : (inBall (noUniformGraph M) 0 1).erase 0 =
      univ \ {⟨0, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} := by
    ext u
    rw [mem_erase, nu_ball_v1_one, Finset.mem_sdiff]
    simp only [mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff, nu_val_zero, ne_eq]
    omega
  rw [reach, this, card_univ_sdiff, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simp
  · simp [Fin.ext_iff]
  · simp [Fin.ext_iff]

theorem nu_reach_v1_two (M : ℕ) : reach (noUniformGraph M) 0 2 = M + 2 := by
  have : (inBall (noUniformGraph M) 0 2).erase 0 =
      univ \ {⟨0, by omega⟩, ⟨3, by omega⟩} := by
    ext u
    rw [mem_erase, nu_ball_v1_two, Finset.mem_sdiff]
    simp only [mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff, nu_val_zero, ne_eq]
    omega
  rw [reach, this, card_univ_sdiff, card_insert_of_notMem, card_singleton]
  · simp
  · simp [Fin.ext_iff]

theorem nu_reach_v1_three (M : ℕ) : reach (noUniformGraph M) 0 3 = M + 3 := by
  have : inBall (noUniformGraph M) 0 3 = univ := by
    ext u; simp [nu_ball_v1_three]
  rw [reach, this, card_erase_of_mem (mem_univ _)]
  simp

theorem nu_reach_v2_one (M : ℕ) : reach (noUniformGraph M) 1 1 = 2 := by
  have : (inBall (noUniformGraph M) 1 1).erase 1 = {⟨0, by omega⟩, ⟨2, by omega⟩} := by
    ext u
    rw [mem_erase, nu_ball_v2_one]
    simp only [mem_insert, mem_singleton, Fin.ext_iff, nu_val_one, ne_eq]
    omega
  rw [reach, this, card_insert_of_notMem, card_singleton]
  simp [Fin.ext_iff]

theorem nu_reach_v2_two (M : ℕ) : reach (noUniformGraph M) 1 2 = M + 3 := by
  have : inBall (noUniformGraph M) 1 2 = univ := by
    ext u; simp [nu_ball_v2_two]
  rw [reach, this, card_erase_of_mem (mem_univ _)]
  simp

/-- `G_M` is strongly connected. -/
theorem noUniformGraph_stronglyConnected (M : ℕ) (u v : Fin (M + 4)) :
    ∃ t, u ∈ inBall (noUniformGraph M) v t :=
  ⟨3 + 2, inBall_trans _ (nu_ball_v1_three M u) (nu_zero_mem M v)⟩

theorem nu_powQ_zero {p : ℝ} (hp : 0 < p) : powQ p 0 = 0 := by
  simp [powQ, Real.zero_rpow hp.ne']

/-- Eq. `visual-no-uniform`, first line (`N = M + 3`). -/
theorem noUniform_score_v1 (M : ℕ) (hM : 1 ≤ M) (g : ℕ → ℝ) (hg : IsDiscount g) {p : ℝ}
    (hp : 0 < p) :
    score (noUniformGraph M) (powQ p) g 0 =
      g 3 + (g 2 - g 3) * (((M + 3 : ℕ) - 1 : ℝ) / (M + 3 : ℕ)) ^ p +
        (g 1 - g 2) * (((M + 3 : ℕ) - 2 : ℝ) / (M + 3 : ℕ)) ^ p := by
  rw [score_eq_reach_sum _ _ (nu_powQ_zero hp) g hg 0 3 (by norm_num)
    (fun u _ => (inDist_le_iff _).2 (nu_ball_v1_three M u))]
  rw [nu_card, show Finset.Ico 1 3 = {1, 2} by decide, sum_pair (by norm_num),
    nu_reach_v1_one, nu_reach_v1_two, nu_reach_v1_three]
  have hN : ((M + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  have e1 : ((M + 1 : ℕ) : ℝ) = ((M + 3 : ℕ) : ℝ) - 2 := by push_cast; ring
  have e2 : ((M + 2 : ℕ) : ℝ) = ((M + 3 : ℕ) : ℝ) - 1 := by push_cast; ring
  simp only [grid, powQ, drop]
  rw [e1, e2, div_self hN, Real.one_rpow]
  ring

/-- Eq. `visual-no-uniform`, second line. -/
theorem noUniform_score_v2 (M : ℕ) (hM : 1 ≤ M) (g : ℕ → ℝ) (hg : IsDiscount g) {p : ℝ}
    (hp : 0 < p) :
    score (noUniformGraph M) (powQ p) g 1 =
      g 2 + (g 1 - g 2) * ((2 : ℝ) / (M + 3 : ℕ)) ^ p := by
  rw [score_eq_reach_sum _ _ (nu_powQ_zero hp) g hg 1 2 (by norm_num)
    (fun u _ => (inDist_le_iff _).2 (nu_ball_v2_two M u))]
  rw [nu_card, show Finset.Ico 1 2 = {1} by decide, sum_singleton,
    nu_reach_v2_one, nu_reach_v2_two]
  have hN : ((M + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [grid, powQ, drop]
  rw [div_self hN, Real.one_rpow]
  push_cast
  ring

theorem nu_tendsto_frac (c : ℝ) :
    Tendsto (fun M : ℕ => (((M + 3 : ℕ) : ℝ) - c) / ((M + 3 : ℕ) : ℝ)) atTop (𝓝 1) := by
  have hx : Tendsto (fun M : ℕ => ((M + 3 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)
  have h : Tendsto (fun M : ℕ => 1 - c * ((M + 3 : ℕ) : ℝ)⁻¹) atTop (𝓝 (1 - c * 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hx))
  rw [mul_zero, sub_zero] at h
  refine h.congr (fun M => ?_)
  have hN : ((M + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

theorem nu_tendsto_two_div :
    Tendsto (fun M : ℕ => (2 : ℝ) / ((M + 3 : ℕ) : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3))

/-- **Prop. 10.** For every prescribed `P > 0` there is `M ≥ 1` such that
`C_P(v₁) > C_P(v₂)` on `G_M`, although `v₂` outranks `v₁` for all sufficiently large `p` on
that same graph. -/
theorem no_uniform_exponent (g : ℕ → ℝ) (hg : IsDiscount g) (h12 : g 2 < g 1)
    (h23 : g 3 < g 2) (P : ℝ) (hP : 0 < P) :
    ∃ M, 1 ≤ M ∧
      score (noUniformGraph M) (powQ P) g 1 < score (noUniformGraph M) (powQ P) g 0 ∧
      ∃ P', ∀ p, P' < p →
        score (noUniformGraph M) (powQ p) g 0 < score (noUniformGraph M) (powQ p) g 1 := by
  have hF : Tendsto (fun M : ℕ =>
      (g 3 + (g 2 - g 3) * ((((M + 3 : ℕ) : ℝ) - 1) / ((M + 3 : ℕ) : ℝ)) ^ P +
        (g 1 - g 2) * ((((M + 3 : ℕ) : ℝ) - 2) / ((M + 3 : ℕ) : ℝ)) ^ P) -
      (g 2 + (g 1 - g 2) * ((2 : ℝ) / ((M + 3 : ℕ) : ℝ)) ^ P)) atTop
      (𝓝 ((g 3 + (g 2 - g 3) * 1 ^ P + (g 1 - g 2) * 1 ^ P) - (g 2 + (g 1 - g 2) * 0 ^ P))) :=
    ((tendsto_const_nhds.add
      (tendsto_const_nhds.mul ((nu_tendsto_frac 1).rpow_const (Or.inr hP.le)))).add
      (tendsto_const_nhds.mul ((nu_tendsto_frac 2).rpow_const (Or.inr hP.le)))).sub
      (tendsto_const_nhds.add
        (tendsto_const_nhds.mul (nu_tendsto_two_div.rpow_const (Or.inr hP.le))))
  have hpos : (0 : ℝ) < (g 3 + (g 2 - g 3) * 1 ^ P + (g 1 - g 2) * 1 ^ P) -
      (g 2 + (g 1 - g 2) * 0 ^ P) := by
    rw [Real.one_rpow, Real.zero_rpow hP.ne']; linarith
  obtain ⟨M, hMF, hM1⟩ := ((hF.eventually_const_lt hpos).and (eventually_ge_atTop 1)).exists
  refine ⟨M, hM1, ?_, ?_⟩
  · rw [noUniform_score_v1 M hM1 g hg hP, noUniform_score_v2 M hM1 g hg hP]
    linarith
  · have hN : (4 : ℝ) ≤ ((M + 3 : ℕ) : ℝ) := by push_cast; norm_cast; omega
    have hb : ∀ c : ℝ, 0 < c → c ≤ 3 → Tendsto (fun p : ℝ => ((((M + 3 : ℕ) : ℝ) - c) /
        ((M + 3 : ℕ) : ℝ)) ^ p) atTop (𝓝 0) := by
      intro c hc0 hc3
      apply tendsto_rpow_atTop_of_base_lt_one
      · have : 0 ≤ (((M + 3 : ℕ) : ℝ) - c) / ((M + 3 : ℕ) : ℝ) :=
          div_nonneg (by linarith) (by linarith)
        linarith
      · rw [div_lt_one (by linarith)]; linarith
    have h2 : Tendsto (fun p : ℝ => ((2 : ℝ) / ((M + 3 : ℕ) : ℝ)) ^ p) atTop (𝓝 0) := by
      apply tendsto_rpow_atTop_of_base_lt_one
      · have : 0 ≤ (2 : ℝ) / ((M + 3 : ℕ) : ℝ) := div_nonneg (by norm_num) (by linarith)
        linarith
      · rw [div_lt_one (by linarith)]; linarith
    have hG : Tendsto (fun p : ℝ =>
        (g 3 + (g 2 - g 3) * ((((M + 3 : ℕ) : ℝ) - 1) / ((M + 3 : ℕ) : ℝ)) ^ p +
          (g 1 - g 2) * ((((M + 3 : ℕ) : ℝ) - 2) / ((M + 3 : ℕ) : ℝ)) ^ p) -
        (g 2 + (g 1 - g 2) * ((2 : ℝ) / ((M + 3 : ℕ) : ℝ)) ^ p)) atTop
        (𝓝 ((g 3 + (g 2 - g 3) * 0 + (g 1 - g 2) * 0) - (g 2 + (g 1 - g 2) * 0))) :=
      ((tendsto_const_nhds.add (tendsto_const_nhds.mul (hb 1 (by norm_num) (by norm_num)))).add
        (tendsto_const_nhds.mul (hb 2 (by norm_num) (by norm_num)))).sub
        (tendsto_const_nhds.add (tendsto_const_nhds.mul h2))
    have hneg : (g 3 + (g 2 - g 3) * 0 + (g 1 - g 2) * 0) - (g 2 + (g 1 - g 2) * 0) < 0 := by
      linarith
    obtain ⟨P0, hP0⟩ := eventually_atTop.1 (hG.eventually_lt_const hneg)
    refine ⟨max P0 0, fun p hp => ?_⟩
    have hp0 : 0 < p := lt_of_le_of_lt (le_max_right _ _) hp
    have := hP0 p (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hp))
    rw [noUniform_score_v1 M hM1 g hg hp0, noUniform_score_v2 M hM1 g hg hp0]
    linarith

end FuzzyCloseness
