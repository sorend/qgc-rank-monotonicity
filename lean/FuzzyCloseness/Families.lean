import FuzzyCloseness.Dominance

/-!
# Proposition 5 (Family thresholds) and Corollary 6 (size-uniform exponential window)

the paper, eq. `visual-L`, Proposition `prop:visual-families`,
Corollary `cor:visual-uniform`.
-/

open Finset Filter Topology

namespace FuzzyCloseness

/-- The set of equal-length increment ratios whose maximum is `Λ_N` (eq. `visual-L`). -/
def ratioSet (Q : ℝ → ℝ) (N : ℕ) : Set ℝ :=
  {r | ∃ i j d, i ≤ j ∧ j ≤ N - 1 ∧ 1 ≤ d ∧ d ≤ N - j ∧
    r = (grid Q N (j + d) - grid Q N j) / (grid Q N (i + d) - grid Q N i)}

/-- Grid increments over a span of length `d` inside `[0, N]` are positive. -/
lemma grid_span_pos {Q : ℝ → ℝ} {N : ℕ} (hpos : GridPositive Q N) {i d : ℕ} (hd : 1 ≤ d)
    (hid : i + d ≤ N) : 0 < grid Q N (i + d) - grid Q N i := by
  induction d, hd using Nat.le_induction with
  | base => linarith [hpos i (by omega)]
  | succ d hd ih =>
    have := ih (by omega)
    have := hpos (i + d) (by omega)
    rw [← add_assoc]; linarith

/-- An element of `ratioSet` below `Λ` gives the multiplicative comparison. -/
lemma num_le_of_ratio {Q : ℝ → ℝ} {N : ℕ} (hpos : GridPositive Q N) {Λ : ℝ}
    (hΛ : ∀ r ∈ ratioSet Q N, r ≤ Λ) {i j d : ℕ} (hij : i ≤ j) (hj : j ≤ N - 1) (hd : 1 ≤ d)
    (hdj : d ≤ N - j) :
    grid Q N (j + d) - grid Q N j ≤ Λ * (grid Q N (i + d) - grid Q N i) := by
  have hden := grid_span_pos hpos hd (i := i) (by omega)
  have := hΛ _ ⟨i, j, d, hij, hj, hd, hdj, rfl⟩
  rwa [div_le_iff₀ hden] at this

/-- The ratio form of the finite test: if `Λ ≥ Λ_N`, `a_s ≥ Λ a_{s+κ}` (`1 ≤ s < N`) and
`g(N) ≥ Λ g(N+κ)`, then (F) and (T) hold. -/
theorem condFT_of_ratio (Q : ℝ → ℝ) (N : ℕ) (hpos : GridPositive Q N) (g : ℕ → ℝ)
    (hg : IsDiscount g) (Λ : ℝ) (hΛ : ∀ r ∈ ratioSet Q N, r ≤ Λ)
    (hF : ∀ κ s, 1 ≤ κ → κ ≤ N - 1 → 1 ≤ s → s ≤ N - 1 → Λ * drop g (s + κ) ≤ drop g s)
    (hT : ∀ κ, 1 ≤ κ → κ ≤ N - 1 → Λ * g (N + κ) ≤ g N) :
    CondF Q g N ∧ CondT Q g N := by
  constructor
  · intro κ i j d s hκ hκN hκj hj hij hd hdj hs hsN
    have hnum := num_le_of_ratio hpos hΛ hij hj hd hdj
    have hden := grid_span_pos hpos hd (i := i) (by omega)
    have h0 : 0 ≤ drop g (s + κ) := by
      unfold drop; linarith [hg.antitone (s + κ) (by omega)]
    calc drop g (s + κ) * (grid Q N (j + d) - grid Q N j)
        ≤ drop g (s + κ) * (Λ * (grid Q N (i + d) - grid Q N i)) :=
          mul_le_mul_of_nonneg_left hnum h0
      _ = (Λ * drop g (s + κ)) * (grid Q N (i + d) - grid Q N i) := by ring
      _ ≤ drop g s * (grid Q N (i + d) - grid Q N i) :=
          mul_le_mul_of_nonneg_right (hF κ s hκ hκN hs hsN) hden.le
  · intro κ i j d hκ hκN hκj hj hij hd hdj
    have hnum := num_le_of_ratio hpos hΛ hij hj hd hdj
    have hden := grid_span_pos hpos hd (i := i) (by omega)
    have h0 : 0 ≤ g (N + κ) := hg.nonneg _ (by omega)
    calc g (N + κ) * (grid Q N (j + d) - grid Q N j)
        ≤ g (N + κ) * (Λ * (grid Q N (i + d) - grid Q N i)) :=
          mul_le_mul_of_nonneg_left hnum h0
      _ = (Λ * g (N + κ)) * (grid Q N (i + d) - grid Q N i) := by ring
      _ ≤ g N * (grid Q N (i + d) - grid Q N i) :=
          mul_le_mul_of_nonneg_right (hT κ hκ hκN) hden.le

/-- Strict ratio form at `s = 1`, with the (necessary) nonnegativity of the drops. -/
theorem condFStrictOne_of_ratio_of_nonneg (Q : ℝ → ℝ) (N : ℕ) (hpos : GridPositive Q N)
    (g : ℕ → ℝ) (hdrop : ∀ κ, 1 ≤ κ → 0 ≤ drop g (1 + κ)) (Λ : ℝ)
    (hΛ : ∀ r ∈ ratioSet Q N, r ≤ Λ)
    (hS : ∀ κ, 1 ≤ κ → κ ≤ N - 1 → Λ * drop g (1 + κ) < drop g 1) :
    CondFStrictOne Q g N := by
  intro κ i j d hκ hκN hκj hj hij hd hdj
  have hnum := num_le_of_ratio hpos hΛ hij hj hd hdj
  have hden := grid_span_pos hpos hd (i := i) (by omega)
  calc drop g (1 + κ) * (grid Q N (j + d) - grid Q N j)
      ≤ drop g (1 + κ) * (Λ * (grid Q N (i + d) - grid Q N i)) :=
        mul_le_mul_of_nonneg_left hnum (hdrop κ hκ)
    _ = (Λ * drop g (1 + κ)) * (grid Q N (i + d) - grid Q N i) := by ring
    _ < drop g 1 * (grid Q N (i + d) - grid Q N i) :=
        mul_lt_mul_of_pos_right (hS κ hκ hκN) hden

/-- The strict ratio form at `s = 1`. -/
theorem condFStrictOne_of_ratio (Q : ℝ → ℝ) (N : ℕ) (hpos : GridPositive Q N) (g : ℕ → ℝ)
    (hg : IsDiscount g) (Λ : ℝ) (hΛ : ∀ r ∈ ratioSet Q N, r ≤ Λ)
    (hS : ∀ κ, 1 ≤ κ → κ ≤ N - 1 → Λ * drop g (1 + κ) < drop g 1) :
    CondFStrictOne Q g N :=
  condFStrictOne_of_ratio_of_nonneg Q N hpos g
    (fun κ hκ => sub_nonneg.2 (hg.antitone _ (by omega))) Λ hΛ hS

/-! ## Named discounts -/

lemma drop_harmonic {t : ℕ} (ht : 1 ≤ t) : drop harmonic t = 1 / ((t : ℝ) * (t + 1)) := by
  have : (1 : ℝ) ≤ t := by exact_mod_cast ht
  unfold drop harmonic; push_cast
  field_simp; ring

theorem harmonic_isDiscount : IsDiscount harmonic := by
  refine ⟨fun t _ => by unfold harmonic; positivity, fun t ht => ?_⟩
  have : (1 : ℝ) ≤ t := by exact_mod_cast ht
  unfold harmonic; push_cast
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

theorem harmonic_convex : DiscretelyConvex harmonic := by
  intro t ht
  have : (1 : ℝ) ≤ t := by exact_mod_cast ht
  rw [drop_harmonic ht, drop_harmonic (by omega)]
  push_cast
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

theorem harmonic_tendsto : TendsToZero harmonic := tendsto_one_div_atTop_nhds_zero_nat

theorem harmonic_drop_strict : drop harmonic 2 < drop harmonic 1 := by
  rw [drop_harmonic (by norm_num), drop_harmonic le_rfl]; norm_num

lemma drop_expDiscount (δ : ℝ) (t : ℕ) : drop (expDiscount δ) t = δ ^ t * (1 - δ) := by
  unfold drop expDiscount; ring

theorem expDiscount_isDiscount {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    IsDiscount (expDiscount δ) := by
  refine ⟨fun t _ => by unfold expDiscount; positivity, fun t _ => ?_⟩
  unfold expDiscount
  exact pow_le_pow_of_le_one h0.le h1.le (Nat.le_succ t)

theorem expDiscount_convex {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    DiscretelyConvex (expDiscount δ) := by
  intro t _
  rw [drop_expDiscount, drop_expDiscount]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h0.le h1.le (Nat.le_succ t))
    (by linarith)

theorem expDiscount_tendsto {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    TendsToZero (expDiscount δ) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1

theorem expDiscount_drop_strict {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    drop (expDiscount δ) 2 < drop (expDiscount δ) 1 := by
  rw [drop_expDiscount, drop_expDiscount]
  have : δ ^ 2 < δ ^ 1 := pow_lt_pow_right_of_lt_one₀ h0 h1 (by norm_num)
  exact mul_lt_mul_of_pos_right this (by linarith)

/-! ## Named quantifiers -/

theorem powQ_isQuantifier {p : ℝ} (hp : 0 < p) : IsQuantifier (powQ p) := by
  refine ⟨fun a ha b _ hab => Real.rpow_le_rpow ha.1 hab hp.le, ?_, ?_⟩
  · unfold powQ; exact Real.zero_rpow hp.ne'
  · unfold powQ; exact Real.one_rpow p

theorem expQ_isQuantifier (c : ℝ) : IsQuantifier (expQ c) := by
  unfold expQ
  by_cases hc : c = 0
  · simp only [hc, ite_true]
    exact ⟨monotoneOn_id, rfl, rfl⟩
  simp only [hc, ite_false]
  have hne : Real.exp c - 1 ≠ 0 := by
    intro h; apply hc; have := Real.exp_eq_one_iff c |>.mp (by linarith); exact this
  refine ⟨fun a _ b _ hab => ?_, by simp, by simp [div_self hne]⟩
  rcases lt_or_gt_of_ne hc with hc | hc
  · have hd : Real.exp c - 1 < 0 := by linarith [Real.exp_lt_one_iff.mpr hc]
    rw [div_le_div_right_of_neg hd]
    have := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hab hc.le)
    linarith
  · have hd : 0 < Real.exp c - 1 := by linarith [Real.one_lt_exp_iff.mpr hc]
    rw [div_le_div_iff_of_pos_right hd]
    have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab hc.le)
    linarith

theorem mostQ_isQuantifier : IsQuantifier mostQ := by
  refine ⟨fun a _ b _ hab => ?_, by norm_num [mostQ], by norm_num [mostQ]⟩
  unfold mostQ
  split_ifs <;> linarith

/-! ## Proposition 5 -/

/-- Midpoint form of the grid points. -/
lemma grid_mid (N j : ℕ) :
    (1 / 2 : ℝ) * ((j : ℕ) / (N : ℝ)) + (1 / 2 : ℝ) * (((j + 2 : ℕ) : ℝ) / N) =
      ((j + 1 : ℕ) : ℝ) / N := by
  push_cast; ring

/-- A quantifier concave on `[0, ∞)` has a concave grid. -/
lemma gridConcave_of_concaveOn {Q : ℝ → ℝ} (hQ : ConcaveOn ℝ (Set.Ici 0) Q) (N : ℕ) :
    GridConcave Q N := by
  intro j _
  have hx : ((j : ℕ) : ℝ) / N ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by positivity)
  have hy : ((j + 2 : ℕ) : ℝ) / N ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by positivity)
  have h := hQ.2 hx hy (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num)
  simp only [smul_eq_mul] at h
  rw [grid_mid] at h
  unfold grid; linarith

/-- Grid convexity: the increments are nondecreasing. -/
def GridConvex (Q : ℝ → ℝ) (N : ℕ) : Prop :=
  ∀ j, j + 2 ≤ N → grid Q N (j + 1) - grid Q N j ≤ grid Q N (j + 2) - grid Q N (j + 1)

lemma gridConvex_of_convexOn {Q : ℝ → ℝ} (hQ : ConvexOn ℝ (Set.Ici 0) Q) (N : ℕ) :
    GridConvex Q N := by
  intro j _
  have hx : ((j : ℕ) : ℝ) / N ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by positivity)
  have hy : ((j + 2 : ℕ) : ℝ) / N ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by positivity)
  have h := hQ.2 hx hy (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num)
  simp only [smul_eq_mul] at h
  rw [grid_mid] at h
  unfold grid; linarith

lemma GridConvex.inc_mono {Q : ℝ → ℝ} {N : ℕ} (h : GridConvex Q N) {a b : ℕ} (hab : a ≤ b)
    (hb : b + 1 ≤ N) :
    grid Q N (a + 1) - grid Q N a ≤ grid Q N (b + 1) - grid Q N b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => exact (ih (by omega)).trans (h b (by omega))

lemma GridConvex.span_le {Q : ℝ → ℝ} {N : ℕ} (h : GridConvex Q N) {j d : ℕ} (hjd : j + d ≤ N) :
    grid Q N (j + d) - grid Q N j ≤ d * (grid Q N N - grid Q N (N - 1)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (by omega)
    have h2 := h.inc_mono (a := j + d) (b := N - 1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ N)] at h2
    rw [← add_assoc]; push_cast; linarith

lemma GridConvex.span_ge {Q : ℝ → ℝ} {N : ℕ} (h : GridConvex Q N) {i d : ℕ} (hid : i + d ≤ N) :
    d * (grid Q N 1 - grid Q N 0) ≤ grid Q N (i + d) - grid Q N i := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (by omega)
    have h2 := h.inc_mono (a := 0) (b := i + d) (by omega) (by omega)
    rw [← add_assoc]; push_cast; simp only [zero_add] at h2; linarith

/-- For a convex positive grid, `Λ_N = (q_N - q_{N-1}) / (q_1 - q_0)`. -/
lemma isGreatest_ratioSet_of_gridConvex {Q : ℝ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hpos : GridPositive Q N) (hcvx : GridConvex Q N) :
    IsGreatest (ratioSet Q N)
      ((grid Q N N - grid Q N (N - 1)) / (grid Q N 1 - grid Q N 0)) := by
  refine ⟨⟨0, N - 1, 1, by omega, le_rfl, le_rfl, by omega, ?_⟩, ?_⟩
  · rw [Nat.sub_add_cancel hN]
  rintro r ⟨i, j, d, hij, hj, hd, hdj, rfl⟩
  have hden := grid_span_pos hpos hd (i := i) (by omega)
  have h1 : 0 < grid Q N 1 - grid Q N 0 := by simpa using hpos 0 (by omega)
  have hNN : 0 < grid Q N N - grid Q N (N - 1) := by
    have := hpos (N - 1) (by omega); rw [Nat.sub_add_cancel hN] at this; linarith
  rw [div_le_div_iff₀ hden h1]
  have hup := hcvx.span_le (j := j) (d := d) (by omega)
  have hlo := hcvx.span_ge (i := i) (d := d) (by omega)
  calc (grid Q N (j + d) - grid Q N j) * (grid Q N 1 - grid Q N 0)
      ≤ (d * (grid Q N N - grid Q N (N - 1))) * (grid Q N 1 - grid Q N 0) :=
        mul_le_mul_of_nonneg_right hup h1.le
    _ = (grid Q N N - grid Q N (N - 1)) * (d * (grid Q N 1 - grid Q N 0)) := by ring
    _ ≤ (grid Q N N - grid Q N (N - 1)) * (grid Q N (i + d) - grid Q N i) :=
        mul_le_mul_of_nonneg_left hlo hNN.le

lemma powQ_gridPositive {p : ℝ} (hp0 : 0 < p) (N : ℕ) : GridPositive (powQ p) N := by
  intro j hj
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold grid powQ
  apply Real.rpow_lt_rpow (by positivity) _ hp0
  push_cast
  exact div_lt_div_of_pos_right (by linarith) hN

/-- Powers `0 < p ≤ 1`: concave grid with positive increments at every size. -/
theorem powQ_gridConcave {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (N : ℕ) :
    GridConcave (powQ p) N ∧ GridPositive (powQ p) N :=
  ⟨gridConcave_of_concaveOn (Real.concaveOn_rpow hp0.le hp1) N, powQ_gridPositive hp0 N⟩

/-- Prop. 5: for `p ≥ 1`, `Λ_N = N^p - (N-1)^p`. -/
theorem Lambda_powQ {p : ℝ} (hp : 1 ≤ p) {N : ℕ} (hN : 2 ≤ N) :
    IsGreatest (ratioSet (powQ p) N) ((N : ℝ) ^ p - ((N : ℝ) - 1) ^ p) := by
  have h := isGreatest_ratioSet_of_gridConvex (by omega) (powQ_gridPositive (by linarith) N)
    (gridConvex_of_convexOn (convexOn_rpow hp) N)
  convert h using 1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hpow : (0 : ℝ) < (N : ℝ) ^ p := Real.rpow_pos_of_pos hNpos p
  unfold grid powQ
  rw [Nat.cast_sub (by omega : 1 ≤ N)]
  simp only [Nat.cast_one, Nat.cast_zero, zero_div, div_self hNpos.ne', Real.one_rpow,
    Real.zero_rpow (by linarith : p ≠ 0)]
  rw [Real.div_rpow (by linarith) hNpos.le, Real.div_rpow zero_le_one hNpos.le, Real.one_rpow]
  field_simp
  simp

/-- Grid increments of the normalized exponential quantifier, `c ≠ 0`. -/
lemma expQ_inc {c : ℝ} (hc : c ≠ 0) (N k : ℕ) :
    grid (expQ c) N (k + 1) - grid (expQ c) N k =
      Real.exp (c * ((k : ℝ) / N)) * ((Real.exp (c / N) - 1) / (Real.exp c - 1)) := by
  unfold grid expQ
  simp only [hc, ite_false]
  have : c * (((k + 1 : ℕ) : ℝ) / N) = c * ((k : ℝ) / N) + c / N := by push_cast; ring
  rw [this, Real.exp_add]
  ring

lemma expQ_inc_factor_pos {c : ℝ} (hc : c ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    0 < (Real.exp (c / N) - 1) / (Real.exp c - 1) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rcases lt_or_gt_of_ne hc with hc | hc
  · apply div_pos_of_neg_of_neg
    · linarith [Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos hc hNpos)]
    · linarith [Real.exp_lt_one_iff.mpr hc]
  · apply div_pos
    · linarith [Real.one_lt_exp_iff.mpr (div_pos hc hNpos)]
    · linarith [Real.one_lt_exp_iff.mpr hc]

lemma expQ_gridPositive (c : ℝ) (N : ℕ) : GridPositive (expQ c) N := by
  intro j hj
  by_cases hc : c = 0
  · have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    unfold grid expQ
    simp only [hc, ite_true]
    push_cast
    exact div_lt_div_of_pos_right (by linarith) hNpos
  · have := expQ_inc hc N j
    have := mul_pos (Real.exp_pos (c * ((j : ℝ) / N))) (expQ_inc_factor_pos hc (N := N) (by omega))
    linarith

/-- Prop. 5: for `c ≤ 0` the normalized exponential grid is concave with positive
increments. -/
theorem expQ_gridConcave {c : ℝ} (hc : c ≤ 0) (N : ℕ) :
    GridConcave (expQ c) N ∧ GridPositive (expQ c) N := by
  refine ⟨fun j hj => ?_, expQ_gridPositive c N⟩
  rcases hc.lt_or_eq with hc | hc
  · rw [expQ_inc hc.ne N (j + 1), expQ_inc hc.ne N j]
    apply mul_le_mul_of_nonneg_right _ (expQ_inc_factor_pos hc.ne (N := N) (by omega)).le
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ hc.le
    gcongr; linarith
  · subst hc
    unfold grid expQ
    simp only [ite_true]
    push_cast
    ring_nf; rfl

/-- Prop. 5: for `c > 0`, the grid has positive increments and `Λ_N = exp(c(N-1)/N)`. -/
theorem Lambda_expQ {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 2 ≤ N) :
    GridPositive (expQ c) N ∧
      IsGreatest (ratioSet (expQ c) N) (Real.exp (c * ((N : ℝ) - 1) / N)) := by
  refine ⟨expQ_gridPositive c N, ?_⟩
  have hcvx : GridConvex (expQ c) N := by
    intro j hj
    rw [expQ_inc hc.ne' N (j + 1), expQ_inc hc.ne' N j]
    apply mul_le_mul_of_nonneg_right _ (expQ_inc_factor_pos hc.ne' (N := N) (by omega)).le
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hc.le
    gcongr; linarith
  have h := isGreatest_ratioSet_of_gridConvex (by omega) (expQ_gridPositive c N) hcvx
  convert h using 1
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hA := expQ_inc_factor_pos hc.ne' (N := M + 1) (by omega)
  have h1 := expQ_inc hc.ne' (M + 1) 0
  rw [zero_add] at h1
  simp only [CharP.cast_eq_zero, zero_div, mul_zero, Real.exp_zero, one_mul] at h1
  rw [show M + 1 - 1 = M by omega, expQ_inc hc.ne', h1, mul_div_cancel_right₀ _ hA.ne']
  congr 1; push_cast; ring

/-- Prop. 5, first claim: `0 < p ≤ 1` gives strict gain dominance under harmonic or
exponential discounts at every size. -/
theorem powQ_strict_dominance {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (g : ℕ → ℝ)
    (hg : g = harmonic ∨ ∃ δ, 0 < δ ∧ δ < 1 ∧ g = expDiscount δ)
    {V : Type*} [Fintype V] [DecidableEq V] (hn : 2 ≤ Fintype.card V)
    (G : Digraph V) [DecidableRel G.Adj] (x y : V) (hxy : x ≠ y) (hmiss : ¬ G.Adj x y) :
    StrictGainDominance G x y (powQ p) g := by
  obtain ⟨hconc, hpos⟩ := powQ_gridConcave hp0 hp1 (Fintype.card V - 1)
  rcases hg with rfl | ⟨δ, h0, h1, rfl⟩
  · exact strict_gain_dominance _ (powQ_isQuantifier hp0) _ harmonic_isDiscount harmonic_convex
      hn hconc hpos harmonic_drop_strict G x y hxy hmiss
  · exact strict_gain_dominance _ (powQ_isQuantifier hp0) _ (expDiscount_isDiscount h0 h1)
      (expDiscount_convex h0 h1) hn hconc hpos
      (expDiscount_drop_strict h0 h1) G x y hxy hmiss

/-- Core exponential coefficient comparison: `Λ δ^{m+κ} y ≤ δ^m y` when `Λ ≤ 1/δ`. -/
lemma expDiscount_coeff_le {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) {Λ : ℝ} (hle : Λ ≤ 1 / δ)
    {κ : ℕ} (hκ : 1 ≤ κ) (m : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    Λ * (δ ^ (m + κ) * y) ≤ δ ^ m * y := by
  have hκ' : δ ^ κ / δ ≤ 1 :=
    (div_le_one h0).mpr (pow_le_of_le_one h0.le h1.le (by omega))
  calc Λ * (δ ^ (m + κ) * y) ≤ (1 / δ) * (δ ^ (m + κ) * y) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
    _ = δ ^ m * y * (δ ^ κ / δ) := by rw [pow_add]; ring
    _ ≤ δ ^ m * y * 1 := mul_le_mul_of_nonneg_left hκ' (by positivity)
    _ = δ ^ m * y := mul_one _

/-- Strict form of `expDiscount_coeff_le`. -/
lemma expDiscount_coeff_lt {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) {Λ : ℝ} (hlt : Λ < 1 / δ)
    {κ : ℕ} (hκ : 1 ≤ κ) (m : ℕ) {y : ℝ} (hy : 0 < y) :
    Λ * (δ ^ (m + κ) * y) < δ ^ m * y := by
  have hκ' : δ ^ κ / δ ≤ 1 :=
    (div_le_one h0).mpr (pow_le_of_le_one h0.le h1.le (by omega))
  calc Λ * (δ ^ (m + κ) * y) < (1 / δ) * (δ ^ (m + κ) * y) :=
        mul_lt_mul_of_pos_right hlt (by positivity)
    _ = δ ^ m * y * (δ ^ κ / δ) := by rw [pow_add]; ring
    _ ≤ δ ^ m * y * 1 := mul_le_mul_of_nonneg_left hκ' (by positivity)
    _ = δ ^ m * y := mul_one _

/-- Exponential discounts satisfy (F) and (T) when `Λ_N ≤ 1/δ`. -/
lemma expDiscount_condFT (Q : ℝ → ℝ) {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) {N : ℕ}
    (hpos : GridPositive Q N) {Λ : ℝ} (hΛ : IsGreatest (ratioSet Q N) Λ) (hle : Λ ≤ 1 / δ) :
    CondF Q (expDiscount δ) N ∧ CondT Q (expDiscount δ) N := by
  refine condFT_of_ratio Q N hpos _ (expDiscount_isDiscount h0 h1) Λ (fun r hr => hΛ.2 hr)
    (fun κ s hκ _ _ _ => ?_) (fun κ hκ _ => ?_)
  · rw [drop_expDiscount, drop_expDiscount]
    exact expDiscount_coeff_le h0 h1 hle hκ s (by linarith)
  · unfold expDiscount
    simpa using expDiscount_coeff_le h0 h1 hle hκ N zero_le_one

/-- Prop. 5, exponential discounting: for any quantifier with positive grid increments and
`Λ_N ≤ 1/δ`, gain dominance holds on every digraph with `N + 1 ≥ 3` vertices. -/
theorem expDiscount_dominance_of_Lambda (Q : ℝ → ℝ) (hQ : IsQuantifier Q) {δ : ℝ}
    (h0 : 0 < δ) (h1 : δ < 1) {V : Type*} [Fintype V] [DecidableEq V]
    (hN : 2 ≤ Fintype.card V - 1) (hpos : GridPositive Q (Fintype.card V - 1)) (Λ : ℝ)
    (hΛ : IsGreatest (ratioSet Q (Fintype.card V - 1)) Λ) (hle : Λ ≤ 1 / δ)
    (G : Digraph V) [DecidableRel G.Adj] (x y : V) (hxy : x ≠ y) (hmiss : ¬ G.Adj x y) :
    GainDominance G x y Q (expDiscount δ) :=
  finite_curvature Q hQ _ (expDiscount_isDiscount h0 h1)
    (by omega) (fun _ => expDiscount_condFT Q h0 h1 hpos hΛ hle) G x y hxy hmiss

/-- Prop. 5, exponential discounting, strict: `Λ_N < 1/δ`. -/
theorem expDiscount_strict_dominance_of_Lambda (Q : ℝ → ℝ) (hQ : IsQuantifier Q) {δ : ℝ}
    (h0 : 0 < δ) (h1 : δ < 1) {V : Type*} [Fintype V] [DecidableEq V]
    (hN : 2 ≤ Fintype.card V - 1) (hpos : GridPositive Q (Fintype.card V - 1)) (Λ : ℝ)
    (hΛ : IsGreatest (ratioSet Q (Fintype.card V - 1)) Λ) (hlt : Λ < 1 / δ)
    (G : Digraph V) [DecidableRel G.Adj] (x y : V) (hxy : x ≠ y) (hmiss : ¬ G.Adj x y) :
    StrictGainDominance G x y Q (expDiscount δ) := by
  have h1δ : 0 < 1 - δ := by linarith
  refine finite_curvature_strict Q hQ _ (expDiscount_isDiscount h0 h1)
    (by omega)
    (fun _ => expDiscount_condFT Q h0 h1 hpos hΛ hlt.le) hpos
    (by rw [drop_expDiscount]; exact mul_pos (pow_pos h0 _) h1δ) (fun _ => ?_) G x y hxy hmiss
  refine condFStrictOne_of_ratio_of_nonneg Q _ hpos _
    (fun κ _ => by rw [drop_expDiscount]; positivity) Λ (fun r hr => hΛ.2 hr)
    (fun κ hκ _ => ?_)
  rw [drop_expDiscount, drop_expDiscount]
  exact expDiscount_coeff_lt h0 h1 hlt hκ 1 h1δ

/-- Harmonic drop comparison: `((N+1)/N) a_{s+κ} ≤ a_s` for `1 ≤ s ≤ N - 1`, `κ ≥ 1`. -/
lemma harmonic_coeff_F {N : ℕ} {Λ : ℝ} (hle : Λ ≤ ((N : ℝ) + 1) / N) {κ s : ℕ} (hκ : 1 ≤ κ)
    (hs : 1 ≤ s) (hsN : s ≤ N - 1) :
    Λ * drop harmonic (s + κ) ≤ drop harmonic s := by
  rw [drop_harmonic (by omega), drop_harmonic hs]
  have hS : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hK : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hSN : (s : ℝ) + 1 ≤ N := by exact_mod_cast (show s + 1 ≤ N by omega)
  push_cast
  calc Λ * (1 / (((s : ℝ) + κ) * ((s : ℝ) + κ + 1)))
      ≤ ((N : ℝ) + 1) / N * (1 / (((s : ℝ) + κ) * ((s : ℝ) + κ + 1))) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
    _ ≤ 1 / ((s : ℝ) * (s + 1)) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by positivity))
        (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ N by linarith)
        (show (0 : ℝ) ≤ κ - 1 by linarith)) (show (0 : ℝ) ≤ 2 * s + κ + 2 by linarith),
        mul_nonneg (show (0 : ℝ) ≤ s + 1 by linarith) (show (0 : ℝ) ≤ 2 * N - s by linarith)]

/-- Harmonic tail comparison: `((N+1)/N) g(N+κ) ≤ g(N)`. -/
lemma harmonic_coeff_T {N : ℕ} (hN : 1 ≤ N) {Λ : ℝ} (hle : Λ ≤ ((N : ℝ) + 1) / N) {κ : ℕ}
    (hκ : 1 ≤ κ) : Λ * harmonic (N + κ) ≤ harmonic N := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hK : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  unfold harmonic
  push_cast
  calc Λ * (1 / ((N : ℝ) + κ)) ≤ ((N : ℝ) + 1) / N * (1 / ((N : ℝ) + κ)) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
    _ ≤ 1 / (N : ℝ) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith

/-- Harmonic strict comparison at `s = 1`. -/
lemma harmonic_coeff_strict {N : ℕ} (hN : 2 ≤ N) {Λ : ℝ} (hle : Λ ≤ ((N : ℝ) + 1) / N)
    {κ : ℕ} (hκ : 1 ≤ κ) : Λ * drop harmonic (1 + κ) < drop harmonic 1 := by
  rw [drop_harmonic (by omega), drop_harmonic le_rfl]
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hK : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have h32 : ((N : ℝ) + 1) / N ≤ 3 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hx : 1 / (((1 + κ : ℕ) : ℝ) * ((1 + κ : ℕ) + 1)) ≤ 1 / 6 := by
    push_cast
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  calc Λ * (1 / (((1 + κ : ℕ) : ℝ) * ((1 + κ : ℕ) + 1)))
      ≤ 3 / 2 * (1 / (((1 + κ : ℕ) : ℝ) * ((1 + κ : ℕ) + 1))) :=
        mul_le_mul_of_nonneg_right (hle.trans h32) (by positivity)
    _ ≤ 3 / 2 * (1 / 6) := by gcongr
    _ < 1 / (((1 : ℕ) : ℝ) * ((1 : ℕ) + 1)) := by norm_num

/-- Prop. 5, harmonic discounting: `Λ_N ≤ (N+1)/N` gives strict gain dominance. -/
theorem harmonic_strict_dominance_of_Lambda (Q : ℝ → ℝ) (hQ : IsQuantifier Q)
    {V : Type*} [Fintype V] [DecidableEq V]
    (hN : 2 ≤ Fintype.card V - 1) (hpos : GridPositive Q (Fintype.card V - 1)) (Λ : ℝ)
    (hΛ : IsGreatest (ratioSet Q (Fintype.card V - 1)) Λ)
    (hle : Λ ≤ ((Fintype.card V - 1 : ℕ) + 1 : ℝ) / (Fintype.card V - 1 : ℕ))
    (G : Digraph V) [DecidableRel G.Adj] (x y : V) (hxy : x ≠ y) (hmiss : ¬ G.Adj x y) :
    StrictGainDominance G x y Q harmonic := by
  have hFT : CondF Q harmonic (Fintype.card V - 1) ∧ CondT Q harmonic (Fintype.card V - 1) :=
    condFT_of_ratio Q _ hpos _ harmonic_isDiscount Λ (fun r hr => hΛ.2 hr)
      (fun κ s hκ _ hs hsN => harmonic_coeff_F hle hκ hs hsN)
      (fun κ hκ _ => harmonic_coeff_T (by omega) hle hκ)
  refine finite_curvature_strict Q hQ _ harmonic_isDiscount (by omega)
    (fun _ => hFT) hpos (by rw [drop_harmonic le_rfl]; norm_num) (fun _ => ?_) G x y hxy hmiss
  refine condFStrictOne_of_ratio_of_nonneg Q _ hpos _
    (fun κ _ => by rw [drop_harmonic (by omega)]; positivity) Λ (fun r hr => hΛ.2 hr)
    (fun κ hκ _ => harmonic_coeff_strict hN hle hκ)

/-- Prop. 5, last claim: for "most" and `N ≥ 4`, condition (F) fails whenever `a₂ > 0`. -/
theorem mostQ_not_condF {N : ℕ} (hN : 4 ≤ N) (g : ℕ → ℝ) (ha2 : 0 < drop g 2) :
    ¬ CondF mostQ g N := by
  intro hF
  have hNpos : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hq0 : grid mostQ N 0 = 0 := by norm_num [grid, mostQ]
  have hq1 : grid mostQ N 1 = 0 := by
    have h : ((1 : ℕ) : ℝ) / N ≤ 3 / 10 := by
      rw [Nat.cast_one, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    simp only [grid, mostQ, h, ite_true]
  have hqN : grid mostQ N N = 1 := by
    unfold grid mostQ
    rw [div_self (by linarith)]; norm_num
  obtain ⟨j, hj1, hjN, hlt⟩ : ∃ j, 1 ≤ j ∧ j ≤ N - 1 ∧ grid mostQ N j < grid mostQ N (j + 1) := by
    by_contra hcon
    push Not at hcon
    have key : ∀ m, 1 ≤ m → m ≤ N → grid mostQ N m ≤ grid mostQ N 1 := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ m hm ih => intro hmN; exact (hcon m hm (by omega)).trans (ih (by omega))
    have := key N (by omega) le_rfl
    linarith
  have h := hF 1 0 j 1 1 le_rfl (by omega) hj1 hjN (by omega) le_rfl (by omega) le_rfl
    (by omega)
  simp only [Nat.reduceAdd, zero_add, hq1, hq0, sub_self, mul_zero] at h
  have := mul_pos ha2 (sub_pos.mpr hlt)
  linarith

/-! ## Corollary 6 -/

/-- **Corollary 6.** For `g(t) = δ^t` and `Q = Q_c` with `c ≤ log(1/δ)`, strict gain
dominance holds on every digraph with at least two vertices. -/
theorem uniform_exponential_window {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) {c : ℝ}
    (hc : c ≤ Real.log (1 / δ)) {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) (G : Digraph V) [DecidableRel G.Adj] (x y : V) (hxy : x ≠ y)
    (hmiss : ¬ G.Adj x y) : StrictGainDominance G x y (expQ c) (expDiscount δ) := by
  rcases le_or_gt c 0 with hc0 | hc0
  · obtain ⟨hconc, hpos⟩ := expQ_gridConcave hc0 (Fintype.card V - 1)
    exact strict_gain_dominance _ (expQ_isQuantifier c) _ (expDiscount_isDiscount h0 h1)
      (expDiscount_convex h0 h1) hn hconc hpos
      (expDiscount_drop_strict h0 h1) G x y hxy hmiss
  by_cases hN : 2 ≤ Fintype.card V - 1
  · obtain ⟨hpos, hΛ⟩ := Lambda_expQ hc0 hN
    refine expDiscount_strict_dominance_of_Lambda _ (expQ_isQuantifier c) h0 h1 hN hpos _ hΛ ?_
      G x y hxy hmiss
    have hNpos : (2 : ℝ) ≤ (Fintype.card V - 1 : ℕ) := by exact_mod_cast hN
    calc Real.exp (c * (((Fintype.card V - 1 : ℕ) : ℝ) - 1) / (Fintype.card V - 1 : ℕ))
        < Real.exp c := by
          apply Real.exp_lt_exp.mpr
          rw [div_lt_iff₀ (by linarith)]
          nlinarith
      _ ≤ Real.exp (Real.log (1 / δ)) := Real.exp_le_exp.mpr hc
      _ = 1 / δ := Real.exp_log (by positivity)
  · have h1δ : 0 < 1 - δ := by linarith
    exact finite_curvature_strict _ (expQ_isQuantifier c) _ (expDiscount_isDiscount h0 h1)
      hn (fun h => absurd h hN) (expQ_gridPositive c _)
      (by rw [drop_expDiscount]; exact mul_pos (pow_pos h0 _) h1δ) (fun h => absurd h hN) G x y hxy hmiss

end FuzzyCloseness
