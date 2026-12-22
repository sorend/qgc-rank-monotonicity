import FuzzyCloseness.ReachIdentity
import FuzzyCloseness.PathLemma

/-!
# Theorem 3 (Grid-concave gain dominance) and Theorem 4 (finite curvature and tail)

the paper, Theorems `thm:visual-main` and `thm:visual-finite`.
-/

open Finset Filter Topology

namespace FuzzyCloseness

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Graph-free helper lemmas -/

section Core

/-- The grid `k ↦ Q(k/N)` is monotone on `{0, …, N}`. -/
theorem grid_mono {Q : ℝ → ℝ} (hQ : IsQuantifier Q) {N a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) :
    grid Q N a ≤ grid Q N b := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    exact le_rfl
  unfold grid
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hbN : (b : ℝ) ≤ N := by exact_mod_cast hb
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  apply hQ.mono
  · exact ⟨by positivity, (div_le_one hN').2 (habR.trans hbN)⟩
  · exact ⟨by positivity, (div_le_one hN').2 hbN⟩
  · exact div_le_div_of_nonneg_right habR hN'.le

/-- Grid concavity: the increments are antitone. -/
theorem grid_inc_anti {Q : ℝ → ℝ} {N : ℕ} (hconc : GridConcave Q N) {k m : ℕ} (hkm : k ≤ m)
    (hm : m + 1 ≤ N) : grid Q N (m + 1) - grid Q N m ≤ grid Q N (k + 1) - grid Q N k := by
  induction m, hkm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hkm ih =>
    have h := hconc m (by omega)
    have := ih (by omega)
    rw [show m + 2 = m + 1 + 1 from rfl] at h
    linarith

/-- Grid concavity: `q(j+d) - q(j) ≤ q(i+d) - q(i)` for `i ≤ j`, `j + d ≤ N`. -/
theorem grid_diff_le {Q : ℝ → ℝ} {N : ℕ} (hconc : GridConcave Q N) {i j : ℕ} (hij : i ≤ j) :
    ∀ d, j + d ≤ N → grid Q N (j + d) - grid Q N j ≤ grid Q N (i + d) - grid Q N i
  | 0, _ => by simp
  | d + 1, h => by
    have ih := grid_diff_le hconc hij d (by omega)
    have := grid_inc_anti hconc (k := i + d) (m := j + d) (by omega) (by omega)
    rw [← add_assoc, ← add_assoc]
    linarith

/-- The increment comparison (eq. `visual-concave-step`). -/
theorem incr_comparison {Q : ℝ → ℝ} (hQ : IsQuantifier Q) {N : ℕ} (hconc : GridConcave Q N)
    {Ry Ry' Rz Rz' : ℕ} (h2 : Rz ≤ Rz') (h3 : Rz' + Ry ≤ Ry' + Rz) (h4 : Ry ≤ Rz)
    (h5 : Ry' ≤ N) (h6 : Rz' ≤ N) :
    grid Q N Rz' - grid Q N Rz ≤ grid Q N Ry' - grid Q N Ry := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h2
  have := grid_diff_le hconc h4 d h6
  have := grid_mono hQ (show Ry + d ≤ Ry' by omega) h5
  linarith

/-- Weak termwise comparison from an inequality on increments of equal length. -/
theorem step_weak {Q : ℝ → ℝ} (hQ : IsQuantifier Q) {N : ℕ} {A B : ℝ} (hB : 0 ≤ B)
    {Ry Ry' Rz Rz' : ℕ} (h1 : Ry ≤ Ry') (h2 : Rz ≤ Rz') (h3 : Rz' + Ry ≤ Ry' + Rz)
    (h5 : Ry' ≤ N) (h6 : Rz' ≤ N)
    (hcmp : ∀ d, 1 ≤ d → Rz + d ≤ N →
      A * (grid Q N (Rz + d) - grid Q N Rz) ≤ B * (grid Q N (Ry + d) - grid Q N Ry)) :
    A * (grid Q N Rz' - grid Q N Rz) ≤ B * (grid Q N Ry' - grid Q N Ry) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h2
  have hmono := grid_mono hQ (show Ry + d ≤ Ry' by omega) h5
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [add_zero, sub_self, mul_zero]
    exact mul_nonneg hB (by linarith [grid_mono hQ h1 h5])
  · calc _ ≤ _ := hcmp d hd h6
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hB

/-- Strict termwise comparison from a strict inequality on increments of equal length. -/
theorem step_strict {Q : ℝ → ℝ} (hQ : IsQuantifier Q) {N : ℕ} {A B : ℝ} (hB : 0 < B)
    {Ry Ry' Rz Rz' : ℕ} (h2 : Rz ≤ Rz') (h3 : Rz' + Ry ≤ Ry' + Rz)
    (h5 : Ry' ≤ N) (h6 : Rz' ≤ N) (hy : grid Q N Ry < grid Q N Ry')
    (hcmp : ∀ d, 1 ≤ d → Rz + d ≤ N →
      A * (grid Q N (Rz + d) - grid Q N Rz) < B * (grid Q N (Ry + d) - grid Q N Ry)) :
    A * (grid Q N Rz' - grid Q N Rz) < B * (grid Q N Ry' - grid Q N Ry) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h2
  have hmono := grid_mono hQ (show Ry + d ≤ Ry' by omega) h5
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [add_zero, sub_self, mul_zero]
    exact mul_pos hB (by linarith)
  · calc _ < _ := hcmp d hd h6
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hB.le

theorem drop_nonneg {g : ℕ → ℝ} (hg : IsDiscount g) {t : ℕ} (ht : 1 ≤ t) : 0 ≤ drop g t := by
  unfold drop; linarith [hg.antitone t ht]

theorem discount_le_of_le {g : ℕ → ℝ} (hg : IsDiscount g) {t t' : ℕ} (ht : 1 ≤ t)
    (htt : t ≤ t') : g t' ≤ g t := by
  induction t', htt using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => linarith [hg.antitone m (by omega)]

theorem drop_le_of_le {g : ℕ → ℝ} (hcvx : DiscretelyConvex g) {t t' : ℕ} (ht : 1 ≤ t)
    (htt : t ≤ t') : drop g t' ≤ drop g t := by
  induction t', htt using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => linarith [hcvx m (by omega)]

end Core

/-! ## Gain increments and finite gain formulas -/

section GainFormulas

variable (G : Digraph V) [DecidableRel G.Adj] (x y : V)

/-- The gain increment `h_v(t) = q_{R'_v(t)} - q_{R_v(t)}`. -/
noncomputable def incr (Q : ℝ → ℝ) (v : V) (t : ℕ) : ℝ :=
  grid Q (Fintype.card V - 1) (reach (addArc G x y) v t) -
    grid Q (Fintype.card V - 1) (reach G v t)

theorem incr_nonneg {Q : ℝ → ℝ} (hQ : IsQuantifier Q) (v : V) (t : ℕ) :
    0 ≤ incr G x y Q v t := by
  unfold incr
  linarith [grid_mono hQ (reach_addArc_mono G x y v t) (reach_le (addArc G x y) v t)]

/-- Finite gain formula with any cut-off `T ≥ max 1 N`. -/
theorem gain_eq_sum {Q : ℝ → ℝ} (hQ : IsQuantifier Q) {g : ℕ → ℝ} (hg : IsDiscount g) (v : V)
    {T : ℕ} (hT : 1 ≤ T) (hNT : Fintype.card V - 1 ≤ T) :
    gain G x y Q g v = ∑ t ∈ Ico 1 T, drop g t * incr G x y Q v t + g T * incr G x y Q v T := by
  have hTD : ∀ (H : Digraph V) [DecidableRel H.Adj], ∀ u, inDist H u v ≠ ⊤ →
      inDist H u v ≤ T := fun H _ u hu =>
    (inDist_le_card H hu).trans (by exact_mod_cast hNT)
  unfold gain incr
  rw [score_eq_reach_sum (addArc G x y) Q hQ.zero g hg v T hT (hTD _),
    score_eq_reach_sum G Q hQ.zero g hg v T hT (hTD _)]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

theorem gain_nonneg {Q : ℝ → ℝ} (hQ : IsQuantifier Q) {g : ℕ → ℝ} (hg : IsDiscount g)
    (v : V) : 0 ≤ gain G x y Q g v := by
  rw [gain_eq_sum G x y hQ hg v (T := Fintype.card V) (by
    have := Fintype.card_pos_iff.2 ⟨v⟩; omega) (by omega)]
  refine add_nonneg (Finset.sum_nonneg fun t ht => ?_) ?_
  · exact mul_nonneg (drop_nonneg hg (Finset.mem_Ico.1 ht).1) (incr_nonneg G x y hQ v t)
  · exact mul_nonneg (hg.nonneg _ (by have := Fintype.card_pos_iff.2 ⟨v⟩; omega))
      (incr_nonneg G x y hQ v _)

/-- `Γ(v) ≥ a₁ h_v(1)`. -/
theorem gain_ge_first {Q : ℝ → ℝ} (hQ : IsQuantifier Q) {g : ℕ → ℝ} (hg : IsDiscount g)
    (v : V) : drop g 1 * incr G x y Q v 1 ≤ gain G x y Q g v := by
  rw [gain_eq_sum G x y hQ hg v (T := Fintype.card V + 1) (by omega) (by omega),
    Finset.sum_eq_sum_Ico_succ_bot (by have := Fintype.card_pos_iff.2 ⟨v⟩; omega)]
  have h1 : 0 ≤ ∑ t ∈ Ico (1 + 1) (Fintype.card V + 1), drop g t * incr G x y Q v t :=
    Finset.sum_nonneg fun t ht =>
      mul_nonneg (drop_nonneg hg (by have := (Finset.mem_Ico.1 ht).1; omega))
        (incr_nonneg G x y hQ v t)
  have h2 := mul_nonneg (hg.nonneg (Fintype.card V + 1) (by omega))
    (incr_nonneg G x y hQ v (Fintype.card V + 1))
  linarith

/-- `h_y(1) > 0` under positive grid increments. -/
theorem incr_target_one_pos {Q : ℝ → ℝ} (hQ : IsQuantifier Q)
    (hpos : GridPositive Q (Fintype.card V - 1)) {x y : V} (hxy : x ≠ y)
    (hmiss : ¬ G.Adj x y) : 0 < incr G x y Q y 1 := by
  have h1 := reach_addArc_target_one G hxy hmiss
  have h2 := reach_le (addArc G x y) y 1
  have h3 := hpos (reach G y 1) (by omega)
  have h4 := grid_mono hQ (N := Fintype.card V - 1) h1 h2
  unfold incr
  linarith

theorem gain_eq_zero_of_unreachable {x y z : V} (Q : ℝ → ℝ) (g : ℕ → ℝ)
    (hκ : inDist (removeVertex G x) y z = ⊤) : gain G x y Q g z = 0 := by
  unfold gain
  rw [score_congr_of_inDist G Q g z (G' := addArc G x y)
    (fun u => (inDist_addArc_of_unreachable G hκ u).symm)]
  ring

/-- Shifted finite form of a competitor's gain (eq. `visual-tail-split`). -/
theorem gain_comp_split {Q : ℝ → ℝ} (hQ : IsQuantifier Q) {g : ℕ → ℝ} (hg : IsDiscount g)
    (hN : 1 ≤ Fintype.card V - 1) (z : V) (κ : ℕ)
    (hzero : ∀ t ≤ κ, reach (addArc G x y) z t = reach G z t) :
    gain G x y Q g z = ∑ s ∈ Ico 1 (Fintype.card V - 1),
        drop g (s + κ) * incr G x y Q z (s + κ) +
      g (Fintype.card V - 1 + κ) * incr G x y Q z (Fintype.card V - 1 + κ) := by
  rw [gain_eq_sum G x y hQ hg z (T := Fintype.card V - 1 + κ) (by omega) (by omega),
    ← Finset.sum_Ico_consecutive _ (show 1 ≤ 1 + κ by omega)
      (show 1 + κ ≤ Fintype.card V - 1 + κ by omega),
    Finset.sum_Ico_add' (fun t => drop g t * incr G x y Q z t) 1 (Fintype.card V - 1) κ]
  have h0 : ∑ t ∈ Ico 1 (1 + κ), drop g t * incr G x y Q z t = 0 :=
    Finset.sum_eq_zero fun t ht => by
      have := (Finset.mem_Ico.1 ht).2
      simp [incr, hzero t (by omega)]
  rw [h0, zero_add]

/-- The termwise increment comparison on graphs (Theorem 3). -/
theorem incr_comp_le {Q : ℝ → ℝ} (hQ : IsQuantifier Q)
    (hconc : GridConcave Q (Fintype.card V - 1)) {z : V} {κ s : ℕ}
    (h3 : reach (addArc G x y) z (s + κ) + reach G y s ≤
      reach (addArc G x y) y s + reach G z (s + κ))
    (h4 : reach G y s ≤ reach G z (s + κ)) :
    incr G x y Q z (s + κ) ≤ incr G x y Q y s :=
  incr_comparison hQ hconc (reach_addArc_mono G x y z _) h3 h4 (reach_le _ y s)
    (reach_le _ z _)

end GainFormulas


/-! ## Rank consequences of gain dominance -/

/-- Gain dominance implies both clauses of the rank axiom (eq. `visual-rank`). -/
theorem rank_clauses_of_gainDominance {G : Digraph V} [DecidableRel G.Adj] {x y : V}
    {Q : ℝ → ℝ} {g : ℕ → ℝ} (h : GainDominance G x y Q g) (z : V) (hz : z ≠ y) :
    (score G Q g z < score G Q g y → score (addArc G x y) Q g z < score (addArc G x y) Q g y) ∧
    (score G Q g z ≤ score G Q g y →
      score (addArc G x y) Q g z ≤ score (addArc G x y) Q g y) := by
  have := h z hz
  unfold gain at this
  constructor <;> intro h' <;> linarith

/-- Strict gain dominance implies strict rank monotonicity. -/
theorem strict_rank_of_strictGainDominance {G : Digraph V} [DecidableRel G.Adj] {x y : V}
    {Q : ℝ → ℝ} {g : ℕ → ℝ} (h : StrictGainDominance G x y Q g) (z : V) (hz : z ≠ y) :
    score G Q g z ≤ score G Q g y → score (addArc G x y) Q g z < score (addArc G x y) Q g y := by
  have := h z hz
  unfold gain at this
  intro h'
  linarith

/-- `Γ(x) = 0`. -/
theorem gain_source_eq_zero (G : Digraph V) [DecidableRel G.Adj] (x y : V) (Q : ℝ → ℝ)
    (g : ℕ → ℝ) : gain G x y Q g x = 0 := by
  unfold gain
  rw [score_congr_of_inDist G Q g x (G' := addArc G x y)
    (fun u => (inDist_addArc_source G x y u).symm)]
  ring

/-- Strict gain dominance implies score monotonicity `C(y) < C'(y)`. -/
theorem score_mono_of_strictGainDominance {G : Digraph V} [DecidableRel G.Adj] {x y : V}
    (hxy : x ≠ y) {Q : ℝ → ℝ} {g : ℕ → ℝ} (h : StrictGainDominance G x y Q g) :
    score G Q g y < score (addArc G x y) Q g y := by
  have := h x hxy
  rw [gain_source_eq_zero] at this
  unfold gain at this
  linarith

/-! ## Theorem 3 -/

/-- **Theorem 3 (weak part).** Grid-concave quantifier, discretely convex discount (no limit
of `g` is assumed): gain dominance on every digraph with at least two vertices, for every
missing arc. -/
theorem gain_dominance (Q : ℝ → ℝ) (hQ : IsQuantifier Q) (g : ℕ → ℝ) (hg : IsDiscount g)
    (hcvx : DiscretelyConvex g) (hn : 2 ≤ Fintype.card V)
    (hconc : GridConcave Q (Fintype.card V - 1)) (G : Digraph V) [DecidableRel G.Adj]
    (x y : V) (hxy : x ≠ y) (hmiss : ¬ G.Adj x y) : GainDominance G x y Q g := by
  have hN : 1 ≤ Fintype.card V - 1 := by omega
  intro z hzy
  by_cases hzx : z = x
  · subst hzx; rw [gain_source_eq_zero]; exact gain_nonneg G z y hQ hg y
  obtain hκ | hκ := em (inDist (removeVertex G x) y z = ⊤)
  · rw [gain_eq_zero_of_unreachable G Q g hκ]; exact gain_nonneg G x y hQ hg y
  obtain ⟨κ, hκ⟩ := ENat.ne_top_iff_exists.1 hκ
  obtain ⟨hκ1, hκN, hzero, hs⟩ := path_comparison G hxy hmiss hzx hzy κ hκ.symm
  rw [gain_comp_split G x y hQ hg hN z κ hzero, gain_eq_sum G x y hQ hg y hN le_rfl]
  refine add_le_add (Finset.sum_le_sum fun s hs' => ?_) ?_
  · have hs1 := (Finset.mem_Ico.1 hs').1
    obtain ⟨h3, h4, -⟩ := hs s hs1
    exact mul_le_mul (drop_le_of_le hcvx hs1 (by omega)) (incr_comp_le G x y hQ hconc h3 h4)
      (incr_nonneg G x y hQ z _) (drop_nonneg hg hs1)
  · obtain ⟨h3, h4, -⟩ := hs _ hN
    exact mul_le_mul (discount_le_of_le hg hN (by omega)) (incr_comp_le G x y hQ hconc h3 h4)
      (incr_nonneg G x y hQ z _) (hg.nonneg _ hN)

/-- **Theorem 3 (strict part).** Positive grid increments and `a₁ > a₂` give strict gain
dominance. -/
theorem strict_gain_dominance (Q : ℝ → ℝ) (hQ : IsQuantifier Q) (g : ℕ → ℝ)
    (hg : IsDiscount g) (hcvx : DiscretelyConvex g)
    (hn : 2 ≤ Fintype.card V) (hconc : GridConcave Q (Fintype.card V - 1))
    (hpos : GridPositive Q (Fintype.card V - 1)) (ha : drop g 2 < drop g 1)
    (G : Digraph V) [DecidableRel G.Adj] (x y : V) (hxy : x ≠ y) (hmiss : ¬ G.Adj x y) :
    StrictGainDominance G x y Q g := by
  have hN : 1 ≤ Fintype.card V - 1 := by omega
  have ha1 : 0 < drop g 1 := lt_of_le_of_lt (drop_nonneg hg (by norm_num)) ha
  have hy1 := incr_target_one_pos G hQ hpos hxy hmiss
  have hgy : 0 < gain G x y Q g y :=
    lt_of_lt_of_le (mul_pos ha1 hy1) (gain_ge_first G x y hQ hg y)
  intro z hzy
  by_cases hzx : z = x
  · subst hzx; rw [gain_source_eq_zero]; exact hgy
  obtain hκ | hκ := em (inDist (removeVertex G x) y z = ⊤)
  · rw [gain_eq_zero_of_unreachable G Q g hκ]; exact hgy
  obtain ⟨κ, hκ⟩ := ENat.ne_top_iff_exists.1 hκ
  obtain ⟨hκ1, hκN, hzero, hs⟩ := path_comparison G hxy hmiss hzx hzy κ hκ.symm
  rw [gain_comp_split G x y hQ hg hN z κ hzero, gain_eq_sum G x y hQ hg y hN le_rfl]
  refine add_lt_add_of_lt_of_le (Finset.sum_lt_sum (fun s hs' => ?_) ⟨1, ?_, ?_⟩) ?_
  · have hs1 := (Finset.mem_Ico.1 hs').1
    obtain ⟨h3, h4, -⟩ := hs s hs1
    exact mul_le_mul (drop_le_of_le hcvx hs1 (by omega)) (incr_comp_le G x y hQ hconc h3 h4)
      (incr_nonneg G x y hQ z _) (drop_nonneg hg hs1)
  · rw [Finset.mem_Ico]; omega
  · obtain ⟨h3, h4, -⟩ := hs 1 le_rfl
    have hA : drop g (1 + κ) < drop g 1 :=
      lt_of_le_of_lt (drop_le_of_le hcvx (t := 2) (by norm_num) (by omega)) ha
    calc drop g (1 + κ) * incr G x y Q z (1 + κ)
        ≤ drop g (1 + κ) * incr G x y Q y 1 :=
          mul_le_mul_of_nonneg_left (incr_comp_le G x y hQ hconc h3 h4)
            (drop_nonneg hg (by omega))
      _ < drop g 1 * incr G x y Q y 1 := mul_lt_mul_of_pos_right hA hy1
  · obtain ⟨h3, h4, -⟩ := hs _ hN
    exact mul_le_mul (discount_le_of_le hg hN (by omega)) (incr_comp_le G x y hQ hconc h3 h4)
      (incr_nonneg G x y hQ z _) (hg.nonneg _ hN)

/-! ## Theorem 4 -/

/-- Condition (F) of Theorem 4 over all admissible indices. -/
def CondF (Q : ℝ → ℝ) (g : ℕ → ℝ) (N : ℕ) : Prop :=
  ∀ κ i j d s, 1 ≤ κ → κ ≤ N - 1 → κ ≤ j → j ≤ N - 1 → i ≤ j → 1 ≤ d → d ≤ N - j →
    1 ≤ s → s ≤ N - 1 →
    drop g (s + κ) * (grid Q N (j + d) - grid Q N j) ≤ drop g s * (grid Q N (i + d) - grid Q N i)

/-- Condition (T) of Theorem 4 over all admissible indices. -/
def CondT (Q : ℝ → ℝ) (g : ℕ → ℝ) (N : ℕ) : Prop :=
  ∀ κ i j d, 1 ≤ κ → κ ≤ N - 1 → κ ≤ j → j ≤ N - 1 → i ≤ j → 1 ≤ d → d ≤ N - j →
    g (N + κ) * (grid Q N (j + d) - grid Q N j) ≤ g N * (grid Q N (i + d) - grid Q N i)

/-- Strict condition (F) at `s = 1` for all admissible indices. -/
def CondFStrictOne (Q : ℝ → ℝ) (g : ℕ → ℝ) (N : ℕ) : Prop :=
  ∀ κ i j d, 1 ≤ κ → κ ≤ N - 1 → κ ≤ j → j ≤ N - 1 → i ≤ j → 1 ≤ d → d ≤ N - j →
    drop g (1 + κ) * (grid Q N (j + d) - grid Q N j) < drop g 1 * (grid Q N (i + d) - grid Q N i)

/-- **Theorem 4 (weak part).** For `n = 2` gain dominance always holds; for `N ≥ 2`
conditions (F) and (T) suffice. -/
theorem finite_curvature (Q : ℝ → ℝ) (hQ : IsQuantifier Q) (g : ℕ → ℝ) (hg : IsDiscount g)
    (hn : 2 ≤ Fintype.card V)
    (hFT : 2 ≤ Fintype.card V - 1 →
      CondF Q g (Fintype.card V - 1) ∧ CondT Q g (Fintype.card V - 1))
    (G : Digraph V) [DecidableRel G.Adj] (x y : V) (hxy : x ≠ y) (hmiss : ¬ G.Adj x y) :
    GainDominance G x y Q g := by
  have hN : 1 ≤ Fintype.card V - 1 := by omega
  intro z hzy
  by_cases hzx : z = x
  · subst hzx; rw [gain_source_eq_zero]; exact gain_nonneg G z y hQ hg y
  obtain hκ | hκ := em (inDist (removeVertex G x) y z = ⊤)
  · rw [gain_eq_zero_of_unreachable G Q g hκ]; exact gain_nonneg G x y hQ hg y
  obtain ⟨κ, hκ⟩ := ENat.ne_top_iff_exists.1 hκ
  obtain ⟨hκ1, hκN, hzero, hs⟩ := path_comparison G hxy hmiss hzx hzy κ hκ.symm
  obtain ⟨hF, hT⟩ := hFT (by omega)
  rw [gain_comp_split G x y hQ hg hN z κ hzero, gain_eq_sum G x y hQ hg y hN le_rfl]
  refine add_le_add (Finset.sum_le_sum fun s hs' => ?_) ?_
  · obtain ⟨hs1, hsN⟩ := Finset.mem_Ico.1 hs'
    obtain ⟨h3, h4, h5⟩ := hs s hs1
    exact step_weak hQ (drop_nonneg hg hs1) (reach_addArc_mono G x y y s)
      (reach_addArc_mono G x y z _) h3 (reach_le _ y s) (reach_le _ z _)
      fun d hd hdN => hF κ _ _ d s hκ1 (by omega) h5 (by omega) h4 hd (by omega) hs1 (by omega)
  · obtain ⟨h3, h4, h5⟩ := hs _ hN
    exact step_weak hQ (hg.nonneg _ hN) (reach_addArc_mono G x y y _)
      (reach_addArc_mono G x y z _) h3 (reach_le _ y _) (reach_le _ z _)
      fun d hd hdN => hT κ _ _ d hκ1 (by omega) h5 (by omega) h4 hd (by omega)

/-- **Theorem 4 (strict part).** -/
theorem finite_curvature_strict (Q : ℝ → ℝ) (hQ : IsQuantifier Q) (g : ℕ → ℝ)
    (hg : IsDiscount g) (hn : 2 ≤ Fintype.card V)
    (hFT : 2 ≤ Fintype.card V - 1 →
      CondF Q g (Fintype.card V - 1) ∧ CondT Q g (Fintype.card V - 1))
    (hpos : GridPositive Q (Fintype.card V - 1)) (ha1 : 0 < drop g 1)
    (hstrict : 2 ≤ Fintype.card V - 1 → CondFStrictOne Q g (Fintype.card V - 1))
    (G : Digraph V) [DecidableRel G.Adj] (x y : V) (hxy : x ≠ y) (hmiss : ¬ G.Adj x y) :
    StrictGainDominance G x y Q g := by
  have hN : 1 ≤ Fintype.card V - 1 := by omega
  have hy1 := incr_target_one_pos G hQ hpos hxy hmiss
  have hgy : 0 < gain G x y Q g y :=
    lt_of_lt_of_le (mul_pos ha1 hy1) (gain_ge_first G x y hQ hg y)
  intro z hzy
  by_cases hzx : z = x
  · subst hzx; rw [gain_source_eq_zero]; exact hgy
  obtain hκ | hκ := em (inDist (removeVertex G x) y z = ⊤)
  · rw [gain_eq_zero_of_unreachable G Q g hκ]; exact hgy
  obtain ⟨κ, hκ⟩ := ENat.ne_top_iff_exists.1 hκ
  obtain ⟨hκ1, hκN, hzero, hs⟩ := path_comparison G hxy hmiss hzx hzy κ hκ.symm
  obtain ⟨hF, hT⟩ := hFT (by omega)
  have hS := hstrict (by omega)
  rw [gain_comp_split G x y hQ hg hN z κ hzero, gain_eq_sum G x y hQ hg y hN le_rfl]
  refine add_lt_add_of_lt_of_le (Finset.sum_lt_sum (fun s hs' => ?_) ⟨1, ?_, ?_⟩) ?_
  · obtain ⟨hs1, hsN⟩ := Finset.mem_Ico.1 hs'
    obtain ⟨h3, h4, h5⟩ := hs s hs1
    exact step_weak hQ (drop_nonneg hg hs1) (reach_addArc_mono G x y y s)
      (reach_addArc_mono G x y z _) h3 (reach_le _ y s) (reach_le _ z _)
      fun d hd hdN => hF κ _ _ d s hκ1 (by omega) h5 (by omega) h4 hd (by omega) hs1 (by omega)
  · rw [Finset.mem_Ico]; omega
  · obtain ⟨h3, h4, h5⟩ := hs 1 le_rfl
    exact step_strict hQ ha1 (reach_addArc_mono G x y z _) h3 (reach_le _ y 1) (reach_le _ z _)
      (by have := hy1; unfold incr at this; linarith)
      fun d hd hdN => hS κ _ _ d hκ1 (by omega) h5 (by omega) h4 hd (by omega)
  · obtain ⟨h3, h4, h5⟩ := hs _ hN
    exact step_weak hQ (hg.nonneg _ hN) (reach_addArc_mono G x y y _)
      (reach_addArc_mono G x y z _) h3 (reach_le _ y _) (reach_le _ z _)
      fun d hd hdN => hT κ _ _ d hκ1 (by omega) h5 (by omega) h4 hd (by omega)

end FuzzyCloseness
