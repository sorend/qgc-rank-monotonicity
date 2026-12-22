import FuzzyCloseness.Defs

/-!
# Section 6.1: finite andness and Proposition 8 (pairwise high-power order)

the paper, eqs. `visual-sbp`, `visual-andness`, Proposition
`prop:visual-high`. Vectors are 0-indexed: `ξ : Fin (M+1) → ℝ` has `N = M + 1` entries and
`ξ (Fin.last M)` is the worst membership `ξ_N`.
-/

open Finset Filter Topology

namespace FuzzyCloseness

/-- Generic summation by parts on `Fin (M+1)` for a sequence `c` with `c 0 = 0`. -/
theorem sum_fin_sbp {M : ℕ} (ξ : Fin (M + 1) → ℝ) (c : ℕ → ℝ) (hc : c 0 = 0) :
    ∑ i : Fin (M + 1), ξ i * (c (i.val + 1) - c i.val) =
      ξ (Fin.last M) * c (M + 1) + ∑ i : Fin M, (ξ i.castSucc - ξ i.succ) * c (i.val + 1) := by
  induction M with
  | zero => simp [hc]
  | succ M ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc]
    rw [ih (fun i => ξ i.castSucc), Fin.sum_univ_castSucc (n := M)]
    simp only [Fin.val_castSucc, Fin.val_last, Fin.succ_last, Fin.succ_castSucc]
    ring

/-- Telescoping: `ξ_N + ∑ (ξ_i - ξ_{i+1}) = ξ_1`. -/
theorem sum_fin_telescope {M : ℕ} (ξ : Fin (M + 1) → ℝ) :
    ξ (Fin.last M) + ∑ i : Fin M, (ξ i.castSucc - ξ i.succ) = ξ 0 := by
  induction M with
  | zero => simp
  | succ M ih =>
    have := ih (fun i => ξ i.castSucc)
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.succ_last, Fin.succ_castSucc] at this ⊢
    simp only [Fin.castSucc_zero] at this
    linarith

/-- Summation by parts, eq. `visual-sbp`:
`F_p(ξ) = ξ_N + ∑_{i=1}^{N-1} (ξ_i - ξ_{i+1}) (i/N)^p` for `p > 0`. -/
theorem powOwa_sbp {M : ℕ} (ξ : Fin (M + 1) → ℝ) {p : ℝ} (hp : 0 < p) :
    powOwa p ξ = ξ (Fin.last M) +
      ∑ i : Fin M, (ξ i.castSucc - ξ i.succ) * ((((i : ℕ) + 1 : ℕ) : ℝ) / (M + 1 : ℕ)) ^ p := by
  have h := sum_fin_sbp ξ (fun k : ℕ => (((k : ℕ) : ℝ) / (M + 1 : ℕ)) ^ p)
    (by simp [Real.zero_rpow hp.ne'])
  unfold powOwa
  rw [h, div_self (by positivity), Real.one_rpow, mul_one]

/-- Power OWA weights `w_i = (i/N)^p - ((i-1)/N)^p` (0-indexed). -/
noncomputable def powWeight (N : ℕ) (p : ℝ) (i : Fin N) : ℝ :=
  (((i.val + 1 : ℕ) : ℝ) / N) ^ p - (((i.val : ℕ) : ℝ) / N) ^ p

/-- Finite-grid orness `(1/(N-1)) ∑_i (N - i) w_i` (1-indexed `i`). -/
noncomputable def orness (N : ℕ) (w : Fin N → ℝ) : ℝ :=
  (1 / ((N : ℝ) - 1)) * ∑ i : Fin N, ((N : ℝ) - ((i : ℕ) + 1 : ℕ)) * w i

/-- Eq. `visual-andness`: `orness_N(p) = (1/(N-1)) ∑_{i=1}^{N-1} (i/N)^p`. -/
theorem orness_powWeight {N : ℕ} (hN : 2 ≤ N) {p : ℝ} (hp : 0 < p) :
    orness N (powWeight N p) =
      (1 / ((N : ℝ) - 1)) * ∑ i ∈ Finset.Ico 1 N, ((i : ℝ) / N) ^ p := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  unfold orness powWeight
  congr 1
  have h := sum_fin_sbp (fun i : Fin (M + 1) => (((M + 1 : ℕ) : ℝ) - ((i : ℕ) + 1 : ℕ)))
    (fun k : ℕ => (((k : ℕ) : ℝ) / (M + 1 : ℕ)) ^ p) (by simp [Real.zero_rpow hp.ne'])
  rw [h]
  simp only [Fin.val_last, sub_self, zero_mul, zero_add, Fin.val_castSucc, Fin.val_succ]
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel,
    ← Fin.sum_univ_eq_sum_range (fun k => (((1 + k : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) ^ p) M]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.add_comm 1 i]
  push_cast
  ring

/-- Finite andness strictly increases in `p` (orness strictly decreases). -/
theorem orness_powWeight_strictAnti {N : ℕ} (hN : 2 ≤ N) :
    StrictAntiOn (fun p => orness N (powWeight N p)) (Set.Ioi 0) := by
  intro p hp q hq hpq
  simp only
  rw [orness_powWeight hN hp, orness_powWeight hN hq]
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (0 : ℝ) < 1 / ((N : ℝ) - 1) := div_pos one_pos (by linarith)
  apply mul_lt_mul_of_pos_left _ hN1
  apply Finset.sum_lt_sum_of_nonempty
  · exact ⟨1, by simp; omega⟩
  · intro i hi
    simp only [Finset.mem_Ico] at hi
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi.1
    have hi2 : (i : ℝ) < N := by exact_mod_cast hi.2
    apply Real.rpow_lt_rpow_of_exponent_gt
    · exact div_pos (by linarith) hN0
    · rw [div_lt_one hN0]; exact hi2
    · exact hpq

theorem sum_range_natCast_real (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Finite andness equals `1/2` at `p = 1`. -/
theorem orness_powWeight_one {N : ℕ} (hN : 2 ≤ N) : orness N (powWeight N 1) = 1 / 2 := by
  rw [orness_powWeight hN one_pos]
  simp only [Real.rpow_one]
  rw [← Finset.sum_div]
  have h : ∑ i ∈ Finset.Ico 1 N, (i : ℝ) = N * (N - 1) / 2 := by
    rw [← sum_range_natCast_real, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N)]
    simp
  rw [h]
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (N : ℝ) ≠ 0 := by linarith
  field_simp

/-- Finite orness tends to one as `p → 0⁺` and to zero as `p → ∞` (andness from zero to one). -/
theorem orness_powWeight_limits {N : ℕ} (hN : 2 ≤ N) :
    Tendsto (fun p => orness N (powWeight N p)) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun p => orness N (powWeight N p)) atTop (𝓝 0) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hpos : ∀ i ∈ Finset.Ico 1 N, (0 : ℝ) < (i : ℝ) / N := by
    intro i hi
    simp only [Finset.mem_Ico] at hi
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi.1
    exact div_pos (by linarith) hN0
  have hlt : ∀ i ∈ Finset.Ico 1 N, (i : ℝ) / N < 1 := by
    intro i hi
    simp only [Finset.mem_Ico] at hi
    rw [div_lt_one hN0]; exact_mod_cast hi.2
  constructor
  · have hlim : Tendsto (fun p : ℝ => (1 / ((N : ℝ) - 1)) * ∑ i ∈ Finset.Ico 1 N, ((i : ℝ) / N) ^ p)
        (𝓝[>] 0) (𝓝 ((1 / ((N : ℝ) - 1)) * ∑ i ∈ Finset.Ico 1 N, ((i : ℝ) / N) ^ (0 : ℝ))) := by
      apply Tendsto.mono_left _ nhdsWithin_le_nhds
      apply Tendsto.const_mul
      apply tendsto_finsetSum _
      intro i hi
      exact (Real.continuousAt_const_rpow (hpos i hi).ne').tendsto
    have hval : (1 / ((N : ℝ) - 1)) * ∑ i ∈ Finset.Ico 1 N, ((i : ℝ) / N) ^ (0 : ℝ) = 1 := by
      simp only [Real.rpow_zero, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      rw [Nat.cast_sub (by omega)]
      push_cast
      have h1 : (N : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact (orness_powWeight hN hp).symm
  · have hlim : Tendsto (fun p : ℝ => (1 / ((N : ℝ) - 1)) * ∑ i ∈ Finset.Ico 1 N, ((i : ℝ) / N) ^ p)
        atTop (𝓝 ((1 / ((N : ℝ) - 1)) * ∑ _i ∈ Finset.Ico 1 N, (0 : ℝ))) := by
      apply Tendsto.const_mul
      apply tendsto_finsetSum _
      intro i hi
      exact tendsto_rpow_atTop_of_base_lt_one _ (by linarith [hpos i hi]) (hlt i hi)
    simp only [Finset.sum_const_zero, mul_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with p hp
    exact (orness_powWeight hN hp).symm

/-- Prop. 8: `F_p(ξ) → ξ_N` as `p → ∞`. -/
theorem powOwa_tendsto_last {M : ℕ} (ξ : Fin (M + 1) → ℝ) :
    Tendsto (fun p => powOwa p ξ) atTop (𝓝 (ξ (Fin.last M))) := by
  have h : Tendsto (fun p : ℝ => ξ (Fin.last M) + ∑ i : Fin M, (ξ i.castSucc - ξ i.succ) *
      ((((i : ℕ) + 1 : ℕ) : ℝ) / (M + 1 : ℕ)) ^ p) atTop
      (𝓝 (ξ (Fin.last M) + ∑ i : Fin M, (ξ i.castSucc - ξ i.succ) * 0)) := by
    apply tendsto_const_nhds.add
    apply tendsto_finsetSum _
    intro i _
    apply Tendsto.const_mul
    apply tendsto_rpow_atTop_of_base_lt_one
    · have : (0 : ℝ) ≤ (((i : ℕ) + 1 : ℕ) : ℝ) / (M + 1 : ℕ) := by positivity
      linarith
    · rw [div_lt_one (by positivity)]
      exact Nat.cast_lt.mpr (by omega)
  simp only [mul_zero, Finset.sum_const_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with p hp
  exact (powOwa_sbp ξ hp).symm

/-- **Prop. 8.** If `j` is the largest index where `ξ` and `ψ` differ, then for all
sufficiently large `p`, `sign(F_p(ξ) - F_p(ψ)) = sign(ξ_j - ψ_j)`. (The paper assumes
decreasing nonnegative vectors; the statement holds without that assumption.) -/
theorem powOwa_eventual_sign {N : ℕ} (ξ ψ : Fin N → ℝ) (j : Fin N) (hj : ξ j ≠ ψ j)
    (habove : ∀ i, j < i → ξ i = ψ i) :
    ∃ P, ∀ p, P < p → SignType.sign (powOwa p ξ - powOwa p ψ) = SignType.sign (ξ j - ψ j) := by
  set d : Fin N → ℝ := fun i => ξ i - ψ i with hd
  set c : ℝ → ℕ → ℝ := fun p k => ((k : ℝ) / N) ^ p with hc
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr j.pos
  have hdiff : ∀ p, powOwa p ξ - powOwa p ψ = ∑ i, d i * (c p (i.val + 1) - c p i.val) := by
    intro p
    unfold powOwa
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hd, hc]
    push_cast
    ring
  have hmono : ∀ p, 0 ≤ p → ∀ a b : ℕ, a ≤ b → c p a ≤ c p b := by
    intro p hp a b hab
    exact Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right (by exact_mod_cast hab) hN.le) hp
  have hnn : ∀ p k, 0 ≤ c p k := fun p k => Real.rpow_nonneg (by positivity) p
  set D := ∑ i ∈ univ.erase j, |d i| with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hE : ∀ p, 0 ≤ p →
      |∑ i ∈ univ.erase j, d i * (c p (i.val + 1) - c p i.val)| ≤ D * c p j := by
    intro p hp
    calc |∑ i ∈ univ.erase j, d i * (c p (i.val + 1) - c p i.val)|
        ≤ ∑ i ∈ univ.erase j, |d i * (c p (i.val + 1) - c p i.val)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ univ.erase j, |d i| * c p j := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hij : i ≠ j := Finset.ne_of_mem_erase hi
          have hw : 0 ≤ c p (i.val + 1) - c p i.val :=
            sub_nonneg.mpr (hmono p hp _ _ (Nat.le_succ _))
          rw [abs_mul, abs_of_nonneg hw]
          rcases lt_or_gt_of_ne hij with h | h
          · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            have : c p (i.val + 1) ≤ c p j := hmono p hp _ _ h
            linarith [hnn p i.val]
          · have : d i = 0 := by simp [hd, habove i h]
            rw [this, abs_zero, zero_mul, zero_mul]
      _ = D * c p j := by rw [Finset.sum_mul]
  set r : ℝ := (j.val : ℝ) / ((j.val : ℝ) + 1) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one (by positivity)]; linarith
  have hfac : ∀ p, c p j = r ^ p * c p (j.val + 1) := by
    intro p
    simp only [hc]
    rw [← Real.mul_rpow hr0 (by positivity)]
    congr 1
    rw [hr]
    push_cast
    field_simp
  have hcpos : ∀ p, 0 < c p (j.val + 1) := fun p =>
    Real.rpow_pos_of_pos (div_pos (by positivity) hN) p
  have hdj : 0 < |d j| := abs_pos.mpr (sub_ne_zero.mpr hj)
  have hlim : Tendsto (fun p : ℝ => r ^ p) atTop (𝓝 0) :=
    tendsto_rpow_atTop_of_base_lt_one r (by linarith) hr1
  have hev : ∀ᶠ p : ℝ in atTop, r ^ p < |d j| / (|d j| + D) :=
    (tendsto_order.1 hlim).2 _ (by positivity)
  obtain ⟨P, hP⟩ := eventually_atTop.1 (hev.and (eventually_gt_atTop 0))
  refine ⟨P, fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := hP p hp.le
  rw [lt_div_iff₀ (by positivity)] at h1
  have hEb := hE p h2.le
  rw [hdiff, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  rw [hfac] at hEb ⊢
  set E := ∑ i ∈ univ.erase j, d i * (c p (i.val + 1) - c p i.val)
  set a := c p (j.val + 1)
  set s := r ^ p
  have ha := hcpos p
  have hs : 0 ≤ s := Real.rpow_nonneg hr0 p
  have hEb' := abs_le.mp hEb
  change SignType.sign (d j * (a - s * a) + E) = SignType.sign (d j)
  rcases lt_or_gt_of_ne (sub_ne_zero.mpr hj) with hneg | hpos
  · have hdj' : d j < 0 := hneg
    rw [abs_of_neg hdj'] at h1
    have key : 0 < a * (-d j - (-d j + D) * s) := mul_pos ha (by linarith)
    rw [sign_neg hdj', sign_neg (by nlinarith)]
  · have hdj' : 0 < d j := hpos
    rw [abs_of_pos hdj'] at h1
    have key : 0 < a * (d j - (d j + D) * s) := mul_pos ha (by linarith)
    rw [sign_pos hdj', sign_pos (by nlinarith)]

end FuzzyCloseness
