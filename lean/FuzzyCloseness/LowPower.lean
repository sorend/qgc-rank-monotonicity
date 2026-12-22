import FuzzyCloseness.HighPower
import FuzzyCloseness.ReachIdentity

/-!
# Proposition 9 (Low-power hierarchy) and the log-reach expansion

the paper, Proposition `prop:visual-low` and eq.
`visual-logreach`. Vectors `ξ : Fin (M+1) → ℝ` have `N = M + 1` entries; `ξ 0` is `ξ_1`.
-/

open Finset Filter Topology

namespace FuzzyCloseness

/-- The coefficients `Φ_0(ξ) = ξ_1`, `Φ_k(ξ) = ∑_{i=1}^{N-1} (ξ_i - ξ_{i+1}) (log(i/N))^k`. -/
noncomputable def Phi {M : ℕ} (ξ : Fin (M + 1) → ℝ) : ℕ → ℝ
  | 0 => ξ 0
  | k + 1 => ∑ i : Fin M, (ξ i.castSucc - ξ i.succ) *
      Real.log ((((i : ℕ) + 1 : ℕ) : ℝ) / (M + 1 : ℕ)) ^ (k + 1)

/-- The log grid `ζ_i = log(i/N)` for `1 ≤ i ≤ N - 1` (0-indexed, `N = M + 1`). -/
noncomputable def logGrid (M : ℕ) (i : Fin M) : ℝ :=
  Real.log ((((i : ℕ) + 1 : ℕ) : ℝ) / (M + 1 : ℕ))

theorem Phi_zero {M : ℕ} (ξ : Fin (M + 1) → ℝ) : Phi ξ 0 = ξ 0 := rfl

theorem Phi_succ {M : ℕ} (ξ : Fin (M + 1) → ℝ) (k : ℕ) :
    Phi ξ (k + 1) = ∑ i : Fin M, (ξ i.castSucc - ξ i.succ) * logGrid M i ^ (k + 1) := rfl

/-- Exponential form of eq. `visual-sbp`: `F_p(ξ) = ξ_N + ∑ (ξ_i - ξ_{i+1}) e^{p ζ_i}`. -/
theorem powOwa_eq_exp {M : ℕ} (ξ : Fin (M + 1) → ℝ) {p : ℝ} (hp : 0 < p) :
    powOwa p ξ = ξ (Fin.last M) +
      ∑ i : Fin M, (ξ i.castSucc - ξ i.succ) * Real.exp (p * logGrid M i) := by
  rw [powOwa_sbp ξ hp]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.rpow_def_of_pos (by positivity), logGrid, mul_comm (Real.log _) p]

/-- The `m`-th term of the exponential expansion of eq. `visual-sbp`. -/
theorem Phi_term {M : ℕ} (ξ : Fin (M + 1) → ℝ) (p : ℝ) (m : ℕ) :
    (if m = 0 then ξ (Fin.last M) else 0) +
      ∑ i : Fin M, (ξ i.castSucc - ξ i.succ) * ((p * logGrid M i) ^ m / m.factorial) =
      p ^ m * Phi ξ m / m.factorial := by
  cases m with
  | zero =>
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, ↓reduceIte]
    rw [sum_fin_telescope, Phi_zero, one_mul]
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero m), zero_add, Phi_succ, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow]
    ring

theorem sum_range_Phi {M : ℕ} (ξ : Fin (M + 1) → ℝ) (p : ℝ) {n : ℕ} (hn : 0 < n) :
    ∑ m ∈ range n, p ^ m * Phi ξ m / m.factorial = ξ (Fin.last M) +
      ∑ i : Fin M, (ξ i.castSucc - ξ i.succ) *
        ∑ m ∈ range n, (p * logGrid M i) ^ m / m.factorial := by
  rw [Finset.sum_congr rfl (fun m _ => (Phi_term ξ p m).symm), Finset.sum_add_distrib,
    Finset.sum_ite_eq' (range n) 0, ite_eq_left (mem_range.mpr hn), Finset.sum_comm]
  simp_rw [Finset.mul_sum]

/-- Prop. 9: `F_p(ξ) = ∑_{k ≥ 0} p^k Φ_k(ξ)/k!` for every `p > 0`. -/
theorem powOwa_hasSum_Phi {M : ℕ} (ξ : Fin (M + 1) → ℝ) {p : ℝ} (hp : 0 < p) :
    HasSum (fun k : ℕ => p ^ k * Phi ξ k / (Nat.factorial k)) (powOwa p ξ) := by
  have hexp : ∀ x : ℝ, HasSum (fun n : ℕ => x ^ n / n.factorial) (Real.exp x) := by
    intro x
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have h1 : HasSum (fun m : ℕ => ∑ i : Fin M, (ξ i.castSucc - ξ i.succ) *
      ((p * logGrid M i) ^ m / m.factorial))
      (∑ i : Fin M, (ξ i.castSucc - ξ i.succ) * Real.exp (p * logGrid M i)) :=
    hasSum_sum fun i _ => (hexp (p * logGrid M i)).mul_left _
  have h0 : HasSum (fun m : ℕ => if m = 0 then ξ (Fin.last M) else 0) (ξ (Fin.last M)) :=
    hasSum_ite_eq 0 _
  rw [powOwa_eq_exp ξ hp]
  convert h0.add h1 using 1
  funext m
  exact (Phi_term ξ p m).symm

/-- Truncation bound for the expansion of Prop. 9. -/
theorem powOwa_taylor {M : ℕ} (ξ : Fin (M + 1) → ℝ) {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 0 < p)
    (hpL : p * (1 + ∑ i : Fin M, |logGrid M i|) ≤ 1) :
    |powOwa p ξ - ∑ m ∈ range n, p ^ m * Phi ξ m / m.factorial| ≤
      p ^ n * ((∑ i : Fin M, |ξ i.castSucc - ξ i.succ|) *
        (1 + ∑ i : Fin M, |logGrid M i|) ^ n * ((n.succ : ℝ) / (n.factorial * n))) := by
  set L := 1 + ∑ i : Fin M, |logGrid M i| with hLdef
  have hL : ∀ i, |logGrid M i| ≤ L := fun i => by
    have := Finset.single_le_sum (fun j _ => abs_nonneg (logGrid M j)) (mem_univ i)
    linarith
  set cn : ℝ := (n.succ : ℝ) / (n.factorial * n) with hcn
  have hcn0 : 0 ≤ cn := by positivity
  rw [powOwa_eq_exp ξ hp, sum_range_Phi ξ p hn, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  calc |∑ i : Fin M, ((ξ i.castSucc - ξ i.succ) * Real.exp (p * logGrid M i) -
          (ξ i.castSucc - ξ i.succ) * ∑ m ∈ range n, (p * logGrid M i) ^ m / m.factorial)|
      ≤ ∑ i : Fin M, |(ξ i.castSucc - ξ i.succ) * Real.exp (p * logGrid M i) -
          (ξ i.castSucc - ξ i.succ) * ∑ m ∈ range n, (p * logGrid M i) ^ m / m.factorial| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin M, |ξ i.castSucc - ξ i.succ| * ((p * L) ^ n * cn) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← mul_sub, abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have hx : |p * logGrid M i| ≤ p * L := by
          rw [abs_mul, abs_of_pos hp]
          exact mul_le_mul_of_nonneg_left (hL i) hp.le
        refine (Real.exp_bound (hx.trans hpL) hn).trans ?_
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx n) hcn0
    _ = p ^ n * ((∑ i : Fin M, |ξ i.castSucc - ξ i.succ|) * L ^ n * cn) := by
        rw [← Finset.sum_mul, mul_pow]
        ring

/-- Prop. 9: the first differing coefficient decides the order for all small `p > 0`. -/
theorem powOwa_low_order {M : ℕ} (ξ ψ : Fin (M + 1) → ℝ) (k : ℕ)
    (hagree : ∀ m < k, Phi ξ m = Phi ψ m) (hk : Phi ψ k < Phi ξ k) :
    ∃ ε > 0, ∀ p, 0 < p → p < ε → powOwa p ψ < powOwa p ξ := by
  set L := 1 + ∑ i : Fin M, |logGrid M i| with hLdef
  have hL1 : 1 ≤ L := by
    have := Finset.sum_nonneg fun i (_ : i ∈ (univ : Finset (Fin M))) => abs_nonneg (logGrid M i)
    linarith
  have hL0 : 0 < L := by linarith
  set cn : ℝ := ((k + 1).succ : ℝ) / ((k + 1).factorial * (k + 1 : ℕ)) with hcn
  have hcn0 : 0 ≤ cn := by positivity
  set K := (∑ i : Fin M, |ξ i.castSucc - ξ i.succ|) * L ^ (k + 1) * cn +
    (∑ i : Fin M, |ψ i.castSucc - ψ i.succ|) * L ^ (k + 1) * cn with hK
  have hK0 : 0 ≤ K := by positivity
  set Δ := (Phi ξ k - Phi ψ k) / k.factorial with hΔ
  have hΔ0 : 0 < Δ := div_pos (by linarith) (by positivity)
  refine ⟨min (1 / L) (Δ / (K + 1)), lt_min (by positivity) (by positivity), fun p hp hpε => ?_⟩
  have hpL : p * L ≤ 1 := by
    have := (lt_div_iff₀ hL0).mp (lt_min_iff.mp hpε).1
    exact this.le
  have hpK : p * K < Δ := by
    have := (lt_div_iff₀ (by linarith : (0 : ℝ) < K + 1)).mp (lt_min_iff.mp hpε).2
    nlinarith
  have tξ := powOwa_taylor ξ (n := k + 1) (Nat.succ_pos k) hp hpL
  have tψ := powOwa_taylor ψ (n := k + 1) (Nat.succ_pos k) hp hpL
  have hA : ∑ m ∈ range k, p ^ m * Phi ξ m / m.factorial =
      ∑ m ∈ range k, p ^ m * Phi ψ m / m.factorial :=
    Finset.sum_congr rfl fun m hm => by rw [hagree m (mem_range.mp hm)]
  have hsum : ∑ m ∈ range (k + 1), p ^ m * Phi ξ m / m.factorial -
      ∑ m ∈ range (k + 1), p ^ m * Phi ψ m / m.factorial = p ^ k * Δ := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hA, hΔ]
    ring
  have hpk : 0 < p ^ k := pow_pos hp k
  have hprod := mul_pos hpk (sub_pos.mpr hpK)
  have hpow : p ^ (k + 1) = p ^ k * p := pow_succ p k
  rw [← hcn, ← hLdef] at tξ tψ
  rw [hpow] at tξ tψ
  have e1 := abs_le.mp tξ
  have e2 := abs_le.mp tψ
  have hKe : p ^ k * (p * K) =
      p ^ k * p * ((∑ i : Fin M, |ξ i.castSucc - ξ i.succ|) * L ^ (k + 1) * cn) +
      p ^ k * p * ((∑ i : Fin M, |ψ i.castSucc - ψ i.succ|) * L ^ (k + 1) * cn) := by
    rw [hK]; ring
  have hmul : p ^ k * (Δ - p * K) = p ^ k * Δ - p ^ k * (p * K) := by ring
  linarith

/-- Prop. 9: distinct vectors differ in some coefficient `Φ_k` with `0 ≤ k ≤ N - 1`. -/
theorem Phi_separates {M : ℕ} {ξ ψ : Fin (M + 1) → ℝ} (hne : ξ ≠ ψ) :
    ∃ k ≤ M, Phi ξ k ≠ Phi ψ k := by
  by_contra hcon
  push Not at hcon
  apply hne
  have hM : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  have hpos : ∀ i : Fin M, (0 : ℝ) < (((i : ℕ) + 1 : ℕ) : ℝ) / (M + 1 : ℕ) :=
    fun i => by positivity
  have hinj : Function.Injective (logGrid M) := by
    intro i j h
    have h1 := Real.log_injOn_pos (Set.mem_Ioi.mpr (hpos i)) (Set.mem_Ioi.mpr (hpos j)) h
    rw [div_left_inj₀ hM.ne', Nat.cast_inj] at h1
    exact Fin.ext (by omega)
  have hne0 : ∀ i, logGrid M i ≠ 0 := by
    intro i
    apply Real.log_ne_zero_of_pos_of_ne_one (hpos i)
    apply ne_of_lt
    rw [div_lt_one hM]
    exact Nat.cast_lt.mpr (by omega)
  have hgap : ∀ i : Fin M, ξ i.castSucc - ξ i.succ = ψ i.castSucc - ψ i.succ := by
    set v : Fin M → ℝ := fun i =>
      ((ξ i.castSucc - ξ i.succ) - (ψ i.castSucc - ψ i.succ)) * logGrid M i with hv
    have hvm : Matrix.vecMul v (Matrix.vandermonde (logGrid M)) = 0 := by
      funext k
      simp only [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply, Pi.zero_apply]
      have := hcon (k.val + 1) (by omega)
      rw [Phi_succ, Phi_succ, ← sub_eq_zero, ← Finset.sum_sub_distrib] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hv]
      ring
    have h0 := Matrix.eq_zero_of_vecMul_eq_zero
      (Matrix.det_vandermonde_ne_zero_iff.mpr hinj) hvm
    intro i
    have hi := congrFun h0 i
    simp only [hv, Pi.zero_apply, mul_eq_zero] at hi
    rcases hi with h | h
    · linarith
    · exact absurd h (hne0 i)
  have h0 : ξ 0 = ψ 0 := hcon 0 (Nat.zero_le _)
  funext i
  induction i using Fin.induction with
  | zero => exact h0
  | succ i ih =>
    have := hgap i
    linarith

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The first-order log-reach coefficient `B_v` of eq. `visual-logreach`. -/
noncomputable def logReachCoeff (G : Digraph V) [DecidableRel G.Adj] (g : ℕ → ℝ) (v : V)
    (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.Ico 1 T, drop g t * Real.log ((reach G v t : ℝ) / (Fintype.card V - 1 : ℕ)) +
    g T * Real.log ((reach G v T : ℝ) / (Fintype.card V - 1 : ℕ))

/-- Uniform second-order bound for a finite exponential sum on `0 < p ≤ 1`. -/
theorem exp_expansion_aux (S : Finset ℕ) (ω ℓ : ℕ → ℝ) :
    ∃ K, ∀ p, 0 < p → p ≤ 1 →
      |∑ t ∈ S, ω t * Real.exp (p * ℓ t) - ∑ t ∈ S, ω t - p * ∑ t ∈ S, ω t * ℓ t| ≤
        K * p ^ 2 := by
  set L := 1 + ∑ t ∈ S, |ℓ t| with hLdef
  have hL1 : 1 ≤ L := by
    have := Finset.sum_nonneg fun t (_ : t ∈ S) => abs_nonneg (ℓ t)
    linarith
  have hL : ∀ t ∈ S, |ℓ t| ≤ L := fun t ht => by
    have := Finset.single_le_sum (fun j _ => abs_nonneg (ℓ j)) ht
    linarith
  set B := L ^ 2 * (Real.exp L + 1 + L) with hB
  have hexpL := Real.exp_pos L
  refine ⟨(∑ t ∈ S, |ω t|) * B, fun p hp hp1 => ?_⟩
  have key : ∀ t ∈ S, |Real.exp (p * ℓ t) - 1 - p * ℓ t| ≤ B * p ^ 2 := by
    intro t ht
    have hx : |p * ℓ t| ≤ p * L := by
      rw [abs_mul, abs_of_pos hp]
      exact mul_le_mul_of_nonneg_left (hL t ht) hp.le
    by_cases h : p * L ≤ 1
    · calc |Real.exp (p * ℓ t) - 1 - p * ℓ t| ≤ (p * ℓ t) ^ 2 :=
            Real.abs_exp_sub_one_sub_id_le (hx.trans h)
        _ = |p * ℓ t| ^ 2 := (sq_abs _).symm
        _ ≤ (p * L) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
        _ ≤ B * p ^ 2 := by
            rw [hB]
            have h1 : 0 ≤ (p * L) ^ 2 := sq_nonneg _
            nlinarith
    · push Not at h
      have h1 : |p * ℓ t| ≤ L := hx.trans (by nlinarith)
      have h2 : Real.exp (p * ℓ t) ≤ Real.exp L :=
        Real.exp_le_exp.mpr ((le_abs_self _).trans h1)
      have h1' := abs_le.mp h1
      have h3 : |Real.exp (p * ℓ t) - 1 - p * ℓ t| ≤ Real.exp L + 1 + L := by
        rw [abs_le]
        constructor <;> linarith [Real.exp_pos (p * ℓ t)]
      have h4 : 1 ≤ (p * L) ^ 2 := by nlinarith
      calc |Real.exp (p * ℓ t) - 1 - p * ℓ t| ≤ Real.exp L + 1 + L := h3
        _ ≤ (Real.exp L + 1 + L) * (p * L) ^ 2 := le_mul_of_one_le_right (by linarith) h4
        _ = B * p ^ 2 := by rw [hB]; ring
  calc |∑ t ∈ S, ω t * Real.exp (p * ℓ t) - ∑ t ∈ S, ω t - p * ∑ t ∈ S, ω t * ℓ t|
      = |∑ t ∈ S, ω t * (Real.exp (p * ℓ t) - 1 - p * ℓ t)| := by
        congr 1
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        ring
    _ ≤ ∑ t ∈ S, |ω t * (Real.exp (p * ℓ t) - 1 - p * ℓ t)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ S, |ω t| * (B * p ^ 2) := by
        refine Finset.sum_le_sum fun t ht => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (key t ht) (abs_nonneg _)
    _ = (∑ t ∈ S, |ω t|) * B * p ^ 2 := by rw [← Finset.sum_mul]; ring

/-- `∑_{t=1}^{T-1} a_t + g(T) = g(1)`. -/
theorem sum_drop_add {g : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Ico 1 T, drop g t + g T = g 1 := by
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ T hT ih =>
    rw [Finset.sum_Ico_succ_top hT, ← ih]
    unfold drop
    ring

/-- Eq. `visual-logreach`: for a vertex of positive in-degree and a common cut-off `T` at least
as large as every finite incoming distance, `C_p(v) = g(1) + p B_v + O(p²)` as `p → 0⁺`. -/
theorem score_logReach_expansion (G : Digraph V) [DecidableRel G.Adj] (g : ℕ → ℝ)
    (hg : IsDiscount g) (v : V) (hin : ∃ u, u ≠ v ∧ G.Adj u v) (T : ℕ) (hT : 1 ≤ T)
    (hTD : ∀ u, inDist G u v ≠ ⊤ → inDist G u v ≤ T) :
    ∃ K, ∀ p, 0 < p → p ≤ 1 →
      |score G (powQ p) g v - g 1 - p * logReachCoeff G g v T| ≤ K * p ^ 2 := by
  obtain ⟨u, huv, hadj⟩ := hin
  have hreach : ∀ t, 1 ≤ t → 1 ≤ reach G v t := by
    intro t ht
    have hu1 : u ∈ inBall G v (0 + 1) :=
      (mem_inBall_succ G).mpr (Or.inr ⟨v, (mem_inBall_zero G).mpr rfl, hadj⟩)
    have hut : u ∈ inBall G v t := inBall_mono G v ht hu1
    unfold reach
    exact Finset.card_pos.mpr ⟨u, Finset.mem_erase.mpr ⟨huv, hut⟩⟩
  have hpos : ∀ t, 1 ≤ t →
      (0 : ℝ) < (reach G v t : ℝ) / ((Fintype.card V - 1 : ℕ) : ℝ) := by
    intro t ht
    have h1 := hreach t ht
    have h2 := reach_le G v t
    apply div_pos
    · exact_mod_cast (by omega : 0 < reach G v t)
    · exact_mod_cast (by omega : 0 < Fintype.card V - 1)
  set ℓ : ℕ → ℝ := fun t => Real.log ((reach G v t : ℝ) / ((Fintype.card V - 1 : ℕ) : ℝ))
    with hℓ
  have hgrid : ∀ p, 0 < p → ∀ t, 1 ≤ t →
      grid (powQ p) (Fintype.card V - 1) (reach G v t) = Real.exp (p * ℓ t) := by
    intro p hp t ht
    simp only [grid, powQ, hℓ]
    rw [Real.rpow_def_of_pos (hpos t ht), mul_comm]
  obtain ⟨K1, hK1⟩ := exp_expansion_aux (Finset.Ico 1 T) (drop g) ℓ
  obtain ⟨K2, hK2⟩ := exp_expansion_aux {T} g ℓ
  refine ⟨K1 + K2, fun p hp hp1 => ?_⟩
  have hQ0 : powQ p 0 = 0 := by simp [powQ, Real.zero_rpow hp.ne']
  rw [score_eq_reach_sum G (powQ p) hQ0 g hg v T hT hTD]
  have hsum : ∑ t ∈ Finset.Ico 1 T, drop g t * grid (powQ p) (Fintype.card V - 1) (reach G v t) =
      ∑ t ∈ Finset.Ico 1 T, drop g t * Real.exp (p * ℓ t) :=
    Finset.sum_congr rfl fun t ht => by rw [hgrid p hp t (Finset.mem_Ico.mp ht).1]
  rw [hsum, hgrid p hp T hT]
  have e1 := hK1 p hp hp1
  have e2 := hK2 p hp hp1
  simp only [Finset.sum_singleton] at e2
  have hB : logReachCoeff G g v T = ∑ t ∈ Finset.Ico 1 T, drop g t * ℓ t + g T * ℓ T := rfl
  rw [← sum_drop_add (g := g) hT, hB]
  calc |∑ t ∈ Finset.Ico 1 T, drop g t * Real.exp (p * ℓ t) + g T * Real.exp (p * ℓ T) -
        (∑ t ∈ Finset.Ico 1 T, drop g t + g T) -
        p * (∑ t ∈ Finset.Ico 1 T, drop g t * ℓ t + g T * ℓ T)|
      = |(∑ t ∈ Finset.Ico 1 T, drop g t * Real.exp (p * ℓ t) - ∑ t ∈ Finset.Ico 1 T, drop g t -
          p * ∑ t ∈ Finset.Ico 1 T, drop g t * ℓ t) +
          (g T * Real.exp (p * ℓ T) - g T - p * (g T * ℓ T))| := by
        congr 1
        ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ K1 * p ^ 2 + K2 * p ^ 2 := add_le_add e1 e2
    _ = (K1 + K2) * p ^ 2 := by ring

end FuzzyCloseness
