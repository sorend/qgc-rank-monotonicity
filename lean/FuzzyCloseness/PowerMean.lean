import FuzzyCloseness.Defs

/-!
# §1.2: affine reduction of shell sums to cumulative reach

the paper, the display after eq. `visual-powermean`:
`∑_{t=1}^N η_v(t) f_t = ∑_{t=1}^{N-1} R_v(t)(f_t - f_{t+1}) + R_v(N) f_N`, where
`η_v(t) = R_v(t) - R_v(t-1)` and `R_v(0) = 0`.
-/

open Finset

namespace FuzzyCloseness

theorem shell_sum_eq (R f : ℕ → ℝ) (hR0 : R 0 = 0) (N : ℕ) :
    ∑ t ∈ Finset.Icc 1 N, (R t - R (t - 1)) * f t =
      ∑ t ∈ Finset.Ico 1 N, R t * (f t - f (t + 1)) + R N * f N := by
  induction N with
  | zero => simp [hR0]
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [hR0]
    · rw [Finset.sum_Ico_succ_top hN]
      simp only [Nat.add_sub_cancel]
      ring

end FuzzyCloseness
