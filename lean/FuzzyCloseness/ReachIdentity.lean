import FuzzyCloseness.Graph

/-!
# Proposition 1 (Reach identity)

the paper, Proposition `prop:visual-representation`.
-/

open Finset Filter Topology

namespace FuzzyCloseness

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]

/-! ## OWA helper lemmas -/

/-- The OWA can be computed with any permutation that sorts the vector in ascending order. -/
theorem owa_eq_of_monotone_perm {n : ℕ} (q : ℕ → ℝ) (ξ : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (h : Monotone (ξ ∘ σ)) :
    owa q ξ = ∑ j : Fin n, (q (j.val + 1) - q j.val) * ξ (σ (Fin.rev j)) := by
  have hs := (Tuple.comp_sort_eq_comp_iff_monotone (f := ξ) (σ := σ)).mpr h
  unfold owa
  refine sum_congr rfl fun j _ => ?_
  rw [show ξ (Tuple.sort ξ (Fin.rev j)) = (ξ ∘ Tuple.sort ξ) (Fin.rev j) from rfl, ← hs]
  rfl

/-- For a monotone sequence, the positions with value `≤ t` form an initial segment, so the OWA
increments over them telescope to `q` of their number. -/
theorem sum_incr_ite_of_monotone {n : ℕ} (q : ℕ → ℝ) (hq : q 0 = 0) (δ : Fin n → ℕ∞)
    (hδ : Monotone δ) (t : ℕ∞) :
    ∑ j : Fin n, (q (j.val + 1) - q j.val) * (if δ j ≤ t then 1 else 0) =
      q (univ.filter fun j => δ j ≤ t).card := by
  set c := (univ.filter fun j => δ j ≤ t).card with hc
  have key : ∀ j : Fin n, δ j ≤ t ↔ j.val < c := by
    intro j
    constructor
    · intro hj
      have hsub : Iic j ⊆ univ.filter fun j => δ j ≤ t := by
        intro i hi
        simp only [mem_Iic] at hi
        simp only [mem_filter, mem_univ, true_and]
        exact (hδ hi).trans hj
      have := card_le_card hsub
      rw [Fin.card_Iic] at this
      omega
    · intro hj
      by_contra hn
      have hsub : (univ.filter fun j => δ j ≤ t) ⊆ Iio j := by
        intro i hi
        simp only [mem_filter, mem_univ, true_and] at hi
        simp only [mem_Iio]
        by_contra hij
        exact hn ((hδ (not_lt.mp hij)).trans hi)
      have := card_le_card hsub
      rw [Fin.card_Iio] at this
      omega
  have hcn : c ≤ n := by
    simpa using card_filter_le (univ : Finset (Fin n)) (fun j => δ j ≤ t)
  calc ∑ j : Fin n, (q (j.val + 1) - q j.val) * (if δ j ≤ t then 1 else 0)
      = ∑ j : Fin n, (if j.val < c then q (j.val + 1) - q j.val else 0) := by
        refine sum_congr rfl fun j _ => ?_
        simp only [key j, mul_ite, mul_one, mul_zero]
    _ = ∑ j ∈ range n, (if j < c then q (j + 1) - q j else 0) :=
        Fin.sum_univ_eq_sum_range (fun j => if j < c then q (j + 1) - q j else 0) n
    _ = ∑ j ∈ range c, (q (j + 1) - q j) := by
        rw [← sum_filter]
        congr 1
        ext j
        simp only [mem_filter, mem_range]
        omega
    _ = q c := by rw [sum_range_sub, hq, sub_zero]

/-- Telescoping of the drops. -/
theorem sum_Ico_drop (g : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    ∑ t ∈ Ico a b, drop g t = g a - g b := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ n hn ih => rw [sum_Ico_succ_top hn, ih, drop]; ring

/-- A discount is nonincreasing on the positive integers. -/
theorem IsDiscount.anti {g : ℕ → ℝ} (hg : IsDiscount g) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    g b ≤ g a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (hg.antitone n (ha.trans hn)).trans ih

/-- The membership `g(d)` (with `g(∞) = 0`) is nonincreasing in `d ≥ 1`. -/
theorem membership_anti {g : ℕ → ℝ} (hg : IsDiscount g) {a b : ℕ∞} (ha : 1 ≤ a)
    (hab : a ≤ b) : membership g b ≤ membership g a := by
  by_cases hb : b = ⊤
  · subst hb
    by_cases ha' : a = ⊤
    · simp [ha']
    · lift a to ℕ using ha'
      simp only [membership, ite_true, ENat.natCast_ne_top, ite_false, ENat.toNat_natCast]
      exact hg.nonneg a (by exact_mod_cast ha)
  · have ha' : a ≠ ⊤ := ne_top_of_le_ne_top hb hab
    lift a to ℕ using ha'
    lift b to ℕ using hb
    simp only [membership, ENat.natCast_ne_top, ite_false, ENat.toNat_natCast]
    exact hg.anti (by exact_mod_cast ha) (by exact_mod_cast hab)

/-- Layer decomposition of a membership value with cut-off `T`. -/
theorem membership_eq_sum (g : ℕ → ℝ) (T : ℕ) (d : ℕ∞) (hd : 1 ≤ d) (hdT : d ≠ ⊤ → d ≤ T) :
    membership g d = ∑ t ∈ Ico 1 T, drop g t * (if d ≤ (t : ℕ∞) then 1 else 0) +
      g T * (if d ≤ (T : ℕ∞) then 1 else 0) := by
  by_cases htop : d = ⊤
  · subst htop
    simp [membership]
  · have h2' := hdT htop
    lift d to ℕ using htop
    have h1 : 1 ≤ d := by exact_mod_cast hd
    have h2 : d ≤ T := by exact_mod_cast h2'
    simp only [membership, ENat.natCast_ne_top, ite_false, ENat.toNat_natCast, Nat.cast_le, mul_ite,
      mul_one, mul_zero, h2, ite_true]
    rw [← sum_filter]
    have hfil : (Ico 1 T).filter (fun t => d ≤ t) = Ico d T := by
      ext t
      simp only [mem_filter, mem_Ico]
      omega
    rw [hfil, sum_Ico_drop g h2]
    ring

/-- Counting sources at distance `≤ t` through any enumeration. -/
theorem card_filter_equiv_sources (v : V) {n : ℕ} (b : Fin n ≃ {u : V // u ≠ v}) (t : ℕ) :
    (univ.filter fun j : Fin n => inDist G (b j : V) v ≤ t).card = reach G v t := by
  rw [reach_eq_card_filter]
  refine card_bij (fun j _ => (b j : V)) ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact ⟨(b j).2, hj⟩
  · intro i _ j _ h
    exact b.injective (Subtype.ext h)
  · intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu
    refine ⟨b.symm ⟨u, hu.1⟩, ?_, by simp⟩
    simpa using hu.2

/-- Reach identity with an arbitrary cut-off `T ≥ 1` at least as large as every finite
incoming distance:
`C(v) = ∑_{t=1}^{T-1} a_t Q(r_v(t)) + g(T) Q(r_v(T))`. -/
theorem score_eq_reach_sum (Q : ℝ → ℝ) (hQ0 : Q 0 = 0) (g : ℕ → ℝ) (hg : IsDiscount g)
    (v : V) (T : ℕ) (_hT : 1 ≤ T) (hTD : ∀ u, inDist G u v ≠ ⊤ → inDist G u v ≤ T) :
    score G Q g v =
      ∑ t ∈ Finset.Ico 1 T, drop g t * grid Q (Fintype.card V - 1) (reach G v t) +
        g T * grid Q (Fintype.card V - 1) (reach G v T) := by
  set q := grid Q (Fintype.card V - 1) with hqdef
  have hq0 : q 0 = 0 := by simp [hqdef, grid, hQ0]
  let e := Fintype.equivFin {u : V // u ≠ v}
  let dist' : Fin (Fintype.card {u : V // u ≠ v}) → ℕ∞ := fun i => inDist G (e.symm i : V) v
  let σ := Tuple.sortDesc dist'
  have hdist1 : ∀ i, 1 ≤ dist' i := fun i => one_le_inDist G (e.symm i).2
  have hmono : Monotone ((membership g ∘ dist') ∘ σ) := fun i j hij =>
    membership_anti hg (hdist1 _) (Tuple.antitone_sortDesc dist' hij)
  have hscore : score G Q g v = owa q (membership g ∘ dist') := by
    unfold score owaOn
    rfl
  rw [hscore, owa_eq_of_monotone_perm q _ σ hmono]
  let b : Fin (Fintype.card {u : V // u ≠ v}) ≃ {u : V // u ≠ v} := (Fin.revPerm.trans σ).trans e.symm
  have hδ : Monotone fun j => dist' (σ (Fin.rev j)) := fun i j hij =>
    Tuple.antitone_sortDesc dist' (Fin.rev_le_rev.mpr hij)
  have hI : ∀ t : ℕ, ∑ j : Fin (Fintype.card {u : V // u ≠ v}), (q (j.val + 1) - q j.val) *
      (if dist' (σ (Fin.rev j)) ≤ (t : ℕ∞) then 1 else 0) = q (reach G v t) := by
    intro t
    rw [sum_incr_ite_of_monotone q hq0 _ hδ, ← card_filter_equiv_sources G v b t]
    rfl
  have hrep : ∀ j : Fin (Fintype.card {u : V // u ≠ v}), (membership g ∘ dist') (σ (Fin.rev j)) =
      ∑ t ∈ Ico 1 T, drop g t * (if dist' (σ (Fin.rev j)) ≤ (t : ℕ∞) then 1 else 0) +
        g T * (if dist' (σ (Fin.rev j)) ≤ (T : ℕ∞) then 1 else 0) := fun j =>
    membership_eq_sum g T _ (hdist1 _) (hTD _)
  simp only [hrep, mul_add, sum_add_distrib, mul_sum]
  rw [sum_comm]
  simp only [← hI, mul_sum]
  congr 1
  · refine sum_congr rfl fun t _ => sum_congr rfl fun j _ => ?_
    ring
  · refine sum_congr rfl fun j _ => ?_
    ring


/-- Proposition 1, first display: `D` is the largest finite incoming distance. -/
theorem reach_identity_finite (Q : ℝ → ℝ) (hQ0 : Q 0 = 0) (g : ℕ → ℝ) (hg : IsDiscount g)
    (v : V) (D : ℕ) (hD : ∃ u, u ≠ v ∧ inDist G u v = D)
    (hmax : ∀ u, u ≠ v → inDist G u v ≠ ⊤ → inDist G u v ≤ D) :
    score G Q g v =
      ∑ t ∈ Finset.Ico 1 D, drop g t * grid Q (Fintype.card V - 1) (reach G v t) +
        g D * grid Q (Fintype.card V - 1) (reach G v D) := by
  have hD1 : 1 ≤ D := by
    obtain ⟨u, hu, hud⟩ := hD
    have := one_le_inDist G (v := v) hu
    rw [hud] at this
    exact_mod_cast this
  refine score_eq_reach_sum G Q hQ0 g hg v D hD1 fun u hu => ?_
  by_cases huv : u = v
  · subst huv
    rw [inDist_self]
    exact zero_le
  · exact hmax u huv hu

/-- Proposition 1: if no source reaches `v`, then `C(v) = 0`. -/
theorem reach_identity_unreachable (Q : ℝ → ℝ) (g : ℕ → ℝ) (v : V)
    (hno : ∀ u, u ≠ v → inDist G u v = ⊤) : score G Q g v = 0 := by
  have h0 : (fun u : {u : V // u ≠ v} => membership g (inDist G u v)) = fun _ => 0 := by
    funext u
    simp [membership, hno u u.2]
  unfold score owaOn owa
  rw [h0]
  simp

/-- Proposition 1, second display: when `g → 0`, `C(v) = ∑_{t ≥ 1} a_t Q(r_v(t))`
(reindexed from `t = 0` as `t + 1`). -/
theorem reach_identity_infinite (Q : ℝ → ℝ) (hQ0 : Q 0 = 0) (g : ℕ → ℝ) (hg : IsDiscount g)
    (hg0 : TendsToZero g) (v : V) :
    HasSum (fun t : ℕ => drop g (t + 1) * grid Q (Fintype.card V - 1) (reach G v (t + 1)))
      (score G Q g v) := by
  set N := Fintype.card V - 1
  set q := grid Q N
  set T := max N 1 with hTdef
  have hT1 : 1 ≤ T := le_max_right _ _
  have hNT : N ≤ T := le_max_left _ _
  have hTD : ∀ u, inDist G u v ≠ ⊤ → inDist G u v ≤ T := fun u hu =>
    (inDist_le_card G hu).trans (by exact_mod_cast hNT)
  have hfin := score_eq_reach_sum G Q hQ0 g hg v T hT1 hTD
  set C := q (reach G v T)
  have hstab : ∀ t, T ≤ t → reach G v t = reach G v T := fun t ht => by
    rw [reach_stable G v (hNT.trans ht), reach_stable G v hNT]
  have htel : HasSum (fun t : ℕ => drop g (t + 1)) (g 1) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => by
      simpa [drop] using hg.antitone (i + 1) (by omega))]
    have hsum : ∀ n, ∑ i ∈ range n, drop g (i + 1) = g 1 - g (n + 1) := fun n => by
      simpa [drop] using sum_range_sub' (fun i => g (i + 1)) n
    simp only [hsum]
    have := (hg0.comp (tendsto_add_atTop_nat 1)).const_sub (g 1)
    simpa using this
  have hfs : HasSum (fun t : ℕ => drop g (t + 1) * (q (reach G v (t + 1)) - C))
      (∑ t ∈ range (T - 1), drop g (t + 1) * (q (reach G v (t + 1)) - C)) := by
    apply hasSum_sum_of_ne_finset_zero
    intro t ht
    simp only [mem_range, not_lt] at ht
    rw [hstab (t + 1) (by omega), sub_self, mul_zero]
  have hsum := (htel.mul_right C).add hfs
  convert hsum using 1
  · funext t
    ring
  · rw [hfin]
    have h1 : ∑ t ∈ Ico 1 T, drop g t * q (reach G v t) =
        ∑ t ∈ range (T - 1), drop g (t + 1) * q (reach G v (t + 1)) := by
      rw [sum_Ico_eq_sum_range]
      refine sum_congr rfl fun t _ => ?_
      rw [add_comm 1 t]
    have h2 : ∑ t ∈ range (T - 1), drop g (t + 1) = g 1 - g T := by
      rw [← sum_Ico_drop g hT1, sum_Ico_eq_sum_range]
      refine sum_congr rfl fun t _ => ?_
      rw [add_comm 1 t]
    change ∑ t ∈ Ico 1 T, drop g t * q (reach G v t) + g T * C = _
    rw [h1, mul_comm (g 1) C, add_comm (C * g 1)]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, h2]
    ring

/-- Equal incoming distances give equal scores (in particular, no distance change means no
score change). -/
theorem score_congr_of_inDist {G' : Digraph V} [DecidableRel G'.Adj] (Q : ℝ → ℝ) (g : ℕ → ℝ)
    (v : V) (h : ∀ u, inDist G u v = inDist G' u v) : score G Q g v = score G' Q g v := by
  simp only [score, h]

end FuzzyCloseness
