import FuzzyCloseness.Defs

/-!
# Basic facts about incoming balls, reach counts and incoming distances
-/

open Finset

namespace FuzzyCloseness

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]

theorem mem_inBall_zero {u v : V} : u ∈ inBall G v 0 ↔ u = v := by
  simp [inBall]

theorem mem_inBall_succ {u v : V} {t : ℕ} :
    u ∈ inBall G v (t + 1) ↔ u ∈ inBall G v t ∨ ∃ w ∈ inBall G v t, G.Adj u w := by
  simp [inBall]

theorem self_mem_inBall (v : V) (t : ℕ) : v ∈ inBall G v t := by
  induction t with
  | zero => exact (mem_inBall_zero G).2 rfl
  | succ t ih => exact (mem_inBall_succ G).2 (Or.inl ih)

theorem inBall_subset_succ (v : V) (t : ℕ) : inBall G v t ⊆ inBall G v (t + 1) :=
  fun _ hu => (mem_inBall_succ G).2 (Or.inl hu)

theorem inBall_mono (v : V) : Monotone (inBall G v) :=
  monotone_nat_of_le_succ (inBall_subset_succ G v)

/-- One step into the ball. -/
theorem mem_inBall_succ_of_adj {u w v : V} {t : ℕ} (hw : w ∈ inBall G v t) (h : G.Adj u w) :
    u ∈ inBall G v (t + 1) :=
  (mem_inBall_succ G).2 (Or.inr ⟨w, hw, h⟩)

/-- Concatenation of walks: `u →(≤s) w →(≤t) v`. -/
theorem mem_inBall_trans {u w v : V} {s t : ℕ} (huw : u ∈ inBall G w s)
    (hwv : w ∈ inBall G v t) : u ∈ inBall G v (s + t) := by
  induction s generalizing u with
  | zero =>
    rw [mem_inBall_zero] at huw
    subst huw
    simpa using hwv
  | succ s ih =>
    rcases (mem_inBall_succ G).1 huw with h | ⟨w', hw', hadj⟩
    · exact inBall_mono G v (by omega) (ih h)
    · have := mem_inBall_succ_of_adj G (ih hw') hadj
      rwa [show s + 1 + t = s + t + 1 by omega]

/-- Balls are monotone under passing to a supergraph. -/
theorem inBall_subset_of_le {G H : Digraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hGH : ∀ a b, G.Adj a b → H.Adj a b) (v : V) (t : ℕ) : inBall G v t ⊆ inBall H v t := by
  induction t with
  | zero => intro u hu; rw [mem_inBall_zero] at hu ⊢; exact hu
  | succ t ih =>
    intro u hu
    rcases (mem_inBall_succ G).1 hu with h | ⟨w, hw, hadj⟩
    · exact inBall_subset_succ H v t (ih h)
    · exact mem_inBall_succ_of_adj H (ih hw) (hGH _ _ hadj)

theorem inBall_removeVertex_subset (x v : V) (t : ℕ) :
    inBall (removeVertex G x) v t ⊆ inBall G v t :=
  inBall_subset_of_le (G := removeVertex G x) (H := G) (fun _ _ h => h.1) v t

/-- If a ball does not grow in one step, it never grows again. -/
theorem inBall_eq_of_succ_eq (v : V) {j : ℕ} (hj : inBall G v (j + 1) = inBall G v j) :
    ∀ t, j ≤ t → inBall G v t = inBall G v j := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t hjt ih =>
    ext u
    rw [mem_inBall_succ]
    constructor
    · rintro (h | ⟨w, hw, hadj⟩)
      · rwa [← ih]
      · rw [ih] at hw
        rw [← hj]
        exact mem_inBall_succ_of_adj G hw hadj
    · rintro h
      left; rwa [ih]

/-- If the ball keeps growing for `k` steps, it has at least `k + 1` elements. -/
theorem card_inBall_ge_of_strict (v : V) (k : ℕ)
    (h : ∀ j < k, inBall G v j ≠ inBall G v (j + 1)) : k + 1 ≤ (inBall G v k).card := by
  induction k with
  | zero => simp [inBall]
  | succ k ih =>
    have h1 := ih (fun j hj => h j (by omega))
    have hss : inBall G v k ⊂ inBall G v (k + 1) :=
      Finset.ssubset_iff_subset_ne.2 ⟨inBall_subset_succ G v k, h k (by omega)⟩
    have := Finset.card_lt_card hss
    omega

/-- Every reach curve is constant from radius `N = |V| - 1` onward. -/
theorem inBall_stable (v : V) {t : ℕ} (ht : Fintype.card V - 1 ≤ t) :
    inBall G v t = inBall G v (Fintype.card V - 1) := by
  set N := Fintype.card V - 1
  by_cases hex : ∃ j ≤ N, inBall G v (j + 1) = inBall G v j
  · obtain ⟨j, hjN, hj⟩ := hex
    rw [inBall_eq_of_succ_eq G v hj t (by omega), inBall_eq_of_succ_eq G v hj N hjN]
  · push Not at hex
    have := card_inBall_ge_of_strict G v (N + 1) (fun j hj => (hex j (by omega)).symm)
    have h2 := Finset.card_le_univ (inBall G v (N + 1))
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
    omega

theorem reach_mono (v : V) : Monotone (reach G v) :=
  fun _ _ hst => Finset.card_le_card (Finset.erase_subset_erase v (inBall_mono G v hst))

theorem reach_le (v : V) (t : ℕ) : reach G v t ≤ Fintype.card V - 1 := by
  have := Finset.card_le_card (Finset.erase_subset_erase v (Finset.subset_univ (inBall G v t)))
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at this
  exact this

theorem reach_stable (v : V) {t : ℕ} (ht : Fintype.card V - 1 ≤ t) :
    reach G v t = reach G v (Fintype.card V - 1) := by
  unfold reach
  rw [inBall_stable G v ht]

/-- Walk characterization: `u ∈ inBall G v t` iff there is a directed walk of some length
`k ≤ t` from `u` to `v`. -/
theorem mem_inBall_iff_walk {u v : V} {t : ℕ} :
    u ∈ inBall G v t ↔ ∃ k ≤ t, ∃ f : Fin (k + 1) → V, f 0 = u ∧ f (Fin.last k) = v ∧
      ∀ i : Fin k, G.Adj (f i.castSucc) (f i.succ) := by
  constructor
  · intro hu
    induction t generalizing u with
    | zero =>
      rw [mem_inBall_zero] at hu
      exact ⟨0, le_rfl, fun _ => v, hu.symm, rfl, fun i => i.elim0⟩
    | succ t ih =>
      rcases (mem_inBall_succ G).1 hu with h | ⟨w, hw, hadj⟩
      · obtain ⟨k, hk, f, h0, hl, hf⟩ := ih h
        exact ⟨k, by omega, f, h0, hl, hf⟩
      · obtain ⟨k, hk, f, h0, hl, hf⟩ := ih hw
        refine ⟨k + 1, by omega, Fin.cons u f, rfl, ?_, ?_⟩
        · rw [← Fin.succ_last, Fin.cons_succ, hl]
        · intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa [h0] using hadj
          · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
            exact hf j
  · rintro ⟨k, hk, f, h0, hl, hf⟩
    refine inBall_mono G v hk ?_
    induction k generalizing u with
    | zero =>
      rw [mem_inBall_zero, ← h0, ← hl]
      rfl
    | succ k ih =>
      have h1 : f 1 ∈ inBall G v k := by
        refine ih (u := f 1) (by omega) (fun i => f i.succ) rfl ?_ ?_
        · simpa using hl
        · intro i
          show G.Adj (f i.castSucc.succ) (f i.succ.succ)
          rw [Fin.succ_castSucc]
          exact hf i.succ
      refine mem_inBall_succ_of_adj G h1 ?_
      rw [← h0]
      simpa using hf 0

theorem inDist_le_iff {u v : V} {t : ℕ} : inDist G u v ≤ t ↔ u ∈ inBall G v t := by
  classical
  unfold inDist
  split_ifs with h
  · rw [Nat.cast_le, Nat.find_le_iff]
    constructor
    · rintro ⟨m, hm, hu⟩
      exact inBall_mono G v hm hu
    · intro hu
      exact ⟨t, le_rfl, hu⟩
  · push Not at h
    simp [h t]

theorem inDist_ne_top_iff {u v : V} : inDist G u v ≠ ⊤ ↔ ∃ t, u ∈ inBall G v t := by
  classical
  unfold inDist
  split_ifs with h <;> simp [h]

/-- All finite distances are at most `N = |V| - 1`. -/
theorem inDist_le_card {u v : V} (h : inDist G u v ≠ ⊤) :
    inDist G u v ≤ ((Fintype.card V - 1 : ℕ) : ℕ∞) := by
  obtain ⟨t, ht⟩ := (inDist_ne_top_iff G).1 h
  rw [inDist_le_iff, ← inBall_stable G v (le_max_right t _)]
  exact inBall_mono G v (le_max_left _ _) ht

theorem inDist_self (v : V) : inDist G v v = 0 := by
  have : inDist G v v ≤ ((0 : ℕ) : ℕ∞) := (inDist_le_iff G).2 ((mem_inBall_zero G).2 rfl)
  simpa using this

theorem one_le_inDist {u v : V} (huv : u ≠ v) : 1 ≤ inDist G u v := by
  rw [Order.one_le_iff_ne_zero]
  intro h
  have : inDist G u v ≤ ((0 : ℕ) : ℕ∞) := by simp [h]
  rw [inDist_le_iff, mem_inBall_zero] at this
  exact huv this

/-- `inDist` is determined by the balls. -/
theorem inDist_eq_of_inBall_eq {G H : Digraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {u v : V} (h : ∀ t, inBall G v t = inBall H v t) : inDist G u v = inDist H u v := by
  classical
  unfold inDist
  simp only [h]

/-- The shortest distance is realized. -/
theorem mem_inBall_of_inDist_eq {u v : V} {k : ℕ} (h : inDist G u v = k) :
    u ∈ inBall G v k :=
  (inDist_le_iff G).1 h.le

/-- A source at distance `k` forces the ball of radius `k` to have at least `k + 1` elements. -/
theorem card_inBall_ge_of_inDist {u v : V} {k : ℕ} (h : inDist G u v = k) :
    k + 1 ≤ (inBall G v k).card := by
  refine card_inBall_ge_of_strict G v k (fun j hj heq => ?_)
  have hu := mem_inBall_of_inDist_eq G h
  rw [inBall_eq_of_succ_eq G v heq.symm k (by omega)] at hu
  have : inDist G u v ≤ (j : ℕ∞) := (inDist_le_iff G).2 hu
  rw [h, Nat.cast_le] at this
  omega

theorem reach_eq_card_filter (v : V) (t : ℕ) :
    reach G v t = (Finset.univ.filter fun u => u ≠ v ∧ inDist G u v ≤ t).card := by
  unfold reach
  congr 1
  ext u
  simp [inDist_le_iff]

theorem card_sources (v : V) : Fintype.card {u : V // u ≠ v} = Fintype.card V - 1 := by
  rw [Fintype.card_subtype_compl]; simp

theorem inBall_addArc_mono (x y v : V) (t : ℕ) : inBall G v t ⊆ inBall (addArc G x y) v t :=
  inBall_subset_of_le (G := G) (H := addArc G x y) (fun _ _ h => Or.inl h) v t

theorem reach_addArc_mono (x y v : V) (t : ℕ) : reach G v t ≤ reach (addArc G x y) v t :=
  Finset.card_le_card (Finset.erase_subset_erase v (inBall_addArc_mono G x y v t))

end FuzzyCloseness
