import FuzzyCloseness.Graph

/-!
# Lemma 2 (Incoming path comparison)

the paper, Lemma `lem:visual-path`. Primes denote the graph
`addArc G x y`; `κ = d_{G-x}(y,z)`.
-/

open Finset

namespace FuzzyCloseness

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]

/-- The balls around `x` do not change when an arc leaving `x` is added. -/
theorem inBall_addArc_source (x y : V) (t : ℕ) : inBall (addArc G x y) x t = inBall G x t := by
  induction t with
  | zero => ext u; simp [mem_inBall_zero]
  | succ t ih =>
    ext u
    rw [mem_inBall_succ, mem_inBall_succ, ih]
    constructor
    · rintro (h | ⟨w, hw, hadj | ⟨hux, -⟩⟩)
      · exact Or.inl h
      · exact Or.inr ⟨w, hw, hadj⟩
      · rw [hux]; exact Or.inl (self_mem_inBall G x t)
    · rintro (h | ⟨w, hw, hadj⟩)
      · exact Or.inl h
      · exact Or.inr ⟨w, hw, Or.inl hadj⟩

/-- The isolated vertex `x` of `G - x` reaches no other vertex. -/
theorem not_mem_inBall_removeVertex {x z : V} (hzx : z ≠ x) (t : ℕ) :
    x ∉ inBall (removeVertex G x) z t := by
  induction t with
  | zero => rw [mem_inBall_zero]; exact Ne.symm hzx
  | succ t ih =>
    rw [mem_inBall_succ]
    rintro (h | ⟨w, -, hadj⟩)
    · exact ih h
    · exact hadj.2.1 rfl

/-- An old walk to `z` either avoids `x` or `x` reaches `z` within the same radius. -/
theorem inBall_avoid (x z : V) (t : ℕ) (w : V) (hw : w ∈ inBall G z t) :
    w ∈ inBall (removeVertex G x) z t ∨ x ∈ inBall G z t := by
  induction t generalizing w with
  | zero => left; rw [mem_inBall_zero] at hw ⊢; exact hw
  | succ t ih =>
    rcases (mem_inBall_succ G).1 hw with h | ⟨w', hw', hadj⟩
    · rcases ih w h with h1 | h1
      · exact Or.inl (inBall_subset_succ _ z t h1)
      · exact Or.inr (inBall_subset_succ G z t h1)
    · rcases ih w' hw' with h1 | h1
      · by_cases hwx : w = x
        · rw [← hwx]; exact Or.inr (mem_inBall_succ_of_adj G hw' hadj)
        · by_cases hw'x : w' = x
          · rw [← hw'x]; exact Or.inr (inBall_subset_succ G z t hw')
          · exact Or.inl (mem_inBall_succ_of_adj _ h1 ⟨hadj, hwx, hw'x⟩)
      · exact Or.inr (inBall_subset_succ G z t h1)

/-- Structure of a new walk: a source of `z` in `G + (x → y)` is either an old source, or it
reaches `y` within `s` in the new graph and `y` reaches `z` within `k` in `G - x`, with
`s + k` at most the radius. -/
theorem inBall_addArc_cases (x y z : V) (t : ℕ) (u : V) (hu : u ∈ inBall (addArc G x y) z t) :
    u ∈ inBall G z t ∨ ∃ s k, s + k ≤ t ∧ u ∈ inBall (addArc G x y) y s ∧
      y ∈ inBall (removeVertex G x) z k := by
  induction t generalizing u with
  | zero => left; rw [mem_inBall_zero] at hu ⊢; exact hu
  | succ t ih =>
    rcases (mem_inBall_succ _).1 hu with h | ⟨w, hw, hadj⟩
    · rcases ih u h with h1 | ⟨s, k, hsk, h1, h2⟩
      · exact Or.inl (inBall_subset_succ G z t h1)
      · exact Or.inr ⟨s, k, by omega, h1, h2⟩
    · rcases ih w hw with h1 | ⟨s, k, hsk, h1, h2⟩
      · rcases hadj with hadj | ⟨hux, hwy⟩
        · exact Or.inl (mem_inBall_succ_of_adj G h1 hadj)
        · rw [hwy] at h1
          rw [hux]
          rcases inBall_avoid G x z t y h1 with h2 | h2
          · refine Or.inr ⟨1, t, by omega, ?_, h2⟩
            exact mem_inBall_succ_of_adj _ (self_mem_inBall _ y 0) (Or.inr ⟨rfl, rfl⟩)
          · exact Or.inl (inBall_subset_succ G z t h2)
      · exact Or.inr ⟨s + 1, k, by omega, mem_inBall_succ_of_adj _ h1 hadj, h2⟩

omit [Fintype V] in
/-- Reach counts of a supergraph ball split into old reach plus newly counted sources. -/
theorem card_erase_eq_add_sdiff {A B : Finset V} {v : V} (hv : v ∈ A) (hAB : A ⊆ B) :
    (B.erase v).card = (A.erase v).card + (B \ A).card := by
  have h1 := Finset.card_sdiff_add_card_eq_card hAB
  rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem (hAB hv)]
  have : 1 ≤ A.card := Finset.card_pos.2 ⟨v, hv⟩
  omega

/-- No distance to `x` improves. -/
theorem inDist_addArc_source (x y u : V) : inDist (addArc G x y) u x = inDist G u x :=
  inDist_eq_of_inBall_eq (fun t => inBall_addArc_source G x y t)

theorem reach_addArc_source (x y : V) (t : ℕ) : reach (addArc G x y) x t = reach G x t := by
  unfold reach
  rw [inBall_addArc_source]

/-- The missing arc makes `x` a new radius-one source of `y`: `Δ_y(1) ≥ 1`. -/
theorem reach_addArc_target_one {x y : V} (hxy : x ≠ y) (hmiss : ¬ G.Adj x y) :
    reach G y 1 + 1 ≤ reach (addArc G x y) y 1 := by
  have hx' : x ∈ inBall (addArc G x y) y 1 :=
    mem_inBall_succ_of_adj _ (self_mem_inBall _ y 0) (Or.inr ⟨rfl, rfl⟩)
  have hx : x ∉ inBall G y 1 := by
    rw [mem_inBall_succ, mem_inBall_zero]
    rintro (h | ⟨w, hw, hadj⟩)
    · exact hxy h
    · rw [mem_inBall_zero] at hw
      rw [hw] at hadj
      exact hmiss hadj
  have hss : (inBall G y 1).erase y ⊂ (inBall (addArc G x y) y 1).erase y := by
    rw [Finset.ssubset_iff_of_subset
      (Finset.erase_subset_erase y (inBall_addArc_mono G x y y 1))]
    exact ⟨x, Finset.mem_erase.2 ⟨hxy, hx'⟩, fun h => hx (Finset.mem_of_mem_erase h)⟩
  exact Finset.card_lt_card hss

/-- If `y` cannot reach `z` in `G - x`, no distance to `z` improves. -/
theorem inDist_addArc_of_unreachable {x y z : V}
    (hκ : inDist (removeVertex G x) y z = ⊤) (u : V) :
    inDist (addArc G x y) u z = inDist G u z := by
  refine inDist_eq_of_inBall_eq (fun t => ?_)
  refine Finset.Subset.antisymm (fun v hv => ?_) (inBall_addArc_mono G x y z t)
  rcases inBall_addArc_cases G x y z t v hv with h | ⟨s, k, -, -, h⟩
  · exact h
  · exact absurd ((inDist_ne_top_iff _).2 ⟨k, h⟩) (not_not.2 hκ)

theorem reach_addArc_of_unreachable {x y z : V}
    (hκ : inDist (removeVertex G x) y z = ⊤) (t : ℕ) :
    reach (addArc G x y) z t = reach G z t := by
  have h : ∀ t, inBall (addArc G x y) z t = inBall G z t := by
    intro t
    refine Finset.Subset.antisymm (fun v hv => ?_) (inBall_addArc_mono G x y z t)
    rcases inBall_addArc_cases G x y z t v hv with h | ⟨s, k, -, -, h⟩
    · exact h
    · exact absurd ((inDist_ne_top_iff _).2 ⟨k, h⟩) (not_not.2 hκ)
  unfold reach
  rw [h]

/-- Lemma 2, main part. For `z ∉ {x, y}` with `κ = d_{G-x}(y,z) < ∞`:
`1 ≤ κ ≤ N - 1`, `Δ_z(t) = 0` for `t ≤ κ`, and for every `s ≥ 1`,
`Δ_z(s+κ) ≤ Δ_y(s)`, `R_y(s) ≤ R_z(s+κ)` and `R_z(s+κ) ≥ κ`.
(The first inequality is stated additively to avoid natural-number subtraction.) -/
theorem path_comparison {x y z : V} (_hxy : x ≠ y) (_hmiss : ¬ G.Adj x y) (hzx : z ≠ x)
    (hzy : z ≠ y) (κ : ℕ) (hκ : inDist (removeVertex G x) y z = κ) :
    1 ≤ κ ∧ κ ≤ Fintype.card V - 2 ∧
      (∀ t ≤ κ, reach (addArc G x y) z t = reach G z t) ∧
      ∀ s, 1 ≤ s →
        reach (addArc G x y) z (s + κ) + reach G y s ≤
            reach (addArc G x y) y s + reach G z (s + κ) ∧
          reach G y s ≤ reach G z (s + κ) ∧
          κ ≤ reach G z (s + κ) := by
  have hyH : y ∈ inBall (removeVertex G x) z κ := mem_inBall_of_inDist_eq _ hκ
  have hyG : y ∈ inBall G z κ := inBall_removeVertex_subset G x z κ hyH
  have hκle : ∀ k, y ∈ inBall (removeVertex G x) z k → κ ≤ k := fun k hk => by
    have := (inDist_le_iff (removeVertex G x)).2 hk
    rw [hκ, Nat.cast_le] at this
    exact this
  have hnew : ∀ t u, u ∈ inBall (addArc G x y) z t → u ∉ inBall G z t →
      κ ≤ t ∧ u ∈ inBall (addArc G x y) y (t - κ) ∧ u ∉ inBall G y (t - κ) := by
    intro t u hu hnot
    rcases inBall_addArc_cases G x y z t u hu with h | ⟨s, k, hsk, h1, h2⟩
    · exact absurd h hnot
    · have := hκle k h2
      refine ⟨by omega, inBall_mono _ y (by omega) h1, fun h3 => hnot ?_⟩
      exact inBall_mono G z (by omega) (mem_inBall_trans G h3 hyG)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := one_le_inDist (removeVertex G x) (Ne.symm hzy)
    rw [hκ] at this
    exact_mod_cast this
  · have h1 := card_inBall_ge_of_inDist _ hκ
    have h2 : inBall (removeVertex G x) z κ ⊆ Finset.univ.erase x := fun u hu =>
      Finset.mem_erase.2 ⟨fun hux => not_mem_inBall_removeVertex G hzx κ (hux ▸ hu),
        Finset.mem_univ u⟩
    have h3 := Finset.card_le_card h2
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ] at h3
    omega
  · intro t ht
    unfold reach
    congr 2
    refine Finset.Subset.antisymm (fun u hu => ?_) (inBall_addArc_mono G x y z t)
    by_contra hnot
    obtain ⟨h1, h2, h3⟩ := hnew t u hu hnot
    rw [show t - κ = 0 by omega] at h2 h3
    rw [mem_inBall_zero] at h2
    exact h3 (h2 ▸ self_mem_inBall G y 0)
  · intro s _
    refine ⟨?_, ?_, ?_⟩
    · have hz := card_erase_eq_add_sdiff (self_mem_inBall G z (s + κ))
        (inBall_addArc_mono G x y z (s + κ))
      have hy := card_erase_eq_add_sdiff (self_mem_inBall G y s)
        (inBall_addArc_mono G x y y s)
      have hsub : inBall (addArc G x y) z (s + κ) \ inBall G z (s + κ) ⊆
          inBall (addArc G x y) y s \ inBall G y s := by
        intro u hu
        rw [Finset.mem_sdiff] at hu ⊢
        obtain ⟨-, h2, h3⟩ := hnew (s + κ) u hu.1 hu.2
        rw [Nat.add_sub_cancel] at h2 h3
        exact ⟨h2, h3⟩
      have := Finset.card_le_card hsub
      unfold reach
      omega
    · unfold reach
      refine Finset.card_le_card_of_injOn (fun u => if u = z then y else u) ?_ ?_
      · intro u hu
        rw [Finset.mem_coe, Finset.mem_erase] at hu
        simp only [Finset.mem_coe, Finset.mem_erase]
        split_ifs with huz
        · exact ⟨Ne.symm hzy, inBall_mono G z (by omega) hyG⟩
        · exact ⟨huz, mem_inBall_trans G hu.2 hyG⟩
      · intro a ha b hb hab
        rw [Finset.mem_coe, Finset.mem_erase] at ha hb
        dsimp only at hab
        split_ifs at hab with h1 h2 h2
        · rw [h1, h2]
        · exact absurd hab.symm hb.1
        · exact absurd hab ha.1
        · exact hab
    · have h1 := card_inBall_ge_of_inDist _ hκ
      have h2 : κ ≤ reach (removeVertex G x) z κ := by
        unfold reach
        rw [Finset.card_erase_of_mem (self_mem_inBall _ z κ)]
        omega
      have h3 : reach (removeVertex G x) z κ ≤ reach G z κ :=
        Finset.card_le_card (Finset.erase_subset_erase z (inBall_removeVertex_subset G x z κ))
      exact h2.trans (h3.trans (reach_mono G z (by omega)))

end FuzzyCloseness
