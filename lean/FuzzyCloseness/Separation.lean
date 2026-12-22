import FuzzyCloseness.ReachIdentity

/-!
# Theorem 7 (Two free-sign separations)

the paper, Theorem `thm:visual-separation` and the midpoint
certificate preceding it.
-/

open Finset

namespace FuzzyCloseness

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Midpoint obstruction: if `2 R_m = R_x + R_y` at every radius, no linear reach score with
free-sign coefficients puts `m` strictly above both endpoints or strictly below both. -/
theorem midpoint_obstruction (G : Digraph V) [DecidableRel G.Adj] (x m y : V)
    (hmid : ∀ t, 1 ≤ t → 2 * reach G m t = reach G x t + reach G y t) (w : ℕ → ℝ) :
    ¬ (linScore G w x < linScore G w m ∧ linScore G w y < linScore G w m) ∧
    ¬ (linScore G w m < linScore G w x ∧ linScore G w m < linScore G w y) := by
  have h : 2 * linScore G w m = linScore G w x + linScore G w y := by
    unfold linScore
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have h1 : (2 * reach G m t : ℝ) = reach G x t + reach G y t := by
      exact_mod_cast hmid t (Finset.mem_Icc.1 ht).1
    linear_combination w t * h1
  constructor
  · rintro ⟨h1, h2⟩; linarith
  · rintro ⟨h1, h2⟩; linarith

/-- The statement of Theorem 7 for a quantifier `Q`, a discount `g` and a direction
(`above = true`: `m` strictly above both endpoints; `false`: strictly below both). -/
def SeparationWitness (Q : ℝ → ℝ) (g : ℕ → ℝ) (above : Bool) : Prop :=
  ∃ (n : ℕ) (G : Digraph (Fin n)) (_ : DecidableRel G.Adj) (x m y : Fin n),
    x ≠ m ∧ m ≠ y ∧ x ≠ y ∧
    -- simple, loopless and acyclic (a topological numbering exists)
    (∀ a, ¬ G.Adj a a) ∧ (∃ f : Fin n → ℕ, ∀ a b, G.Adj a b → f b < f a) ∧
    -- midpoint reach profile
    (∀ t, 1 ≤ t → 2 * reach G m t = reach G x t + reach G y t) ∧
    -- exact strict preferences of the quantifier-guided score
    (if above then score G Q g x < score G Q g m ∧ score G Q g y < score G Q g m
      else score G Q g m < score G Q g x ∧ score G Q g m < score G Q g y) ∧
    -- no free-sign linear reach score reproduces them
    (∀ w : ℕ → ℝ,
      if above then ¬ (linScore G w x < linScore G w m ∧ linScore G w y < linScore G w m)
      else ¬ (linScore G w m < linScore G w x ∧ linScore G w m < linScore G w y))

/-! ## Depth-two components -/

/-- Reach identity for a vertex whose incoming ball is stable from radius two. -/
theorem score_depth_two (G : Digraph V) [DecidableRel G.Adj] (Q : ℝ → ℝ) (hQ0 : Q 0 = 0)
    (g : ℕ → ℝ) (hg : IsDiscount g) (v : V) (hst : inBall G v 3 = inBall G v 2) :
    score G Q g v = drop g 1 * grid Q (Fintype.card V - 1) (reach G v 1) +
      g 2 * grid Q (Fintype.card V - 1) (reach G v 2) := by
  rw [score_eq_reach_sum G Q hQ0 g hg v 2 (by norm_num)]
  · simp
  · intro u hu
    obtain ⟨t, ht⟩ := (inDist_ne_top_iff G).1 hu
    apply (inDist_le_iff G).2
    rcases le_total t 2 with h | h
    · exact inBall_mono G v h ht
    · rwa [← inBall_eq_of_succ_eq G v hst t h]

theorem reach_depth_two (G : Digraph V) [DecidableRel G.Adj] (v : V)
    (hst : inBall G v 3 = inBall G v 2) (t : ℕ) (ht : 2 ≤ t) : reach G v t = reach G v 2 := by
  unfold reach; rw [inBall_eq_of_succ_eq G v hst t ht]

/-- The disjoint union of components, each consisting of a label `v` with `β` own sources,
the first `α` pointing to `v` and the others to the first source. Entry `a` of the parent
table is `p + 1` for an arc `a → p` and `0` for none. -/
def compParents (cs : List (ℕ × ℕ)) (base : ℕ) : List ℕ :=
  match cs with
  | [] => []
  | (α, β) :: rest =>
      0 :: (List.range β).map (fun i => if i < α then base + 1 else base + 2) ++
        compParents rest (base + β + 1)

/-- The three-component separation digraph (every vertex has out-degree at most one). -/
def compGraph (n : ℕ) (cs : List (ℕ × ℕ)) : Digraph (Fin n) where
  Adj a b := (compParents cs 0).getD a.val 0 = b.val + 1

instance compGraph.instDecidableRel (n : ℕ) (cs : List (ℕ × ℕ)) :
    DecidableRel (compGraph n cs).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ = _))

theorem harmonic_isDiscount' : IsDiscount harmonic where
  nonneg t _ := by unfold harmonic; positivity
  antitone t ht := by
    unfold harmonic
    apply one_div_le_one_div_of_le (by exact_mod_cast ht)
    push_cast; linarith

theorem halfExp_isDiscount : IsDiscount (expDiscount (1 / 2)) where
  nonneg t _ := by unfold expDiscount; positivity
  antitone t _ := by
    unfold expDiscount; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

/-! ## The square-root graph: `(α, β) = (3,6), (2,8), (1,10)`, `x = 0`, `m = 7`, `y = 16` -/

abbrev sqrtGraph : Digraph (Fin 27) := compGraph 27 [(3, 6), (2, 8), (1, 10)]

set_option maxRecDepth 100000 in
theorem sqrtGraph_facts :
    (∀ a, ¬ sqrtGraph.Adj a a) ∧ (∀ a b, sqrtGraph.Adj a b → b.val < a.val) ∧
    inBall sqrtGraph 0 3 = inBall sqrtGraph 0 2 ∧
    inBall sqrtGraph 7 3 = inBall sqrtGraph 7 2 ∧
    inBall sqrtGraph 16 3 = inBall sqrtGraph 16 2 ∧
    reach sqrtGraph 0 1 = 3 ∧ reach sqrtGraph 0 2 = 6 ∧
    reach sqrtGraph 7 1 = 2 ∧ reach sqrtGraph 7 2 = 8 ∧
    reach sqrtGraph 16 1 = 1 ∧ reach sqrtGraph 16 2 = 10 := by
  decide +kernel

/-! ## The square graph: `(α, β) = (5,5), (3,6), (1,7)`, `x = 0`, `m = 6`, `y = 13` -/

abbrev sqGraph : Digraph (Fin 21) := compGraph 21 [(5, 5), (3, 6), (1, 7)]

set_option maxRecDepth 100000 in
theorem sqGraph_facts :
    (∀ a, ¬ sqGraph.Adj a a) ∧ (∀ a b, sqGraph.Adj a b → b.val < a.val) ∧
    inBall sqGraph 0 3 = inBall sqGraph 0 2 ∧
    inBall sqGraph 6 3 = inBall sqGraph 6 2 ∧
    inBall sqGraph 13 3 = inBall sqGraph 13 2 ∧
    reach sqGraph 0 1 = 5 ∧ reach sqGraph 0 2 = 5 ∧
    reach sqGraph 6 1 = 3 ∧ reach sqGraph 6 2 = 6 ∧
    reach sqGraph 13 1 = 1 ∧ reach sqGraph 13 2 = 7 := by
  decide +kernel

/-- The right-hand side of the depth-two reach identity. -/
noncomputable def depthTwoScore {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (Q : ℝ → ℝ) (g : ℕ → ℝ) (N : ℕ) (v : Fin n) : ℝ :=
  drop g 1 * grid Q N (reach G v 1) + g 2 * grid Q N (reach G v 2)

/-- Generic assembly of a separation witness from a depth-two graph. -/
theorem separationWitness_of {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (Q : ℝ → ℝ) (hQ0 : Q 0 = 0) (g : ℕ → ℝ) (hg : IsDiscount g) (above : Bool)
    (x m y : Fin n) (hxm : x ≠ m) (hmy : m ≠ y) (hxy : x ≠ y)
    (hloop : ∀ a, ¬ G.Adj a a) (htop : ∀ a b, G.Adj a b → b.val < a.val)
    (hx : inBall G x 3 = inBall G x 2) (hm : inBall G m 3 = inBall G m 2)
    (hy : inBall G y 3 = inBall G y 2)
    (h1 : 2 * reach G m 1 = reach G x 1 + reach G y 1)
    (h2 : 2 * reach G m 2 = reach G x 2 + reach G y 2)
    (hpref : if above then
        depthTwoScore G Q g (n - 1) x < depthTwoScore G Q g (n - 1) m ∧
          depthTwoScore G Q g (n - 1) y < depthTwoScore G Q g (n - 1) m
      else depthTwoScore G Q g (n - 1) m < depthTwoScore G Q g (n - 1) x ∧
          depthTwoScore G Q g (n - 1) m < depthTwoScore G Q g (n - 1) y) :
    SeparationWitness Q g above := by
  have hmid : ∀ t, 1 ≤ t → 2 * reach G m t = reach G x t + reach G y t := by
    intro t ht
    rcases Nat.lt_or_ge t 2 with h | h
    · obtain rfl : t = 1 := by omega
      exact h1
    · rw [reach_depth_two G m hm t h, reach_depth_two G x hx t h, reach_depth_two G y hy t h, h2]
  refine ⟨n, G, inferInstance, x, m, y, hxm, hmy, hxy, hloop, ⟨Fin.val, htop⟩, hmid, ?_, ?_⟩
  · rw [score_depth_two G Q hQ0 g hg x hx, score_depth_two G Q hQ0 g hg m hm,
      score_depth_two G Q hQ0 g hg y hy]
    simpa only [Fintype.card_fin, depthTwoScore] using hpref
  · intro w
    have := midpoint_obstruction G x m y hmid w
    cases above
    · exact this.2
    · exact this.1

theorem sqrt_ineqs :
    √(3 / 26) + √(6 / 26) < √(2 / 26) + √(8 / 26) ∧
    √(1 / 26) + √(10 / 26) < √(2 / 26) + √(8 / 26) := by
  have h26 : (0 : ℝ) ≤ 26 := by norm_num
  simp only [Real.sqrt_div' _ h26, ← add_div]
  have hs : 0 < √(26 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have h8 : √(8 : ℝ) = 2 * √2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hB : √(2 : ℝ) + √8 = √18 := by
    rw [h8, show (18 : ℝ) = 3 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]; ring
  rw [hB]
  have h18 : (0 : ℝ) ≤ √18 := Real.sqrt_nonneg _
  have h18sq : √(18 : ℝ) ^ 2 = 18 := Real.sq_sqrt (by norm_num)
  constructor
  · apply div_lt_div_of_pos_right _ hs
    apply lt_of_pow_lt_pow_left₀ 2 h18
    have e : (√3 + √6 : ℝ) ^ 2 = 9 + 2 * √18 := by
      rw [add_sq, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), mul_assoc,
        ← Real.sqrt_mul (by norm_num)]; norm_num; ring
    have : √(18 : ℝ) < 9 / 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    rw [e, h18sq]; linarith
  · apply div_lt_div_of_pos_right _ hs
    apply lt_of_pow_lt_pow_left₀ 2 h18
    have e : (√1 + √10 : ℝ) ^ 2 = 11 + 2 * √10 := by
      rw [add_sq, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num; ring
    have : √(10 : ℝ) < 7 / 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    rw [e, h18sq]; linarith

/-- **Theorem 7**, square root, harmonic discount. -/
theorem separation_sqrt_harmonic : SeparationWitness Real.sqrt harmonic true := by
  obtain ⟨hl, ht, hx, hm, hy, rx1, rx2, rm1, rm2, ry1, ry2⟩ := sqrtGraph_facts
  refine separationWitness_of sqrtGraph Real.sqrt Real.sqrt_zero
    harmonic harmonic_isDiscount' true 0 7 16 (by decide) (by decide) (by decide)
    hl ht hx hm hy (by rw [rm1, rx1, ry1]) (by rw [rm2, rx2, ry2]) ?_
  simp only [depthTwoScore, rx1, rx2, rm1, rm2, ry1, ry2, grid, drop, harmonic]
  simp only [↓reduceIte, Nat.reduceSub, Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one]
  obtain ⟨h1, h2⟩ := sqrt_ineqs
  constructor <;> linarith

/-- **Theorem 7**, square root, half-exponential discount `2^{-t}`. -/
theorem separation_sqrt_halfExp : SeparationWitness Real.sqrt (expDiscount (1 / 2)) true := by
  obtain ⟨hl, ht, hx, hm, hy, rx1, rx2, rm1, rm2, ry1, ry2⟩ := sqrtGraph_facts
  refine separationWitness_of sqrtGraph Real.sqrt Real.sqrt_zero
    (expDiscount (1 / 2)) halfExp_isDiscount true 0 7 16 (by decide) (by decide) (by decide)
    hl ht hx hm hy (by rw [rm1, rx1, ry1]) (by rw [rm2, rx2, ry2]) ?_
  simp only [depthTwoScore, rx1, rx2, rm1, rm2, ry1, ry2, grid, drop, expDiscount]
  simp only [↓reduceIte, Nat.reduceSub, Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one]
  obtain ⟨h1, h2⟩ := sqrt_ineqs
  constructor <;> linarith

/-- **Theorem 7**, square, harmonic discount. -/
theorem separation_sq_harmonic : SeparationWitness (fun r => r ^ 2) harmonic false := by
  obtain ⟨hl, ht, hx, hm, hy, rx1, rx2, rm1, rm2, ry1, ry2⟩ := sqGraph_facts
  refine separationWitness_of sqGraph (fun r => r ^ 2) (by norm_num)
    harmonic harmonic_isDiscount' false 0 6 13 (by decide) (by decide) (by decide)
    hl ht hx hm hy (by rw [rm1, rx1, ry1]) (by rw [rm2, rx2, ry2]) ?_
  simp only [depthTwoScore, rx1, rx2, rm1, rm2, ry1, ry2, grid, drop, harmonic]
  norm_num

/-- **Theorem 7**, square, half-exponential discount `2^{-t}`. -/
theorem separation_sq_halfExp :
    SeparationWitness (fun r => r ^ 2) (expDiscount (1 / 2)) false := by
  obtain ⟨hl, ht, hx, hm, hy, rx1, rx2, rm1, rm2, ry1, ry2⟩ := sqGraph_facts
  refine separationWitness_of sqGraph (fun r => r ^ 2) (by norm_num)
    (expDiscount (1 / 2)) halfExp_isDiscount false 0 6 13 (by decide) (by decide) (by decide)
    hl ht hx hm hy (by rw [rm1, rx1, ry1]) (by rw [rm2, rx2, ry2]) ?_
  simp only [depthTwoScore, rx1, rx2, rm1, rm2, ry1, ry2, grid, drop, expDiscount]
  norm_num

end FuzzyCloseness
