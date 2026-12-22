import Mathlib

/-!
# Definitions for the formalization of the compact paper (variant 02)

The conventions follow §1.1 of the paper.

* A digraph is a Mathlib `Digraph V` on a finite vertex type `V` with decidable adjacency.
* Distances are measured **into** the scored vertex. `inBall G v t` is the set of vertices
  with a directed walk of length at most `t` to `v` (it contains `v` itself).
* `reach G v t = R_v(t)` excludes the scored vertex.
* `inDist G u v : ℕ∞` is the length of a shortest directed path from `u` to `v`, or `⊤`.
* A discount `g : ℕ → ℝ` is only used on positive integers; `g ∞ = 0` is encoded by
  `membership`.
* The score `score G Q g v` is the quantifier-guided OWA of the memberships `g (d(u,v))`
  of all sources `u ≠ v`, **sorted in descending order** (`owa`). It is *not* defined
  through the reach identity, which is proved in `ReachIdentity.lean`.
-/

open Finset Filter Topology

namespace FuzzyCloseness

/-! ## Discounts and quantifiers -/

/-- The discount drop `a_t = g(t) - g(t+1)`. -/
def drop (g : ℕ → ℝ) (t : ℕ) : ℝ := g t - g (t + 1)

/-- A distance discount: nonnegative and nonincreasing on the positive integers. -/
structure IsDiscount (g : ℕ → ℝ) : Prop where
  nonneg : ∀ t, 1 ≤ t → 0 ≤ g t
  antitone : ∀ t, 1 ≤ t → g (t + 1) ≤ g t

/-- Discrete convexity: the drops `a_t` are nonincreasing for `t ≥ 1`. -/
def DiscretelyConvex (g : ℕ → ℝ) : Prop :=
  ∀ t, 1 ≤ t → drop g (t + 1) ≤ drop g t

/-- The discount tends to zero. -/
def TendsToZero (g : ℕ → ℝ) : Prop := Tendsto g atTop (𝓝 0)

/-- A (RIM) quantifier: nondecreasing on `[0,1]`, `Q 0 = 0`, `Q 1 = 1`. -/
structure IsQuantifier (Q : ℝ → ℝ) : Prop where
  mono : MonotoneOn Q (Set.Icc 0 1)
  zero : Q 0 = 0
  one : Q 1 = 1

/-- The quantifier grid `q_k = Q(k/N)`. -/
noncomputable def grid (Q : ℝ → ℝ) (N : ℕ) (k : ℕ) : ℝ := Q ((k : ℝ) / N)

/-- Grid concavity at `N`: the increments `q_{j+1} - q_j` are nonincreasing in `j`. -/
def GridConcave (Q : ℝ → ℝ) (N : ℕ) : Prop :=
  ∀ j, j + 2 ≤ N → grid Q N (j + 2) - grid Q N (j + 1) ≤ grid Q N (j + 1) - grid Q N j

/-- All grid increments are positive. -/
def GridPositive (Q : ℝ → ℝ) (N : ℕ) : Prop :=
  ∀ j, j + 1 ≤ N → grid Q N j < grid Q N (j + 1)

/-- Harmonic discount `g(t) = 1/t`. -/
noncomputable def harmonic (t : ℕ) : ℝ := 1 / (t : ℝ)

/-- Exponential discount `g(t) = δ^t`. -/
noncomputable def expDiscount (δ : ℝ) (t : ℕ) : ℝ := δ ^ t

/-- Power quantifier `Q_p(r) = r^p` (real power). -/
noncomputable def powQ (p : ℝ) (r : ℝ) : ℝ := r ^ p

/-- Normalized exponential quantifier `Q_c(r) = (e^{cr}-1)/(e^c-1)`, with `Q_0(r) = r`. -/
noncomputable def expQ (c : ℝ) (r : ℝ) : ℝ :=
  if c = 0 then r else (Real.exp (c * r) - 1) / (Real.exp c - 1)

/-- The quantifier "most" of equation (most). -/
noncomputable def mostQ (r : ℝ) : ℝ :=
  if r ≤ 3 / 10 then 0 else if r ≤ 4 / 5 then 2 * r - 3 / 5 else 1

/-! ## Ordered weighted averages -/

/-- Quantifier-guided OWA of a vector of length `N`: sort descending and weight the `j`-th
largest value (0-indexed) by `q (j+1) - q j`. `Tuple.sort` sorts ascending, so the `j`-th
largest value sits at ascending position `Fin.rev j`. -/
noncomputable def owa {N : ℕ} (q : ℕ → ℝ) (ξ : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, (q (j.val + 1) - q j.val) * ξ (Tuple.sort ξ (Fin.rev j))

/-- OWA of a family indexed by a finite type (enumerated by `Fintype.equivFin`). -/
noncomputable def owaOn {ι : Type*} [Fintype ι] (q : ℕ → ℝ) (ξ : ι → ℝ) : ℝ :=
  owa q (ξ ∘ (Fintype.equivFin ι).symm)

/-! ## Digraphs, balls, reach and distances -/

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Add the arc `x → y`. -/
def addArc (G : Digraph V) (x y : V) : Digraph V where
  Adj a b := G.Adj a b ∨ (a = x ∧ b = y)

instance addArc.instDecidableRel (G : Digraph V) [DecidableRel G.Adj] (x y : V) :
    DecidableRel (addArc G x y).Adj :=
  fun a b => inferInstanceAs (Decidable (G.Adj a b ∨ (a = x ∧ b = y)))

/-- Remove all arcs incident to `x` (the graph `G - x`, keeping `x` as an isolated vertex). -/
def removeVertex (G : Digraph V) (x : V) : Digraph V where
  Adj a b := G.Adj a b ∧ a ≠ x ∧ b ≠ x

instance removeVertex.instDecidableRel (G : Digraph V) [DecidableRel G.Adj] (x : V) :
    DecidableRel (removeVertex G x).Adj :=
  fun a b => inferInstanceAs (Decidable (G.Adj a b ∧ a ≠ x ∧ b ≠ x))

/-- `inBall G v t`: vertices with a directed walk of length at most `t` **into** `v`. -/
def inBall (G : Digraph V) [DecidableRel G.Adj] (v : V) : ℕ → Finset V
  | 0 => {v}
  | t + 1 => inBall G v t ∪ Finset.univ.filter (fun u => ∃ w ∈ inBall G v t, G.Adj u w)

/-- Incoming reach count `R_v(t) = |{u ≠ v : d(u,v) ≤ t}|`. -/
def reach (G : Digraph V) [DecidableRel G.Adj] (v : V) (t : ℕ) : ℕ :=
  ((inBall G v t).erase v).card

open Classical in
/-- Incoming distance `d(u,v)`, `⊤` if `u` cannot reach `v`. -/
noncomputable def inDist (G : Digraph V) [DecidableRel G.Adj] (u v : V) : ℕ∞ :=
  if h : ∃ t, u ∈ inBall G v t then (Nat.find h : ℕ∞) else ⊤

/-- Membership `g(d)` with `g(∞) = 0`. -/
noncomputable def membership (g : ℕ → ℝ) (d : ℕ∞) : ℝ :=
  if d = ⊤ then 0 else g d.toNat

/-- The quantifier-guided closeness `C(v)`: OWA over all sources `u ≠ v` of the memberships
`g(d(u,v))`, with quantifier grid `Q(k/N)`, `N = |V| - 1`. -/
noncomputable def score (G : Digraph V) [DecidableRel G.Adj] (Q : ℝ → ℝ) (g : ℕ → ℝ)
    (v : V) : ℝ :=
  owaOn (grid Q (Fintype.card V - 1)) (fun u : {u : V // u ≠ v} => membership g (inDist G u v))

/-- The gain `Γ(v) = C'(v) - C(v)` from adding the arc `x → y`. -/
noncomputable def gain (G : Digraph V) [DecidableRel G.Adj] (x y : V) (Q : ℝ → ℝ)
    (g : ℕ → ℝ) (v : V) : ℝ :=
  score (addArc G x y) Q g v - score G Q g v

/-- Gain dominance for the arc `x → y`: the target gains at least as much as every competitor. -/
def GainDominance (G : Digraph V) [DecidableRel G.Adj] (x y : V) (Q : ℝ → ℝ)
    (g : ℕ → ℝ) : Prop :=
  ∀ z, z ≠ y → gain G x y Q g z ≤ gain G x y Q g y

/-- Strict gain dominance for the arc `x → y`. -/
def StrictGainDominance (G : Digraph V) [DecidableRel G.Adj] (x y : V) (Q : ℝ → ℝ)
    (g : ℕ → ℝ) : Prop :=
  ∀ z, z ≠ y → gain G x y Q g z < gain G x y Q g y

/-- A linear cumulative-reach score `L_w(v) = ∑_{t=1}^N w_t R_v(t)` with free-sign `w`. -/
def linScore (G : Digraph V) [DecidableRel G.Adj] (w : ℕ → ℝ) (v : V) : ℝ :=
  ∑ t ∈ Finset.Icc 1 (Fintype.card V - 1), w t * (reach G v t : ℝ)

/-! ## Power-weighted OWA of a vector (Section 7) -/

/-- `F_p(ξ) = ∑_i ξ_i [(i/N)^p - ((i-1)/N)^p]` (1-indexed in the paper; here `i : Fin N`
is 0-indexed, so the weight of `ξ i` is `((i+1)/N)^p - (i/N)^p`). -/
noncomputable def powOwa {N : ℕ} (p : ℝ) (ξ : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, ξ i * ((((i.val + 1 : ℕ) : ℝ) / N) ^ p - (((i.val : ℕ) : ℝ) / N) ^ p)

end FuzzyCloseness
