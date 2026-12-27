import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.ZMod.Basic

/-!
# The largest equal matchings in a star edge coloring

A simple bipartite graph with parts `L` and `R` and an edge coloring by `C` is a table
`L → R → Option C`; `none` is a missing edge. An A-coloring is a star edge coloring, and a
C-coloring also makes every four-cycle rainbow. The section `GraphForm` restates these
notions for `SimpleGraph` with walks, paths and cycles, and proves that the attainable
fractions agree.

Main results:

* `exact_threshold`: for every `t ≥ 1` the largest `r / n` with `t` classes of size `r`
  is `optimum t`, for A-colorings and for C-colorings, and it is attained without
  four-cycles; `2 / 3` is the largest fraction attainable for arbitrarily large `t`.
* `graph_exact_threshold`: the same statement for `SimpleGraph`.
* `moment_bound`: `3 ∑ d² ≤ (2t + 1) ∑ d` for the degrees of an A-coloring.
* `tournament_cover`: local tournaments with outdegree `d x + d y - t - 1` give an
  A-coloring of a cover with equal color classes.
* `shift_lift`: a `p`-fold lift over `ZMod p` removes all four-cycles.
* `eventually_two_thirds`, `max_colors_tendsto`: at `r = 2n/3` and `n = 3m`.
-/

namespace GyarfasSarkozyEqualMatchings

open Finset

/-! ## Definitions -/

/-- A bipartite graph on the parts `L`, `R` with colored edges; `none` is a missing edge. -/
abbrev Table (L R C : Type*) := L → R → Option C

section Defs

variable {L R C : Type*}

/-- No walk of four edges, starting in `L`, has colors `a, b, a, b` with `a ≠ b`. -/
def NoAlternation (f : Table L R C) : Prop :=
  ∀ (x₀ x₁ x₂ : L) (y₀ y₁ : R) (a b : C), a ≠ b →
    f x₀ y₀ = some a → f x₁ y₀ = some b → f x₁ y₁ = some a → f x₂ y₁ ≠ some b

/-- A proper edge coloring without a two-colored walk of four edges from either side. -/
def AColoring (f : Table L R C) : Prop :=
  (∀ (x : L) (y z : R) (a : C), f x y = some a → f x z = some a → y = z) ∧
  (∀ (x : L) (y : R) (z : L) (a : C), f x y = some a → f z y = some a → x = z) ∧
  NoAlternation f ∧ NoAlternation (fun y x => f x y)

/-- A four-cycle `x y x' y'` with the colors of its edges in cyclic order. -/
def Square (f : Table L R C) (x x' : L) (y y' : R) (a b c d : C) : Prop :=
  x ≠ x' ∧ y ≠ y' ∧ f x y = some a ∧ f x' y = some b ∧
    f x' y' = some c ∧ f x y' = some d

/-- An A-coloring in which every four-cycle has four colors. -/
def CColoring [DecidableEq C] (f : Table L R C) : Prop :=
  AColoring f ∧ ∀ x x' y y' a b c d, Square f x x' y y' a b c d →
    ({a, b, c, d} : Finset C).card = 4

/-- An A-coloring of a graph without four-cycles. -/
def SquareFreeStar (f : Table L R C) : Prop :=
  AColoring f ∧ ∀ x x' y y' a b c d, ¬ Square f x x' y y' a b c d

lemma SquareFreeStar.cColoring [DecidableEq C] {f : Table L R C} (h : SquareFreeStar f) :
    CColoring f :=
  ⟨h.1, fun x x' y y' a b c d hs => (h.2 x x' y y' a b c d hs).elim⟩

/-- The number of edges of color `a`. -/
def classSize [Fintype L] [Fintype R] [DecidableEq C] (f : Table L R C) (a : C) : ℕ :=
  (univ.filter fun e : L × R => f e.1 e.2 = some a).card

end Defs

/-- The fractions `r / n` realized with `t` colors on `n + n` vertices. -/
def fractions (P : ∀ n t : ℕ, Table (Fin n) (Fin n) (Fin t) → Prop) (t : ℕ) : Set ℚ :=
  {q : ℚ | ∃ n r : ℕ, 0 < n ∧ 0 < r ∧ q = (r : ℚ) / n ∧
    ∃ f : Table (Fin n) (Fin n) (Fin t), P n t f ∧ ∀ a : Fin t, classSize f a = r}

/-- The fractions realized for arbitrarily large `t`. -/
def unboundedFractions (P : ∀ n t : ℕ, Table (Fin n) (Fin n) (Fin t) → Prop) : Set ℚ :=
  {q : ℚ | ∀ k : ℕ, ∃ t : ℕ, k < t ∧ q ∈ fractions P t}

/-- The threshold `c_t`. -/
def optimum (t : ℕ) : ℚ :=
  let s : ℚ := ↑(t / 3 : ℕ)
  if t % 3 = 2 then 3 * (s + 1) * (2 * s + 1) / (3 * s + 2) ^ 2
  else (2 * s + 1) / (3 * s + 1)

lemma optimum_three_mul (s : ℕ) : optimum (3 * s) = (2 * s + 1) / (3 * s + 1) := by
  have h1 : 3 * s / 3 = s := by omega
  have h2 : 3 * s % 3 ≠ 2 := by omega
  simp [optimum, h1]

lemma optimum_three_mul_add_one (s : ℕ) :
    optimum (3 * s + 1) = (2 * s + 1) / (3 * s + 1) := by
  have h1 : (3 * s + 1) / 3 = s := by omega
  have h2 : (3 * s + 1) % 3 ≠ 2 := by omega
  simp [optimum, h1]

lemma optimum_three_mul_add_two (s : ℕ) :
    optimum (3 * s + 2) = 3 * (s + 1) * (2 * s + 1) / (3 * s + 2) ^ 2 := by
  have h1 : (3 * s + 2) / 3 = s := by omega
  have h2 : (3 * s + 2) % 3 = 2 := by omega
  simp [optimum, h1, h2]

lemma exists_residue (t : ℕ) : ∃ s, t = 3 * s ∨ t = 3 * s + 1 ∨ t = 3 * s + 2 :=
  ⟨t / 3, by omega⟩

/-! ## Maps of tables -/

section Hom

variable {L R C L' R' C' : Type*}

/-- `g` maps into `f`, injectively on colors and on the neighbors of each vertex. -/
structure LocalEmbedding (g : Table L' R' C') (f : Table L R C)
    (φ : L' → L) (ψ : R' → R) (χ : C' → C) : Prop where
  map : ∀ x y a, g x y = some a → f (φ x) (ψ y) = some (χ a)
  color : Function.Injective χ
  left : ∀ x y z a b, g x y = some a → g x z = some b → ψ y = ψ z → y = z
  right : ∀ x z y a b, g x y = some a → g z y = some b → φ x = φ z → x = z

variable {g : Table L' R' C'} {f : Table L R C} {φ : L' → L} {ψ : R' → R} {χ : C' → C}

lemma LocalEmbedding.aColoring (h : LocalEmbedding g f φ ψ χ) (hf : AColoring f) :
    AColoring g := by
  obtain ⟨p1, p2, n1, n2⟩ := hf
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z a h1 h2
    exact h.left x y z a a h1 h2 (p1 _ _ _ _ (h.map _ _ _ h1) (h.map _ _ _ h2))
  · intro x y z a h1 h2
    exact h.right x z y a a h1 h2 (p2 _ _ _ _ (h.map _ _ _ h1) (h.map _ _ _ h2))
  · intro x₀ x₁ x₂ y₀ y₁ a b hab h1 h2 h3 h4
    exact n1 _ _ _ _ _ _ _ (h.color.ne hab) (h.map _ _ _ h1) (h.map _ _ _ h2)
      (h.map _ _ _ h3) (h.map _ _ _ h4)
  · intro y₀ y₁ y₂ x₀ x₁ a b hab h1 h2 h3 h4
    exact n2 _ _ _ _ _ _ _ (h.color.ne hab) (h.map _ _ _ h1) (h.map _ _ _ h2)
      (h.map _ _ _ h3) (h.map _ _ _ h4)

lemma LocalEmbedding.square (h : LocalEmbedding g f φ ψ χ) {x x' y y' a b c d}
    (hs : Square g x x' y y' a b c d) :
    Square f (φ x) (φ x') (ψ y) (ψ y') (χ a) (χ b) (χ c) (χ d) := by
  obtain ⟨hx, hy, h1, h2, h3, h4⟩ := hs
  exact ⟨fun e => hx (h.right _ _ _ _ _ h1 h2 e), fun e => hy (h.left _ _ _ _ _ h1 h4 e),
    h.map _ _ _ h1, h.map _ _ _ h2, h.map _ _ _ h3, h.map _ _ _ h4⟩

lemma LocalEmbedding.squareFreeStar (h : LocalEmbedding g f φ ψ χ) (hf : SquareFreeStar f) :
    SquareFreeStar g :=
  ⟨h.aColoring hf.1, fun _ _ _ _ _ _ _ _ hs => hf.2 _ _ _ _ _ _ _ _ (h.square hs)⟩

end Hom

/-! ## Realizations and the elementary operations on them -/

/-- A graph without four-cycles with an A-coloring, `N` vertices in each part and `t`
color classes of size `r`. -/
def Realizes (t N r : ℕ) : Prop :=
  ∃ f : Table (Fin N) (Fin N) (Fin t), SquareFreeStar f ∧ ∀ a, classSize f a = r

lemma realizes_of_table {L R : Type*} [Fintype L] [Fintype R] {t N r : ℕ}
    (f : Table L R (Fin t)) (hf : SquareFreeStar f) (hL : Fintype.card L = N)
    (hR : Fintype.card R = N) (hr : ∀ a, classSize f a = r) : Realizes t N r := by
  let eL := (Fintype.equivFinOfCardEq hL).symm
  let eR := (Fintype.equivFinOfCardEq hR).symm
  refine ⟨fun x y => f (eL x) (eR y), ?_, fun a => ?_⟩
  · refine LocalEmbedding.squareFreeStar (φ := eL) (ψ := eR) (χ := id) ?_ hf
    exact ⟨fun _ _ _ h => h, Function.injective_id, fun _ _ _ _ _ _ _ h => eR.injective h,
      fun _ _ _ _ _ _ _ h => eL.injective h⟩
  · rw [← hr a]
    refine card_equiv (Equiv.prodCongr eL eR) fun e => ?_
    simp

/-- Delete one color class. -/
lemma Realizes.dropColor {t N r : ℕ} (h : Realizes (t + 1) N r) : Realizes t N r := by
  obtain ⟨f, hf, hr⟩ := h
  refine realizes_of_table (fun x y => (f x y).bind (Fin.lastCases none some)) ?_
    (Fintype.card_fin N) (Fintype.card_fin N) (fun a => ?_)
  · have key : ∀ x y a, (f x y).bind (Fin.lastCases none some) = some a →
        f x y = some (Fin.castSucc a) := by
      intro x y a h
      cases hc : f x y with
      | none => simp [hc] at h
      | some c =>
        rw [hc] at h
        induction c using Fin.lastCases with
        | last => simp at h
        | cast c => simpa using h
    refine LocalEmbedding.squareFreeStar (φ := id) (ψ := id) (χ := Fin.castSucc) ?_ hf
    exact ⟨key, Fin.castSucc_injective _, fun _ _ _ _ _ _ _ h => h,
      fun _ _ _ _ _ _ _ h => h⟩
  · rw [← hr a.castSucc]
    unfold classSize
    congr 1
    refine filter_congr fun e _ => ?_
    dsimp only
    generalize f e.1 e.2 = o
    rcases o with _ | c
    · simp
    · induction c using Fin.lastCases with
      | last => simp [(Fin.castSucc_lt_last a).ne']
      | cast c => simp

/-- `q` disjoint copies with the colors identified, `k` isolated vertices added to each
part, and every class trimmed to `r'` edges. -/
lemma Realizes.copies {t N r : ℕ} (h : Realizes t N r) (q k r' : ℕ) (hr' : r' ≤ q * r) :
    Realizes t (q * N + k) r' := by
  obtain ⟨f, hf, hr⟩ := h
  let g : Table ((Fin q × Fin N) ⊕ Fin k) ((Fin q × Fin N) ⊕ Fin k) (Fin t) :=
    fun x y => match x, y with
      | .inl (i, x), .inl (j, y) => if i = j then f x y else none
      | _, _ => none
  have hg : ∀ x y a, g x y = some a →
      ∃ i u v, x = .inl (i, u) ∧ y = .inl (i, v) ∧ f u v = some a := by
    intro x y a h
    rcases x with ⟨i, u⟩ | x <;> rcases y with ⟨j, v⟩ | y <;> simp [g] at h
    exact ⟨i, u, v, rfl, by rw [h.1], h.2⟩
  let proj : (Fin q × Fin N) ⊕ Fin k → Fin N ⊕ Fin k := Sum.map Prod.snd id
  let f' : Table (Fin N ⊕ Fin k) (Fin N ⊕ Fin k) (Fin t) := fun x y => match x, y with
    | .inl x, .inl y => f x y
    | _, _ => none
  have hf' : SquareFreeStar f' := by
    have hf'' : ∀ x y a, f' x y = some a →
        ∃ u v, x = .inl u ∧ y = .inl v ∧ f u v = some a := by
      intro x y a h
      rcases x with u | x <;> rcases y with v | y <;> simp [f'] at h
      exact ⟨u, v, rfl, rfl, h⟩
    obtain ⟨⟨p1, p2, n1, n2⟩, sq⟩ := hf
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro x y z a h1 h2
      obtain ⟨u, v, rfl, rfl, e1⟩ := hf'' _ _ _ h1
      obtain ⟨u', w, hu, rfl, e2⟩ := hf'' _ _ _ h2
      cases hu
      rw [p1 _ _ _ _ e1 e2]
    · intro x y z a h1 h2
      obtain ⟨u, v, rfl, rfl, e1⟩ := hf'' _ _ _ h1
      obtain ⟨u', w, rfl, hw, e2⟩ := hf'' _ _ _ h2
      cases hw
      rw [p2 _ _ _ _ e1 e2]
    · intro x₀ x₁ x₂ y₀ y₁ a b hab h1 h2 h3 h4
      obtain ⟨u0, v0, rfl, rfl, e1⟩ := hf'' _ _ _ h1
      obtain ⟨u1, v, rfl, hv, e2⟩ := hf'' _ _ _ h2
      cases hv
      obtain ⟨u, v1, hu, rfl, e3⟩ := hf'' _ _ _ h3
      cases hu
      obtain ⟨u2, v, rfl, hv, e4⟩ := hf'' _ _ _ h4
      cases hv
      exact n1 _ _ _ _ _ _ _ hab e1 e2 e3 e4
    · intro y₀ y₁ y₂ x₀ x₁ a b hab h1 h2 h3 h4
      obtain ⟨u0, v0, rfl, rfl, e1⟩ := hf'' _ _ _ h1
      obtain ⟨u, v1, hu, rfl, e2⟩ := hf'' _ _ _ h2
      cases hu
      obtain ⟨u1, v, rfl, hv, e3⟩ := hf'' _ _ _ h3
      cases hv
      obtain ⟨u, v2, hu, rfl, e4⟩ := hf'' _ _ _ h4
      cases hu
      exact n2 _ _ _ _ _ _ _ hab e1 e2 e3 e4
    · rintro x x' y y' a b c d ⟨hx, hy, h1, h2, h3, h4⟩
      obtain ⟨u, v, rfl, rfl, e1⟩ := hf'' _ _ _ h1
      obtain ⟨u', w, rfl, hw, e2⟩ := hf'' _ _ _ h2
      cases hw
      obtain ⟨u1, v', hu, rfl, e3⟩ := hf'' _ _ _ h3
      cases hu
      have e4 : f u v' = some d := h4
      exact sq u u' v v' a b c d ⟨fun e => hx (by rw [e]), fun e => hy (by rw [e]),
        e1, e2, e3, e4⟩
  have hgS : SquareFreeStar g := by
    refine LocalEmbedding.squareFreeStar (f := f') (φ := proj) (ψ := proj) (χ := id) ?_ hf'
    refine ⟨?_, Function.injective_id, ?_, ?_⟩
    · intro x y a h
      obtain ⟨i, u, v, rfl, rfl, e⟩ := hg _ _ _ h
      exact e
    · intro x y z a b h1 h2 e
      obtain ⟨i, u, v, rfl, rfl, -⟩ := hg _ _ _ h1
      obtain ⟨j, u', w, hu, rfl, -⟩ := hg _ _ _ h2
      cases hu
      simp only [proj, Sum.map_inl, Sum.inl.injEq] at e
      rw [e]
    · intro x z y a b h1 h2 e
      obtain ⟨i, u, v, rfl, rfl, -⟩ := hg _ _ _ h1
      obtain ⟨j, u', w, rfl, hw, -⟩ := hg _ _ _ h2
      cases hw
      simp only [proj, Sum.map_inl, Sum.inl.injEq] at e
      rw [e]
  have hgsize : ∀ a, q * r ≤ classSize g a := by
    intro a
    have := card_le_card_of_injOn (s := (univ : Finset (Fin q)) ×ˢ
        (univ.filter fun e : Fin N × Fin N => f e.1 e.2 = some a))
      (t := univ.filter fun e : _ × _ => g e.1 e.2 = some a)
      (fun p => (.inl (p.1, p.2.1), .inl (p.1, p.2.2)))
      (by
        intro p hp
        simp only [coe_product, coe_univ, coe_filter, mem_univ, true_and, Set.mem_prod,
          Set.mem_univ, Set.mem_ofPred_eq] at hp
        simp [g, hp])
      (by
        rintro ⟨i, u, v⟩ _ ⟨j, u', v'⟩ _ e
        simp only [Prod.mk.injEq, Sum.inl.injEq] at e
        obtain ⟨⟨rfl, rfl⟩, -, rfl⟩ := e
        rfl)
    rw [card_product, card_univ, Fintype.card_fin] at this
    rw [show (univ.filter fun e : Fin N × Fin N => f e.1 e.2 = some a).card = r from hr a]
      at this
    exact this
  have htrim : ∀ a, ∃ T, T ⊆ (univ.filter fun e : _ × _ => g e.1 e.2 = some a) ∧ T.card = r' :=
    fun a => exists_subset_card_eq (hr'.trans (hgsize a))
  choose T hT hTc using htrim
  refine realizes_of_table (fun x y => (g x y).filter fun a => decide ((x, y) ∈ T a))
    ?_ (by simp) (by simp) (fun a => ?_)
  · refine LocalEmbedding.squareFreeStar (f := g) (φ := id) (ψ := id) (χ := id) ?_ hgS
    refine ⟨fun x y a h => ?_, Function.injective_id, fun _ _ _ _ _ _ _ h => h,
      fun _ _ _ _ _ _ _ h => h⟩
    exact (Option.filter_eq_some_iff.1 h).1
  · rw [← hTc a]
    unfold classSize
    congr 1
    ext ⟨x, y⟩
    simp only [mem_filter, mem_univ, true_and, Option.filter_eq_some_iff, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨(mem_filter.1 (hT a h)).2, h⟩⟩

/-! ## The lift without four-cycles -/

/-- Lift along the shifts `lam x * mu y` in `ZMod p`. -/
def shiftTable {L R C : Type*} {p : ℕ} (f : Table L R C) (lam : L → ZMod p)
    (mu : R → ZMod p) : Table (L × ZMod p) (R × ZMod p) C :=
  fun x y => if y.2 = x.2 + lam x.1 * mu y.1 then f x.1 y.1 else none

/-- Lifting an A-coloring along `lam x * mu y`, with `lam`, `mu` injective into a prime
field, keeps it an A-coloring, removes all four-cycles and multiplies the sizes by `p`. -/
theorem shift_lift {L R C : Type*} [Fintype L] [Fintype R] [DecidableEq C] {p : ℕ}
    [Fact p.Prime] (f : Table L R C) (lam : L → ZMod p) (mu : R → ZMod p)
    (hlam : Function.Injective lam) (hmu : Function.Injective mu) (hf : AColoring f) :
    SquareFreeStar (shiftTable f lam mu) ∧
      ∀ a, classSize (shiftTable f lam mu) a = classSize f a * p := by
  have key : ∀ x y a, shiftTable f lam mu x y = some a →
      y.2 = x.2 + lam x.1 * mu y.1 ∧ f x.1 y.1 = some a := by
    intro x y a h
    unfold shiftTable at h
    split at h
    · exact ⟨‹_›, h⟩
    · simp at h
  have E : LocalEmbedding (shiftTable f lam mu) f Prod.fst Prod.fst id := by
    refine ⟨fun x y a h => (key _ _ _ h).2, Function.injective_id, ?_, ?_⟩
    · intro x y z a b h1 h2 e
      refine Prod.ext e ?_
      rw [(key _ _ _ h1).1, (key _ _ _ h2).1, e]
    · intro x z y a b h1 h2 e
      refine Prod.ext e ?_
      have h := (key _ _ _ h1).1.symm.trans (key _ _ _ h2).1
      rw [e] at h
      exact add_right_cancel h
  refine ⟨⟨E.aColoring hf, fun x x' y y' a b c d hs => ?_⟩, fun a => ?_⟩
  · have hb := E.square hs
    obtain ⟨-, -, h1, h2, h3, h4⟩ := hs
    have e1 := (key _ _ _ h1).1
    have e2 := (key _ _ _ h2).1
    have e3 := (key _ _ _ h3).1
    have e4 := (key _ _ _ h4).1
    have : (lam x.1 - lam x'.1) * (mu y.1 - mu y'.1) = 0 := by
      linear_combination -e1 + e2 - e3 + e4
    rcases mul_eq_zero.1 this with h | h
    · exact hb.1 (hlam (sub_eq_zero.1 h))
    · exact hb.2.1 (hmu (sub_eq_zero.1 h))
  · have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    unfold classSize
    conv_rhs => rw [← ZMod.card p, ← card_univ (α := ZMod p), ← card_product]
    symm
    refine card_bij (fun q _ => ((q.1.1, q.2), (q.1.2, q.2 + lam q.1.1 * mu q.1.2)))
      (fun q hq => ?_) (fun q _ q' _ e => ?_) (fun e he => ?_)
    · simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at hq
      simp [shiftTable, hq]
    · simp only [Prod.mk.injEq] at e
      exact Prod.ext (Prod.ext e.1.1 e.2.1) e.1.2
    · obtain ⟨⟨x, u⟩, ⟨y, v⟩⟩ := e
      simp only [mem_filter, mem_univ, true_and] at he
      obtain ⟨h1, h2⟩ := key _ _ _ he
      exact ⟨((x, y), u), by simp [h2], Prod.ext rfl (Prod.ext rfl h1.symm)⟩

/-! ## Local tournaments -/

/-- The classes of positions at an end of an edge: `0` the edge, `1` its out-neighbors,
`2` its in-neighbors, `3` unused. -/
private def kind {t : ℕ} (p₀ : Fin t) (O A : Finset (Fin t)) (p : Fin t) : Fin 4 :=
  if p = p₀ then 0 else if p ∈ O then 1 else if p ∈ A then 2 else 3

private lemma card_kind {t : ℕ} {p₀ : Fin t} {O A : Finset (Fin t)} (h0 : p₀ ∈ A)
    (hOA : O ⊆ A) (h0O : p₀ ∉ O) :
    (univ.filter fun p => kind p₀ O A p = 0).card = 1 ∧
    (univ.filter fun p => kind p₀ O A p = 1).card = O.card ∧
    (univ.filter fun p => kind p₀ O A p = 2).card + 1 + O.card = A.card ∧
    (univ.filter fun p => kind p₀ O A p = 3).card + A.card = t := by
  have e0 : (univ.filter fun p => kind p₀ O A p = 0) = {p₀} := by
    ext p; rw [Finset.mem_filter_univ]; simp only [mem_singleton, kind]
    split_ifs <;> simp_all
  have e1 : (univ.filter fun p => kind p₀ O A p = 1) = O := by
    ext p; rw [Finset.mem_filter_univ]; simp only [kind]
    split_ifs <;> simp_all
  have e2 : (univ.filter fun p => kind p₀ O A p = 2) = A \ insert p₀ O := by
    ext p; rw [Finset.mem_filter_univ]; simp only [kind, mem_sdiff, mem_insert]
    split_ifs <;> simp_all
  have e3 : (univ.filter fun p => kind p₀ O A p = 3) = Aᶜ := by
    ext p; rw [Finset.mem_filter_univ]; simp only [kind, mem_compl]
    split_ifs with h1 h2 h3
    · subst h1; simp [h0]
    · simp [hOA h2]
    · simp [h3]
    · simp [h3]
  have hsub : insert p₀ O ⊆ A := insert_subset h0 hOA
  have hc := card_sdiff_add_card_eq_card hsub
  rw [card_insert_of_notMem h0O] at hc
  refine ⟨by rw [e0, card_singleton], by rw [e1], by rw [e2]; omega, ?_⟩
  rw [e3, card_compl_add_card, Fintype.card_fin]

/-- The transport of positions along one edge. -/
private lemma exists_transport {t : ℕ} {p₀ q₀ : Fin t} {O A O' A' : Finset (Fin t)}
    (h0 : p₀ ∈ A) (hOA : O ⊆ A) (h0O : p₀ ∉ O)
    (h0' : q₀ ∈ A') (hOA' : O' ⊆ A') (h0O' : q₀ ∉ O')
    (hk : O.card = O'.card) (hdeg : O.card + t + 1 = A.card + A'.card) :
    ∃ σ : Equiv.Perm (Fin t), σ p₀ = q₀ ∧ (∀ p ∈ O, σ p ∈ O') ∧
      ∀ p, p ∈ A → p ≠ p₀ → σ p ∈ A' → p ∈ O ∧ σ p ∈ O' := by
  obtain ⟨a0, a1, a2, a3⟩ := card_kind h0 hOA h0O
  obtain ⟨b0, b1, b2, b3⟩ := card_kind h0' hOA' h0O'
  let τ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  have hcard : ∀ i : Fin 4, Fintype.card {p // kind p₀ O A p = i} =
      Fintype.card {p // τ (kind q₀ O' A' p) = i} := by
    intro i
    have h : ∀ p, τ (kind q₀ O' A' p) = i ↔ kind q₀ O' A' p = τ i := fun p => by
      constructor
      · intro h; rw [← h]; exact (Equiv.swap_apply_self _ _ _).symm
      · intro h; rw [h]; exact Equiv.swap_apply_self _ _ _
    rw [Fintype.card_congr (Equiv.subtypeEquivRight h), Fintype.card_subtype,
      Fintype.card_subtype]
    have t0 : τ 0 = 0 := by decide
    have t1 : τ 1 = 1 := by decide
    have t2 : τ 2 = 3 := by decide
    have t3 : τ 3 = 2 := by decide
    fin_cases i
    · show _ = (univ.filter fun p => kind q₀ O' A' p = τ 0).card
      rw [t0, b0]; exact a0
    · show _ = (univ.filter fun p => kind q₀ O' A' p = τ 1).card
      rw [t1, b1, ← hk]; exact a1
    · show (univ.filter fun p => kind p₀ O A p = 2).card =
        (univ.filter fun p => kind q₀ O' A' p = τ 2).card
      rw [t2]; omega
    · show (univ.filter fun p => kind p₀ O A p = 3).card =
        (univ.filter fun p => kind q₀ O' A' p = τ 3).card
      rw [t3]; omega
  let σ : Equiv.Perm (Fin t) := Equiv.ofFiberEquiv (f := kind p₀ O A)
    (g := fun p => τ (kind q₀ O' A' p)) fun i => Fintype.equivOfCardEq (hcard i)
  have hσ : ∀ p, kind q₀ O' A' (σ p) = τ (kind p₀ O A p) := by
    intro p
    have h : τ (kind q₀ O' A' (σ p)) = kind p₀ O A p :=
      Equiv.ofFiberEquiv_map (g := fun p => τ (kind q₀ O' A' p)) _ p
    rw [← h]
    exact (Equiv.swap_apply_self _ _ _).symm
  refine ⟨σ, ?_, fun p hpO => ?_, fun p hpA hp hmem => ?_⟩
  · have h := hσ p₀
    have k0 : kind p₀ O A p₀ = 0 := by simp [kind]
    rw [k0, show τ 0 = 0 by decide] at h
    unfold kind at h
    split_ifs at h with h1 <;> first | exact h1 | exact absurd h (by decide)
  · have hp : p ≠ p₀ := fun e => h0O (e ▸ hpO)
    have h := hσ p
    have k1 : kind p₀ O A p = 1 := by simp [kind, hp, hpO]
    rw [k1, show τ 1 = 1 by decide] at h
    unfold kind at h
    split_ifs at h with h1 h2 <;> first | exact h2 | exact absurd h (by decide)
  · have h := hσ p
    by_cases hpO : p ∈ O
    · have k1 : kind p₀ O A p = 1 := by simp [kind, hp, hpO]
      rw [k1, show τ 1 = 1 by decide] at h
      refine ⟨hpO, ?_⟩
      unfold kind at h
      split_ifs at h with h1 h2 <;> first | exact h2 | exact absurd h (by decide)
    · have k2 : kind p₀ O A p = 2 := by simp [kind, hp, hpO, hpA]
      rw [k2, show τ 2 = 3 by decide] at h
      unfold kind at h
      split_ifs at h with h1 h2 <;> exact absurd h (by decide)

private lemma card_perm_apply {t : ℕ} (p c : Fin t) :
    (univ.filter fun π : Equiv.Perm (Fin t) => π p = c).card * t = t.factorial := by
  have h : ∀ c', (univ.filter fun π : Equiv.Perm (Fin t) => π p = c').card =
      (univ.filter fun π : Equiv.Perm (Fin t) => π p = c).card := by
    intro c'
    refine card_equiv (Equiv.mulLeft (Equiv.swap c' c)) fun π => ?_
    simp only [mem_filter, mem_univ, true_and, Equiv.coe_mulLeft, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
  have hs := card_eq_sum_card_fiberwise (s := (univ : Finset (Equiv.Perm (Fin t))))
    (t := univ) (f := fun π => π p) (fun _ _ => mem_univ _)
  rw [card_univ, Fintype.card_perm, Fintype.card_fin, sum_congr rfl fun c' _ => h c',
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hs
  rw [mul_comm]; exact hs.symm

/-- Local tournaments `aL x`, `aR y` on the edges at each vertex of a bipartite graph `E`
of maximum degree at most `t`, in which `xy` has outdegree `d x + d y - t - 1` at both
ends, give an A-coloring of a `t!`-fold cover with `t` color classes of equal size. Every
copy keeps the degree of its base vertex, and at a copy the color of a second edge occurs
at the other end of the first edge exactly when the first points to the second. -/
theorem tournament_cover {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L]
    [DecidableEq R] {t : ℕ} (ht : 0 < t) (E : L → R → Prop) [∀ x y, Decidable (E x y)]
    (aL : L → R → R → Prop) (aR : R → L → L → Prop)
    [∀ x y z, Decidable (aL x y z)] [∀ y x z, Decidable (aR y x z)]
    (hdL : ∀ x, (univ.filter fun y => E x y).card ≤ t)
    (hdR : ∀ y, (univ.filter fun x => E x y).card ≤ t)
    (asymL : ∀ x y z, E x y → E x z → aL x y z → ¬ aL x z y)
    (asymR : ∀ y x z, E x y → E z y → aR y x z → ¬ aR y z x)
    (outL : ∀ x y, E x y → (univ.filter fun z => E x z ∧ aL x y z).card + t + 1 =
      (univ.filter fun z => E x z).card + (univ.filter fun w => E w y).card)
    (outR : ∀ x y, E x y → (univ.filter fun w => E w y ∧ aR y x w).card + t + 1 =
      (univ.filter fun z => E x z).card + (univ.filter fun w => E w y).card) :
    ∃ f : Table (L × Equiv.Perm (Fin t)) (R × Equiv.Perm (Fin t)) (Fin t),
      AColoring f ∧
      (∀ c, classSize f c * t =
        (univ.filter fun e : L × R => E e.1 e.2).card * t.factorial) ∧
      (∀ v, (univ.filter fun w => (f v w).isSome).card =
        (univ.filter fun y => E v.1 y).card) ∧
      (∀ w, (univ.filter fun v => (f v w).isSome).card =
        (univ.filter fun x => E x w.1).card) ∧
      (∀ v w w' a b, f v w = some b → f v w' = some a → a ≠ b →
        ((∃ v', f v' w = some a) ↔ aL v.1 w.1 w'.1)) ∧
      (∀ v w v' a b, f v w = some b → f v' w = some a → a ≠ b →
        ((∃ w', f v w' = some a) ↔ aR w.1 v.1 v'.1)) := by
  have : NeZero t := ⟨ht.ne'⟩
  -- positions of the edges at each vertex
  have posL : ∀ x, ∃ α : R → Fin t, ∀ y z, E x y → E x z → α y = α z → y = z := by
    intro x
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := {y // E x y}) (β := Fin t)
      (by rw [Fintype.card_subtype, Fintype.card_fin]; exact hdL x)
    refine ⟨fun y => if h : E x y then e ⟨y, h⟩ else 0, fun y z hy hz h => ?_⟩
    simp only [dite_eq_left hy, dite_eq_left hz] at h
    exact congrArg Subtype.val (e.injective h)
  have posR : ∀ y, ∃ β : L → Fin t, ∀ x z, E x y → E z y → β x = β z → x = z := by
    intro y
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := {x // E x y}) (β := Fin t)
      (by rw [Fintype.card_subtype, Fintype.card_fin]; exact hdR y)
    refine ⟨fun x => if h : E x y then e ⟨x, h⟩ else 0, fun x z hx hz h => ?_⟩
    simp only [dite_eq_left hx, dite_eq_left hz] at h
    exact congrArg Subtype.val (e.injective h)
  choose α hα using posL
  choose β hβ using posR
  have transport : ∀ x y, ∃ σ : Equiv.Perm (Fin t), E x y → σ (α x y) = β y x ∧
      (∀ z w, E x z → E w y → z ≠ y → σ (α x z) = β y w → aL x y z ∧ aR y x w) ∧
      (∀ z, E x z → aL x y z → ∃ w, E w y ∧ σ (α x z) = β y w) ∧
      (∀ w, E w y → aR y x w → ∃ z, E x z ∧ σ (α x z) = β y w) := by
    intro x y
    by_cases h : E x y
    swap
    · exact ⟨1, fun h' => absurd h' h⟩
    have irrL : ¬ aL x y y := fun a => asymL x y y h h a a
    have irrR : ¬ aR y x x := fun a => asymR y x x h h a a
    have cOL : ((univ.filter fun z => E x z ∧ aL x y z).image (α x)).card =
        (univ.filter fun z => E x z ∧ aL x y z).card := by
      refine card_image_of_injOn fun a ha b hb e => ?_
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
      exact hα x a b ha.1 hb.1 e
    have cOR : ((univ.filter fun w => E w y ∧ aR y x w).image (β y)).card =
        (univ.filter fun w => E w y ∧ aR y x w).card := by
      refine card_image_of_injOn fun a ha b hb e => ?_
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
      exact hβ y a b ha.1 hb.1 e
    have cAL : ((univ.filter fun z => E x z).image (α x)).card =
        (univ.filter fun z => E x z).card := by
      refine card_image_of_injOn fun a ha b hb e => ?_
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
      exact hα x a b ha hb e
    have cAR : ((univ.filter fun w => E w y).image (β y)).card =
        (univ.filter fun w => E w y).card := by
      refine card_image_of_injOn fun a ha b hb e => ?_
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
      exact hβ y a b ha hb e
    have o1 := outL x y h
    have o2 := outR x y h
    obtain ⟨σ, hσ0, hσO, hσ⟩ := exists_transport (t := t) (p₀ := α x y) (q₀ := β y x)
      (O := (univ.filter fun z => E x z ∧ aL x y z).image (α x))
      (A := (univ.filter fun z => E x z).image (α x))
      (O' := (univ.filter fun w => E w y ∧ aR y x w).image (β y))
      (A' := (univ.filter fun w => E w y).image (β y))
      (mem_image_of_mem _ (by simpa using h))
      (image_subset_image fun z hz => by
        simp only [mem_filter, mem_univ, true_and] at hz ⊢; exact hz.1)
      (by
        simp only [mem_image, mem_filter, mem_univ, true_and, not_exists, not_and, and_imp]
        intro z hz ha e
        exact irrL (hα x z y hz h e ▸ ha))
      (mem_image_of_mem _ (by simpa using h))
      (image_subset_image fun z hz => by
        simp only [mem_filter, mem_univ, true_and] at hz ⊢; exact hz.1)
      (by
        simp only [mem_image, mem_filter, mem_univ, true_and, not_exists, not_and, and_imp]
        intro z hz ha e
        exact irrR (hβ y z x hz h e ▸ ha))
      (by rw [cOL, cOR]; omega) (by rw [cOL, cAL, cAR]; exact o1)
    have onto : ((univ.filter fun z => E x z ∧ aL x y z).image (α x)).image σ =
        (univ.filter fun w => E w y ∧ aR y x w).image (β y) := by
      refine eq_of_subset_of_card_le (fun q hq => ?_) ?_
      · obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
        exact hσO p hp
      · rw [card_image_of_injective _ σ.injective, cOL, cOR]
        omega
    refine ⟨σ, fun _ => ⟨hσ0, fun z w hz hw hzy e => ?_, fun z hz ha => ?_,
      fun w hw ha => ?_⟩⟩
    swap
    · obtain ⟨w, hw, ew⟩ := mem_image.1 (hσO (α x z) (mem_image_of_mem _ (by simp [hz, ha])))
      simp only [mem_filter, mem_univ, true_and] at hw
      exact ⟨w, hw.1, ew.symm⟩
    swap
    · have : β y w ∈ ((univ.filter fun z => E x z ∧ aL x y z).image (α x)).image σ := by
        rw [onto]; exact mem_image_of_mem _ (by simp [hw, ha])
      obtain ⟨p, hp, ep⟩ := mem_image.1 this
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hp
      simp only [mem_filter, mem_univ, true_and] at hz
      exact ⟨z, hz.1, ep⟩
    obtain ⟨m1, m2⟩ := hσ (α x z) (mem_image_of_mem _ (by simpa using hz))
      (fun e' => hzy (hα x z y hz h e'))
      (e ▸ mem_image_of_mem _ (by simpa using hw))
    obtain ⟨z', hz', ez⟩ := mem_image.1 m1
    obtain ⟨w', hw', ew⟩ := mem_image.1 m2
    simp only [mem_filter, mem_univ, true_and] at hz' hw'
    rw [e] at ew
    exact ⟨hα x z' z hz'.1 hz ez ▸ hz'.2, hβ y w' w hw'.1 hw ew ▸ hw'.2⟩
  choose σ hσ using transport
  let f : Table (L × Equiv.Perm (Fin t)) (R × Equiv.Perm (Fin t)) (Fin t) := fun v w =>
    if E v.1 w.1 ∧ w.2 = v.2 * (σ v.1 w.1)⁻¹ then some (v.2 (α v.1 w.1)) else none
  -- an edge of the cover, with its color read at both ends
  have key : ∀ x π y ρ c, f (x, π) (y, ρ) = some c →
      E x y ∧ ρ = π * (σ x y)⁻¹ ∧ π (α x y) = c ∧ ρ (β y x) = c := by
    intro x π y ρ c h
    simp only [f] at h
    split at h
    case isFalse => simp at h
    case isTrue h' =>
      have hc := Option.some.inj h
      refine ⟨h'.1, h'.2, hc, ?_⟩
      rw [h'.2, ← (hσ x y h'.1).1, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
        Equiv.symm_apply_apply, hc]
  have back : ∀ x y (π ρ : Equiv.Perm (Fin t)), ρ = π * (σ x y)⁻¹ → π = ρ * σ x y := by
    intro x y π ρ h; rw [h, inv_mul_cancel_right]
  have pL : ∀ v w w' c, f v w = some c → f v w' = some c → w = w' := by
    rintro ⟨x, π⟩ ⟨y, ρ⟩ ⟨z, ρ'⟩ c h1 h2
    obtain ⟨e1, r1, c1, -⟩ := key _ _ _ _ _ h1
    obtain ⟨e2, r2, c2, -⟩ := key _ _ _ _ _ h2
    obtain rfl : y = z := hα x y z e1 e2 (π.injective (c1.trans c2.symm))
    rw [r1, r2]
  have pR : ∀ v w v' c, f v w = some c → f v' w = some c → v = v' := by
    rintro ⟨x, π⟩ ⟨y, ρ⟩ ⟨z, π'⟩ c h1 h2
    obtain ⟨e1, r1, -, c1⟩ := key _ _ _ _ _ h1
    obtain ⟨e2, r2, -, c2⟩ := key _ _ _ _ _ h2
    obtain rfl : x = z := hβ y x z e1 e2 (ρ.injective (c1.trans c2.symm))
    rw [back _ _ _ _ r1, back _ _ _ _ r2]
  -- if the color of one edge at a vertex occurs across another, the latter points to it
  have arrowL : ∀ v w w' v' a, ∀ b, f v w = some b → f v w' = some a → f v' w = some a →
      a ≠ b → aL v.1 w.1 w'.1 := by
    rintro ⟨x, π⟩ ⟨y, ρ⟩ ⟨z, ρ'⟩ ⟨x', π'⟩ a b h1 h2 h3 hab
    obtain ⟨e1, r1, c1, -⟩ := key _ _ _ _ _ h1
    obtain ⟨e2, -, c2, -⟩ := key _ _ _ _ _ h2
    obtain ⟨e3, -, -, c3⟩ := key _ _ _ _ _ h3
    have hzy : z ≠ y := by
      rintro rfl; exact hab (c2.symm.trans c1)
    have h : σ x y (α x z) = β y x' := by
      apply ρ.injective
      rw [c3, r1, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply, c2]
    exact ((hσ x y e1).2.1 z x' e2 e3 hzy h).1
  have arrowR : ∀ v w v' w' a, ∀ b, f v w = some b → f v' w = some a → f v w' = some a →
      a ≠ b → aR w.1 v.1 v'.1 := by
    rintro ⟨x, π⟩ ⟨y, ρ⟩ ⟨x', π'⟩ ⟨z, ρ'⟩ a b h1 h2 h3 hab
    obtain ⟨e1, r1, c1, -⟩ := key _ _ _ _ _ h1
    obtain ⟨e2, -, -, c2⟩ := key _ _ _ _ _ h2
    obtain ⟨e3, -, c3, -⟩ := key _ _ _ _ _ h3
    have hzy : z ≠ y := by
      rintro rfl; exact hab (c3.symm.trans c1)
    have h : σ x y (α x z) = β y x' := by
      apply ρ.injective
      rw [c2, r1, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply, c3]
    exact ((hσ x y e1).2.1 z x' e3 e2 hzy h).2
  have mk : ∀ x y (π : Equiv.Perm (Fin t)), E x y →
      f (x, π) (y, π * (σ x y)⁻¹) = some (π (α x y)) := by
    intro x y π h; simp [f, h]
  have mk' : ∀ x y (ρ : Equiv.Perm (Fin t)), E x y →
      f (x, ρ * σ x y) (y, ρ) = some (ρ (β y x)) := by
    intro x y ρ h
    have := mk x y (ρ * σ x y) h
    rwa [mul_inv_cancel_right, Equiv.Perm.mul_apply, (hσ x y h).1] at this
  refine ⟨f, ⟨pL, pR, ?_, ?_⟩, fun c => ?_, ?_, ?_, ?_, ?_⟩
  · intro v₀ v₁ v₂ w₀ w₁ a b hab h1 h2 h3 h4
    have q1 := arrowL v₁ w₀ w₁ v₀ a b h2 h3 h1 hab
    have q2 := arrowL v₁ w₁ w₀ v₂ b a h3 h2 h4 hab.symm
    exact asymL _ _ _ (key _ _ _ _ _ h2).1 (key _ _ _ _ _ h3).1 q1 q2
  · intro w₀ w₁ w₂ v₀ v₁ a b hab h1 h2 h3 h4
    have q1 := arrowR v₀ w₁ v₁ w₀ a b h2 h3 h1 hab
    have q2 := arrowR v₁ w₁ v₀ w₂ b a h3 h2 h4 hab.symm
    exact asymR _ _ _ (key _ _ _ _ _ h2).1 (key _ _ _ _ _ h3).1 q1 q2
  · have hc : classSize f c = ∑ e ∈ univ.filter (fun e : L × R => E e.1 e.2),
        (univ.filter fun π : Equiv.Perm (Fin t) => π (α e.1 e.2) = c).card := by
      rw [← card_sigma]
      unfold classSize
      symm
      refine card_bij (fun q _ => ((q.1.1, q.2), (q.1.2, q.2 * (σ q.1.1 q.1.2)⁻¹)))
        (fun q hq => ?_) (fun q _ q' _ e => ?_) (fun e he => ?_)
      · simp only [mem_sigma, mem_filter, mem_univ, true_and] at hq
        simp [f, hq]
      · simp only [Prod.mk.injEq] at e
        obtain ⟨⟨x, y⟩, π⟩ := q
        obtain ⟨⟨x', y'⟩, π'⟩ := q'
        obtain ⟨⟨rfl, rfl⟩, rfl, -⟩ := e
        rfl
      · obtain ⟨⟨x, π⟩, ⟨y, ρ⟩⟩ := e
        simp only [mem_filter, mem_univ, true_and] at he
        obtain ⟨h1, h2, h3, -⟩ := key _ _ _ _ _ he
        exact ⟨⟨(x, y), π⟩, by simp [h1, h3], by simp [h2]⟩
    rw [hc, sum_mul, sum_congr rfl fun e _ => card_perm_apply (α e.1 e.2) c, sum_const,
      smul_eq_mul]
  · rintro ⟨x, π⟩
    symm
    refine card_bij (fun y _ => (y, π * (σ x y)⁻¹)) (fun y hy => ?_)
      (fun y _ z _ e => (Prod.mk.inj e).1) (fun w hw => ?_)
    · rw [mem_filter] at hy ⊢
      exact ⟨mem_univ _, by rw [mk x y π hy.2]; rfl⟩
    · obtain ⟨y, ρ⟩ := w
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hw).2
      obtain ⟨h1, h2, -⟩ := key _ _ _ _ _ hc
      exact ⟨y, mem_filter.2 ⟨mem_univ _, h1⟩, by rw [h2]⟩
  · rintro ⟨y, ρ⟩
    symm
    refine card_bij (fun x _ => (x, ρ * σ x y)) (fun x hx => ?_)
      (fun x _ z _ e => (Prod.mk.inj e).1) (fun v hv => ?_)
    · rw [mem_filter] at hx ⊢
      exact ⟨mem_univ _, by rw [mk' x y ρ hx.2]; rfl⟩
    · obtain ⟨x, π⟩ := v
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hv).2
      obtain ⟨h1, h2, -⟩ := key _ _ _ _ _ hc
      exact ⟨x, mem_filter.2 ⟨mem_univ _, h1⟩, by rw [back _ _ _ _ h2]⟩
  · intro v w w' a b h1 h2 hab
    refine ⟨fun ⟨v', h3⟩ => arrowL v w w' v' a b h1 h2 h3 hab, fun h => ?_⟩
    obtain ⟨x, π⟩ := v
    obtain ⟨y, ρ⟩ := w
    obtain ⟨z, ρ'⟩ := w'
    obtain ⟨e1, r1, -⟩ := key _ _ _ _ _ h1
    obtain ⟨e2, -, c2, -⟩ := key _ _ _ _ _ h2
    obtain ⟨x', hx', e⟩ := (hσ x y e1).2.2.1 z e2 h
    refine ⟨(x', ρ * σ x' y), ?_⟩
    rw [mk' x' y ρ hx', ← e, r1, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
      Equiv.symm_apply_apply, c2]
  · intro v w v' a b h1 h2 hab
    refine ⟨fun ⟨w', h3⟩ => arrowR v w v' w' a b h1 h2 h3 hab, fun h => ?_⟩
    obtain ⟨x, π⟩ := v
    obtain ⟨y, ρ⟩ := w
    obtain ⟨x', π'⟩ := v'
    obtain ⟨e1, r1, -⟩ := key _ _ _ _ _ h1
    obtain ⟨e2, -, -, c2⟩ := key _ _ _ _ _ h2
    obtain ⟨z, hz, e⟩ := (hσ x y e1).2.2.2 x' e2 h
    refine ⟨(z, π * (σ x z)⁻¹), ?_⟩
    rw [mk x z π hz, back _ _ _ _ r1, Equiv.Perm.mul_apply, e, c2]

/-! ## The upper bound -/

section Upper

variable {L R C : Type*} [Fintype L] [Fintype R] [Fintype C] [DecidableEq C]

/-- The colors at a vertex of the first part. -/
def colorsAt (f : Table L R C) (x : L) : Finset C :=
  univ.filter fun a => ∃ y, f x y = some a

/-- The degree of a vertex of the first part. -/
def degree (f : Table L R C) (x : L) : ℕ :=
  (univ.filter fun y => (f x y).isSome).card

omit [Fintype L] in
lemma card_colorsAt {f : Table L R C} (hf : AColoring f) (x : L) :
    (colorsAt f x).card = degree f x := by
  symm
  unfold degree
  refine card_bij (fun y hy => (f x y).get (mem_filter.1 hy).2) (fun y hy => ?_)
    (fun y hy z hz e => ?_) (fun a ha => ?_)
  · exact mem_filter.2 ⟨mem_univ _, y, (Option.some_get _).symm⟩
  · refine hf.1 x y z ((f x y).get (mem_filter.1 hy).2) (Option.some_get _).symm ?_
    rw [e]; exact (Option.some_get _).symm
  · obtain ⟨y, hy⟩ := (mem_filter.1 ha).2
    exact ⟨y, by simp [hy], by simp [hy]⟩

/-- The arrows at the vertices of the first part: each edge `xy` sends at least
`|S x ∩ S y| - 1` of them, and no pair of edges at `x` carries two. -/
private lemma arrow_count {f : Table L R C} (hf : AColoring f) :
    2 * ∑ x, ∑ y ∈ univ.filter (fun y => (f x y).isSome),
        ((colorsAt f x ∩ colorsAt (fun y x => f x y) y).card - 1) ≤
      ∑ x, degree f x * (degree f x - 1) := by
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  set T := fun y => colorsAt (fun y x => f x y) y with hT
  -- the arrows at `x`, as ordered pairs of colors
  set A := (colorsAt f x).offDiag.filter
    (fun p => ∃ y, f x y = some p.1 ∧ p.2 ∈ T y) with hA
  have hle : ∑ y ∈ univ.filter (fun y => (f x y).isSome),
      ((colorsAt f x ∩ T y).card - 1) ≤ A.card := by
    set N := univ.filter (fun y => (f x y).isSome) with hN
    have hc : ∀ y ∈ N, ∃ a, f x y = some a := fun y hy =>
      Option.isSome_iff_exists.1 (mem_filter.1 hy).2
    have : ∑ y ∈ N, ((colorsAt f x ∩ T y).card - 1) =
        (N.sigma fun y => (colorsAt f x ∩ T y).filter fun b => f x y ≠ some b).card := by
      rw [card_sigma]
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨a, ha⟩ := hc y hy
      have hmem : a ∈ colorsAt f x ∩ T y := by
        simp only [hT, colorsAt, mem_inter, mem_filter, mem_univ, true_and]
        exact ⟨⟨y, ha⟩, x, ha⟩
      rw [← card_erase_of_mem hmem]
      congr 1
      ext b
      rw [mem_erase, mem_filter, ha, Ne, Ne, Option.some.injEq, and_comm,
        eq_comm (a := b)]
    rw [this]
    refine card_le_card_of_injOn (fun q => (((f x q.1).getD q.2), q.2)) (fun q hq => ?_)
      (fun q hq q' hq' e => ?_)
    · obtain ⟨y, b⟩ := q
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter] at hq
      obtain ⟨hy, hb, hne⟩ := hq
      obtain ⟨a, ha⟩ := hc y hy
      rw [mem_inter] at hb
      simp only [hA, ha, Option.getD_some, mem_coe, mem_filter, mem_offDiag]
      refine ⟨⟨?_, hb.1, fun h => hne (h ▸ ha)⟩, y, ha, hb.2⟩
      simp only [colorsAt, mem_filter, mem_univ, true_and]
      exact ⟨y, ha⟩
    · obtain ⟨y, b⟩ := q
      obtain ⟨y', b'⟩ := q'
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe] at hq hq'
      obtain ⟨a, ha⟩ := hc y hq.1
      obtain ⟨a', ha'⟩ := hc y' hq'.1
      simp only [ha, ha', Option.getD_some, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain rfl := hf.1 x y y' a ha ha'
      rfl
  have hone : ∀ p ∈ A, p.swap ∉ A := by
    rintro ⟨a, b⟩ h h'
    simp only [hA, hT, colorsAt, mem_filter, mem_offDiag, mem_univ, true_and,
      Prod.swap_prod_mk] at h h'
    obtain ⟨⟨-, -, hab⟩, y, hy, x₁, hx₁⟩ := h
    obtain ⟨-, z, hz, x₂, hx₂⟩ := h'
    exact hf.2.2.1 x₁ x x₂ y z b a hab.symm hx₁ hy hz hx₂
  have h2 : 2 * A.card ≤ (colorsAt f x).offDiag.card := by
    have hdis : Disjoint A (A.image Prod.swap) := by
      rw [disjoint_left]
      intro p hp h
      obtain ⟨q, hq, rfl⟩ := mem_image.1 h
      exact hone q hq hp
    have hsub : A ∪ A.image Prod.swap ⊆ (colorsAt f x).offDiag := by
      refine union_subset (filter_subset _ _) fun p hp => ?_
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
      have := mem_offDiag.1 (mem_filter.1 hq).1
      exact mem_offDiag.2 ⟨this.2.1, this.1, this.2.2.symm⟩
    have := card_le_card hsub
    rw [card_union_of_disjoint hdis, card_image_of_injective _ Prod.swap_injective] at this
    omega
  rw [offDiag_card, card_colorsAt hf] at h2
  rw [Nat.mul_sub_one]
  change 2 * ∑ y ∈ univ.filter (fun y => (f x y).isSome),
    ((colorsAt f x ∩ T y).card - 1) ≤ _
  omega

/-- The moment bound: in an A-coloring with `t` colors the degrees satisfy
`3 ∑ d² ≤ (2t + 1) ∑ d`, both sums over all vertices. -/
theorem moment_bound {f : Table L R C} (hf : AColoring f) :
    3 * (∑ x, degree f x ^ 2 + ∑ y, degree (fun y x => f x y) y ^ 2) ≤
      (2 * Fintype.card C + 1) *
        (∑ x, degree f x + ∑ y, degree (fun y x => f x y) y) := by
  set g : Table R L C := fun y x => f x y with hg
  have hg' : AColoring g := ⟨fun y x z a h1 h2 => hf.2.1 x y z a h1 h2,
    fun y x z a h1 h2 => hf.1 x y z a h1 h2, hf.2.2.2, hf.2.2.1⟩
  set t := Fintype.card C
  set E := univ.filter (fun e : L × R => (f e.1 e.2).isSome) with hE
  have sumL : ∀ F : L → R → ℕ,
      ∑ e ∈ E, F e.1 e.2 = ∑ x, ∑ y ∈ univ.filter (fun y => (f x y).isSome), F x y := by
    intro F
    rw [hE, sum_filter, Fintype.sum_prod_type]
    exact sum_congr rfl fun x _ => (sum_filter _ _).symm
  have sumR : ∀ F : L → R → ℕ,
      ∑ e ∈ E, F e.1 e.2 = ∑ y, ∑ x ∈ univ.filter (fun x => (g y x).isSome), F x y := by
    intro F
    rw [hE, sum_filter, Fintype.sum_prod_type, sum_comm]
    exact sum_congr rfl fun y _ => (sum_filter _ _).symm
  have dL : ∑ e ∈ E, degree f e.1 = ∑ x, degree f x ^ 2 := by
    rw [sumL fun x _ => degree f x]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_const, smul_eq_mul, sq]; rfl
  have dR : ∑ e ∈ E, degree g e.2 = ∑ y, degree g y ^ 2 := by
    rw [sumR fun _ y => degree g y]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_const, smul_eq_mul, sq]; rfl
  have cL : E.card = ∑ x, degree f x := by
    rw [card_eq_sum_ones, sumL fun _ _ => 1]
    exact sum_congr rfl fun x _ => (card_eq_sum_ones _).symm
  have cR : E.card = ∑ y, degree g y := by
    rw [card_eq_sum_ones, sumR fun _ _ => 1]
    exact sum_congr rfl fun y _ => (card_eq_sum_ones _).symm
  set I := fun e : L × R => (colorsAt f e.1 ∩ colorsAt g e.2).card - 1 with hI
  have oL : 2 * ∑ e ∈ E, I e ≤ ∑ x, degree f x * (degree f x - 1) := by
    rw [sumL fun x y => I (x, y)]
    exact arrow_count hf
  have oR : 2 * ∑ e ∈ E, I e ≤ ∑ y, degree g y * (degree g y - 1) := by
    rw [sumR fun x y => I (x, y)]
    have := arrow_count hg'
    refine le_of_eq_of_le ?_ this
    congr 1
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    simp only [hI, inter_comm]
    rfl
  have low : ∑ e ∈ E, (degree f e.1 + degree g e.2) ≤ ∑ e ∈ E, (I e + (t + 1)) := by
    refine sum_le_sum fun e he => ?_
    have h1 := card_union_add_card_inter (colorsAt f e.1) (colorsAt g e.2)
    have h2 := card_le_univ (colorsAt f e.1 ∪ colorsAt g e.2)
    have h3 : 0 < (colorsAt f e.1 ∩ colorsAt g e.2).card := by
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (mem_filter.1 he).2
      refine card_pos.2 ⟨a, mem_inter.2 ⟨?_, ?_⟩⟩
      · exact mem_filter.2 ⟨mem_univ _, e.2, ha⟩
      · exact mem_filter.2 ⟨mem_univ _, e.1, ha⟩
    rw [card_colorsAt hf, card_colorsAt hg'] at h1
    simp only [hI]
    omega
  rw [sum_add_distrib, sum_add_distrib, dL, dR, sum_const, smul_eq_mul] at low
  have sq' : ∀ d : ℕ, d * (d - 1) + d = d ^ 2 := by
    intro d
    cases d with
    | zero => rfl
    | succ n => simp; ring
  have sL : ∑ x, degree f x * (degree f x - 1) + ∑ x, degree f x = ∑ x, degree f x ^ 2 := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => sq' _
  have sR : ∑ y, degree g y * (degree g y - 1) + ∑ y, degree g y = ∑ y, degree g y ^ 2 := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => sq' _
  rw [← cL] at sL ⊢
  rw [← cR] at sR ⊢
  nlinarith

/-- The moment bound at an integer `a`, for color classes of size `r`. -/
theorem class_size_bound {N t r : ℕ} {f : Table (Fin N) (Fin N) (Fin t)} (hf : AColoring f)
    (hr : ∀ a, classSize f a = r) (a : ℤ) :
    (r : ℤ) * t * (6 * a + 3 - (2 * t + 1)) ≤ 3 * N * (a * (a + 1)) := by
  set g : Table (Fin N) (Fin N) (Fin t) := fun y x => f x y with hg
  have hE : (univ.filter (fun e : Fin N × Fin N => (f e.1 e.2).isSome)).card = t * r := by
    rw [card_eq_sum_card_fiberwise (t := univ.image some)
      (f := fun e : Fin N × Fin N => f e.1 e.2)]
    · rw [sum_image (fun _ _ _ _ h => Option.some.inj h)]
      have : ∀ c : Fin t, ((univ.filter (fun e : Fin N × Fin N => (f e.1 e.2).isSome)).filter
          fun e => f e.1 e.2 = some c).card = r := by
        intro c
        rw [← hr c, classSize, filter_filter]
        congr 1
        refine filter_congr fun e _ => ⟨fun h => h.2, fun h => ⟨by simp [h], h⟩⟩
      simp [this]
    · intro e he
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at he
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 he
      simp [hc]
  have cL : ∑ x, degree f x = t * r := by
    rw [← hE, card_filter, Fintype.sum_prod_type]
    exact sum_congr rfl fun x _ => card_filter _ _
  have cR : ∑ y, degree g y = t * r := by
    rw [← hE, card_filter, Fintype.sum_prod_type, sum_comm]
    exact sum_congr rfl fun x _ => card_filter _ _
  have hm := moment_bound hf
  rw [Fintype.card_fin, ← hg, cL, cR] at hm
  have key : ∀ h : Fin N → ℕ, (2 * a + 1) * (∑ x, (h x : ℤ)) - N * (a * (a + 1)) ≤
      ∑ x, (h x : ℤ) ^ 2 := by
    intro h
    have : ∑ x, ((2 * a + 1) * (h x : ℤ) - a * (a + 1)) ≤ ∑ x, (h x : ℤ) ^ 2 := by
      refine sum_le_sum fun x _ => ?_
      have : 0 ≤ ((h x : ℤ) - a) * ((h x : ℤ) - a - 1) := by
        rcases le_or_gt ((h x : ℤ)) a with h' | h'
        · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
        · exact mul_nonneg (by omega) (by omega)
      nlinarith
    rwa [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at this
  have k1 := key (degree f)
  have k2 := key (degree g)
  have cLz : (∑ x, (degree f x : ℤ)) = t * r := by exact_mod_cast cL
  have cRz : (∑ x, (degree g x : ℤ)) = t * r := by exact_mod_cast cR
  have hmz : (3 : ℤ) * (∑ x, (degree f x : ℤ) ^ 2 + ∑ y, (degree g y : ℤ) ^ 2) ≤
      (2 * t + 1) * (t * r + t * r) := by exact_mod_cast hm
  rw [cLz] at k1
  rw [cRz] at k2
  nlinarith

end Upper

/-- No A-coloring with `t ≥ 1` equal color classes exceeds `optimum t`. -/
theorem ratio_le_optimum {N t r : ℕ} (hN : 0 < N) (ht : 0 < t)
    {f : Table (Fin N) (Fin N) (Fin t)} (hf : AColoring f) (hr : ∀ a, classSize f a = r) :
    (r : ℚ) / N ≤ optimum t := by
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  obtain ⟨s, rfl | rfl | rfl⟩ := exists_residue t
  · have h := class_size_bound hf hr (2 * s)
    push_cast at h
    have hs : (0 : ℤ) < s := by exact_mod_cast (show 0 < s by omega)
    have : (r : ℤ) * (3 * s + 1) ≤ (2 * s + 1) * N := by
      refine le_of_mul_le_mul_left ?_ (show (0 : ℤ) < 6 * s by positivity)
      nlinarith
    rw [optimum_three_mul, div_le_div_iff₀ hN' (by positivity)]
    exact_mod_cast this
  · have h := class_size_bound hf hr (2 * s + 1)
    push_cast at h
    have : (r : ℤ) * (3 * s + 1) ≤ (2 * s + 1) * N := by
      refine le_of_mul_le_mul_left ?_ (show (0 : ℤ) < 6 * (s + 1) by positivity)
      nlinarith
    rw [optimum_three_mul_add_one, div_le_div_iff₀ hN' (by positivity)]
    exact_mod_cast this
  · have h := class_size_bound hf hr (2 * s + 1)
    push_cast at h
    have : (r : ℤ) * (3 * s + 2) ^ 2 ≤ 3 * (s + 1) * (2 * s + 1) * N := by
      refine le_of_mul_le_mul_left ?_ (show (0 : ℤ) < 2 by norm_num)
      nlinarith
    rw [optimum_three_mul_add_two, div_le_div_iff₀ hN' (by positivity)]
    exact_mod_cast this

/-! ## The base graphs -/

/-- A graph without four-cycles with an A-coloring whose `t` classes have equal size
`r = q N`, with `N` vertices in each part. -/
def Attains (t : ℕ) (q : ℚ) : Prop :=
  ∃ N r : ℕ, 0 < N ∧ 0 < r ∧ q = (r : ℚ) / N ∧ Realizes t N r

/-- A tournament cover followed by the shift lift. -/
lemma attains_of_tournaments {L R : Type} [Fintype L] [Fintype R] [DecidableEq L]
    [DecidableEq R] {t n m : ℕ} (ht : 0 < t) (hn : 0 < n) (hm : 0 < m)
    (hL : Fintype.card L = n) (hR : Fintype.card R = n)
    (E : L → R → Prop) [∀ x y, Decidable (E x y)]
    (hE : (univ.filter fun e : L × R => E e.1 e.2).card = m)
    (aL : L → R → R → Prop) (aR : R → L → L → Prop)
    [∀ x y z, Decidable (aL x y z)] [∀ y x z, Decidable (aR y x z)]
    (hdL : ∀ x, (univ.filter fun y => E x y).card ≤ t)
    (hdR : ∀ y, (univ.filter fun x => E x y).card ≤ t)
    (asymL : ∀ x y z, E x y → E x z → aL x y z → ¬ aL x z y)
    (asymR : ∀ y x z, E x y → E z y → aR y x z → ¬ aR y z x)
    (outL : ∀ x y, E x y → (univ.filter fun z => E x z ∧ aL x y z).card + t + 1 =
      (univ.filter fun z => E x z).card + (univ.filter fun w => E w y).card)
    (outR : ∀ x y, E x y → (univ.filter fun w => E w y ∧ aR y x w).card + t + 1 =
      (univ.filter fun z => E x z).card + (univ.filter fun w => E w y).card) :
    Attains t ((m : ℚ) / (n * t)) := by
  obtain ⟨f, hf, hsize, -⟩ :=
    tournament_cover ht E aL aR hdL hdR asymL asymR outL outR
  -- every class has `m (t-1)!` edges
  have hfac : t.factorial = t * (t - 1).factorial := (Nat.mul_factorial_pred ht.ne').symm
  have hsize' : ∀ c, classSize f c = m * (t - 1).factorial := by
    intro c
    refine Nat.eq_of_mul_eq_mul_right ht ?_
    rw [hsize c, hE, hfac]; ring
  have hcard : ∀ (V : Type) [Fintype V], Fintype.card V = n →
      Fintype.card (V × Equiv.Perm (Fin t)) = n * t.factorial := by
    intro V _ h
    rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, h]
  obtain ⟨p, hp, hpr⟩ := Nat.exists_infinite_primes (n * t.factorial)
  have : Fact p.Prime := ⟨hpr⟩
  have : NeZero p := ⟨hpr.ne_zero⟩
  have inj : ∀ (V : Type) [Fintype V], Fintype.card V = n * t.factorial →
      ∃ lam : V → ZMod p, Function.Injective lam := by
    intro V _ h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := V) (β := ZMod p)
      (by rw [ZMod.card, h]; exact hp)
    exact ⟨e, e.injective⟩
  obtain ⟨lam, hlam⟩ := inj _ (hcard L hL)
  obtain ⟨mu, hmu⟩ := inj _ (hcard R hR)
  obtain ⟨hg, hgs⟩ := shift_lift f lam mu hlam hmu hf
  have hpos : 0 < n * t.factorial * p :=
    Nat.mul_pos (Nat.mul_pos hn (Nat.factorial_pos t)) hpr.pos
  refine ⟨n * t.factorial * p, m * (t - 1).factorial * p, hpos,
    Nat.mul_pos (Nat.mul_pos hm (Nat.factorial_pos _)) hpr.pos, ?_, ?_⟩
  · have h1 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have h2 : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
    have h3 : (p : ℚ) ≠ 0 := by exact_mod_cast hpr.ne_zero
    have h4 : ((t - 1).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    rw [hfac]
    push_cast
    field_simp
  · refine realizes_of_table _ hg ?_ ?_ fun a => ?_
    · rw [Fintype.card_prod, hcard L hL, ZMod.card]
    · rw [Fintype.card_prod, hcard R hR, ZMod.card]
    · rw [hgs a, hsize' a]

/-- The cyclic tournament: `u` points to the next `k` residues. -/
private def Cyc (m k : ℕ) (u v : ZMod m) : Prop := 1 ≤ (v - u).val ∧ (v - u).val ≤ k

private instance (m k : ℕ) (u v : ZMod m) : Decidable (Cyc m k u v) :=
  inferInstanceAs (Decidable (_ ∧ _))

private lemma cyc_asymm {k : ℕ} {u v : ZMod (2 * k + 1)} (h : Cyc (2 * k + 1) k u v) :
    ¬ Cyc (2 * k + 1) k v u := by
  intro h'
  have h0 : v - u ≠ 0 := by
    intro e
    have := h.1
    rw [e, ZMod.val_zero] at this
    omega
  have : NeZero (v - u) := ⟨h0⟩
  have e : (u - v).val = 2 * k + 1 - (v - u).val := by
    rw [← neg_sub v u, ZMod.val_neg_of_ne_zero]
  unfold Cyc at h h'
  omega

private lemma card_val_window (m a b : ℕ) [NeZero m] (hb : b < m) (u : ZMod m) :
    (univ.filter fun v : ZMod m => a ≤ (v - u).val ∧ (v - u).val ≤ b).card = b + 1 - a := by
  rw [← Nat.card_Icc a b]
  refine card_bij (fun v _ => (v - u).val) (fun v hv => ?_) (fun v _ w _ e => ?_)
    (fun i hi => ?_)
  · exact mem_Icc.2 (mem_filter.1 hv).2
  · exact sub_left_injective (ZMod.val_injective m e)
  · rw [mem_Icc] at hi
    have h : ((u + (i : ZMod m)) - u).val = i := by
      rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (by omega)]
    exact ⟨u + i, mem_filter.2 ⟨mem_univ _, by rw [h]; exact hi⟩, h⟩

private lemma card_cyc (k : ℕ) (u : ZMod (2 * k + 1)) :
    (univ.filter fun v => Cyc (2 * k + 1) k u v).card = k :=
  (card_val_window (2 * k + 1) 1 k (by omega) u).trans (by omega)

/-- `t = 3s + 1`: the complete bipartite graph with `2s + 1` vertices in each part. -/
lemma attains_one (s : ℕ) : Attains (3 * s + 1) ((2 * s + 1 : ℚ) / (3 * s + 1)) := by
  have h := attains_of_tournaments (L := ZMod (2 * s + 1)) (R := ZMod (2 * s + 1))
    (t := 3 * s + 1) (n := 2 * s + 1) (m := (2 * s + 1) * (2 * s + 1))
    (by omega) (by omega) (Nat.mul_pos (by omega) (by omega)) (ZMod.card _) (ZMod.card _)
    (fun _ _ => True) (by simp [ZMod.card])
    (fun _ y z => Cyc (2 * s + 1) s y z) (fun _ x z => Cyc (2 * s + 1) s x z)
    (fun _ => by simp [ZMod.card]; omega) (fun _ => by simp [ZMod.card]; omega)
    (fun _ _ _ _ _ h => cyc_asymm h) (fun _ _ _ _ _ h => cyc_asymm h)
    (fun _ y _ => by
      simp only [true_and, filter_true, card_univ, ZMod.card, card_cyc]; omega)
    (fun x _ _ => by
      simp only [true_and, filter_true, card_univ, ZMod.card, card_cyc]; omega)
  convert h using 1
  have : (2 * (s : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

/-- `t = 3s`: delete one color class from the construction with `3s + 1` colors. -/
lemma attains_zero (s : ℕ) : Attains (3 * s) ((2 * s + 1 : ℚ) / (3 * s + 1)) := by
  obtain ⟨N, r, hN, hr, hq, h⟩ := attains_one s
  exact ⟨N, r, hN, hr, hq, h.dropColor⟩

namespace Two

/-- `2s + 1` high vertices and `s + 1` low vertices. -/
abbrev V (s : ℕ) := ZMod (2 * s + 1) ⊕ Fin (s + 1)

/-- All high-low edges, the cyclic shifts `0, …, s` between the high sets, no low-low
edge. -/
def E (s : ℕ) : V s → V s → Prop
  | .inl h, .inl h' => (h' - h).val ≤ s
  | .inl _, .inr _ => True
  | .inr _, .inl _ => True
  | .inr _, .inr _ => False

instance (s : ℕ) : DecidableRel (E s)
  | .inl h, .inl h' => inferInstanceAs (Decidable ((h' - h).val ≤ s))
  | .inl _, .inr _ => inferInstanceAs (Decidable True)
  | .inr _, .inl _ => inferInstanceAs (Decidable True)
  | .inr _, .inr _ => inferInstanceAs (Decidable False)

/-- The neighbors of a high vertex as the nonzero residues mod `2s + 3`: `1, …, s + 1`
for the high neighbors, `s + 2, …, 2s + 2` for the low ones. -/
def label {s : ℕ} (d : ZMod (2 * s + 1) → ℕ) : V s → ZMod (2 * s + 3)
  | .inl h => ((d h + 1 : ℕ) : ZMod (2 * s + 3))
  | .inr i => ((s + 2 + i.val : ℕ) : ZMod (2 * s + 3))

/-- The tournament at a high vertex whose high neighbors are at offsets `d`, and at a low
vertex. -/
def arr (s : ℕ) (d : ZMod (2 * s + 1) → ZMod (2 * s + 1) → ℕ) :
    V s → V s → V s → Prop
  | .inl x, y, z => Cyc (2 * s + 3) (s + 1) (label (d x) y) (label (d x) z)
  | .inr _, .inl y, .inl z => Cyc (2 * s + 1) s y z
  | .inr _, _, _ => False

instance (s : ℕ) (d : ZMod (2 * s + 1) → ZMod (2 * s + 1) → ℕ) (x y z : V s) :
    Decidable (arr s d x y z) :=
  match x, y, z with
  | .inl x, y, z =>
    inferInstanceAs (Decidable (Cyc (2 * s + 3) (s + 1) (label (d x) y) (label (d x) z)))
  | .inr _, .inl y, .inl z => inferInstanceAs (Decidable (Cyc (2 * s + 1) s y z))
  | .inr _, .inl _, .inr _ => inferInstanceAs (Decidable False)
  | .inr _, .inr _, _ => inferInstanceAs (Decidable False)

private lemma cyc_asymm' {s : ℕ} {u v : ZMod (2 * s + 3)}
    (h : Cyc (2 * s + 3) (s + 1) u v) : ¬ Cyc (2 * s + 3) (s + 1) v u :=
  cyc_asymm (k := s + 1) h

/-- The conditions at the vertices of one part. `nb x y` says that `y` is a neighbor of
`x`, and `d x h` is the offset of the high neighbor `h` of the high vertex `x`. -/
structure Side (s : ℕ) (nb : V s → V s → Prop) [DecidableRel nb]
    (d : ZMod (2 * s + 1) → ZMod (2 * s + 1) → ℕ) : Prop where
  hl : ∀ x i, nb (.inl x) (.inr i)
  lh : ∀ i h, nb (.inr i) (.inl h)
  ll : ∀ i j, ¬ nb (.inr i) (.inr j)
  inj : ∀ x, Set.InjOn (d x) {h | nb (.inl x) (.inl h)}
  le : ∀ x h, nb (.inl x) (.inl h) → d x h ≤ s
  card : ∀ x, (univ.filter fun h => nb (.inl x) (.inl h)).card = s + 1

variable {s : ℕ} {nb : V s → V s → Prop} [DecidableRel nb]
  {d : ZMod (2 * s + 1) → ZMod (2 * s + 1) → ℕ}

private lemma card_split (p : V s → Prop) [DecidablePred p] :
    (univ.filter p).card = (univ.filter fun h => p (.inl h)).card +
      (univ.filter fun i => p (.inr i)).card := by
  rw [card_filter, Fintype.sum_sum_type, ← card_filter, ← card_filter]

lemma Side.degree_low (S : Side s nb d) (i : Fin (s + 1)) :
    (univ.filter fun y => nb (.inr i) y).card = 2 * s + 1 := by
  rw [card_split, filter_true_of_mem fun h _ => S.lh i h,
    filter_false_of_mem fun j _ => S.ll i j]
  simp [ZMod.card]

lemma Side.degree_high (S : Side s nb d) (x : ZMod (2 * s + 1)) :
    (univ.filter fun y => nb (.inl x) y).card = 2 * s + 2 := by
  rw [card_split, filter_true_of_mem fun i _ => S.hl x i, S.card x, card_univ,
    Fintype.card_fin]
  omega

private lemma val_label_high {h : ℕ} (hh : h ≤ s) :
    ((h + 1 : ℕ) : ZMod (2 * s + 3)).val = h + 1 :=
  ZMod.val_natCast_of_lt (by omega)

private lemma val_label_low (i : Fin (s + 1)) :
    ((s + 2 + i.val : ℕ) : ZMod (2 * s + 3)).val = s + 2 + i.val :=
  ZMod.val_natCast_of_lt (by have := i.isLt; omega)

/-- `label` maps the neighbors of a high vertex onto the nonzero residues. -/
private lemma Side.image_label (S : Side s nb d) (x : ZMod (2 * s + 1)) :
    Set.InjOn (label (d x)) (univ.filter fun y => nb (.inl x) y) ∧
      (univ.filter fun y => nb (.inl x) y).image (label (d x)) = univ.erase 0 := by
  have val_high : ∀ h, nb (.inl x) (.inl h) → (label (d x) (.inl h)).val = d x h + 1 :=
    fun h hh => val_label_high (S.le x h hh)
  have val_low : ∀ i, (label (d x) (.inr i)).val = s + 2 + i.val :=
    fun i => val_label_low i
  have inj : Set.InjOn (label (d x)) (univ.filter fun y => nb (.inl x) y) := by
    intro y hy z hz e
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy hz
    have ev := congrArg ZMod.val e
    rcases y with y | i <;> rcases z with z | j
    · rw [val_high y hy, val_high z hz] at ev
      rw [S.inj x hy hz (by omega)]
    · rw [val_high y hy, val_low] at ev
      have := S.le x y hy
      omega
    · rw [val_low, val_high z hz] at ev
      have := S.le x z hz
      omega
    · rw [val_low, val_low] at ev
      rw [Fin.ext (show i.val = j.val by omega)]
  refine ⟨inj, eq_of_subset_of_card_le (fun w hw => ?_) ?_⟩
  · obtain ⟨y, hy, rfl⟩ := mem_image.1 hw
    refine mem_erase.2 ⟨fun e => ?_, mem_univ _⟩
    have ev := congrArg ZMod.val e
    rw [ZMod.val_zero] at ev
    rcases y with y | i
    · rw [val_high y (mem_filter.1 hy).2] at ev
      omega
    · rw [val_low] at ev
      omega
  · rw [card_image_of_injOn inj, S.degree_high, card_erase_of_mem (mem_univ _), card_univ,
      ZMod.card]
    omega

/-- Outdegree at a high vertex: `s + 1` minus one if the deleted residue `0` was an
out-neighbor. -/
private lemma Side.out_high (S : Side s nb d) (x : ZMod (2 * s + 1)) (y : V s) :
    (univ.filter fun z => nb (.inl x) z ∧ arr s d (.inl x) y z).card +
      (if Cyc (2 * s + 3) (s + 1) (label (d x) y) 0 then 1 else 0) = s + 1 := by
  obtain ⟨inj, img⟩ := S.image_label x
  set u := label (d x) y with hu
  have h1 : (univ.filter fun z => nb (.inl x) z ∧ arr s d (.inl x) y z).card =
      ((univ.erase 0).filter fun w => Cyc (2 * s + 3) (s + 1) u w).card := by
    rw [← img, filter_image, card_image_of_injOn
      (inj.mono (coe_subset.2 (filter_subset _ _))), filter_filter]
    rfl
  have h2 : (univ.filter fun w => Cyc (2 * s + 3) (s + 1) u w).card = s + 1 :=
    card_cyc (s + 1) u
  rw [h1, filter_erase]
  split_ifs with h
  · have hm : (0 : ZMod (2 * s + 3)) ∈ univ.filter fun w => Cyc (2 * s + 3) (s + 1) u w :=
      mem_filter.2 ⟨mem_univ _, h⟩
    rw [card_erase_add_one hm, h2]
  · rw [erase_eq_of_notMem (fun hm => h (mem_filter.1 hm).2), h2]

private lemma points_to_zero {u : ZMod (2 * s + 3)} (hu : u ≠ 0) :
    Cyc (2 * s + 3) (s + 1) u 0 ↔ s + 2 ≤ u.val := by
  have : NeZero u := ⟨hu⟩
  have hlt := ZMod.val_lt u
  unfold Cyc
  rw [zero_sub, ZMod.val_neg_of_ne_zero]
  omega

/-- The outdegree condition (1) at every vertex of one part, when the other part has the
degrees of the same construction. -/
lemma Side.out (S : Side s nb d) (x y : V s) (hy : nb x y) (dy : ℕ)
    (hh : ∀ h, y = .inl h → dy = 2 * s + 2) (hl : ∀ i, y = .inr i → dy = 2 * s + 1) :
    (univ.filter fun z => nb x z ∧ arr s d x y z).card + (3 * s + 2) + 1 =
      (univ.filter fun z => nb x z).card + dy := by
  rcases x with x | j
  · have h := S.out_high x y
    rw [S.degree_high]
    rcases y with y | i
    · have hv : (label (d x) (.inl y)).val = d x y + 1 := val_label_high (S.le x y hy)
      have hne : label (d x) (.inl y) ≠ 0 := fun e => by
        rw [e, ZMod.val_zero] at hv; omega
      rw [ite_eq_right (by rw [points_to_zero hne, hv]; have := S.le x y hy; omega)] at h
      rw [hh y rfl]
      omega
    · have hv : (label (d x) (.inr i)).val = s + 2 + i.val := val_label_low i
      have hne : label (d x) (.inr i) ≠ 0 := fun e => by
        rw [e, ZMod.val_zero] at hv; omega
      rw [ite_eq_left (by rw [points_to_zero hne, hv]; omega)] at h
      rw [hl i rfl]
      omega
  · rcases y with y | i
    swap
    · exact absurd hy (S.ll j i)
    have h : (univ.filter fun z => nb (.inr j) z ∧ arr s d (.inr j) (.inl y) z).card = s := by
      rw [card_split]
      have e1 : (univ.filter fun h => nb (.inr j) (.inl h) ∧
          arr s d (.inr j) (.inl y) (.inl h)) =
          univ.filter fun h => Cyc (2 * s + 1) s y h :=
        filter_congr fun h _ => ⟨fun h' => h'.2, fun h' => ⟨S.lh j h, h'⟩⟩
      have e2 : (univ.filter fun i => nb (.inr j) (.inr i) ∧
          arr s d (.inr j) (.inl y) (.inr i)) = ∅ :=
        filter_false_of_mem fun i _ h' => S.ll j i h'.1
      rw [e1, e2, card_cyc, card_empty, add_zero]
    rw [h, S.degree_low, hh y rfl]
    omega

lemma arr_asymm (x y z : V s) (h : arr s d x y z) :
    ¬ arr s d x z y := by
  rcases x with x | j
  · exact cyc_asymm' h
  · rcases y with y | i <;> rcases z with z | k
    · exact cyc_asymm (k := s) h
    all_goals exact h.elim

private lemma card_shift_right (u : ZMod (2 * s + 1)) :
    (univ.filter fun v : ZMod (2 * s + 1) => (v - u).val ≤ s).card = s + 1 := by
  have := card_val_window (2 * s + 1) 0 s (by omega) u
  simpa using this

private lemma card_shift_left (v : ZMod (2 * s + 1)) :
    (univ.filter fun u : ZMod (2 * s + 1) => (v - u).val ≤ s).card = s + 1 := by
  rw [← card_shift_right (-v)]
  refine card_equiv (Equiv.neg _) fun u => ?_
  simp only [mem_filter, mem_univ, true_and, Equiv.neg_apply]
  rw [show -u - -v = v - u by ring]

/-- Offsets at a high vertex of the first part. -/
def dL (s : ℕ) (x h : ZMod (2 * s + 1)) : ℕ := (h - x).val

/-- Offsets at a high vertex of the second part. -/
def dR (s : ℕ) (y h : ZMod (2 * s + 1)) : ℕ := (y - h).val

lemma sideL (s : ℕ) : Side s (E s) (dL s) where
  hl _ _ := trivial
  lh _ _ := trivial
  ll _ _ := id
  inj _ _ _ _ _ e := sub_left_injective (ZMod.val_injective _ e)
  le _ _ h := h
  card x := card_shift_right x

lemma sideR (s : ℕ) : Side s (fun y x => E s x y) (dR s) where
  hl _ _ := trivial
  lh _ _ := trivial
  ll _ _ := id
  inj _ _ _ _ _ e := sub_right_injective (ZMod.val_injective _ e)
  le _ _ h := h
  card y := card_shift_left y

end Two

/-- `t = 3s + 2`. -/
lemma attains_two (s : ℕ) :
    Attains (3 * s + 2) (3 * (s + 1) * (2 * s + 1) / (3 * s + 2) ^ 2 : ℚ) := by
  have SL := Two.sideL s
  have SR := Two.sideR s
  have hcard : Fintype.card (Two.V s) = 3 * s + 2 := by
    rw [Fintype.card_sum, ZMod.card, Fintype.card_fin]; omega
  have hedges : (univ.filter fun e : Two.V s × Two.V s => Two.E s e.1 e.2).card =
      3 * (s + 1) * (2 * s + 1) := by
    rw [card_filter, Fintype.sum_prod_type]
    simp only [← card_filter]
    rw [Fintype.sum_sum_type, sum_congr rfl fun x _ => SL.degree_high x,
      sum_congr rfl fun i _ => SL.degree_low i]
    simp only [sum_const, card_univ, ZMod.card, Fintype.card_fin, smul_eq_mul]
    ring
  have degL : ∀ x : Two.V s, (univ.filter fun y => Two.E s x y).card ≤ 3 * s + 2 := by
    rintro (x | i)
    · rw [SL.degree_high]; omega
    · rw [SL.degree_low]; omega
  have degR : ∀ y : Two.V s, (univ.filter fun x => Two.E s x y).card ≤ 3 * s + 2 := by
    rintro (y | i)
    · rw [SR.degree_high y]; omega
    · rw [SR.degree_low i]; omega
  have h := attains_of_tournaments (t := 3 * s + 2) (n := 3 * s + 2)
    (m := 3 * (s + 1) * (2 * s + 1)) (by omega) (by omega)
    (Nat.mul_pos (by omega) (by omega)) hcard hcard (Two.E s) hedges
    (Two.arr s (Two.dL s)) (Two.arr s (Two.dR s)) degL degR
    (fun x y z _ _ h => Two.arr_asymm x y z h) (fun y x z _ _ h => Two.arr_asymm y x z h)
    (fun x y h => SL.out x y h _
      (fun b e => by subst e; exact SR.degree_high b)
      (fun i e => by subst e; exact SR.degree_low i))
    (fun x y h => (SR.out y x h _
      (fun b e => by subst e; exact SL.degree_high b)
      (fun i e => by subst e; exact SL.degree_low i)).trans (add_comm _ _))
  convert h using 1
  push_cast
  ring

/-- Every `optimum t` is attained by a graph without four-cycles. -/
theorem attains_optimum (t : ℕ) (ht : 0 < t) : Attains t (optimum t) := by
  obtain ⟨s, rfl | rfl | rfl⟩ := exists_residue t
  · rw [optimum_three_mul]; exact attains_zero s
  · rw [optimum_three_mul_add_one]; exact attains_one s
  · rw [optimum_three_mul_add_two]; exact attains_two s

/-! ## The threshold and its consequences -/

lemma two_thirds_lt_optimum (t : ℕ) : 2 / 3 < optimum t := by
  obtain ⟨s, rfl | rfl | rfl⟩ := exists_residue t
  · rw [optimum_three_mul, div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  · rw [optimum_three_mul_add_one, div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  · rw [optimum_three_mul_add_two, div_lt_div_iff₀ (by norm_num) (by positivity)]
    have : (0 : ℚ) ≤ s := by positivity
    nlinarith

/-- The Gyárfás–Sárközy bound `(2t+1)/(3t)`. -/
lemma optimum_le (t : ℕ) (ht : 0 < t) : optimum t ≤ (2 * t + 1) / (3 * t) := by
  have ht' : (0 : ℚ) < t := by exact_mod_cast ht
  obtain ⟨s, rfl | rfl | rfl⟩ := exists_residue t
  · have hs : (0 : ℚ) < s := by exact_mod_cast (show 0 < s by omega)
    rw [optimum_three_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast; nlinarith
  · rw [optimum_three_mul_add_one, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast; nlinarith
  · have : (0 : ℚ) ≤ s := by positivity
    rw [optimum_three_mul_add_two, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast; nlinarith

/-- The bound is attained with equality for `t ≡ 1 (mod 3)`. -/
lemma optimum_eq_bound (s : ℕ) :
    optimum (3 * s + 1) = (2 * (3 * s + 1 : ℕ) + 1) / (3 * (3 * s + 1 : ℕ)) := by
  rw [optimum_three_mul_add_one, div_eq_div_iff (by positivity) (by positivity)]
  push_cast; ring

lemma optimum_small : optimum 2 = 3 / 4 ∧ optimum 3 = 3 / 4 ∧ optimum 4 = 3 / 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show 2 = 3 * 0 + 2 from rfl, optimum_three_mul_add_two]; norm_num
  · rw [show 3 = 3 * 1 from rfl, optimum_three_mul]; norm_num
  · rw [show 4 = 3 * 1 + 1 from rfl, optimum_three_mul_add_one]; norm_num

open Filter Topology in
/-- `c_t` tends to `2 / 3`. -/
theorem tendsto_optimum : Tendsto optimum atTop (𝓝 (2 / 3)) := by
  have hup : Tendsto (fun t : ℕ => (2 / 3 : ℚ) + 1 / t) atTop (𝓝 (2 / 3)) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℚ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun t => (two_thirds_lt_optimum t).le) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht' : (0 : ℚ) < t := by exact_mod_cast ht
  refine (optimum_le t ht).trans ?_
  rw [div_add_div _ _ (by norm_num) ht'.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- For each `t ≥ 1` and all large `m` there is a graph without four-cycles with `3m`
vertices in each part and an A-coloring with `t` classes of size `2m`. -/
theorem eventually_two_thirds (t : ℕ) (ht : 0 < t) :
    ∀ᶠ m in Filter.atTop, Realizes t (3 * m) (2 * m) := by
  obtain ⟨N, r, hN, hr, hq, h⟩ := attains_optimum t ht
  have hlt : 2 * N < 3 * r := by
    have h23 := two_thirds_lt_optimum t
    rw [hq, div_lt_div_iff₀ (by norm_num) (by exact_mod_cast hN)] at h23
    have : 2 * N < r * 3 := by exact_mod_cast h23
    omega
  refine Filter.eventually_atTop.2 ⟨r * N, fun m hm => ?_⟩
  set q := 3 * m / N
  have h1 : q * N ≤ 3 * m := Nat.div_mul_le_self _ _
  have h2 : 3 * m < q * N + N := Nat.lt_div_mul_add hN
  have h3 : 2 * m ≤ q * r := by
    refine Nat.le_of_mul_le_mul_right ?_ hN
    have a1 : (3 * m - N) * r ≤ q * N * r := Nat.mul_le_mul_right r (by omega)
    have a2 : m * (2 * N + 1) ≤ m * (3 * r) := Nat.mul_le_mul_left m hlt
    have a3 : N ≤ 3 * m := by
      have : N ≤ r * N := Nat.le_mul_of_pos_left N hr
      omega
    zify [a3] at a1 a2 hm ⊢
    nlinarith
  have := h.copies q (3 * m - q * N) (2 * m) h3
  rwa [Nat.add_sub_cancel' h1] at this

/-- Some number of colors tending to infinity is realized at `r = 2n/3`, `n = 3m`. -/
theorem exists_colors_tendsto :
    ∃ τ : ℕ → ℕ, Filter.Tendsto τ Filter.atTop Filter.atTop ∧
      ∀ᶠ m in Filter.atTop, Realizes (τ m) (3 * m) (2 * m) := by
  classical
  have h : ∀ t, ∃ M, ∀ m ≥ M, Realizes (t + 1) (3 * m) (2 * m) := fun t =>
    Filter.eventually_atTop.1 (eventually_two_thirds (t + 1) (Nat.succ_pos t))
  choose M hM using h
  let τ : ℕ → ℕ := fun m => Nat.findGreatest (fun t => M t ≤ m) m + 1
  refine ⟨τ, Filter.tendsto_atTop.2 fun k => ?_, Filter.eventually_atTop.2 ⟨M 0, fun m hm => ?_⟩⟩
  · filter_upwards [Filter.eventually_ge_atTop (max k (M k))] with m hm
    have : k ≤ Nat.findGreatest (fun t => M t ≤ m) m :=
      Nat.le_findGreatest (by omega) (show M k ≤ m by omega)
    simp only [τ]; omega
  · exact hM _ m (Nat.findGreatest_spec (P := fun t => M t ≤ m) (Nat.zero_le _) hm)

/-- The numbers of colors of a coloring satisfying `P` with `3m` vertices in each part
and all classes of size `2m`. -/
def colorCounts (P : ∀ n t : ℕ, Table (Fin n) (Fin n) (Fin t) → Prop) (m : ℕ) : Set ℕ :=
  {t | ∃ f : Table (Fin (3 * m)) (Fin (3 * m)) (Fin t),
    P (3 * m) t f ∧ ∀ a, classSize f a = 2 * m}

/-- The largest number of colors at `r = 2n/3` tends to infinity through all multiples
`n = 3m`, for every property `P` that all A-colorings without four-cycles satisfy. -/
theorem max_colors_tendsto (P : ∀ n t : ℕ, Table (Fin n) (Fin n) (Fin t) → Prop)
    (hP : ∀ n t f, SquareFreeStar f → P n t f) :
    ∃ T : ℕ → ℕ, Filter.Tendsto T Filter.atTop Filter.atTop ∧
      ∀ᶠ m in Filter.atTop, IsGreatest (colorCounts P m) (T m) := by
  obtain ⟨τ, hτ, hr⟩ := exists_colors_tendsto
  have mem : ∀ m t, Realizes t (3 * m) (2 * m) → t ∈ colorCounts P m := by
    rintro m t ⟨f, hf, h⟩
    exact ⟨f, hP _ _ _ hf, h⟩
  have bdd : ∀ m, 0 < m → BddAbove (colorCounts P m) := by
    refine fun m hm => ⟨9 * m * m, fun t ⟨f, hf, h⟩ => ?_⟩
    have hsum : ∑ a : Fin t, classSize f a ≤
        Fintype.card (Fin (3 * m) × Fin (3 * m)) := by
      unfold classSize
      rw [← card_biUnion]
      · exact card_le_univ _
      · intro a _ b _ hab
        refine disjoint_filter.2 fun e _ h1 h2 => hab ?_
        rw [h1] at h2
        exact Option.some.inj h2
    rw [sum_congr rfl fun a _ => h a, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, Fintype.card_prod, Fintype.card_fin] at hsum
    have : t * 1 ≤ t * (2 * m) := Nat.mul_le_mul_left t (by omega)
    nlinarith
  have great : ∀ᶠ m in Filter.atTop, IsGreatest (colorCounts P m) (sSup (colorCounts P m)) := by
    filter_upwards [hr, Filter.eventually_gt_atTop 0] with m h hm
    exact ⟨Nat.sSup_mem ⟨_, mem _ _ h⟩ (bdd m hm), fun t ht => le_csSup (bdd m hm) ht⟩
  refine ⟨fun m => sSup (colorCounts P m), ?_, great⟩
  refine Filter.tendsto_atTop_mono' _ ?_ hτ
  filter_upwards [hr, great] with m h hg
  exact hg.2 (mem _ _ h)

/-- A single matching of size `2m` exists for every `m`: an arbitrary sequence of
colorings need not use many colors. -/
theorem one_matching (m : ℕ) : Realizes 1 (3 * m) (2 * m) := by
  let f : Table (Fin (3 * m)) (Fin (3 * m)) (Fin 1) := fun x y =>
    if x = y ∧ x.val < 2 * m then some 0 else none
  have key : ∀ x y a, f x y = some a → x = y := by
    intro x y a h
    simp only [f] at h
    split at h
    · exact (‹x = y ∧ _›).1
    · simp at h
  have noalt : ∀ a b : Fin 1, a ≠ b → False := fun a b h => h (Subsingleton.elim _ _)
  refine ⟨f, ⟨⟨?_, ?_, fun _ _ _ _ _ a b h => (noalt a b h).elim,
    fun _ _ _ _ _ a b h => (noalt a b h).elim⟩, ?_⟩, fun a => ?_⟩
  · intro x y z a h1 h2
    rw [← key _ _ _ h1, ← key _ _ _ h2]
  · intro x y z a h1 h2
    rw [key _ _ _ h1, key _ _ _ h2]
  · rintro x x' y y' a b c d ⟨hx, -, h1, h2, -, -⟩
    exact hx ((key _ _ _ h1).trans (key _ _ _ h2).symm)
  · have : (univ.filter fun e : Fin (3 * m) × Fin (3 * m) => f e.1 e.2 = some a) =
        (univ.filter fun x : Fin (3 * m) => x.val < 2 * m).image fun x => (x, x) := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq, f,
        Subsingleton.elim a 0]
      constructor
      · intro h
        split at h
        · obtain ⟨rfl, h'⟩ := ‹x = y ∧ _›
          exact ⟨x, h', rfl, rfl⟩
        · simp at h
      · rintro ⟨z, hz, rfl, rfl⟩
        simp [hz]
    rw [classSize, this, card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1,
      Fin.card_filter_val_lt]
    omega

/-- The threshold for any property between graphs without four-cycles and A-colorings. -/
theorem isGreatest_fractions (P : ∀ n t : ℕ, Table (Fin n) (Fin n) (Fin t) → Prop)
    (hP : ∀ n t f, SquareFreeStar f → P n t f) (hA : ∀ n t f, P n t f → AColoring f)
    (t : ℕ) (ht : 0 < t) : IsGreatest (fractions P t) (optimum t) := by
  constructor
  · obtain ⟨N, r, hN, hr, hq, f, hf, h⟩ := attains_optimum t ht
    exact ⟨N, r, hN, hr, hq, f, hP _ _ _ hf, h⟩
  · rintro q ⟨N, r, hN, -, rfl, f, hf, h⟩
    exact ratio_le_optimum hN ht (hA _ _ _ hf) h

open Filter in
/-- `2 / 3` is the largest fraction attainable for arbitrarily large `t`. -/
theorem isGreatest_unbounded (P : ∀ n t : ℕ, Table (Fin n) (Fin n) (Fin t) → Prop)
    (hP : ∀ n t f, SquareFreeStar f → P n t f) (hA : ∀ n t f, P n t f → AColoring f) :
    IsGreatest (unboundedFractions P) (2 / 3) := by
  constructor
  · intro k
    obtain ⟨m, hm, hm0⟩ :=
      ((eventually_two_thirds (k + 1) (Nat.succ_pos k)).and (eventually_gt_atTop 0)).exists
    obtain ⟨f, hf, h⟩ := hm
    refine ⟨k + 1, Nat.lt_succ_self k, 3 * m, 2 * m, by omega, by omega, ?_, f, hP _ _ _ hf, h⟩
    have : (m : ℚ) ≠ 0 := by exact_mod_cast hm0.ne'
    push_cast
    field_simp
  · intro q hq
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨k, hk⟩ := eventually_atTop.1 (tendsto_optimum.eventually_lt_const hlt)
    obtain ⟨t, ht, hmem⟩ := hq k
    have := (isGreatest_fractions P hP hA t (by omega)).2 hmem
    exact absurd (hk t ht.le) (not_lt.2 this)

/-- **Exact threshold.** For every `t ≥ 1`, `optimum t` is the largest fraction for
A-colorings and for C-colorings, and a graph without four-cycles attains it; `2 / 3` is
the largest fraction attainable for arbitrarily large `t`. -/
theorem exact_threshold :
    (∀ t : ℕ, 0 < t →
      IsGreatest (fractions (fun _ _ f => AColoring f) t) (optimum t) ∧
      IsGreatest (fractions (fun _ _ f => CColoring f) t) (optimum t) ∧
      optimum t ∈ fractions (fun _ _ f => SquareFreeStar f) t) ∧
    IsGreatest (unboundedFractions fun _ _ f => AColoring f) (2 / 3) ∧
    IsGreatest (unboundedFractions fun _ _ f => CColoring f) (2 / 3) := by
  refine ⟨fun t ht => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact isGreatest_fractions _ (fun _ _ _ h => h.1) (fun _ _ _ h => h) t ht
  · exact isGreatest_fractions _ (fun _ _ _ h => h.cColoring) (fun _ _ _ h => h.1) t ht
  · exact (isGreatest_fractions _ (fun _ _ _ h => h) (fun _ _ _ h => h.1) t ht).1
  · exact isGreatest_unbounded _ (fun _ _ _ h => h.1) (fun _ _ _ h => h)
  · exact isGreatest_unbounded _ (fun _ _ _ h => h.cColoring) (fun _ _ _ h => h.1)

/-! ## The same statements for `SimpleGraph` -/

section GraphForm

variable {V C : Type*} (G : SimpleGraph V) (c : Sym2 V → C)

/-- Edges with a common vertex have different colors. -/
def IsProper : Prop :=
  ∀ u v w, G.Adj u v → G.Adj u w → c s(u, v) = c s(u, w) → v = w

/-- The walk uses at most two colors. -/
def TwoColored {u v : V} (p : G.Walk u v) : Prop :=
  ∃ a b, ∀ e ∈ p.edges, c e = a ∨ c e = b

/-- A star edge coloring (condition A): proper, and no path or cycle of four edges uses
just two colors. -/
def IsStarEdgeColoring : Prop :=
  IsProper G c ∧
    (∀ (u v : V) (p : G.Walk u v), p.IsPath → p.length = 4 → ¬ TwoColored G c p) ∧
    ∀ (u : V) (p : G.Walk u u), p.IsCycle → p.length = 4 → ¬ TwoColored G c p

/-- Condition B on four-cycles: their four edges have different colors. -/
def FourCyclesRainbow : Prop :=
  ∀ (u : V) (p : G.Walk u u), p.IsCycle → p.length = 4 → (p.edges.map c).Nodup

/-- The graph has no four-cycle. -/
def FourCycleFree : Prop :=
  ∀ (u : V) (p : G.Walk u u), p.IsCycle → p.length ≠ 4

variable {G c}

private lemma walk_four {u v : V} (p : G.Walk u v) (h : p.length = 4) :
    ∃ (v₁ v₂ v₃ : V) (h₁ : G.Adj u v₁) (h₂ : G.Adj v₁ v₂) (h₃ : G.Adj v₂ v₃)
      (h₄ : G.Adj v₃ v), p = .cons h₁ (.cons h₂ (.cons h₃ (.cons h₄ .nil))) := by
  cases p with
  | nil => simp at h
  | cons h₁ p =>
    cases p with
    | nil => simp at h
    | cons h₂ p =>
      cases p with
      | nil => simp at h
      | cons h₃ p =>
        cases p with
        | nil => simp at h
        | cons h₄ p =>
          cases p with
          | nil => exact ⟨_, _, _, h₁, h₂, h₃, h₄, rfl⟩
          | cons h₅ p => simp at h

private lemma cycle_four_iff (u v₁ v₂ v₃ : V) (h₁ : G.Adj u v₁) (h₂ : G.Adj v₁ v₂)
    (h₃ : G.Adj v₂ v₃) (h₄ : G.Adj v₃ u) :
    (SimpleGraph.Walk.cons h₁ (.cons h₂ (.cons h₃ (.cons h₄ .nil)))).IsCycle ↔
      u ≠ v₂ ∧ v₁ ≠ v₃ := by
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  constructor
  · rintro ⟨hp, -⟩
    simp [SimpleGraph.Walk.isPath_def] at hp
    exact ⟨Ne.symm (by tauto), by tauto⟩
  · rintro ⟨d02, d13⟩
    refine ⟨?_, ?_⟩
    · simp [SimpleGraph.Walk.isPath_def, h₂.ne, h₃.ne, h₄.ne, d13, d02.symm, h₁.ne']
    · simp [h₁.ne, h₂.ne, h₄.ne', d02, d13, h₁.ne']

/-- A star coloring, read on five consecutive vertices of a walk in a graph in which
`side` flips along every edge. -/
private lemma star_iff_walks (side : V → Bool) (hside : ∀ u v, G.Adj u v → side v = !side u) :
    IsStarEdgeColoring G c ↔ IsProper G c ∧ ∀ v₀ v₁ v₂ v₃ v₄, G.Adj v₀ v₁ → G.Adj v₁ v₂ →
      G.Adj v₂ v₃ → G.Adj v₃ v₄ → c s(v₀, v₁) ≠ c s(v₁, v₂) → c s(v₂, v₃) = c s(v₀, v₁) →
      c s(v₃, v₄) ≠ c s(v₁, v₂) := by
  refine and_congr_right fun hp => ⟨?_, ?_⟩
  · intro h v₀ v₁ v₂ v₃ v₄ h₁ h₂ h₃ h₄ hab e3 e4
    have d02 : v₀ ≠ v₂ := by rintro rfl; exact hab (by rw [Sym2.eq_swap])
    have d13 : v₁ ≠ v₃ := by
      rintro rfl; exact hab (by rw [← e3, Sym2.eq_swap])
    have d24 : v₂ ≠ v₄ := by
      rintro rfl; exact hab (by rw [← e3, ← e4, Sym2.eq_swap])
    have d03 : v₀ ≠ v₃ := by
      intro e
      have := congrArg side e
      rw [hside _ _ h₃, hside _ _ h₂, hside _ _ h₁] at this
      cases hs : side v₀ <;> simp [hs] at this
    have d14 : v₁ ≠ v₄ := by
      intro e
      have := congrArg side e
      rw [hside _ _ h₄, hside _ _ h₃, hside _ _ h₂] at this
      cases hs : side v₁ <;> simp [hs] at this
    have two : TwoColored G c (.cons h₁ (.cons h₂ (.cons h₃ (.cons h₄ .nil)))) :=
      ⟨c s(v₀, v₁), c s(v₁, v₂), by simp [e3, e4]⟩
    by_cases d04 : v₀ = v₄
    · subst d04
      refine h.2 v₀ (.cons h₁ (.cons h₂ (.cons h₃ (.cons h₄ .nil)))) ?_ rfl two
      exact (cycle_four_iff _ _ _ _ _ _ _ _).2 ⟨d02, d13⟩
    · refine h.1 v₀ v₄ _ ?_ rfl two
      simp [SimpleGraph.Walk.isPath_def, h₁.ne, h₂.ne, h₃.ne, h₄.ne, d02, d03, d04, d13,
        d14, d24]
  · intro h
    suffices main : ∀ (u v : V) (p : G.Walk u v), p.length = 4 → p.IsTrail →
        ¬ TwoColored G c p from
      ⟨fun u v p hp' hl => main u v p hl hp'.isTrail,
        fun u p hc hl => main u u p hl hc.isCircuit.isTrail⟩
    intro u v p hl htr ⟨a, b, hab⟩
    obtain ⟨v₁, v₂, v₃, h₁, h₂, h₃, h₄, rfl⟩ := walk_four p hl
    have nd : [s(u, v₁), s(v₁, v₂), s(v₂, v₃), s(v₃, v)].Nodup := by
      simpa using htr.edges_nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
    obtain ⟨⟨n12, -, -⟩, ⟨n23, -⟩, n34, -⟩ := nd
    have ne12 : c s(u, v₁) ≠ c s(v₁, v₂) := by
      intro e
      refine n12 ?_
      rw [Sym2.eq_swap] at e
      rw [hp v₁ u v₂ h₁.symm h₂ e, Sym2.eq_swap]
    have ne23 : c s(v₁, v₂) ≠ c s(v₂, v₃) := by
      intro e
      refine n23 ?_
      rw [Sym2.eq_swap] at e
      rw [hp v₂ v₁ v₃ h₂.symm h₃ e, Sym2.eq_swap]
    have ne34 : c s(v₂, v₃) ≠ c s(v₃, v) := by
      intro e
      refine n34 ?_
      rw [Sym2.eq_swap] at e
      rw [hp v₃ v₂ v h₃.symm h₄ e, Sym2.eq_swap]
    simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hab
    obtain ⟨x1, x2, x3, x4⟩ := hab
    have e3 : c s(v₂, v₃) = c s(u, v₁) := by
      rcases x1 with x1 | x1 <;> rcases x2 with x2 | x2 <;> rcases x3 with x3 | x3 <;>
        simp_all
    have e4 : c s(v₃, v) = c s(v₁, v₂) := by
      rcases x1 with x1 | x1 <;> rcases x2 with x2 | x2 <;> rcases x4 with x4 | x4 <;>
        simp_all
    exact h u v₁ v₂ v₃ v h₁ h₂ h₃ h₄ ne12 e3 e4

end GraphForm

section Bipartite

variable {n t : ℕ}

/-- The table of a bipartite graph with `n + n` vertices and an edge coloring. -/
def tableOf (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj]
    (c : Sym2 (Fin n ⊕ Fin n) → Fin t) : Table (Fin n) (Fin n) (Fin t) :=
  fun x y => if G.Adj (.inl x) (.inr y) then some (c s(.inl x, .inr y)) else none

variable {G : SimpleGraph (Fin n ⊕ Fin n)} [DecidableRel G.Adj]
  {c : Sym2 (Fin n ⊕ Fin n) → Fin t}

lemma tableOf_eq_some {x y : Fin n} {a : Fin t} :
    tableOf G c x y = some a ↔ G.Adj (.inl x) (.inr y) ∧ c s(.inl x, .inr y) = a := by
  unfold tableOf
  split_ifs with h <;> simp [h]

omit [DecidableRel G.Adj] in
private lemma side_flip (hG : G ≤ completeBipartiteGraph (Fin n) (Fin n)) (u v)
    (h : G.Adj u v) : v.isLeft = !u.isLeft := by
  have := hG h
  rcases u with u | u <;> rcases v with v | v <;> simp at this ⊢

omit [DecidableRel G.Adj] in
/-- The two shapes of an edge of a bipartite graph. -/
private lemma adj_cases (hG : G ≤ completeBipartiteGraph (Fin n) (Fin n)) {u v}
    (h : G.Adj u v) : (∃ x y, u = .inl x ∧ v = .inr y) ∨ (∃ x y, u = .inr y ∧ v = .inl x) := by
  have := hG h
  rcases u with u | u <;> rcases v with v | v <;> simp at this
  · exact .inl ⟨u, v, rfl, rfl⟩
  · exact .inr ⟨v, u, rfl, rfl⟩

omit [DecidableRel G.Adj] in
private lemma not_adj_same (hG : G ≤ completeBipartiteGraph (Fin n) (Fin n)) (x y : Fin n) :
    ¬ G.Adj (.inl x) (.inl y) ∧ ¬ G.Adj (.inr x) (.inr y) :=
  ⟨fun h => by simpa using hG h, fun h => by simpa using hG h⟩

lemma aColoring_tableOf (hG : G ≤ completeBipartiteGraph (Fin n) (Fin n)) :
    AColoring (tableOf G c) ↔ IsStarEdgeColoring G c := by
  rw [star_iff_walks _ (side_flip hG)]
  unfold AColoring NoAlternation
  simp only [ne_eq, tableOf_eq_some]
  constructor
  · rintro ⟨p1, p2, n1, n2⟩
    refine ⟨fun u v w h1 h2 e => ?_, fun v₀ v₁ v₂ v₃ v₄ h₁ h₂ h₃ h₄ hab e3 e4 => ?_⟩
    · rcases adj_cases hG h1 with ⟨x, y, rfl, rfl⟩ | ⟨x, y, rfl, rfl⟩
      · rcases adj_cases hG h2 with ⟨x', z, hx, rfl⟩ | ⟨x', z, hx, -⟩
        · cases hx
          rw [p1 x y z _ ⟨h1, rfl⟩ ⟨h2, e.symm⟩]
        · cases hx
      · rcases adj_cases hG h2 with ⟨x', z, hx, -⟩ | ⟨z, y', hy, rfl⟩
        · cases hx
        · cases hy
          rw [p2 x y z _ ⟨h1.symm, rfl⟩ ⟨h2.symm, by
            rw [Sym2.eq_swap, ← e, Sym2.eq_swap]⟩]
    · rcases v₀ with x₀ | y₀ <;> rcases v₁ with x₁ | y₁ <;>
        try first
          | (exact absurd h₁ (not_adj_same hG _ _).1)
          | (exact absurd h₁ (not_adj_same hG _ _).2)
      all_goals
        rcases v₂ with x₂ | y₂ <;> try first
          | (exact absurd h₂ (not_adj_same hG _ _).1)
          | (exact absurd h₂ (not_adj_same hG _ _).2)
      all_goals
        rcases v₃ with x₃ | y₃ <;> try first
          | (exact absurd h₃ (not_adj_same hG _ _).1)
          | (exact absurd h₃ (not_adj_same hG _ _).2)
      all_goals
        rcases v₄ with x₄ | y₄ <;> try first
          | (exact absurd h₄ (not_adj_same hG _ _).1)
          | (exact absurd h₄ (not_adj_same hG _ _).2)
      · exact n1 x₀ x₂ x₄ y₁ y₃ _ _ hab ⟨h₁, rfl⟩ ⟨h₂.symm, by rw [Sym2.eq_swap]⟩
          ⟨h₃, e3⟩ ⟨h₄.symm, by rw [Sym2.eq_swap]; exact e4⟩
      · exact n2 y₀ y₂ y₄ x₁ x₃ _ _ hab ⟨h₁.symm, by rw [Sym2.eq_swap]⟩ ⟨h₂, rfl⟩
          ⟨h₃.symm, by rw [Sym2.eq_swap]; exact e3⟩ ⟨h₄, e4⟩
  · rintro ⟨hp, h⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y z a h1 h2
      exact Sum.inr_injective (hp _ _ _ h1.1 h2.1 (h1.2.trans h2.2.symm))
    · intro x y z a h1 h2
      refine Sum.inl_injective (hp (.inr y) _ _ h1.1.symm h2.1.symm ?_)
      rw [Sym2.eq_swap, h1.2, Sym2.eq_swap, h2.2]
    · intro x₀ x₁ x₂ y₀ y₁ a b hab h1 h2 h3 h4
      have k2 : c s(.inr y₀, .inl x₁) = b := by rw [Sym2.eq_swap]; exact h2.2
      have k4 : c s(.inr y₁, .inl x₂) = b := by rw [Sym2.eq_swap]; exact h4.2
      exact h _ _ _ _ _ h1.1 h2.1.symm h3.1 h4.1.symm (by rw [h1.2, k2]; exact hab)
        (by rw [h3.2, h1.2]) (by rw [k4, k2])
    · intro y₀ y₁ y₂ x₀ x₁ a b hab h1 h2 h3 h4
      have k1 : c s(.inr y₀, .inl x₀) = a := by rw [Sym2.eq_swap]; exact h1.2
      have k3 : c s(.inr y₁, .inl x₁) = a := by rw [Sym2.eq_swap]; exact h3.2
      exact h _ _ _ _ _ h1.1.symm h2.1 h3.1.symm h4.1 (by rw [k1, h2.2]; exact hab)
        (by rw [k3, k1]) (by rw [h4.2, h2.2])

/-- Four-cycles of the graph and squares of the table. -/
private lemma cycles_iff_squares (hG : G ≤ completeBipartiteGraph (Fin n) (Fin n))
    (Q : List (Fin t) → Prop) (hQ : ∀ a b c d, Q [a, b, c, d] ↔ Q [b, c, d, a])
    (hQ' : ∀ a b c d, Q [a, b, c, d] ↔ Q [d, c, b, a]) :
    (∀ (u) (p : G.Walk u u), p.IsCycle → p.length = 4 → Q (p.edges.map c)) ↔
      ∀ x x' y y' a b c' d, Square (tableOf G c) x x' y y' a b c' d → Q [a, b, c', d] := by
  unfold Square
  simp only [tableOf_eq_some]
  constructor
  · rintro h x x' y y' a b c' d ⟨hx, hy, h1, h2, h3, h4⟩
    have hc := h _ (.cons h1.1 (.cons h2.1.symm (.cons h3.1 (.cons h4.1.symm .nil))))
      ((cycle_four_iff _ _ _ _ _ _ _ _).2 ⟨by simpa using hx, by simpa using hy⟩) rfl
    have k2 : c s(.inr y, .inl x') = b := by rw [Sym2.eq_swap]; exact h2.2
    have k4 : c s(.inr y', .inl x) = d := by rw [Sym2.eq_swap]; exact h4.2
    simpa [h1.2, k2, h3.2, k4] using hc
  · intro h u p hc hl
    obtain ⟨v₁, v₂, v₃, h₁, h₂, h₃, h₄, rfl⟩ := walk_four p hl
    obtain ⟨d02, d13⟩ := (cycle_four_iff _ _ _ _ _ _ _ _).1 hc
    simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.map_cons,
      List.map_nil]
    rcases u with x | y <;> rcases v₁ with x₁ | y₁ <;>
      try first
        | (exact absurd h₁ (not_adj_same hG _ _).1)
        | (exact absurd h₁ (not_adj_same hG _ _).2)
    all_goals
      rcases v₂ with x₂ | y₂ <;> try first
        | (exact absurd h₂ (not_adj_same hG _ _).1)
        | (exact absurd h₂ (not_adj_same hG _ _).2)
    all_goals
      rcases v₃ with x₃ | y₃ <;> try first
        | (exact absurd h₃ (not_adj_same hG _ _).1)
        | (exact absurd h₃ (not_adj_same hG _ _).2)
    · have k2 : c s(.inl x₂, .inr y₁) = c s(.inr y₁, .inl x₂) := by rw [Sym2.eq_swap]
      have k4 : c s(.inl x, .inr y₃) = c s(.inr y₃, .inl x) := by rw [Sym2.eq_swap]
      exact h x x₂ y₁ y₃ _ _ _ _ ⟨by simpa using d02, by simpa using d13,
        ⟨h₁, rfl⟩, ⟨h₂.symm, k2⟩, ⟨h₃, rfl⟩, ⟨h₄.symm, k4⟩⟩
    · have k1 : c s(.inl x₁, .inr y) = c s(.inr y, .inl x₁) := by rw [Sym2.eq_swap]
      have k3 : c s(.inl x₃, .inr y₂) = c s(.inr y₂, .inl x₃) := by rw [Sym2.eq_swap]
      have := h x₁ x₃ y y₂ _ _ _ _ ⟨by simpa using d13, by simpa using d02,
        ⟨h₁.symm, k1⟩, ⟨h₄, rfl⟩, ⟨h₃.symm, k3⟩, ⟨h₂, rfl⟩⟩
      rw [hQ', hQ, hQ, hQ]
      exact this

lemma cColoring_tableOf (hG : G ≤ completeBipartiteGraph (Fin n) (Fin n)) :
    CColoring (tableOf G c) ↔ IsStarEdgeColoring G c ∧ FourCyclesRainbow G c := by
  refine and_congr (aColoring_tableOf hG) ?_
  have key : ∀ a b c d : Fin t, ({a, b, c, d} : Finset (Fin t)).card = 4 ↔
      [a, b, c, d].Nodup := by
    intro a b c d
    rw [show ({a, b, c, d} : Finset (Fin t)) = [a, b, c, d].toFinset by simp]
    exact Multiset.toFinset_card_eq_card_iff_nodup
      (m := (([a, b, c, d] : List (Fin t)) : Multiset (Fin t)))
  simp only [key]
  refine (cycles_iff_squares hG List.Nodup (fun a b c d => ?_) fun a b c d => ?_).symm
  · exact (List.perm_append_comm (l₁ := [a]) (l₂ := [b, c, d])).nodup_iff
  · exact (List.reverse_perm [a, b, c, d]).nodup_iff.symm

lemma squareFreeStar_tableOf (hG : G ≤ completeBipartiteGraph (Fin n) (Fin n)) :
    SquareFreeStar (tableOf G c) ↔ IsStarEdgeColoring G c ∧ FourCycleFree G := by
  refine and_congr (aColoring_tableOf hG) ?_
  have := cycles_iff_squares (c := c) hG (fun _ => False) (fun _ _ _ _ => Iff.rfl)
    (fun _ _ _ _ => Iff.rfl)
  exact this.symm

lemma ncard_color_class (hG : G ≤ completeBipartiteGraph (Fin n) (Fin n)) (a : Fin t) :
    {e | e ∈ G.edgeSet ∧ c e = a}.ncard = classSize (tableOf G c) a := by
  have : {e | e ∈ G.edgeSet ∧ c e = a} =
      (fun p : Fin n × Fin n => s(.inl p.1, .inr p.2)) ''
        (univ.filter fun p : Fin n × Fin n => tableOf G c p.1 p.2 = some a) := by
    ext e
    induction e using Sym2.ind with
    | h u v =>
      simp only [Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet, Set.mem_image, coe_filter,
        mem_univ, true_and, tableOf_eq_some, Prod.exists]
      constructor
      · rintro ⟨h, hc⟩
        rcases adj_cases hG h with ⟨x, y, rfl, rfl⟩ | ⟨x, y, rfl, rfl⟩
        · exact ⟨x, y, ⟨h, hc⟩, rfl⟩
        · exact ⟨x, y, ⟨h.symm, by rw [Sym2.eq_swap]; exact hc⟩, Sym2.eq_swap⟩
      · rintro ⟨x, y, ⟨h, hc⟩, e⟩
        rw [← SimpleGraph.mem_edgeSet, ← e]
        exact ⟨h, hc⟩
  rw [this, Set.ncard_image_of_injective, Set.ncard_coe_finset, classSize]
  intro p q e
  simpa [Prod.ext_iff] using e

/-- Every table with at least one color is the table of a bipartite graph. -/
lemma exists_graph (ht : 0 < t) (f : Table (Fin n) (Fin n) (Fin t)) :
    ∃ (G : SimpleGraph (Fin n ⊕ Fin n)) (_ : DecidableRel G.Adj)
      (c : Sym2 (Fin n ⊕ Fin n) → Fin t),
      G ≤ completeBipartiteGraph (Fin n) (Fin n) ∧ tableOf G c = f := by
  classical
  let d : Fin t := ⟨0, ht⟩
  let g : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Option (Fin t) := fun u v =>
    match u, v with
    | .inl x, .inr y => f x y
    | .inr y, .inl x => f x y
    | _, _ => none
  have gs : ∀ u v, g u v = g v u := by
    rintro (u | u) (v | v) <;> rfl
  let G : SimpleGraph (Fin n ⊕ Fin n) :=
    { Adj := fun u v => (g u v).isSome
      symm := ⟨fun u v h => by rwa [gs]⟩
      loopless := ⟨fun u h => by rcases u with u | u <;> simp [g] at h⟩ }
  let c : Sym2 (Fin n ⊕ Fin n) → Fin t :=
    Sym2.lift ⟨fun u v => (g u v).getD d, fun u v => by
      change (g u v).getD d = (g v u).getD d
      rw [gs]⟩
  refine ⟨G, inferInstance, c, fun u v h => ?_, ?_⟩
  · rcases u with u | u <;> rcases v with v | v <;> simp [G, g] at h ⊢
  · funext x y
    have e : G.Adj (.inl x) (.inr y) ↔ (f x y).isSome := Iff.rfl
    have ec : c s(.inl x, .inr y) = (f x y).getD d := rfl
    unfold tableOf
    rw [ec]
    cases h : f x y with
    | none => rw [ite_eq_right (by rw [e, h]; simp)]
    | some a => rw [ite_eq_left (by rw [e, h]; simp)]; rfl

end Bipartite

/-- The fractions `r / n` realized by bipartite graphs with `n + n` vertices and `t`
color classes of size `r`. -/
def graphFractions (Q : ∀ n t : ℕ, SimpleGraph (Fin n ⊕ Fin n) →
    (Sym2 (Fin n ⊕ Fin n) → Fin t) → Prop) (t : ℕ) : Set ℚ :=
  {q : ℚ | ∃ n r : ℕ, 0 < n ∧ 0 < r ∧ q = (r : ℚ) / n ∧
    ∃ G : SimpleGraph (Fin n ⊕ Fin n), ∃ c : Sym2 (Fin n ⊕ Fin n) → Fin t,
      G ≤ completeBipartiteGraph (Fin n) (Fin n) ∧ Q n t G c ∧
        ∀ a : Fin t, {e | e ∈ G.edgeSet ∧ c e = a}.ncard = r}

private lemma graphFractions_eq (Q : ∀ n t : ℕ, SimpleGraph (Fin n ⊕ Fin n) →
    (Sym2 (Fin n ⊕ Fin n) → Fin t) → Prop)
    (P : ∀ n t : ℕ, Table (Fin n) (Fin n) (Fin t) → Prop)
    (h : ∀ n t (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj] c,
      G ≤ completeBipartiteGraph (Fin n) (Fin n) → (P n t (tableOf G c) ↔ Q n t G c))
    (t : ℕ) (ht : 0 < t) : graphFractions Q t = fractions P t := by
  classical
  ext q
  constructor
  · rintro ⟨n, r, hn, hr, hq, G, c, hG, hQ, hs⟩
    exact ⟨n, r, hn, hr, hq, tableOf G c, (h n t G c hG).2 hQ,
      fun a => (ncard_color_class hG a).symm.trans (hs a)⟩
  · rintro ⟨n, r, hn, hr, hq, f, hf, hs⟩
    obtain ⟨G, _, c, hG, rfl⟩ := exists_graph ht f
    exact ⟨n, r, hn, hr, hq, G, c, hG, (h n t G c hG).1 hf,
      fun a => (ncard_color_class hG a).trans (hs a)⟩

/-- **Exact threshold for graphs.** For every `t ≥ 1`, `optimum t` is the largest `r / n`
for star edge colorings (A) and for star edge colorings with rainbow four-cycles (C) of
simple bipartite graphs, and a graph without four-cycles attains it. `2 / 3` is the
largest fraction attainable for arbitrarily large `t`. -/
theorem graph_exact_threshold :
    (∀ t : ℕ, 0 < t →
      IsGreatest (graphFractions (fun _ _ G c => IsStarEdgeColoring G c) t) (optimum t) ∧
      IsGreatest (graphFractions
        (fun _ _ G c => IsStarEdgeColoring G c ∧ FourCyclesRainbow G c) t) (optimum t) ∧
      optimum t ∈ graphFractions
        (fun _ _ G c => IsStarEdgeColoring G c ∧ FourCycleFree G) t) ∧
    IsGreatest {q | ∀ k, ∃ t, k < t ∧
      q ∈ graphFractions (fun _ _ G c => IsStarEdgeColoring G c) t} (2 / 3) ∧
    IsGreatest {q | ∀ k, ∃ t, k < t ∧ q ∈ graphFractions
      (fun _ _ G c => IsStarEdgeColoring G c ∧ FourCyclesRainbow G c) t} (2 / 3) := by
  have eA := graphFractions_eq (fun _ _ G c => IsStarEdgeColoring G c)
    (fun _ _ f => AColoring f) (fun _ _ _ _ _ hG => aColoring_tableOf hG)
  have eC := graphFractions_eq
    (fun _ _ G c => IsStarEdgeColoring G c ∧ FourCyclesRainbow G c)
    (fun _ _ f => CColoring f) (fun _ _ _ _ _ hG => cColoring_tableOf hG)
  have eF := graphFractions_eq
    (fun _ _ G c => IsStarEdgeColoring G c ∧ FourCycleFree G)
    (fun _ _ f => SquareFreeStar f) (fun _ _ _ _ _ hG => squareFreeStar_tableOf hG)
  have unb : ∀ (Q : ∀ n t : ℕ, SimpleGraph (Fin n ⊕ Fin n) →
      (Sym2 (Fin n ⊕ Fin n) → Fin t) → Prop)
      (P : ∀ n t : ℕ, Table (Fin n) (Fin n) (Fin t) → Prop),
      (∀ t, 0 < t → graphFractions Q t = fractions P t) →
      {q | ∀ k, ∃ t, k < t ∧ q ∈ graphFractions Q t} = unboundedFractions P := by
    intro Q P h
    ext q
    refine forall_congr' fun k => exists_congr fun t => and_congr_right fun hk => ?_
    rw [h t (by omega)]
  obtain ⟨h1, h2, h3⟩ := exact_threshold
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · rw [eA t ht, eC t ht, eF t ht]; exact h1 t ht
  · rw [unb _ _ eA]; exact h2
  · rw [unb _ _ eC]; exact h3

/-! ### Further claims of the written page -/

section Further
open Finset

/-- Local tournaments `aL x`, `aR y` on the edges at each vertex of a bipartite graph `E`
of maximum degree at most `t`, in which `xy` has outdegree `d x + d y - t - 1` at both
ends, give an A-coloring of a `t!`-fold cover with `t` color classes of equal size. Every
copy keeps the degree of its base vertex, and at a copy the color of a second edge occurs
at the other end of the first edge exactly when the first points to the second. -/
theorem tournament_cover_isCover {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L]
    [DecidableEq R] {t : ℕ} (ht : 0 < t) (E : L → R → Prop) [∀ x y, Decidable (E x y)]
    (aL : L → R → R → Prop) (aR : R → L → L → Prop)
    [∀ x y z, Decidable (aL x y z)] [∀ y x z, Decidable (aR y x z)]
    (hdL : ∀ x, (univ.filter fun y => E x y).card ≤ t)
    (hdR : ∀ y, (univ.filter fun x => E x y).card ≤ t)
    (asymL : ∀ x y z, E x y → E x z → aL x y z → ¬ aL x z y)
    (asymR : ∀ y x z, E x y → E z y → aR y x z → ¬ aR y z x)
    (outL : ∀ x y, E x y → (univ.filter fun z => E x z ∧ aL x y z).card + t + 1 =
      (univ.filter fun z => E x z).card + (univ.filter fun w => E w y).card)
    (outR : ∀ x y, E x y → (univ.filter fun w => E w y ∧ aR y x w).card + t + 1 =
      (univ.filter fun z => E x z).card + (univ.filter fun w => E w y).card) :
    ∃ f : Table (L × Equiv.Perm (Fin t)) (R × Equiv.Perm (Fin t)) (Fin t),
      AColoring f ∧
      (∀ c, classSize f c * t =
        (univ.filter fun e : L × R => E e.1 e.2).card * t.factorial) ∧
      (∀ v, (univ.filter fun w => (f v w).isSome).card =
        (univ.filter fun y => E v.1 y).card) ∧
      (∀ w, (univ.filter fun v => (f v w).isSome).card =
        (univ.filter fun x => E x w.1).card) ∧
      (∀ v w w' a b, f v w = some b → f v w' = some a → a ≠ b →
        ((∃ v', f v' w = some a) ↔ aL v.1 w.1 w'.1)) ∧
      (∀ v w v' a b, f v w = some b → f v' w = some a → a ≠ b →
        ((∃ w', f v w' = some a) ↔ aR w.1 v.1 v'.1)) ∧
      (∀ v w, (f v w).isSome → E v.1 w.1) ∧
      (∀ v y, E v.1 y → ∃! π, (f v (y, π)).isSome) := by
  have : NeZero t := ⟨ht.ne'⟩
  -- positions of the edges at each vertex
  have posL : ∀ x, ∃ α : R → Fin t, ∀ y z, E x y → E x z → α y = α z → y = z := by
    intro x
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := {y // E x y}) (β := Fin t)
      (by rw [Fintype.card_subtype, Fintype.card_fin]; exact hdL x)
    refine ⟨fun y => if h : E x y then e ⟨y, h⟩ else 0, fun y z hy hz h => ?_⟩
    simp only [dite_eq_left hy, dite_eq_left hz] at h
    exact congrArg Subtype.val (e.injective h)
  have posR : ∀ y, ∃ β : L → Fin t, ∀ x z, E x y → E z y → β x = β z → x = z := by
    intro y
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := {x // E x y}) (β := Fin t)
      (by rw [Fintype.card_subtype, Fintype.card_fin]; exact hdR y)
    refine ⟨fun x => if h : E x y then e ⟨x, h⟩ else 0, fun x z hx hz h => ?_⟩
    simp only [dite_eq_left hx, dite_eq_left hz] at h
    exact congrArg Subtype.val (e.injective h)
  choose α hα using posL
  choose β hβ using posR
  have transport : ∀ x y, ∃ σ : Equiv.Perm (Fin t), E x y → σ (α x y) = β y x ∧
      (∀ z w, E x z → E w y → z ≠ y → σ (α x z) = β y w → aL x y z ∧ aR y x w) ∧
      (∀ z, E x z → aL x y z → ∃ w, E w y ∧ σ (α x z) = β y w) ∧
      (∀ w, E w y → aR y x w → ∃ z, E x z ∧ σ (α x z) = β y w) := by
    intro x y
    by_cases h : E x y
    swap
    · exact ⟨1, fun h' => absurd h' h⟩
    have irrL : ¬ aL x y y := fun a => asymL x y y h h a a
    have irrR : ¬ aR y x x := fun a => asymR y x x h h a a
    have cOL : ((univ.filter fun z => E x z ∧ aL x y z).image (α x)).card =
        (univ.filter fun z => E x z ∧ aL x y z).card := by
      refine card_image_of_injOn fun a ha b hb e => ?_
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
      exact hα x a b ha.1 hb.1 e
    have cOR : ((univ.filter fun w => E w y ∧ aR y x w).image (β y)).card =
        (univ.filter fun w => E w y ∧ aR y x w).card := by
      refine card_image_of_injOn fun a ha b hb e => ?_
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
      exact hβ y a b ha.1 hb.1 e
    have cAL : ((univ.filter fun z => E x z).image (α x)).card =
        (univ.filter fun z => E x z).card := by
      refine card_image_of_injOn fun a ha b hb e => ?_
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
      exact hα x a b ha hb e
    have cAR : ((univ.filter fun w => E w y).image (β y)).card =
        (univ.filter fun w => E w y).card := by
      refine card_image_of_injOn fun a ha b hb e => ?_
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
      exact hβ y a b ha hb e
    have o1 := outL x y h
    have o2 := outR x y h
    obtain ⟨σ, hσ0, hσO, hσ⟩ := exists_transport (t := t) (p₀ := α x y) (q₀ := β y x)
      (O := (univ.filter fun z => E x z ∧ aL x y z).image (α x))
      (A := (univ.filter fun z => E x z).image (α x))
      (O' := (univ.filter fun w => E w y ∧ aR y x w).image (β y))
      (A' := (univ.filter fun w => E w y).image (β y))
      (mem_image_of_mem _ (by simpa using h))
      (image_subset_image fun z hz => by
        simp only [mem_filter, mem_univ, true_and] at hz ⊢; exact hz.1)
      (by
        simp only [mem_image, mem_filter, mem_univ, true_and, not_exists, not_and, and_imp]
        intro z hz ha e
        exact irrL (hα x z y hz h e ▸ ha))
      (mem_image_of_mem _ (by simpa using h))
      (image_subset_image fun z hz => by
        simp only [mem_filter, mem_univ, true_and] at hz ⊢; exact hz.1)
      (by
        simp only [mem_image, mem_filter, mem_univ, true_and, not_exists, not_and, and_imp]
        intro z hz ha e
        exact irrR (hβ y z x hz h e ▸ ha))
      (by rw [cOL, cOR]; omega) (by rw [cOL, cAL, cAR]; exact o1)
    have onto : ((univ.filter fun z => E x z ∧ aL x y z).image (α x)).image σ =
        (univ.filter fun w => E w y ∧ aR y x w).image (β y) := by
      refine eq_of_subset_of_card_le (fun q hq => ?_) ?_
      · obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
        exact hσO p hp
      · rw [card_image_of_injective _ σ.injective, cOL, cOR]
        omega
    refine ⟨σ, fun _ => ⟨hσ0, fun z w hz hw hzy e => ?_, fun z hz ha => ?_,
      fun w hw ha => ?_⟩⟩
    swap
    · obtain ⟨w, hw, ew⟩ := mem_image.1 (hσO (α x z) (mem_image_of_mem _ (by simp [hz, ha])))
      simp only [mem_filter, mem_univ, true_and] at hw
      exact ⟨w, hw.1, ew.symm⟩
    swap
    · have : β y w ∈ ((univ.filter fun z => E x z ∧ aL x y z).image (α x)).image σ := by
        rw [onto]; exact mem_image_of_mem _ (by simp [hw, ha])
      obtain ⟨p, hp, ep⟩ := mem_image.1 this
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hp
      simp only [mem_filter, mem_univ, true_and] at hz
      exact ⟨z, hz.1, ep⟩
    obtain ⟨m1, m2⟩ := hσ (α x z) (mem_image_of_mem _ (by simpa using hz))
      (fun e' => hzy (hα x z y hz h e'))
      (e ▸ mem_image_of_mem _ (by simpa using hw))
    obtain ⟨z', hz', ez⟩ := mem_image.1 m1
    obtain ⟨w', hw', ew⟩ := mem_image.1 m2
    simp only [mem_filter, mem_univ, true_and] at hz' hw'
    rw [e] at ew
    exact ⟨hα x z' z hz'.1 hz ez ▸ hz'.2, hβ y w' w hw'.1 hw ew ▸ hw'.2⟩
  choose σ hσ using transport
  let f : Table (L × Equiv.Perm (Fin t)) (R × Equiv.Perm (Fin t)) (Fin t) := fun v w =>
    if E v.1 w.1 ∧ w.2 = v.2 * (σ v.1 w.1)⁻¹ then some (v.2 (α v.1 w.1)) else none
  -- an edge of the cover, with its color read at both ends
  have key : ∀ x π y ρ c, f (x, π) (y, ρ) = some c →
      E x y ∧ ρ = π * (σ x y)⁻¹ ∧ π (α x y) = c ∧ ρ (β y x) = c := by
    intro x π y ρ c h
    simp only [f] at h
    split at h
    case isFalse => simp at h
    case isTrue h' =>
      have hc := Option.some.inj h
      refine ⟨h'.1, h'.2, hc, ?_⟩
      rw [h'.2, ← (hσ x y h'.1).1, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
        Equiv.symm_apply_apply, hc]
  have back : ∀ x y (π ρ : Equiv.Perm (Fin t)), ρ = π * (σ x y)⁻¹ → π = ρ * σ x y := by
    intro x y π ρ h; rw [h, inv_mul_cancel_right]
  have pL : ∀ v w w' c, f v w = some c → f v w' = some c → w = w' := by
    rintro ⟨x, π⟩ ⟨y, ρ⟩ ⟨z, ρ'⟩ c h1 h2
    obtain ⟨e1, r1, c1, -⟩ := key _ _ _ _ _ h1
    obtain ⟨e2, r2, c2, -⟩ := key _ _ _ _ _ h2
    obtain rfl : y = z := hα x y z e1 e2 (π.injective (c1.trans c2.symm))
    rw [r1, r2]
  have pR : ∀ v w v' c, f v w = some c → f v' w = some c → v = v' := by
    rintro ⟨x, π⟩ ⟨y, ρ⟩ ⟨z, π'⟩ c h1 h2
    obtain ⟨e1, r1, -, c1⟩ := key _ _ _ _ _ h1
    obtain ⟨e2, r2, -, c2⟩ := key _ _ _ _ _ h2
    obtain rfl : x = z := hβ y x z e1 e2 (ρ.injective (c1.trans c2.symm))
    rw [back _ _ _ _ r1, back _ _ _ _ r2]
  -- if the color of one edge at a vertex occurs across another, the latter points to it
  have arrowL : ∀ v w w' v' a, ∀ b, f v w = some b → f v w' = some a → f v' w = some a →
      a ≠ b → aL v.1 w.1 w'.1 := by
    rintro ⟨x, π⟩ ⟨y, ρ⟩ ⟨z, ρ'⟩ ⟨x', π'⟩ a b h1 h2 h3 hab
    obtain ⟨e1, r1, c1, -⟩ := key _ _ _ _ _ h1
    obtain ⟨e2, -, c2, -⟩ := key _ _ _ _ _ h2
    obtain ⟨e3, -, -, c3⟩ := key _ _ _ _ _ h3
    have hzy : z ≠ y := by
      rintro rfl; exact hab (c2.symm.trans c1)
    have h : σ x y (α x z) = β y x' := by
      apply ρ.injective
      rw [c3, r1, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply, c2]
    exact ((hσ x y e1).2.1 z x' e2 e3 hzy h).1
  have arrowR : ∀ v w v' w' a, ∀ b, f v w = some b → f v' w = some a → f v w' = some a →
      a ≠ b → aR w.1 v.1 v'.1 := by
    rintro ⟨x, π⟩ ⟨y, ρ⟩ ⟨x', π'⟩ ⟨z, ρ'⟩ a b h1 h2 h3 hab
    obtain ⟨e1, r1, c1, -⟩ := key _ _ _ _ _ h1
    obtain ⟨e2, -, -, c2⟩ := key _ _ _ _ _ h2
    obtain ⟨e3, -, c3, -⟩ := key _ _ _ _ _ h3
    have hzy : z ≠ y := by
      rintro rfl; exact hab (c3.symm.trans c1)
    have h : σ x y (α x z) = β y x' := by
      apply ρ.injective
      rw [c2, r1, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply, c3]
    exact ((hσ x y e1).2.1 z x' e3 e2 hzy h).2
  have mk : ∀ x y (π : Equiv.Perm (Fin t)), E x y →
      f (x, π) (y, π * (σ x y)⁻¹) = some (π (α x y)) := by
    intro x y π h; simp [f, h]
  have mk' : ∀ x y (ρ : Equiv.Perm (Fin t)), E x y →
      f (x, ρ * σ x y) (y, ρ) = some (ρ (β y x)) := by
    intro x y ρ h
    have := mk x y (ρ * σ x y) h
    rwa [mul_inv_cancel_right, Equiv.Perm.mul_apply, (hσ x y h).1] at this
  refine ⟨f, ⟨pL, pR, ?_, ?_⟩, fun c => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v₀ v₁ v₂ w₀ w₁ a b hab h1 h2 h3 h4
    have q1 := arrowL v₁ w₀ w₁ v₀ a b h2 h3 h1 hab
    have q2 := arrowL v₁ w₁ w₀ v₂ b a h3 h2 h4 hab.symm
    exact asymL _ _ _ (key _ _ _ _ _ h2).1 (key _ _ _ _ _ h3).1 q1 q2
  · intro w₀ w₁ w₂ v₀ v₁ a b hab h1 h2 h3 h4
    have q1 := arrowR v₀ w₁ v₁ w₀ a b h2 h3 h1 hab
    have q2 := arrowR v₁ w₁ v₀ w₂ b a h3 h2 h4 hab.symm
    exact asymR _ _ _ (key _ _ _ _ _ h2).1 (key _ _ _ _ _ h3).1 q1 q2
  · have hc : classSize f c = ∑ e ∈ univ.filter (fun e : L × R => E e.1 e.2),
        (univ.filter fun π : Equiv.Perm (Fin t) => π (α e.1 e.2) = c).card := by
      rw [← card_sigma]
      unfold classSize
      symm
      refine card_bij (fun q _ => ((q.1.1, q.2), (q.1.2, q.2 * (σ q.1.1 q.1.2)⁻¹)))
        (fun q hq => ?_) (fun q _ q' _ e => ?_) (fun e he => ?_)
      · simp only [mem_sigma, mem_filter, mem_univ, true_and] at hq
        simp [f, hq]
      · simp only [Prod.mk.injEq] at e
        obtain ⟨⟨x, y⟩, π⟩ := q
        obtain ⟨⟨x', y'⟩, π'⟩ := q'
        obtain ⟨⟨rfl, rfl⟩, rfl, -⟩ := e
        rfl
      · obtain ⟨⟨x, π⟩, ⟨y, ρ⟩⟩ := e
        simp only [mem_filter, mem_univ, true_and] at he
        obtain ⟨h1, h2, h3, -⟩ := key _ _ _ _ _ he
        exact ⟨⟨(x, y), π⟩, by simp [h1, h3], by simp [h2]⟩
    rw [hc, sum_mul, sum_congr rfl fun e _ => card_perm_apply (α e.1 e.2) c, sum_const,
      smul_eq_mul]
  · rintro ⟨x, π⟩
    symm
    refine card_bij (fun y _ => (y, π * (σ x y)⁻¹)) (fun y hy => ?_)
      (fun y _ z _ e => (Prod.mk.inj e).1) (fun w hw => ?_)
    · rw [mem_filter] at hy ⊢
      exact ⟨mem_univ _, by rw [mk x y π hy.2]; rfl⟩
    · obtain ⟨y, ρ⟩ := w
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hw).2
      obtain ⟨h1, h2, -⟩ := key _ _ _ _ _ hc
      exact ⟨y, mem_filter.2 ⟨mem_univ _, h1⟩, by rw [h2]⟩
  · rintro ⟨y, ρ⟩
    symm
    refine card_bij (fun x _ => (x, ρ * σ x y)) (fun x hx => ?_)
      (fun x _ z _ e => (Prod.mk.inj e).1) (fun v hv => ?_)
    · rw [mem_filter] at hx ⊢
      exact ⟨mem_univ _, by rw [mk' x y ρ hx.2]; rfl⟩
    · obtain ⟨x, π⟩ := v
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hv).2
      obtain ⟨h1, h2, -⟩ := key _ _ _ _ _ hc
      exact ⟨x, mem_filter.2 ⟨mem_univ _, h1⟩, by rw [back _ _ _ _ h2]⟩
  · intro v w w' a b h1 h2 hab
    refine ⟨fun ⟨v', h3⟩ => arrowL v w w' v' a b h1 h2 h3 hab, fun h => ?_⟩
    obtain ⟨x, π⟩ := v
    obtain ⟨y, ρ⟩ := w
    obtain ⟨z, ρ'⟩ := w'
    obtain ⟨e1, r1, -⟩ := key _ _ _ _ _ h1
    obtain ⟨e2, -, c2, -⟩ := key _ _ _ _ _ h2
    obtain ⟨x', hx', e⟩ := (hσ x y e1).2.2.1 z e2 h
    refine ⟨(x', ρ * σ x' y), ?_⟩
    rw [mk' x' y ρ hx', ← e, r1, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
      Equiv.symm_apply_apply, c2]
  · intro v w v' a b h1 h2 hab
    refine ⟨fun ⟨w', h3⟩ => arrowR v w v' w' a b h1 h2 h3 hab, fun h => ?_⟩
    obtain ⟨x, π⟩ := v
    obtain ⟨y, ρ⟩ := w
    obtain ⟨x', π'⟩ := v'
    obtain ⟨e1, r1, -⟩ := key _ _ _ _ _ h1
    obtain ⟨e2, -, -, c2⟩ := key _ _ _ _ _ h2
    obtain ⟨z, hz, e⟩ := (hσ x y e1).2.2.2 x' e2 h
    refine ⟨(z, π * (σ x z)⁻¹), ?_⟩
    rw [mk x z π hz, back _ _ _ _ r1, Equiv.Perm.mul_apply, e, c2]
  · intro v w h
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h
    exact (key v.1 v.2 w.1 w.2 c hc).1
  · rintro ⟨x, π⟩ y h
    refine ⟨π * (σ x y)⁻¹, by change (f (x, π) (y, π * (σ x y)⁻¹)).isSome; rw [mk x y π h]; rfl,
      fun ρ hρ => ?_⟩
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hρ
    exact (key _ _ _ _ _ hc).2.1

/-! ## Claims of the written page that had no exact statement -/

theorem max_colors_A :
    ∃ T : ℕ → ℕ, Filter.Tendsto T Filter.atTop Filter.atTop ∧
      ∀ᶠ m in Filter.atTop, IsGreatest (colorCounts (fun _ _ f => AColoring f) m) (T m) :=
  max_colors_tendsto _ fun _ _ _ h => h.1

theorem max_colors_C :
    ∃ T : ℕ → ℕ, Filter.Tendsto T Filter.atTop Filter.atTop ∧
      ∀ᶠ m in Filter.atTop, IsGreatest (colorCounts (fun _ _ f => CColoring f) m) (T m) :=
  max_colors_tendsto _ fun _ _ _ h => h.cColoring

/-- Three disjoint copies, trimmed. -/
theorem three_copies {t N r : ℕ} (h : Realizes t N r) (hr : 2 * N < 3 * r) :
    Realizes t (3 * N) (2 * N) := by
  simpa using h.copies 3 0 (2 * N) (by omega)

/-- The shift lift keeps the color set at every copy, on both sides. -/
theorem shift_lift_colors {L R C : Type*} {p : ℕ} (f : Table L R C) (lam : L → ZMod p)
    (mu : R → ZMod p) :
    (∀ x u a, (∃ y, shiftTable f lam mu (x, u) y = some a) ↔ ∃ y, f x y = some a) ∧
    (∀ y v a, (∃ x, shiftTable f lam mu x (y, v) = some a) ↔ ∃ x, f x y = some a) := by
  refine ⟨fun x u a => ⟨?_, ?_⟩, fun y v a => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨y, v⟩, h⟩
    unfold shiftTable at h
    split at h
    · exact ⟨y, h⟩
    · simp at h
  · rintro ⟨y, h⟩
    exact ⟨(y, u + lam x * mu y), by simpa [shiftTable] using h⟩
  · rintro ⟨⟨x, u⟩, h⟩
    unfold shiftTable at h
    split at h
    · exact ⟨x, h⟩
    · simp at h
  · rintro ⟨x, h⟩
    exact ⟨(x, v - lam x * mu y), by simpa [shiftTable] using h⟩

end Further

end GyarfasSarkozyEqualMatchings
