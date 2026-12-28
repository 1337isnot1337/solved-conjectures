import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.SimpleRing.Matrix

/-!
# Inverses of cliques in Cayley graphs of primitive groups

Problem 20 on Peter Cameron's problem page concerns a primitive permutation group `G` with a
regular subgroup `H`, a `G`-invariant graph that is neither complete nor null, a clique `A` and an
independent set `B` with `|A| * |B| = |H|`. It asks whether `A⁻¹` is also a clique.

This file proves that the answer is no (`cameron_problem_20_false`), with two infinite families:

* `grid_counterexample`: `G` is the wreath product of `S_n` and `S_2` on the cells of an `n × n`
  grid, for every even `n ≥ 4`;
* `matrix_counterexample`: `G` is an affine group on the `2 × 2` matrices over a field with
  `q = 2 ^ k ≥ 4` elements, and `G` is basic, that is, it preserves no Cartesian structure.

`grid_products_counterexample` shows that, for another independent set in the grid, some element
of `H` is a product in two ways and the products do not cover `H`.

Points are identified with elements of `H` by `h ↦ h o`. Lean composes permutations from right to
left, so the written product `a b` (first `a`, then `b`) is `b * a` here. Inverses, and hence the
set of points of `A⁻¹`, do not depend on this convention.
-/

namespace InverseCliques

open Equiv MulAction
open scoped Pointwise

universe u

/-! ## The question -/

section Definitions

variable {Ω : Type u}

/-- A permutation group is regular if exactly one of its elements takes `x` to `y`, for all
points `x` and `y`. -/
def IsRegular (H : Subgroup (Perm Ω)) : Prop :=
  ∀ x y : Ω, ∃! h : H, (h : Perm Ω) x = y

/-- The points that correspond to the elements of `A` when `h` is identified with `h o`. -/
def points {H : Subgroup (Perm Ω)} (o : Ω) (A : Set H) : Set Ω :=
  (fun h : H => (h : Perm Ω) o) '' A

/-- All hypotheses of Problem 20, together with the failure of its conclusion. -/
structure IsCounterexample (G H : Subgroup (Perm Ω)) (Γ : SimpleGraph Ω) (o : Ω)
    (A B : Set H) : Prop where
  primitive : IsPreprimitive G Ω
  le : H ≤ G
  regular : IsRegular H
  invariant : ∀ g ∈ G, ∀ x y, Γ.Adj (g x) (g y) ↔ Γ.Adj x y
  not_complete : Γ ≠ ⊤
  not_null : Γ ≠ ⊥
  clique : Γ.IsClique (points o A)
  indep : Γ.IsIndepSet (points o B)
  card_mul_card : A.ncard * B.ncard = Nat.card H
  inv_not_clique : ¬ Γ.IsClique (points o A⁻¹)

/-- The affirmative answer to Problem 20: for every finite primitive group `G` with a regular
subgroup `H` and all `Γ`, `A`, `B` as in the question, `A⁻¹` is a clique. -/
def CameronProblem20 : Prop :=
  ∀ (Ω : Type) [Finite Ω] (G H : Subgroup (Perm Ω)) (Γ : SimpleGraph Ω) (o : Ω) (A B : Set H),
    IsPreprimitive G Ω → H ≤ G → IsRegular H →
    (∀ g ∈ G, ∀ x y, Γ.Adj (g x) (g y) ↔ Γ.Adj x y) → Γ ≠ ⊤ → Γ ≠ ⊥ →
    Γ.IsClique (points o A) → Γ.IsIndepSet (points o B) →
    A.ncard * B.ncard = Nat.card H → Γ.IsClique (points o A⁻¹)

/-- `G` preserves a Cartesian structure: the points can be identified with the functions
`Fin m → K`, where `m ≥ 2` and `K` has at least two elements, so that every element of `G`
permutes the coordinates and applies a permutation of `K` in each coordinate. -/
def PreservesCartesianStructure (G : Subgroup (Perm Ω)) : Prop :=
  ∃ (m : ℕ) (K : Type u) (φ : Ω ≃ (Fin m → K)), 2 ≤ m ∧ Nontrivial K ∧
    ∀ g ∈ G, ∃ (σ : Perm (Fin m)) (f : Fin m → Perm K), ∀ x i, φ (g x) i = f i (φ x (σ i))

/-- A primitive group is basic if it preserves no Cartesian structure. -/
def IsBasic (G : Subgroup (Perm Ω)) : Prop :=
  IsPreprimitive G Ω ∧ ¬ PreservesCartesianStructure G

/-- If a group element takes one point of a block into the block, it takes all of them there. -/
lemma block_closed {G : Subgroup (Perm Ω)} {W : Set Ω} (hW : IsBlock G W) {g : Perm Ω}
    (hg : g ∈ G) {x y : Ω} (hx : x ∈ W) (hgx : g x ∈ W) (hy : y ∈ W) : g y ∈ W := by
  have h : (⟨g, hg⟩ : G) • W = W := hW.smul_eq_of_mem hx hgx
  rw [← h]
  exact Set.smul_mem_smul_set (a := (⟨g, hg⟩ : G)) hy

/-- An `H`-invariant graph is a Cayley graph of `H`: whether `h o` and `k o` are adjacent depends
only on `h⁻¹ * k`. -/
theorem adj_iff_cayley {H : Subgroup (Perm Ω)} {Γ : SimpleGraph Ω}
    (hΓ : ∀ g ∈ H, ∀ x y, Γ.Adj (g x) (g y) ↔ Γ.Adj x y) (o : Ω) (h k : H) :
    Γ.Adj ((h : Perm Ω) o) ((k : Perm Ω) o) ↔ Γ.Adj o (((h⁻¹ * k : H) : Perm Ω) o) := by
  rw [← hΓ h h.2 o]
  simp

end Definitions

/-! ## A twisted regular subgroup -/

/-- The data of the construction: an automorphism `τ` of `V` with `τ² = 1` and a homomorphism
`χ` to `ℤ/2` with `χ ∘ τ = χ`. Surjectivity of `χ` is not needed. -/
structure Twist (V : Type u) [AddCommGroup V] where
  τ : V ≃+ V
  χ : V →+ ZMod 2
  τ_τ : ∀ x, τ (τ x) = x
  χ_τ : ∀ x, χ (τ x) = χ x

namespace Twist

variable {V : Type u} [AddCommGroup V] (T : Twist V)

/-- `τ ^ χ(u)`. -/
def lin (u : V) : V ≃+ V := if T.χ u = 0 then AddEquiv.refl V else T.τ

/-- The permutation `h_u`. -/
def perm (u : V) : Perm V := (T.lin u).toEquiv.trans (Equiv.addRight u)

lemma perm_eq (u x : V) : T.perm u x = T.lin u x + u := rfl

lemma perm_apply (u x : V) : T.perm u x = if T.χ u = 0 then x + u else T.τ x + u := by
  rw [perm_eq, lin]; split_ifs <;> rfl

@[simp] lemma perm_apply_zero (u : V) : T.perm u 0 = u := by simp [perm_eq]

lemma χ_lin (u x : V) : T.χ (T.lin u x) = T.χ x := by
  rw [lin]; split_ifs
  · rfl
  · exact T.χ_τ x

lemma lin_lin (u x : V) : T.lin u (T.lin u x) = x := by
  rw [lin]; split_ifs
  · rfl
  · exact T.τ_τ x

lemma perm_mul (v u : V) : T.perm v * T.perm u = T.perm (T.lin v u + v) := by
  ext x
  have two : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [Perm.mul_apply, perm_eq, perm_eq, perm_eq, map_add, ← add_assoc]
  congr 2
  have hw : T.χ (T.lin v u + v) = T.χ u + T.χ v := by rw [map_add, χ_lin]
  generalize T.lin v u + v = w at hw
  rw [lin, lin, lin, hw]
  rcases two (T.χ u) with hu | hu <;> rcases two (T.χ v) with hv | hv <;>
    simp [hu, hv, h2, T.τ_τ]

lemma perm_zero : T.perm 0 = 1 := by ext x; simp [perm_apply]

lemma perm_inv (u : V) : (T.perm u)⁻¹ = T.perm (-T.lin u u) := by
  rw [inv_eq_iff_mul_eq_one, perm_mul, map_neg, lin_lin, neg_add_cancel, perm_zero]

/-- The group `H = {h_u : u ∈ V}`. -/
def group : Subgroup (Perm V) where
  carrier := Set.range T.perm
  mul_mem' := by rintro _ _ ⟨v, rfl⟩ ⟨u, rfl⟩; exact ⟨_, (T.perm_mul v u).symm⟩
  one_mem' := ⟨0, T.perm_zero⟩
  inv_mem' := by rintro _ ⟨u, rfl⟩; exact ⟨_, (T.perm_inv u).symm⟩

/-- The identification of `u` with `h_u`. -/
def equiv : V ≃ T.group where
  toFun u := ⟨T.perm u, u, rfl⟩
  invFun h := (h : Perm V) 0
  left_inv u := T.perm_apply_zero u
  right_inv := by rintro ⟨_, u, rfl⟩; simp

@[simp] lemma coe_equiv (u : V) : (T.equiv u : Perm V) = T.perm u := rfl

/-- **Lemma 1**, first part: `H` is regular. -/
theorem group_regular : IsRegular T.group := by
  intro x y
  refine ⟨T.equiv y * (T.equiv x)⁻¹, ?_, ?_⟩
  · have : (T.perm x)⁻¹ x = 0 := by rw [Perm.inv_eq_iff_eq]; simp
    change T.perm y ((T.perm x)⁻¹ x) = y
    rw [this, perm_apply_zero]
  · intro h hh
    rw [eq_mul_inv_iff_mul_eq]
    apply T.equiv.symm.injective
    rw [T.equiv.symm_apply_apply]
    change (h : Perm V) (T.perm x 0) = y
    simpa using hh

/-- **Lemma 1**, second part: `h_u` is identified with `u`, and its inverse with `-u` or with
`-τ(u)`. -/
theorem perm_inv_apply_zero (u : V) :
    (T.perm u)⁻¹ 0 = if T.χ u = 0 then -u else -T.τ u := by
  rw [perm_inv, perm_apply_zero, lin]; split_ifs <;> rfl

lemma points_image (S : Set V) : points 0 (T.equiv '' S) = S := by
  simp [points, Set.image_image]

lemma points_inv (S : Set V) :
    points 0 (T.equiv '' S)⁻¹ = (fun u => if T.χ u = 0 then -u else -T.τ u) '' S := by
  rw [points, ← Set.image_inv_eq_inv, Set.image_image, Set.image_image]
  refine Set.image_congr fun u _ => ?_
  simpa using T.perm_inv_apply_zero u

/-- `H` consists of automorphisms of the graph with connection set `S = τ(S)`. -/
theorem group_invariant {Γ : SimpleGraph V} {S : Set V} (hΓ : ∀ x y, Γ.Adj x y ↔ x - y ∈ S)
    (hS : ∀ x, T.τ x ∈ S ↔ x ∈ S) : ∀ g ∈ T.group, ∀ x y, Γ.Adj (g x) (g y) ↔ Γ.Adj x y := by
  rintro _ ⟨u, rfl⟩ x y
  rw [hΓ, hΓ, perm_eq, perm_eq, add_sub_add_right_eq_sub, ← map_sub, lin]
  split_ifs
  · rfl
  · exact hS _

/-- **Lemma 2.** If `A` contains `a` and `b` with `χ(a) = 0`, `χ(b) = 1` and
`a - τ(b) ∉ S ∪ {0}`, then `A⁻¹` is not a clique. -/
theorem inv_not_clique {Γ : SimpleGraph V} {S : Set V} (hΓ : ∀ x y, Γ.Adj x y ↔ x - y ∈ S)
    {A : Set V} {a b : V} (ha : a ∈ A) (hb : b ∈ A) (hχa : T.χ a = 0) (hχb : T.χ b = 1)
    (hab : a - T.τ b ∉ S ∪ {0}) : ¬ Γ.IsClique (points 0 (T.equiv '' A)⁻¹) := by
  intro h
  rw [points_inv] at h
  have h1 : -T.τ b ∈ (fun u => if T.χ u = 0 then -u else -T.τ u) '' A := ⟨b, hb, by simp [hχb]⟩
  have h2 : -a ∈ (fun u => if T.χ u = 0 then -u else -T.τ u) '' A := ⟨a, ha, by simp [hχa]⟩
  have e : -T.τ b - -a = a - T.τ b := by abel
  refine hab ?_
  by_cases hne : -T.τ b = -a
  · right; rw [← e, hne]; simp
  · left; rw [← e, ← hΓ]; exact h h1 h2 hne

/-- The criterion used for both families. -/
theorem isCounterexample {G : Subgroup (Perm V)} {Γ : SimpleGraph V} {S : Set V}
    (hG : IsPreprimitive G V) (hle : T.group ≤ G)
    (hinv : ∀ g ∈ G, ∀ x y, Γ.Adj (g x) (g y) ↔ Γ.Adj x y)
    (hΓ : ∀ x y, Γ.Adj x y ↔ x - y ∈ S) (hbot : Γ ≠ ⊥)
    {A B : Set V} (hA : Γ.IsClique A) (hB : Γ.IsIndepSet B) (hAB : A.ncard * B.ncard = Nat.card V)
    {a b : V} (ha : a ∈ A) (hb : b ∈ A) (hχa : T.χ a = 0) (hχb : T.χ b = 1)
    (hab : a - T.τ b ∉ S ∪ {0}) :
    IsCounterexample G T.group Γ 0 (T.equiv '' A) (T.equiv '' B) where
  primitive := hG
  le := hle
  regular := T.group_regular
  invariant := hinv
  not_complete := by
    rintro rfl
    exact T.inv_not_clique hΓ ha hb hχa hχb hab fun _ _ _ _ h => h
  not_null := hbot
  clique := by rwa [points_image]
  indep := by rwa [points_image]
  card_mul_card := by
    rw [Set.ncard_image_of_injective _ T.equiv.injective,
      Set.ncard_image_of_injective _ T.equiv.injective, hAB, Nat.card_congr T.equiv]
  inv_not_clique := T.inv_not_clique hΓ ha hb hχa hχb hab

end Twist

/-- The group of translations of `V`. -/
def translations (V : Type u) [AddCommGroup V] : Subgroup (Perm V) where
  carrier := Set.range Equiv.addRight
  mul_mem' := by
    rintro _ _ ⟨v, rfl⟩ ⟨u, rfl⟩; exact ⟨u + v, by ext x; simp [add_assoc]⟩
  one_mem' := ⟨0, by ext x; simp⟩
  inv_mem' := by rintro _ ⟨u, rfl⟩; exact ⟨-u, by ext x; simp⟩

/-- The translations form an abelian regular group. -/
theorem translations_regular_comm (V : Type u) [AddCommGroup V] :
    IsRegular (translations V) ∧ ∀ g ∈ translations V, ∀ h ∈ translations V, g * h = h * g := by
  constructor
  · intro x y
    refine ⟨⟨Equiv.addRight (y - x), _, rfl⟩, by simp, ?_⟩
    rintro ⟨_, u, rfl⟩ h
    have h' : x + u = y := h
    simp [← h']
  · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    ext x; simp [add_right_comm]

/-! ## The grid -/

section Grid

/-- The group `S_n ≀ S_2` in its product action on the cells of the grid `α × α`: permutations
of the first coordinate and of the second coordinate, possibly after exchanging the two
coordinates. -/
def gridGroup (α : Type u) : Subgroup (Perm (α × α)) where
  carrier := {g | ∃ f₁ f₂ : Perm α,
    (∀ p, g p = (f₁ p.1, f₂ p.2)) ∨ (∀ p, g p = (f₁ p.2, f₂ p.1))}
  mul_mem' := by
    rintro g h ⟨f₁, f₂, hg | hg⟩ ⟨k₁, k₂, hh | hh⟩
    · exact ⟨f₁ * k₁, f₂ * k₂, .inl fun p => by simp [hg, hh]⟩
    · exact ⟨f₁ * k₁, f₂ * k₂, .inr fun p => by simp [hg, hh]⟩
    · exact ⟨f₁ * k₂, f₂ * k₁, .inr fun p => by simp [hg, hh]⟩
    · exact ⟨f₁ * k₂, f₂ * k₁, .inl fun p => by simp [hg, hh]⟩
  one_mem' := ⟨1, 1, .inl fun p => by simp⟩
  inv_mem' := by
    rintro g ⟨f₁, f₂, hg | hg⟩
    · exact ⟨f₁⁻¹, f₂⁻¹, .inl fun p => by rw [Perm.inv_eq_iff_eq, hg]; simp⟩
    · exact ⟨f₂⁻¹, f₁⁻¹, .inr fun p => by rw [Perm.inv_eq_iff_eq, hg]; simp⟩

/-- Two distinct cells are adjacent when they agree in one coordinate. -/
def gridGraph (α : Type u) : SimpleGraph (α × α) where
  Adj p q := p ≠ q ∧ (p.1 = q.1 ∨ p.2 = q.2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma gridGroup_invariant (α : Type u) : ∀ g ∈ gridGroup α, ∀ x y,
    (gridGraph α).Adj (g x) (g y) ↔ (gridGraph α).Adj x y := by
  rintro g ⟨f₁, f₂, hg | hg⟩ x y
  · simp only [gridGraph, ne_eq, g.injective.eq_iff]
    simp [hg]
  · simp only [gridGraph, ne_eq, g.injective.eq_iff]
    simp [hg, or_comm]

variable {α : Type u}

lemma rc_mem (f₁ f₂ : Perm α) : Equiv.prodCongr f₁ f₂ ∈ gridGroup α :=
  ⟨f₁, f₂, .inl fun _ => rfl⟩

lemma sw_mem (f₁ f₂ : Perm α) :
    (Equiv.prodComm α α).trans (Equiv.prodCongr f₁ f₂) ∈ gridGroup α :=
  ⟨f₁, f₂, .inr fun _ => rfl⟩

/-- The product action is primitive when `α` has at least three elements. -/
theorem gridGroup_primitive (h3 : ∀ b d : α, ∃ z, z ≠ b ∧ z ≠ d) :
    IsPreprimitive (gridGroup α) (α × α) := by
  classical
  have : IsPretransitive (gridGroup α) (α × α) := ⟨fun x y =>
    ⟨⟨_, rc_mem (swap x.1 y.1) (swap x.2 y.2)⟩, by
      change (swap x.1 y.1 x.1, swap x.2 y.2 x.2) = y; simp⟩⟩
  refine ⟨fun {W} hW => ?_⟩
  have row : ∀ a b c, (a, b) ∈ W → (c, b) ∈ W → a ≠ c → W = Set.univ := by
    intro a b c h1 h2 hac
    have hr : ∀ x, (x, b) ∈ W := by
      intro x
      by_cases hx : a = x
      · rwa [← hx]
      have e : swap c x a = a := swap_apply_of_ne_of_ne hac hx
      have := block_closed hW (rc_mem (swap c x) 1) h1 (by simpa [e] using h1) h2
      simpa using this
    refine Set.eq_univ_of_forall fun ⟨x, y⟩ => ?_
    have := block_closed hW (sw_mem (swap x b) (swap b x)) (hr x)
      (by simpa using hr x) (hr (swap b x y))
    simpa using this
  have col : ∀ a b d, (a, b) ∈ W → (a, d) ∈ W → b ≠ d → W = Set.univ := by
    intro a b d h1 h2 hbd
    have := block_closed hW (sw_mem (swap a b) (swap a b)) h1 (by simpa using h1) h2
    refine row a b (swap a b d) h1 (by simpa using this) fun h => hbd ?_
    rw [eq_comm, swap_apply_eq_iff] at h
    simpa using h.symm
  by_cases hs : W.Subsingleton
  · exact .inl hs
  right
  obtain ⟨⟨a, b⟩, h1, ⟨c, d⟩, h2, hne⟩ := Set.not_subsingleton_iff.1 hs
  by_cases hac : a = c
  · subst hac; exact col a b d h1 h2 fun h => hne (by rw [h])
  by_cases hbd : b = d
  · subst hbd; exact row a b c h1 h2 hac
  obtain ⟨z, hzb, hzd⟩ := h3 b d
  have e : swap b z d = d := swap_apply_of_ne_of_ne (Ne.symm hbd) (Ne.symm hzd)
  have := block_closed hW (rc_mem 1 (swap b z)) h2 (by simpa [e] using h2) h1
  exact col a b z h1 (by simpa using this) hzb.symm

/-- The grid group does preserve a Cartesian structure, so it is not basic. -/
theorem gridGroup_preservesCartesianStructure [Nontrivial α] :
    PreservesCartesianStructure (gridGroup α) := by
  refine ⟨2, α, (finTwoArrowEquiv α).symm, le_rfl, inferInstance, ?_⟩
  rintro g ⟨f₁, f₂, hg | hg⟩
  · exact ⟨1, ![f₁, f₂], fun x i => by rw [hg]; fin_cases i <;> rfl⟩
  · exact ⟨swap 0 1, ![f₁, f₂], fun x i => by rw [hg]; fin_cases i <;> simp⟩

variable {n : ℕ}

/-- The exchange of coordinates and the parity of `x + y` on `(ℤ/n)²`, for even `n`. -/
def gridTwist (hn : 2 ∣ n) : Twist (ZMod n × ZMod n) where
  τ := AddEquiv.prodComm
  χ := (ZMod.castHom hn (ZMod 2)).toAddMonoidHom.comp
    (AddMonoidHom.fst (ZMod n) (ZMod n) + AddMonoidHom.snd (ZMod n) (ZMod n))
  τ_τ _ := rfl
  χ_τ x := by simp [add_comm]

lemma gridTwist_χ (hn : 2 ∣ n) (x y : ZMod n) :
    (gridTwist hn).χ (x, y) = ZMod.castHom hn (ZMod 2) (x + y) := rfl

@[simp] lemma gridTwist_τ (hn : 2 ∣ n) (x y : ZMod n) : (gridTwist hn).τ (x, y) = (y, x) := rfl

/-- The clique `A = {(0, y)}`. -/
def gridA (n : ℕ) : Set (ZMod n × ZMod n) := {p | p.1 = 0}

/-- The independent set `B = {(x, x)}`. -/
def gridB (n : ℕ) : Set (ZMod n × ZMod n) := {p | p.1 = p.2}

/-- The independent set `B' = {(x, x) : x ≠ n - 2, n - 1} ∪ {(n - 2, n - 1), (n - 1, n - 2)}`. -/
def gridB' (n : ℕ) : Set (ZMod n × ZMod n) :=
  {p | p.1 = p.2 ∧ p.1 ≠ -2 ∧ p.1 ≠ -1} ∪ {(-2, -1), (-1, -2)}

lemma gridB_eq (n : ℕ) : gridB n = Set.range fun x : ZMod n => (x, (1 : Perm (ZMod n)) x) := by
  ext ⟨x, y⟩; simp [gridB, eq_comm]

lemma gridB'_eq (n : ℕ) :
    gridB' n = Set.range fun x : ZMod n => (x, swap (-2 : ZMod n) (-1) x) := by
  ext ⟨x, y⟩
  simp only [gridB', Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq, Set.mem_range, exists_eq_left, swap_apply_def]
  split_ifs <;> grind

lemma natCast_ne_zero {n k : ℕ} (hk : 0 < k) (hkn : k < n) : (k : ZMod n) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hk hkn

lemma gridGroup_primitive_zmod (h4 : 4 ≤ n) :
    IsPreprimitive (gridGroup (ZMod n)) (ZMod n × ZMod n) := by
  have : NeZero n := ⟨by omega⟩
  refine gridGroup_primitive fun b d => ?_
  obtain ⟨z, -, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {b, d}) (t := (Finset.univ : Finset (ZMod n)))
    (by rw [Finset.card_univ, ZMod.card]; have := Finset.card_le_two (a := b) (b := d); omega)
  exact ⟨z, by simpa using hz⟩

lemma gridTwist_group_le (hn : 2 ∣ n) : (gridTwist hn).group ≤ gridGroup (ZMod n) := by
  rintro _ ⟨u, rfl⟩
  by_cases h : (gridTwist hn).χ u = 0
  · exact ⟨Equiv.addRight u.1, Equiv.addRight u.2, .inl fun p => by
      rw [Twist.perm_apply, ite_eq_left h]; rfl⟩
  · exact ⟨Equiv.addRight u.1, Equiv.addRight u.2, .inr fun p => by
      rw [Twist.perm_apply, ite_eq_right h]; rfl⟩

/-- The graph of any permutation `σ` can serve as the independent set. -/
lemma grid_isCounterexample (hn : 2 ∣ n) (h4 : 4 ≤ n) (σ : Perm (ZMod n)) :
    IsCounterexample (gridGroup (ZMod n)) (gridTwist hn).group (gridGraph (ZMod n)) 0
      ((gridTwist hn).equiv '' gridA n)
      ((gridTwist hn).equiv '' Set.range fun x : ZMod n => (x, σ x)) := by
  have : NeZero n := ⟨by omega⟩
  have h1 : (1 : ZMod n) ≠ 0 := by simpa using natCast_ne_zero (n := n) one_pos (by omega)
  have h2 : (2 : ZMod n) ≠ 0 := by simpa using natCast_ne_zero (n := n) two_pos (by omega)
  refine (gridTwist hn).isCounterexample (S := {s | s ≠ 0 ∧ (s.1 = 0 ∨ s.2 = 0)})
    (a := (0, 2)) (b := (0, 1)) (gridGroup_primitive_zmod h4) (gridTwist_group_le hn)
    (gridGroup_invariant _) ?_ ?_ ?_ ?_ ?_ rfl rfl ?_ ?_ ?_
  · intro x y; simp [gridGraph, sub_eq_zero]
  · intro h
    have : (gridGraph (ZMod n)).Adj (0, 0) (0, 1) := ⟨by simpa using h1.symm, .inl rfl⟩
    rw [h] at this
    exact this
  · intro p hp q hq hne
    exact ⟨hne, .inl (hp.trans hq.symm)⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne ⟨-, h | h⟩
    · exact hne (by simp only at h; rw [h])
    · exact hne (by simp only at h; rw [σ.injective h])
  · have hA : gridA n = Set.range fun y : ZMod n => ((0 : ZMod n), y) := by
      ext ⟨x, y⟩; simp [gridA, eq_comm]
    rw [hA, ← Set.image_univ, ← Set.image_univ, Set.ncard_image_of_injective _ fun x y h => by
      simpa using h, Set.ncard_image_of_injective _ fun x y h => (Prod.ext_iff.1 h).1,
      Set.ncard_univ, Nat.card_prod]
  · rw [gridTwist_χ, zero_add, map_ofNat]; decide
  · rw [gridTwist_χ, zero_add, map_one]
  · simp [h1, h2]

/-- **Theorem, part 1.** For every even `n ≥ 4` the group `S_n ≀ S_2` on the `n × n` grid gives a
counterexample. -/
theorem grid_counterexample (n : ℕ) (hn : Even n) (h4 : 4 ≤ n) :
    ∃ (H : Subgroup (Perm (ZMod n × ZMod n))) (A B : Set H),
      IsCounterexample (gridGroup (ZMod n)) H (gridGraph (ZMod n)) 0 A B ∧
      points 0 A = {p | p.1 = 0} ∧ points 0 B = {p | p.1 = p.2} := by
  refine ⟨(gridTwist hn.two_dvd).group, (gridTwist hn.two_dvd).equiv '' gridA n,
    (gridTwist hn.two_dvd).equiv '' gridB n, ?_, Twist.points_image _ _, Twist.points_image _ _⟩
  rw [gridB_eq]
  exact grid_isCounterexample hn.two_dvd h4 1

/-- For `n = 4` the set `A⁻¹` consists of the cells `(0,0)`, `(0,2)`, `(3,0)` and `(1,0)`. -/
theorem grid_four_inverse :
    points 0 ((gridTwist (n := 4) ⟨2, rfl⟩).equiv '' gridA 4)⁻¹ =
      {(0, 0), (0, 2), (3, 0), (1, 0)} := by
  rw [Twist.points_inv]
  ext ⟨x, y⟩
  simp only [Set.mem_image, gridA, Set.mem_ofPred_eq, Prod.exists, gridTwist_χ, gridTwist_τ,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x y
  decide

/-- **The conclusion about products fails too.** For every even `n ≥ 4` there is a counterexample
on the grid with the independent set `B'` in which two different pairs in `A × B` have the same
product and the products do not cover `H`. The product `b * a` applies `a` first; it is `a b` in
the written proof. -/
theorem grid_products_counterexample (n : ℕ) (hn : Even n) (h4 : 4 ≤ n) :
    ∃ (H : Subgroup (Perm (ZMod n × ZMod n))) (A B : Set H),
      IsCounterexample (gridGroup (ZMod n)) H (gridGraph (ZMod n)) 0 A B ∧
      points 0 A = {p | p.1 = 0} ∧ points 0 B = gridB' n ∧
      (∃ a ∈ A, ∃ b ∈ B, ∃ a' ∈ A, ∃ b' ∈ B, (a, b) ≠ (a', b') ∧ b * a = b' * a') ∧
      ∃ h : H, ∀ a ∈ A, ∀ b ∈ B, b * a ≠ h := by
  have h1 : (1 : ZMod n) ≠ 0 := by simpa using natCast_ne_zero (n := n) one_pos (by omega)
  have h2 : (2 : ZMod n) ≠ 0 := by simpa using natCast_ne_zero (n := n) two_pos (by omega)
  set T := gridTwist hn.two_dvd with hT
  have c0 : ∀ x : ZMod n, T.χ (x, x) = 0 := fun x => by
    rw [hT, gridTwist_χ, map_add]; exact CharTwo.add_self_eq_zero _
  have c1 : T.χ (-2, -1) = 1 := by
    rw [hT, gridTwist_χ, map_add, map_neg, map_neg, map_one, map_ofNat]; decide
  have c2 : T.χ (-1, -2) = 1 := by
    rw [hT, gridTwist_χ, map_add, map_neg, map_neg, map_one, map_ofNat]; decide
  have key : ∀ a b : ZMod n × ZMod n, T.equiv.symm (T.equiv b * T.equiv a) = T.perm b a :=
    fun a b => by
      change T.perm b (T.perm a 0) = _
      rw [T.perm_apply_zero]
  refine ⟨T.group, T.equiv '' gridA n, T.equiv '' gridB' n, ?_, T.points_image _,
    T.points_image _, ?_, T.equiv (-2, 0), ?_⟩
  · rw [gridB'_eq]
    exact grid_isCounterexample hn.two_dvd h4 _
  · refine ⟨_, ⟨(0, -1), rfl, rfl⟩, _, ⟨(0, 0), .inl ⟨rfl, ?_, ?_⟩, rfl⟩,
      _, ⟨(0, 2), rfl, rfl⟩, _, ⟨(-2, -1), .inr (.inl rfl), rfl⟩, ?_, ?_⟩
    · simpa using h2
    · simpa using h1
    · intro h
      have := T.equiv.injective (Prod.ext_iff.1 h).2
      exact h1 (by simpa using (Prod.ext_iff.1 this).2)
    · apply T.equiv.symm.injective
      rw [key, key, T.perm_apply, T.perm_apply, c0, c1]
      simp [hT]
  · rintro _ ⟨⟨a, y⟩, ha, rfl⟩ _ ⟨⟨x, z⟩, hb, rfl⟩ h
    have ha : a = 0 := ha
    subst ha
    have h := congrArg T.equiv.symm h
    rw [key, T.equiv.symm_apply_apply, T.perm_apply] at h
    rcases hb with ⟨hxz, hx, -⟩ | hb | hb
    · have hxz : x = z := hxz
      subst hxz
      rw [c0] at h
      exact hx (by simpa using (Prod.ext_iff.1 h).1)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hb
      rw [c1] at h
      have := (Prod.ext_iff.1 h).2
      simp [hT, h1] at this
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hb
      rw [c2] at h
      have := (Prod.ext_iff.1 h).2
      simp [hT, h2] at this

/-- The group of the first family contains the abelian regular group of translations. -/
theorem translations_le_gridGroup (n : ℕ) :
    translations (ZMod n × ZMod n) ≤ gridGroup (ZMod n) := by
  rintro _ ⟨u, rfl⟩
  exact ⟨Equiv.addRight u.1, Equiv.addRight u.2, .inl fun _ => rfl⟩

end Grid

/-! ## A basic group -/

section MatrixGroup

open Matrix

/-- The `2 × 2` matrices over `F`. -/
abbrev M2 (F : Type u) : Type u := Matrix (Fin 2) (Fin 2) F

variable (F : Type u) [Field F]

/-- The affine group of all maps `X ↦ P X Q + C` and `X ↦ P Xᵀ Q + C` with `P`, `Q` invertible. -/
def matrixGroup : Subgroup (Perm (M2 F)) where
  carrier := {g | ∃ P Q C : M2 F, IsUnit P ∧ IsUnit Q ∧
    ((∀ X, g X = P * X * Q + C) ∨ (∀ X, g X = P * Xᵀ * Q + C))}
  mul_mem' := by
    rintro g h ⟨P, Q, C, hP, hQ, hg | hg⟩ ⟨P', Q', C', hP', hQ', hh | hh⟩
    · exact ⟨P * P', Q' * Q, P * C' * Q + C, hP.mul hP', hQ'.mul hQ, .inl fun X => by
        simp only [Perm.mul_apply, hg, hh]; noncomm_ring⟩
    · exact ⟨P * P', Q' * Q, P * C' * Q + C, hP.mul hP', hQ'.mul hQ, .inr fun X => by
        simp only [Perm.mul_apply, hg, hh]; noncomm_ring⟩
    · exact ⟨P * Q'ᵀ, P'ᵀ * Q, P * C'ᵀ * Q + C, hP.mul ((isUnit_transpose _).2 hQ'),
        ((isUnit_transpose _).2 hP').mul hQ, .inr fun X => by
        simp only [Perm.mul_apply, hg, hh, transpose_add, transpose_mul]; noncomm_ring⟩
    · exact ⟨P * Q'ᵀ, P'ᵀ * Q, P * C'ᵀ * Q + C, hP.mul ((isUnit_transpose _).2 hQ'),
        ((isUnit_transpose _).2 hP').mul hQ, .inl fun X => by
        simp only [Perm.mul_apply, hg, hh, transpose_add, transpose_mul, transpose_transpose]
        noncomm_ring⟩
  one_mem' := ⟨1, 1, 0, isUnit_one, isUnit_one, .inl fun X => by simp⟩
  inv_mem' := by
    have cancel : ∀ P P' Q Q' C X : M2 F, P * P' = 1 → Q' * Q = 1 →
        P * (P' * X * Q' + -(P' * C * Q')) * Q + C = X := by
      intro P P' Q Q' C X h1 h2
      calc _ = (P * P') * X * (Q' * Q) - (P * P') * C * (Q' * Q) + C := by noncomm_ring
        _ = X := by rw [h1, h2]; simp
    rintro g ⟨_, _, C, ⟨P, rfl⟩, ⟨Q, rfl⟩, hg | hg⟩
    · refine ⟨(P⁻¹ : (M2 F)ˣ), (Q⁻¹ : (M2 F)ˣ), -((P⁻¹ : (M2 F)ˣ) * C * (Q⁻¹ : (M2 F)ˣ)),
        Units.isUnit _, Units.isUnit _, .inl fun X => ?_⟩
      rw [Perm.inv_eq_iff_eq, hg]
      exact (cancel _ _ _ _ C X P.mul_inv Q.inv_mul).symm
    · refine ⟨((Q⁻¹ : (M2 F)ˣ) : M2 F)ᵀ, ((P⁻¹ : (M2 F)ˣ) : M2 F)ᵀ,
        (-(((P⁻¹ : (M2 F)ˣ) : M2 F) * C * ((Q⁻¹ : (M2 F)ˣ) : M2 F)))ᵀ,
        (isUnit_transpose _).2 (Units.isUnit _), (isUnit_transpose _).2 (Units.isUnit _),
        .inr fun X => ?_⟩
      rw [Perm.inv_eq_iff_eq, hg]
      have e : (((Q⁻¹ : (M2 F)ˣ) : M2 F)ᵀ * Xᵀ * ((P⁻¹ : (M2 F)ˣ) : M2 F)ᵀ +
          (-(((P⁻¹ : (M2 F)ˣ) : M2 F) * C * ((Q⁻¹ : (M2 F)ˣ) : M2 F)))ᵀ)ᵀ =
          ((P⁻¹ : (M2 F)ˣ) : M2 F) * X * ((Q⁻¹ : (M2 F)ˣ) : M2 F) +
            -(((P⁻¹ : (M2 F)ˣ) : M2 F) * C * ((Q⁻¹ : (M2 F)ˣ) : M2 F)) := by
        simp only [transpose_add, transpose_mul, transpose_transpose, mul_assoc]
      rw [e]
      exact (cancel _ _ _ _ C X P.mul_inv Q.inv_mul).symm

/-- Two matrices are adjacent when their difference has rank 1. -/
def matrixGraph : SimpleGraph (M2 F) where
  Adj X Y := (X - Y).rank = 1
  symm := ⟨fun X Y h => by
    have e : Y - X = (-1 : M2 F) * (X - Y) := by simp
    rw [e, rank_mul_eq_right_of_isUnit_det _ _
      ((isUnit_iff_isUnit_det (-1 : M2 F)).1 isUnit_one.neg)]
    exact h⟩
  loopless := ⟨fun X h => by simp at h⟩

variable {F}

lemma rank_eq_one_iff (X : M2 F) : X.rank = 1 ↔ X ≠ 0 ∧ X.det = 0 := by
  constructor
  · intro h
    refine ⟨fun h0 => by simp [h0] at h, ?_⟩
    by_contra hd
    rw [rank_of_det_ne_zero hd] at h
    simp at h
  · rintro ⟨h0, hd⟩
    have hv : ∃ u v : Fin 2 → F, X = vecMulVec u v := by
      rw [det_fin_two] at hd
      by_cases h00 : X 0 0 = 0
      · by_cases h01 : X 0 1 = 0
        · exact ⟨![0, 1], ![X 1 0, X 1 1], by
            ext i j; fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply, h00, h01]⟩
        · have h10 : X 1 0 = 0 := by simpa [h00, h01] using hd
          exact ⟨![X 0 1, X 1 1], ![0, 1], by
            ext i j; fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply, h00, h10]⟩
      · refine ⟨![1, X 1 0 / X 0 0], ![X 0 0, X 0 1], ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply, h00]
        field_simp
        linear_combination hd
    obtain ⟨u, v, hX⟩ := hv
    have hle : X.rank ≤ 1 := by rw [hX]; exact rank_vecMulVec_le u v
    have hne : X.rank ≠ 0 := by
      intro hr
      obtain ⟨V, U, e, hV, hU, hM⟩ := exists_rank_normal_form X
      have hz : V * X * U = 0 := by
        rw [hM]
        ext i j
        rcases hi : e i with a | a
        · exact absurd a.2 (by omega)
        · rcases hj : e j with b | b
          · exact absurd b.2 (by omega)
          · simp [submatrix_apply, hi, hj]
      rw [hU.mul_left_eq_zero, hV.mul_right_eq_zero] at hz
      exact h0 hz
    omega

lemma matrixGroup_invariant : ∀ g ∈ matrixGroup F, ∀ X Y,
    (matrixGraph F).Adj (g X) (g Y) ↔ (matrixGraph F).Adj X Y := by
  have key : ∀ P Q C X Y : M2 F, IsUnit P → IsUnit Q →
      ((P * X * Q + C) - (P * Y * Q + C)).rank = (X - Y).rank := by
    intro P Q C X Y hP hQ
    have e : (P * X * Q + C) - (P * Y * Q + C) = P * (X - Y) * Q := by noncomm_ring
    rw [e, rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 hQ),
      rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 hP)]
  rintro g ⟨P, Q, C, hP, hQ, hg | hg⟩ X Y
  · change (g X - g Y).rank = 1 ↔ (X - Y).rank = 1
    rw [hg, hg, key _ _ _ _ _ hP hQ]
  · change (g X - g Y).rank = 1 ↔ (X - Y).rank = 1
    rw [hg, hg, key _ _ _ _ _ hP hQ, ← transpose_sub, rank_transpose]

/-- The group of the second family contains the abelian regular group of translations. -/
theorem translations_le_matrixGroup : translations (M2 F) ≤ matrixGroup F := by
  rintro _ ⟨C, rfl⟩
  exact ⟨1, 1, C, isUnit_one, isUnit_one, .inl fun X => by simp⟩

lemma mulMul_mem {P Q : (M2 F)ˣ} : (Units.mulLeft P).trans (Units.mulRight Q) ∈ matrixGroup F :=
  ⟨P, Q, 0, P.isUnit, Q.isUnit, .inl fun X => by simp⟩

/-- Every matrix is a sum of invertible matrices and their negatives. -/
lemma eq_top_of_units (S : AddSubgroup (M2 F)) (h : ∀ U : M2 F, IsUnit U → U ∈ S) (X : M2 F) :
    X ∈ S := by
  have h' : ∀ a b c d : F, a * d - b * c ≠ 0 → !![a, b; c, d] ∈ S := fun a b c d hd =>
    h _ ((isUnit_iff_isUnit_det _).2 (by rw [det_fin_two_of]; exact hd.isUnit))
  have e : X = !![1, X 0 1; 0, 1] - !![1, 0; 0, 1] + (!![1, 0; X 1 0, 1] - !![1, 0; 0, 1]) +
      (!![X 0 0, 1; 1, 0] - !![0, 1; 1, 0]) + (!![0, 1; 1, X 1 1] - !![0, 1; 1, 0]) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [e]
  refine S.add_mem (S.add_mem (S.add_mem ?_ ?_) ?_) ?_ <;>
    exact S.sub_mem (h' _ _ _ _ (by simp)) (h' _ _ _ _ (by simp))

/-- The affine group is primitive: a block that contains `0` is a two-sided ideal. -/
theorem matrixGroup_primitive : IsPreprimitive (matrixGroup F) (M2 F) := by
  have ht : ∀ C : M2 F, Equiv.addRight C ∈ matrixGroup F := fun C =>
    translations_le_matrixGroup ⟨C, rfl⟩
  have : IsPretransitive (matrixGroup F) (M2 F) := ⟨fun X Y =>
    ⟨⟨_, ht (Y - X)⟩, by change X + (Y - X) = Y; abel⟩⟩
  refine IsPreprimitive.of_isTrivialBlock_base (0 : M2 F) fun {W} h0 hW => ?_
  have hadd : ∀ {X Y}, X ∈ W → Y ∈ W → X + Y ∈ W := fun {X Y} hX hY =>
    block_closed hW (ht Y) h0 (by simpa using hY) hX
  have hneg : ∀ {X}, X ∈ W → -X ∈ W := fun {X} hX => by
    simpa using block_closed hW (ht (-X)) hX (by simpa using h0) h0
  have hmul : ∀ (P Q : (M2 F)ˣ) {X}, X ∈ W → (P : M2 F) * X * Q ∈ W := fun P Q {X} hX =>
    block_closed hW (mulMul_mem (P := P) (Q := Q)) h0 (by simpa using h0) hX
  let S : AddSubgroup (M2 F) :=
    { carrier := W, zero_mem' := h0, add_mem' := hadd, neg_mem' := hneg }
  have hl : ∀ {X Y : M2 F}, Y ∈ W → X * Y ∈ W := fun {X Y} hY =>
    eq_top_of_units (S.comap (AddMonoidHom.mulRight Y))
      (by rintro _ ⟨P, rfl⟩; change (P : M2 F) * Y ∈ W; simpa using hmul P 1 hY) X
  have hr : ∀ {X Y : M2 F}, X ∈ W → X * Y ∈ W := fun {X Y} hX =>
    eq_top_of_units (S.comap (AddMonoidHom.mulLeft X))
      (by rintro _ ⟨Q, rfl⟩; change X * (Q : M2 F) ∈ W; simpa using hmul 1 Q hX) Y
  let I : TwoSidedIdeal (M2 F) := .mk' W h0 hadd hneg hl hr
  have hI : ∀ X, X ∈ I ↔ X ∈ W := fun X => TwoSidedIdeal.mem_mk' ..
  rcases eq_bot_or_eq_top I with h | h
  · left
    intro X hX Y hY
    rw [← hI, h, TwoSidedIdeal.mem_bot] at hX hY
    rw [hX, hY]
  · right
    exact Set.eq_univ_of_forall fun X => by rw [← hI, h]; trivial

/-- The stabilizer of `0` is transitive on the matrices of rank 1. -/
lemma exists_units_of_rank_one {X Y : M2 F} (hX : X ≠ 0 ∧ X.det = 0) (hY : Y ≠ 0 ∧ Y.det = 0) :
    ∃ P Q : (M2 F)ˣ, (P : M2 F) * X * Q = Y := by
  have base : ∀ X : M2 F, X 0 0 ≠ 0 → X.det = 0 →
      ∃ P Q : (M2 F)ˣ, X = (P : M2 F) * (!![1, 0; 0, 0] : M2 F) * (Q : M2 F) := by
    intro X h hd
    have u1 : IsUnit !![1, 0; X 1 0 / X 0 0, 1] := (isUnit_iff_isUnit_det _).2 (by simp)
    have u2 : IsUnit !![X 0 0, X 0 1; 0, 1] := (isUnit_iff_isUnit_det _).2 (by simp [h])
    refine ⟨u1.unit, u2.unit, ?_⟩
    rw [det_fin_two] at hd
    rw [IsUnit.unit_spec, IsUnit.unit_spec]
    ext i j; fin_cases i <;> fin_cases j <;> simp [h]
    field_simp
    linear_combination hd
  have us : IsUnit (!![0, 1; 1, 0] : M2 F) := (isUnit_iff_isUnit_det _).2 (by simp)
  have ss : (!![0, 1; 1, 0] : M2 F) * !![0, 1; 1, 0] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have col : ∀ X : M2 F, (X 0 0 ≠ 0 ∨ X 0 1 ≠ 0) → X.det = 0 →
      ∃ P Q : (M2 F)ˣ, X = (P : M2 F) * (!![1, 0; 0, 0] : M2 F) * (Q : M2 F) := by
    intro X h hd
    by_cases h0 : X 0 0 = 0
    · obtain ⟨P, Q, e⟩ := base (X * !![0, 1; 1, 0])
        (by simpa [mul_apply, h0] using h) (by rw [det_mul, hd, zero_mul])
      refine ⟨P, Q * us.unit, ?_⟩
      rw [Units.val_mul, IsUnit.unit_spec, ← mul_assoc, ← e, mul_assoc, ss, mul_one]
    · exact base X h0 hd
  have all : ∀ X : M2 F, X ≠ 0 → X.det = 0 →
      ∃ P Q : (M2 F)ˣ, X = (P : M2 F) * (!![1, 0; 0, 0] : M2 F) * (Q : M2 F) := by
    intro X h hd
    by_cases h0 : X 0 0 ≠ 0 ∨ X 0 1 ≠ 0
    · exact col X h0 hd
    push Not at h0
    have h1 : X 1 0 ≠ 0 ∨ X 1 1 ≠ 0 := by
      by_contra h1
      push Not at h1
      exact h (by ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1])
    obtain ⟨P, Q, e⟩ := col (!![0, 1; 1, 0] * X)
      (by simpa [mul_apply] using h1) (by rw [det_mul, hd, mul_zero])
    refine ⟨us.unit * P, Q, ?_⟩
    rw [Units.val_mul, IsUnit.unit_spec, mul_assoc, mul_assoc, ← mul_assoc (P : M2 F), ← e,
      ← mul_assoc, ss, one_mul]
  obtain ⟨P, Q, hX⟩ := all X hX.1 hX.2
  obtain ⟨P', Q', hY⟩ := all Y hY.1 hY.2
  refine ⟨P' * P⁻¹, Q⁻¹ * Q', ?_⟩
  rw [hX, hY]
  simp [mul_assoc]

section Count

variable [Finite F]

lemma ncard_isUnit : {X : M2 F | IsUnit X}.ncard =
    (Nat.card F ^ 2 - 1) * (Nat.card F ^ 2 - Nat.card F) := by
  have := Fintype.ofFinite F
  have e : {X : M2 F | IsUnit X} = (fun U : GL (Fin 2) F => (U : M2 F)) '' Set.univ := by
    ext X; simp [IsUnit]
  rw [e, Set.ncard_image_of_injective _ Units.val_injective, Set.ncard_univ, card_GL_field]
  simp [Fin.prod_univ_two, Nat.card_eq_fintype_card]

omit [Field F] [Finite F] in
lemma card_M2 : Nat.card (M2 F) = Nat.card F ^ 4 := by
  rw [show M2 F = (Fin 2 → Fin 2 → F) from rfl, Nat.card_fun, Nat.card_fun, Nat.card_fin, ← pow_mul]

lemma ncard_rank_one : {X : M2 F | X ≠ 0 ∧ X.det = 0}.ncard =
    (Nat.card F ^ 2 - 1) * (Nat.card F + 1) := by
  have h1 : {X : M2 F | IsUnit X}ᶜ = insert 0 {X : M2 F | X ≠ 0 ∧ X.det = 0} := by
    ext X
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
      not_not, Set.mem_insert_iff]
    by_cases h : X = 0 <;> simp [h]
  have h2 := Set.ncard_add_ncard_compl {X : M2 F | IsUnit X}
  rw [h1, Set.ncard_insert_of_notMem (by simp), ncard_isUnit, card_M2] at h2
  have hq : 1 < Nat.card F := Finite.one_lt_card
  generalize Nat.card F = q at *
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hq
  have e1 : (1 + r + 1) ^ 2 - 1 = (r + 1) * (r + 3) := by
    rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring
  have e2 : (1 + r + 1) ^ 2 - (1 + r + 1) = (r + 1) * (r + 2) := by
    rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring
  rw [e1, e2] at h2
  rw [e1]
  nlinarith

end Count

end MatrixGroup

/-- Bernoulli's inequality in the form used for basic groups. -/
lemma mul_sub_one_le {m k s : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) (h : k ^ m = s ^ 2) :
    m * (k - 1) ≤ 2 * (s - 1) := by
  have hs : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · have := Nat.pow_pos (n := m) hk; omega
    · exact hs
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have b := one_add_mul_self_le_rpow_one_add (s := (k : ℝ) - 1) (by linarith)
    (p := (m : ℝ) / 2) (by linarith)
  have e : (1 + ((k : ℝ) - 1)) ^ ((m : ℝ) / 2) = s := by
    rw [add_sub_cancel, ← Real.sqrt_sq (Nat.cast_nonneg s : (0 : ℝ) ≤ s),
      show ((s : ℝ) ^ 2) = (k : ℝ) ^ m by exact_mod_cast h.symm, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    ring_nf
  rw [e] at b
  have : ((m * (k - 1) : ℕ) : ℝ) ≤ ((2 * (s - 1) : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub hk, Nat.cast_sub hs]
    linarith
  exact_mod_cast this

/-- In a Cartesian structure, at most `m (|K| - 1)` points differ from a given one in exactly one
coordinate. -/
lemma ncard_neighbours_le {Ω K : Type u} [Finite K] {m : ℕ} (φ : Ω ≃ (Fin m → K)) (o : Ω) :
    {x | ∃! i, φ x i ≠ φ o i}.ncard ≤ m * (Nat.card K - 1) := by
  classical
  have := Fintype.ofFinite K
  have hsub : {x | ∃! i, φ x i ≠ φ o i} ⊆
      ((Finset.univ.sigma fun i : Fin m => Finset.univ.erase (φ o i)).image
        fun p => φ.symm (Function.update (φ o) p.1 p.2) : Finset Ω) := by
    rintro x ⟨i, hi, hu⟩
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_sigma,
      Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    refine ⟨⟨i, φ x i⟩, hi, ?_⟩
    rw [Equiv.symm_apply_eq]
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp only [Function.update_of_ne hj]
      by_contra h
      exact hj (hu j (Ne.symm h))
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine Finset.card_image_le.trans ?_
  simp [Finset.card_sigma, Nat.card_eq_fintype_card]

section MatrixFamily

open Matrix

variable {F : Type u} [Field F] [Finite F]

/-- The affine group preserves no Cartesian structure when `q ≥ 4`. The points at distance one
from `0` in such a structure form a set that is invariant under the stabilizer of `0`. It would
contain all matrices of rank 1 or all invertible matrices, and it is too small for that. -/
theorem matrixGroup_not_cartesian (h4 : 4 ≤ Nat.card F) :
    ¬ PreservesCartesianStructure (matrixGroup F) := by
  classical
  rintro ⟨m, K, φ, hm, hK, hG⟩
  have i0 : Fin m := ⟨0, by omega⟩
  have : Finite K := Finite.of_injective (fun a => φ.symm fun _ => a) fun a b h =>
    congrFun (φ.symm.injective h) i0
  set U : Set (M2 F) := {x | ∃! i, φ x i ≠ φ 0 i} with hU
  have hinv : ∀ (P Q : (M2 F)ˣ) (X : M2 F), X ∈ U → (P : M2 F) * X * Q ∈ U := by
    rintro P Q X ⟨i, hi, hu⟩
    obtain ⟨σ, f, h⟩ := hG _ (mulMul_mem (P := P) (Q := Q))
    have hX := h X
    have h0 := h 0
    simp only [Equiv.trans_apply, Units.mulLeft_apply, Units.mulRight_apply, mul_zero,
      zero_mul] at hX h0
    have key : ∀ j, φ ((P : M2 F) * X * Q) j ≠ φ 0 j ↔ φ X (σ j) ≠ φ 0 (σ j) := fun j => by
      rw [hX, h0 j, (f j).injective.ne_iff]
    refine ⟨σ.symm i, (key _).2 (by simpa using hi), fun j hj => ?_⟩
    rw [Equiv.eq_symm_apply]
    exact hu _ ((key j).1 hj)
  have hcard : Nat.card K ^ m = (Nat.card F ^ 2) ^ 2 := by
    rw [← pow_mul, ← card_M2, Nat.card_congr φ, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin m),
      Fintype.card_fin]
  have hle : U.ncard ≤ 2 * (Nat.card F ^ 2 - 1) :=
    (ncard_neighbours_le φ 0).trans (mul_sub_one_le hm Nat.card_pos hcard)
  obtain ⟨X, hX⟩ : U.Nonempty := by
    obtain ⟨a, ha⟩ := exists_ne (φ 0 i0)
    refine ⟨φ.symm (Function.update (φ 0) i0 a), i0, by simpa using ha, fun j hj => ?_⟩
    by_contra h
    simp [Function.update_of_ne h] at hj
  have hX0 : X ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi, -⟩ := hX
    exact hi rfl
  have hpos : 0 < Nat.card F ^ 2 - 1 := Nat.sub_pos_of_lt (by nlinarith)
  have hge : (Nat.card F ^ 2 - 1) * 3 ≤ U.ncard := by
    by_cases hd : X.det = 0
    · refine le_trans ?_ (Set.ncard_le_ncard (s := {Y : M2 F | Y ≠ 0 ∧ Y.det = 0}) fun Y hY => ?_)
      · rw [ncard_rank_one]; exact Nat.mul_le_mul_left _ (by omega)
      · obtain ⟨P, Q, rfl⟩ := exists_units_of_rank_one ⟨hX0, hd⟩ hY
        exact hinv P Q X hX
    · refine le_trans ?_ (Set.ncard_le_ncard (s := {Y : M2 F | IsUnit Y}) fun Y hY => ?_)
      · rw [ncard_isUnit]
        exact Nat.mul_le_mul_left _ (Nat.le_sub_of_add_le (by nlinarith))
      · obtain ⟨V, rfl⟩ := hY
        obtain ⟨Z, rfl⟩ := (isUnit_iff_isUnit_det X).2 (Ne.isUnit hd)
        simpa using hinv (V * Z⁻¹) 1 _ hX
  omega

variable [CharP F 2]

/-- The transposition and the map `X ↦ l(x₁₁)`. -/
def matrixTwist (l : F →+ ZMod 2) : Twist (M2 F) where
  τ := transposeAddEquiv (Fin 2) (Fin 2) F
  χ := l.comp (entryAddMonoidHom F 0 0)
  τ_τ _ := rfl
  χ_τ _ := rfl

/-- The matrices `!![x, t y; y, x + y]`. If `t` is not of the form `z² + z`, they represent the
multiplications of the field with `q²` elements in a basis over `F`. -/
def fieldSet (t : F) : Set (M2 F) := Set.range fun p : F × F => !![p.1, t * p.2; p.2, p.1 + p.2]

omit [Finite F] [CharP F 2] in
lemma fieldSet_det {t : F} (ht : ∀ z : F, z * z + z ≠ t) (x y : F)
    (h : (!![x, t * y; y, x + y] : M2 F).det = 0) : (!![x, t * y; y, x + y] : M2 F) = 0 := by
  rw [det_fin_two_of] at h
  have hy : y = 0 := by
    by_contra hy
    refine ht (x / y) ?_
    field_simp
    linear_combination h
  subst hy
  have hx : x = 0 := by simpa using h
  subst hx
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- **Theorem, part 2.** For every field `F` with `q = 2 ^ k ≥ 4` elements the affine group
`X ↦ P X Q + C`, `X ↦ P Xᵀ Q + C` on the `2 × 2` matrices gives a counterexample, and this group
is basic. -/
theorem matrix_counterexample {F : Type u} [Field F] {k : ℕ} (hk : 2 ≤ k)
    (hF : Nat.card F = 2 ^ k) :
    IsBasic (matrixGroup F) ∧ ∃ (H : Subgroup (Perm (M2 F))) (A B : Set H),
      IsCounterexample (matrixGroup F) H (matrixGraph F) 0 A B ∧
      points 0 A = {X | X 1 = 0} := by
  have : Finite F := Nat.finite_of_card_ne_zero (by rw [hF]; positivity)
  have := Fintype.ofFinite F
  have h4 : 4 ≤ Nat.card F := by
    rw [hF]; exact Nat.pow_le_pow_right (n := 2) two_pos hk
  have : CharP F 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact charP_of_card_eq_prime_pow (f := k) (by rw [← Nat.card_eq_fintype_card, hF])
  refine ⟨⟨matrixGroup_primitive, matrixGroup_not_cartesian h4⟩, ?_⟩
  -- a nonzero additive map to `ℤ/2`
  obtain ⟨l, c, hc⟩ : ∃ (l : F →+ ZMod 2) (c : F), l c = 1 := by
    let _ := ZMod.algebra F 2
    have h := (Module.forall_dual_apply_eq_zero_iff (ZMod 2) (1 : F)).not.2 one_ne_zero
    push Not at h
    obtain ⟨l, hl⟩ := h
    have two : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    exact ⟨l.toAddMonoidHom, 1, two _ hl⟩
  -- an element that is not of the form `z² + z`
  obtain ⟨t, ht⟩ : ∃ t : F, ∀ z : F, z * z + z ≠ t := by
    by_contra h
    push Not at h
    have hi := Finite.injective_iff_surjective.2 h
    have := @hi 0 1 (by simp [CharTwo.add_self_eq_zero])
    exact zero_ne_one this
  refine ⟨(matrixTwist l).group, (matrixTwist l).equiv '' {X | X 1 = 0},
    (matrixTwist l).equiv '' fieldSet t, ?_, Twist.points_image _ _⟩
  refine (matrixTwist l).isCounterexample (S := {X | X.rank = 1}) (a := !![0, 1; 0, 0])
    (b := !![c, 1; 0, 0]) matrixGroup_primitive ?_ matrixGroup_invariant (fun _ _ => Iff.rfl)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨C, rfl⟩
    by_cases h : (matrixTwist l).χ C = 0
    · exact ⟨1, 1, C, isUnit_one, isUnit_one, .inl fun X => by
        rw [Twist.perm_apply, ite_eq_left h]; simp⟩
    · exact ⟨1, 1, C, isUnit_one, isUnit_one, .inr fun X => by
        rw [Twist.perm_apply, ite_eq_right h]; simp [matrixTwist]⟩
  · intro h
    have : (matrixGraph F).Adj !![1, 0; 0, 0] 0 := (rank_eq_one_iff _).2 (by
      refine ⟨fun h => ?_, by simp⟩
      simpa using congrFun (congrFun h 0) 0)
    rw [h] at this
    exact this
  · intro X hX Y hY hne
    refine (rank_eq_one_iff _).2 ⟨sub_ne_zero.2 hne, ?_⟩
    have hX : X 1 = 0 := hX
    have hY : Y 1 = 0 := hY
    simp [det_fin_two, hX, hY]
  · rintro _ ⟨p, rfl⟩ _ ⟨r, rfl⟩ hne h
    have h := ((rank_eq_one_iff _).1 h).2
    have e : (!![p.1, t * p.2; p.2, p.1 + p.2] - !![r.1, t * r.2; r.2, r.1 + r.2] : M2 F) =
        !![p.1 - r.1, t * (p.2 - r.2); p.2 - r.2, (p.1 - r.1) + (p.2 - r.2)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    rw [e] at h
    exact hne (sub_eq_zero.1 (e.trans (fieldSet_det ht _ _ h)))
  · have hA : {X : M2 F | X 1 = 0} =
        (fun p : F × F => (!![p.1, p.2; 0, 0] : M2 F)) '' Set.univ := by
      ext X
      simp only [Set.mem_ofPred_eq, Set.image_univ, Set.mem_range, Prod.exists]
      constructor
      · intro h
        exact ⟨X 0 0, X 0 1, by ext i j; fin_cases i <;> fin_cases j <;> simp [h]⟩
      · rintro ⟨x, y, rfl⟩
        ext j; fin_cases j <;> simp
    have i1 : Function.Injective fun p : F × F => (!![p.1, p.2; 0, 0] : M2 F) := fun p r h =>
      Prod.ext (by simpa using congrFun (congrFun h 0) 0) (by simpa using congrFun (congrFun h 0) 1)
    have i2 : Function.Injective fun p : F × F =>
        (!![p.1, t * p.2; p.2, p.1 + p.2] : M2 F) := fun p r h =>
      Prod.ext (by simpa using congrFun (congrFun h 0) 0) (by simpa using congrFun (congrFun h 1) 0)
    rw [hA, fieldSet, ← Set.image_univ, Set.ncard_image_of_injective _ i1,
      Set.ncard_image_of_injective _ i2, Set.ncard_univ, Nat.card_prod, card_M2]
    ring
  · ext j; fin_cases j <;> simp
  · ext j; fin_cases j <;> simp
  · simp [matrixTwist]
  · simpa [matrixTwist] using hc
  · have e : (!![0, 1; 0, 0] - (matrixTwist l).τ !![c, 1; 0, 0] : M2 F) = !![-c, 1; -1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [matrixTwist]
    have hd : (!![-c, 1; -1, 0] : M2 F).det = 1 := by simp
    rw [e]
    rintro (h | h)
    · rw [((rank_eq_one_iff _).1 h).2] at hd
      exact zero_ne_one hd
    · rw [Set.mem_singleton_iff.1 h] at hd
      simp at hd

end MatrixFamily

/-- **The answer to Problem 20 is no.** -/
theorem cameron_problem_20_false : ¬ CameronProblem20 := by
  intro h
  obtain ⟨H, A, B, hc, -⟩ := grid_counterexample 4 (by decide) le_rfl
  have : Finite (ZMod 4 × ZMod 4) := inferInstance
  exact hc.inv_not_clique (h _ _ H _ 0 A B hc.primitive hc.le hc.regular hc.invariant
    hc.not_complete hc.not_null hc.clique hc.indep hc.card_mul_card)

open Equiv MulAction

variable {Ω : Type*}

/-- A regular permutation group has as many elements as there are points. -/
theorem IsRegular.card_eq {H : Subgroup (Perm Ω)} (hH : IsRegular H) (o : Ω) :
    Nat.card H = Nat.card Ω :=
  Nat.card_eq_of_bijective (fun h : H => (h : Perm Ω) o)
    ⟨fun _ k h => (hH o ((k : Perm Ω) o)).unique h rfl, fun y => (hH o y).exists⟩

/-- The positive statement recorded with Problem 20: if `G` also contains the multiplications by
`H` on the other side, then `A⁻¹` is a clique whenever `A` is one. -/
theorem inv_isClique_of_other_multiplications {G H : Subgroup (Perm Ω)} {Γ : SimpleGraph Ω}
    {o : Ω} {A : Set H} (hle : H ≤ G)
    (hΓ : ∀ g ∈ G, ∀ x y, Γ.Adj (g x) (g y) ↔ Γ.Adj x y)
    (hG : ∀ h : H, ∃ g ∈ G, ∀ k : H, g ((k : Perm Ω) o) = ((k * h : H) : Perm Ω) o)
    (hA : Γ.IsClique (points o A)) : Γ.IsClique (points o A⁻¹) := by
  have hH := fun g hg => hΓ g (hle hg)
  rintro _ ⟨h, hh, rfl⟩ _ ⟨k, hk, rfl⟩ hne
  change Γ.Adj ((h : Perm Ω) o) ((k : Perm Ω) o)
  have hne' : ((k⁻¹ : H) : Perm Ω) o ≠ ((h⁻¹ : H) : Perm Ω) o := by
    intro he
    apply hne
    obtain ⟨g₁, -, e₁⟩ := hG h
    have a := e₁ k⁻¹
    have b := e₁ h⁻¹
    rw [he, b, inv_mul_cancel] at a
    have a' := congrArg (k : Perm Ω) a
    simpa using a'.symm
  have adj := hA ⟨_, hk, rfl⟩ ⟨_, hh, rfl⟩ hne'
  obtain ⟨g₁, hg₁, e₁⟩ := hG h
  have := (hΓ g₁ hg₁ _ _).2 adj
  simp only [e₁, inv_mul_cancel] at this
  have := (hH k k.2 _ _).2 this
  simpa using this

/-- In particular the answer to Problem 20 is yes when `H` is abelian. -/
theorem inv_isClique_of_comm {G H : Subgroup (Perm Ω)} {Γ : SimpleGraph Ω} {o : Ω} {A : Set H}
    (hle : H ≤ G) (hΓ : ∀ g ∈ G, ∀ x y, Γ.Adj (g x) (g y) ↔ Γ.Adj x y)
    (hcomm : ∀ h k : H, h * k = k * h) (hA : Γ.IsClique (points o A)) :
    Γ.IsClique (points o A⁻¹) :=
  inv_isClique_of_other_multiplications hle hΓ
    (fun h => ⟨h, hle h.2, fun k => by rw [hcomm k h]; rfl⟩) hA

/-- Hence the regular subgroup `H` of a counterexample is never abelian. -/
theorem IsCounterexample.not_comm {G H : Subgroup (Perm Ω)} {Γ : SimpleGraph Ω} {o : Ω}
    {A B : Set H} (hc : IsCounterexample G H Γ o A B) : ¬ ∀ h k : H, h * k = k * h :=
  fun h => hc.inv_not_clique (inv_isClique_of_comm hc.le hc.invariant h hc.clique)

end InverseCliques
