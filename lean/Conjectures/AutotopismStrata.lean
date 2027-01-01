/-
Signs and lift counts for autotopism strata of Latin squares, after
`results/alon-tarsi-autotopism-signed-strata/PROOF.md`.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace AutotopismStrata

open Finset Equiv

/-! ### The sign on a fixed autotopism stratum -/

section Sign

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The Alon–Tarsi sign: the product of the signs of the row and column permutations. -/
def sign (ρ κ : X → Perm X) : ℤˣ := (∏ i, Perm.sign (ρ i)) * ∏ j, Perm.sign (κ j)

omit [DecidableEq X] in
/-- If every cycle of a permutation has even length, its cycles can be coloured
alternately. -/
theorem exists_alternating (α : Perm X) (even : ∀ i, Even (Function.minimalPeriod α i)) :
    ∃ A : Finset X, ∀ i, α i ∈ A ↔ i ∉ A := by
  classical
  let r : Setoid X := Perm.SameCycle.setoid α
  let rep : X → X := fun i => (Quotient.mk r i).out
  have same : ∀ i, ∃ t : ℕ, (α ^ t) (rep i) = i := fun i =>
    Perm.SameCycle.exists_nat_pow_eq (show α.SameCycle (rep i) i from Quotient.mk_out i)
  choose t ht using same
  have repα : ∀ i, rep (α i) = rep i := fun i => by
    change (Quotient.mk r (α i)).out = (Quotient.mk r i).out
    rw [Quotient.sound (show r (α i) i from (Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl α i)))]
  -- the parity of the time taken from the representative is well defined
  have parity : ∀ x a b, (α ^ a) x = (α ^ b) x → (Even a ↔ Even b) := by
    intro x a b h
    rw [Perm.coe_pow, Perm.coe_pow] at h
    have pos : 0 < Function.minimalPeriod α x :=
      Function.minimalPeriod_pos_of_mem_periodicPts (α.injective.mem_periodicPts x)
    have mod : a % Function.minimalPeriod α x = b % Function.minimalPeriod α x := by
      refine (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (Nat.mod_lt _ pos)
        (Nat.mod_lt _ pos)).1 ?_
      rwa [Function.iterate_mod_minimalPeriod_eq, Function.iterate_mod_minimalPeriod_eq]
    have two := (even x).two_dvd
    rw [Nat.even_iff, Nat.even_iff, ← Nat.mod_mod_of_dvd a two, ← Nat.mod_mod_of_dvd b two, mod]
  refine ⟨univ.filter fun i => Even (t i), fun i => ?_⟩
  have step : (α ^ (t (α i))) (rep i) = (α ^ (t i + 1)) (rep i) := by
    conv_lhs => rw [← repα i]
    rw [ht (α i), pow_succ', Perm.mul_apply, ht i]
  simp only [mem_filter, mem_univ, true_and]
  rw [parity _ _ _ step, Nat.even_add_one]

/-- A set which `α` exchanges with its complement is half of everything. -/
theorem card_alternating (α : Perm X) (A : Finset X) (alt : ∀ i, α i ∈ A ↔ i ∉ A) :
    A.map α.toEmbedding = Aᶜ ∧ 2 * #A = Fintype.card X := by
  have image : A.map α.toEmbedding = Aᶜ := by
    ext x
    rw [mem_map_equiv, mem_compl]
    have := alt (α.symm x)
    rw [α.apply_symm_apply] at this
    tauto
  refine ⟨image, ?_⟩
  have h := congrArg card image
  rw [card_map, card_compl] at h
  have := card_le_univ A
  omega

/-- A sign which is multiplied by `f` at each step of `α` has total product
`f ^ (n / 2)`. -/
theorem prod_alternating (α : Perm X) (A : Finset X) (alt : ∀ i, α i ∈ A ↔ i ∉ A)
    (s : X → ℤˣ) (f : ℤˣ) (step : ∀ i, s (α i) = s i * f) :
    ∏ i, s i = f ^ (Fintype.card X / 2) := by
  obtain ⟨image, half⟩ := card_alternating α A alt
  have pair : ∀ i ∈ A, s i * s (α i) = f := fun i _ => by
    rw [step, ← mul_assoc, Int.units_mul_self, one_mul]
  rw [← prod_mul_prod_compl A s, ← image, prod_map]
  change (∏ i ∈ A, s i) * ∏ i ∈ A, s (α i) = _
  rw [← prod_mul_distrib, prod_congr rfl pair, prod_const]
  congr 1
  omega

/-- **The sign is constant on a stratum with even cycles.** Let `ρ` and `κ` be the rows and
columns of a Latin square fixed by the autotopism `(α, β, γ)`. If all cycles of `α` and `β`
have even length, the sign of the square is `(sgn α · sgn β) ^ (n / 2)`. -/
theorem sign_of_even_cycles (ρ κ : X → Perm X) (α β γ : Perm X)
    (rows : ∀ i j, ρ (α i) (β j) = γ (ρ i j)) (cols : ∀ i j, κ (β j) (α i) = γ (κ j i))
    (hα : ∀ i, Even (Function.minimalPeriod α i))
    (hβ : ∀ j, Even (Function.minimalPeriod β j)) :
    sign ρ κ = (Perm.sign α * Perm.sign β) ^ (Fintype.card X / 2) := by
  obtain ⟨A, hA⟩ := exists_alternating α hα
  obtain ⟨B, hB⟩ := exists_alternating β hβ
  have move : ∀ (σ τ π : Perm X), (∀ j, τ (π j) = γ (σ j)) →
      Perm.sign τ = Perm.sign σ * (Perm.sign π * Perm.sign γ) := by
    intro σ τ π h
    have e : τ * π = γ * σ := Equiv.ext h
    have := congrArg Perm.sign e
    rw [map_mul, map_mul] at this
    calc Perm.sign τ = Perm.sign τ * Perm.sign π * Perm.sign π := by
          rw [mul_assoc, Int.units_mul_self, mul_one]
      _ = _ := by rw [this]; ac_rfl
  unfold sign
  rw [prod_alternating α A hA (fun i => Perm.sign (ρ i)) (Perm.sign β * Perm.sign γ)
      fun i => move _ _ β (rows i),
    prod_alternating β B hB (fun j => Perm.sign (κ j)) (Perm.sign α * Perm.sign γ)
      fun j => move _ _ α fun i => cols i j, ← mul_pow]
  congr 1
  rw [mul_mul_mul_comm, Int.units_mul_self, mul_one, mul_comm]

end Sign

/-! ### Cyclic quotient skeletons -/

variable {m d : ℕ} (K : Fin m → Fin m → ZMod d → Fin m)

/-- The slots of colour `k` in row orbit `i`. -/
abbrev RowSlots (i k : Fin m) := {p : Fin m × ZMod d // K i p.1 p.2 = k}

/-- The slots of colour `k` in column orbit `j`. -/
abbrev ColSlots (j k : Fin m) := {p : Fin m × ZMod d // K p.1 j p.2 = k}

/-- `z` is a legal lift of the skeleton `K`. -/
structure Legal (z : Fin m → Fin m → ZMod d → ZMod d) : Prop where
  row : ∀ i k, Function.Bijective fun e : RowSlots K i k => z i e.1.1 e.1.2
  col : ∀ j k, Function.Bijective fun e : ColSlots K j k => z e.1.1 j e.1.2 - e.1.2

/-- The entries of an equivariant square. -/
def entry (z : Fin m → Fin m → ZMod d → ZMod d) (r c : Fin m × ZMod d) : Fin m × ZMod d :=
  (K r.1 c.1 (c.2 - r.2), r.2 + z r.1 c.1 (c.2 - r.2))

/-- The square given by `K` and `z` is Latin exactly when the lift is legal. -/
theorem latin_iff [NeZero d] (z : Fin m → Fin m → ZMod d → ZMod d) :
    ((∀ r, Function.Bijective (entry K z r)) ∧
      ∀ c, Function.Bijective fun r => entry K z r c) ↔ Legal K z := by
  constructor
  · rintro ⟨rows, cols⟩
    refine ⟨fun i k => ⟨fun e e' h => ?_, fun t => ?_⟩, fun j k => ⟨fun e e' h => ?_, fun t => ?_⟩⟩
    · have : entry K z (i, 0) (e.1.1, e.1.2) = entry K z (i, 0) (e'.1.1, e'.1.2) := by
        simp only [entry, sub_zero, zero_add, e.2, e'.2]
        exact Prod.ext rfl h
      exact Subtype.ext ((rows _).1 this)
    · obtain ⟨⟨j, y⟩, h⟩ := (rows (i, 0)).2 (k, t)
      simp only [entry, sub_zero, zero_add, Prod.mk.injEq] at h
      exact ⟨⟨(j, y), h.1⟩, h.2⟩
    · have : entry K z (e.1.1, -e.1.2) (j, 0) = entry K z (e'.1.1, -e'.1.2) (j, 0) := by
        simp only [entry, zero_sub, neg_neg, e.2, e'.2]
        refine Prod.ext rfl ?_
        change -e.1.2 + _ = -e'.1.2 + _
        rw [neg_add_eq_sub, neg_add_eq_sub]; exact h
      have := Prod.mk.injEq .. ▸ (cols (j, 0)).1 this
      exact Subtype.ext (Prod.ext this.1 (neg_injective this.2))
    · obtain ⟨⟨i, x⟩, h⟩ := (cols (j, 0)).2 (k, t)
      simp only [entry, zero_sub, Prod.mk.injEq] at h
      refine ⟨⟨(i, -x), h.1⟩, ?_⟩
      change z i j (-x) - -x = t
      rw [sub_neg_eq_add, add_comm]; exact h.2
  · intro L
    constructor
    · intro r
      refine (Finite.injective_iff_bijective).1 fun c c' h => ?_
      simp only [entry, Prod.mk.injEq] at h
      have := (L.row r.1 (K r.1 c.1 (c.2 - r.2))).1
        (a₁ := ⟨(c.1, c.2 - r.2), rfl⟩) (a₂ := ⟨(c'.1, c'.2 - r.2), h.1.symm⟩)
        (add_left_cancel h.2)
      simp only [Subtype.mk.injEq, Prod.mk.injEq, sub_left_inj] at this
      exact Prod.ext this.1 this.2
    · intro c
      refine (Finite.injective_iff_bijective).1 fun r r' h => ?_
      simp only [entry, Prod.mk.injEq] at h
      have key : ∀ s : Fin m × ZMod d, ∀ w : ZMod d, s.2 + w = c.2 + (w - (c.2 - s.2)) := by
        intro s w; abel
      have := (L.col c.1 (K r.1 c.1 (c.2 - r.2))).1
        (a₁ := ⟨(r.1, c.2 - r.2), rfl⟩) (a₂ := ⟨(r'.1, c.2 - r'.2), h.1.symm⟩)
        (by
          have e := h.2
          rw [key r, key r'] at e
          exact add_left_cancel e)
      simp only [Subtype.mk.injEq, Prod.mk.injEq, sub_right_inj] at this
      exact Prod.ext this.1 this.2

/-- The bipartite graph of colour `k`: row orbits on the left, column orbits on the
right. -/
def colorGraph (k : Fin m) : SimpleGraph (Fin m ⊕ Fin m) where
  Adj u v := match u, v with
    | .inl i, .inr j => ∃ a, K i j a = k
    | .inr j, .inl i => ∃ a, K i j a = k
    | _, _ => False
  symm := ⟨fun u v h => by
    rcases u with i | j <;> rcases v with i' | j' <;> exact h⟩
  loopless := ⟨fun u h => by rcases u with i | j <;> exact h⟩

/-- One phase for every component of every colour. -/
abbrev Phases := ∀ k, (colorGraph K k).ConnectedComponent → ZMod d

/-- Add the phase of its component to every slot. -/
def shift (t : Phases K) (z : Fin m → Fin m → ZMod d → ZMod d) :
    Fin m → Fin m → ZMod d → ZMod d :=
  fun i j a => z i j a + t (K i j a) ((colorGraph K (K i j a)).connectedComponentMk (.inl i))

theorem component_eq {i j k : Fin m} {a : ZMod d} (h : K i j a = k) :
    (colorGraph K k).connectedComponentMk (.inl i) =
      (colorGraph K k).connectedComponentMk (.inr j) :=
  SimpleGraph.ConnectedComponent.sound
    (show (colorGraph K k).Adj (.inl i) (.inr j) from ⟨a, h⟩).reachable

theorem Legal.shift {z : Fin m → Fin m → ZMod d → ZMod d} (L : Legal K z) (t : Phases K) :
    Legal K (shift K t z) := by
  constructor
  · intro i k
    have e : (fun e : RowSlots K i k => AutotopismStrata.shift K t z i e.1.1 e.1.2) =
        Equiv.addRight (t k ((colorGraph K k).connectedComponentMk (.inl i))) ∘
          fun e : RowSlots K i k => z i e.1.1 e.1.2 := by
      funext ⟨p, hp⟩
      subst hp
      rfl
    rw [e]
    exact (Equiv.bijective _).comp (L.row i k)
  · intro j k
    have e : (fun e : ColSlots K j k => AutotopismStrata.shift K t z e.1.1 j e.1.2 - e.1.2) =
        Equiv.addRight (t k ((colorGraph K k).connectedComponentMk (.inr j))) ∘
          fun e : ColSlots K j k => z e.1.1 j e.1.2 - e.1.2 := by
      funext ⟨p, hp⟩
      subst hp
      change z p.1 j p.2 + _ - p.2 = z p.1 j p.2 - p.2 + _
      rw [component_eq K (rfl : K p.1 j p.2 = K p.1 j p.2), add_sub_right_comm]
      rfl
    rw [e]
    exact (Equiv.bijective _).comp (L.col j k)

/-- A legal lift has a slot of every colour in every component, so shifting is free. -/
theorem shift_injective [NeZero d] {z : Fin m → Fin m → ZMod d → ZMod d} (L : Legal K z) :
    Function.Injective fun t : Phases K => shift K t z := by
  intro t t' h
  funext k c
  obtain ⟨v, rfl⟩ := c.exists_rep
  change t k ((colorGraph K k).connectedComponentMk v) =
    t' k ((colorGraph K k).connectedComponentMk v)
  have slot : ∀ i j a, K i j a = k →
      t k ((colorGraph K k).connectedComponentMk (.inl i)) =
        t' k ((colorGraph K k).connectedComponentMk (.inl i)) := by
    intro i j a hk
    have := congrFun (congrFun (congrFun h i) j) a
    subst hk
    exact add_left_cancel this
  rcases v with i | j
  · obtain ⟨⟨⟨j, a⟩, hk⟩, -⟩ := (L.row i k).2 0
    exact slot i j a hk
  · obtain ⟨⟨⟨i, a⟩, hk⟩, -⟩ := (L.col j k).2 0
    rw [← component_eq K hk]
    exact slot i j a hk

/-- The number of components, over all colours. -/
noncomputable def components : ℕ :=
  ∑ k, Nat.card (colorGraph K k).ConnectedComponent

theorem card_phases [NeZero d] : Nat.card (Phases K) = d ^ components K := by
  unfold components Phases
  rw [Nat.card_pi, ← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun k _ => ?_
  rw [Nat.card_fun, Nat.card_zmod]

/-- **Divisibility.** The number of legal lifts of a skeleton is divisible by
`d ^ components`. -/
theorem pow_components_dvd [NeZero d] :
    d ^ components K ∣ Nat.card {z // Legal K z} := by
  have action : ∀ z : Fin m → Fin m → ZMod d → ZMod d, shift K 0 z = z := fun z => by
    funext i j a; exact add_zero _
  have add : ∀ (s t : Phases K) z, shift K (s + t) z = shift K s (shift K t z) := by
    intro s t z
    funext i j a
    change z i j a + (_ + _) = z i j a + _ + _
    rw [add_comm (s _ _), add_assoc]
  let _ : AddAction (Phases K) {z // Legal K z} :=
    { vadd := fun t z => ⟨shift K t z.1, z.2.shift K t⟩
      zero_vadd := fun z => Subtype.ext (action z.1)
      add_vadd := fun s t z => Subtype.ext (add s t z.1) }
  have free : ∀ z : {z // Legal K z}, AddAction.stabilizer (Phases K) z = ⊥ := by
    intro z
    refine (AddSubgroup.eq_bot_iff_forall _).2 fun t ht => ?_
    exact shift_injective K z.2 ((Subtype.ext_iff.1 ht).trans (action z.1).symm)
  rw [Nat.card_congr (AddAction.selfEquivOrbitsQuotientProd free), Nat.card_prod,
    card_phases]
  exact dvd_mul_left _ _

/-! ### Label sums on components -/

/-- The sum of the labels of the slots of colour `k` in the component `c`. -/
def labelSum [NeZero d] (k : Fin m) (c : (colorGraph K k).ConnectedComponent)
    [DecidablePred fun i => (colorGraph K k).connectedComponentMk (.inl i) = c] : ZMod d :=
  ∑ i ∈ univ.filter (fun i => (colorGraph K k).connectedComponentMk (.inl i) = c),
    ∑ e : RowSlots K i k, e.1.2

/-- Summing over the slots of a component by rows or by columns. -/
theorem sum_rows_cols [NeZero d] {M : Type*} [AddCommMonoid M] (k : Fin m)
    (c : (colorGraph K k).ConnectedComponent)
    [DecidablePred fun i => (colorGraph K k).connectedComponentMk (.inl i) = c]
    [DecidablePred fun j => (colorGraph K k).connectedComponentMk (.inr j) = c]
    (w : Fin m → Fin m → ZMod d → M) :
    ∑ i ∈ univ.filter (fun i => (colorGraph K k).connectedComponentMk (.inl i) = c),
        ∑ e : RowSlots K i k, w i e.1.1 e.1.2 =
      ∑ j ∈ univ.filter (fun j => (colorGraph K k).connectedComponentMk (.inr j) = c),
        ∑ e : ColSlots K j k, w e.1.1 j e.1.2 := by
  classical
  have rows : ∀ i, ∑ e : RowSlots K i k, w i e.1.1 e.1.2 =
      ∑ j, ∑ a, if K i j a = k then w i j a else 0 := by
    intro i
    rw [← sum_subtype (univ.filter fun p : Fin m × ZMod d => K i p.1 p.2 = k)
      (fun p => by simp) (fun p => w i p.1 p.2), sum_filter, Fintype.sum_prod_type]
  have cols : ∀ j, ∑ e : ColSlots K j k, w e.1.1 j e.1.2 =
      ∑ i, ∑ a, if K i j a = k then w i j a else 0 := by
    intro j
    rw [← sum_subtype (univ.filter fun p : Fin m × ZMod d => K p.1 j p.2 = k)
      (fun p => by simp) (fun p => w p.1 j p.2), sum_filter, Fintype.sum_prod_type]
  simp only [rows, cols]
  rw [sum_filter, sum_filter]
  have move : ∀ (i j : Fin m),
      (if (colorGraph K k).connectedComponentMk (.inl i) = c
        then ∑ a, (if K i j a = k then w i j a else 0) else 0) =
      (if (colorGraph K k).connectedComponentMk (.inr j) = c
        then ∑ a, (if K i j a = k then w i j a else 0) else 0) := by
    intro i j
    by_cases h : ∃ a, K i j a = k
    · obtain ⟨a, ha⟩ := h
      have e := component_eq K ha
      simp only [e]
    · have zero : ∑ a, (if K i j a = k then w i j a else 0) = 0 :=
        sum_eq_zero fun a _ => ite_eq_right fun ha => h ⟨a, ha⟩
      rw [zero, ite_self, ite_self]
  have push : ∀ (P : Prop) [Decidable P] (f : Fin m → M),
      (if P then ∑ x, f x else 0) = ∑ x, if P then f x else 0 := by
    intro P _ f
    split <;> simp
  simp only [push]
  rw [sum_comm (f := fun j i => if (colorGraph K k).connectedComponentMk (.inr j) = c
    then ∑ a, (if K i j a = k then w i j a else 0) else 0)] at *
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => move i j

/-- A component has as many row orbits as column orbits, when every orbit has `n` slots of
each colour. -/
theorem card_rows_cols [NeZero d] {n : ℕ} (hn : 0 < n) (k : Fin m)
    (row : ∀ i, Nat.card (RowSlots K i k) = n) (col : ∀ j, Nat.card (ColSlots K j k) = n)
    (c : (colorGraph K k).ConnectedComponent)
    [DecidablePred fun i => (colorGraph K k).connectedComponentMk (.inl i) = c]
    [DecidablePred fun j => (colorGraph K k).connectedComponentMk (.inr j) = c] :
    #(univ.filter fun i => (colorGraph K k).connectedComponentMk (.inl i) = c) =
      #(univ.filter fun j => (colorGraph K k).connectedComponentMk (.inr j) = c) := by
  classical
  have := sum_rows_cols K k c (fun _ _ _ => (1 : ℕ))
  simp only [sum_const, card_univ, smul_eq_mul, mul_one, ← Nat.card_eq_fintype_card, row,
    col] at this
  exact Nat.eq_of_mul_eq_mul_right hn this

/-- **Necessity.** A skeleton with a legal lift has label sum zero on every component. -/
theorem labelSum_eq_zero [NeZero d] {z : Fin m → Fin m → ZMod d → ZMod d} (L : Legal K z)
    (k : Fin m) (c : (colorGraph K k).ConnectedComponent)
    [DecidablePred fun i => (colorGraph K k).connectedComponentMk (.inl i) = c] :
    labelSum K k c = 0 := by
  classical
  have card : ∀ {α : Type} [Fintype α] (f : α → ZMod d), Function.Bijective f →
      Nat.card α = d ∧ ∑ x, f x = ∑ y : ZMod d, y := by
    intro α _ f hf
    exact ⟨(Nat.card_eq_of_bijective f hf).trans (Nat.card_zmod d),
      hf.sum_comp fun y => y⟩
  have size := card_rows_cols K (NeZero.pos d) k (fun i => (card _ (L.row i k)).1)
    (fun j => (card _ (L.col j k)).1) c
  have r := sum_rows_cols K k c z
  have s := sum_rows_cols K k c (fun i j a => z i j a - a)
  simp only [(card _ (L.row _ k)).2] at r
  simp only [(card _ (L.col _ k)).2, sum_sub_distrib (f := fun e : RowSlots K _ k =>
    z _ e.1.1 e.1.2)] at s
  simp only [(card _ (L.row _ k)).2, sum_const] at s
  simp only [sum_const] at r
  unfold labelSum
  rw [sum_sub_distrib, sum_const, size] at s
  exact sub_eq_self.1 s

/-! ### The involution: exact counts -/

/-- Two bits which add up to one are the two different bits. -/
theorem bijective_of_sum {α : Type*} [Fintype α] (card : Fintype.card α = 2)
    (f : α → ZMod 2) (total : ∑ x, f x = 1) : Function.Bijective f := by
  classical
  refine (Fintype.bijective_iff_injective_and_card f).2 ⟨?_, by rw [card, ZMod.card]⟩
  obtain ⟨x, y, xy, e⟩ := card_eq_two.1 (show #(univ : Finset α) = 2 from card)
  rw [e, sum_pair xy] at total
  have ne : f x ≠ f y := by
    intro h
    rw [h] at total
    exact (by decide : ∀ a : ZMod 2, a + a ≠ 1) _ total
  have mem : ∀ a, a = x ∨ a = y := fun a => by
    have := mem_univ a
    rwa [e, mem_insert, mem_singleton] at this
  intro a b h
  rcases mem a with rfl | rfl <;> rcases mem b with rfl | rfl
  exacts [rfl, absurd h ne, absurd h.symm ne, rfl]

variable (K : Fin m → Fin m → ZMod 2 → Fin m)

/-- With `d = 2` any two legal lifts differ by one phase on each component. -/
theorem shift_surjective {z z' : Fin m → Fin m → ZMod 2 → ZMod 2} (L : Legal K z)
    (L' : Legal K z') : ∃ t : Phases K, shift K t z = z' := by
  classical
  let w : Fin m → Fin m → ZMod 2 → ZMod 2 := fun i j a => z' i j a - z i j a
  have two : ∀ a b c e : ZMod 2, a ≠ b → c ≠ e → c - a = e - b := by decide
  have row : ∀ i j j' a a', K i j a = K i j' a' → w i j a = w i j' a' := by
    intro i j j' a a' h
    by_cases same : (j, a) = (j', a')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ same
      rfl
    have ne : (⟨(j, a), h⟩ : RowSlots K i (K i j' a')) ≠ ⟨(j', a'), rfl⟩ :=
      fun c => same (Subtype.ext_iff.1 c)
    exact two _ _ _ _ (fun c => ne ((L.row i _).1 c)) fun c => ne ((L'.row i _).1 c)
  have col : ∀ i i' j a a', K i j a = K i' j a' → w i j a = w i' j a' := by
    intro i i' j a a' h
    by_cases same : (i, a) = (i', a')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ same
      rfl
    have ne : (⟨(i, a), h⟩ : ColSlots K j (K i' j a')) ≠ ⟨(i', a'), rfl⟩ :=
      fun c => same (Subtype.ext_iff.1 c)
    have := two _ _ _ _ (fun c => ne ((L.col j _).1 c)) fun c => ne ((L'.col j _).1 c)
    simpa [w, sub_sub_sub_cancel_right] using this
  -- the phase of a vertex is read at any slot there
  have vertex : ∀ k, ∀ v : Fin m ⊕ Fin m, ∃ x : ZMod 2,
      (∀ i j a, K i j a = k → v = .inl i → w i j a = x) ∧
      (∀ i j a, K i j a = k → v = .inr j → w i j a = x) := by
    intro k v
    rcases v with i | j
    · obtain ⟨⟨⟨j, a⟩, h⟩, -⟩ := (L.row i k).2 0
      refine ⟨w i j a, fun i' j' a' h' e => ?_, fun _ _ _ _ e => nomatch e⟩
      obtain rfl := Sum.inl.inj e
      exact row _ _ _ _ _ (h'.trans h.symm)
    · obtain ⟨⟨⟨i, a⟩, h⟩, -⟩ := (L.col j k).2 0
      refine ⟨w i j a, fun _ _ _ _ e => (nomatch e), fun i' j' a' h' e => ?_⟩
      obtain rfl := Sum.inr.inj e
      exact col _ _ _ _ _ (h'.trans h.symm)
  choose g gl gr using vertex
  have step : ∀ k u v, (colorGraph K k).Adj u v → g k u = g k v := by
    intro k u v h
    rcases u with i | j <;> rcases v with i' | j'
    · exact h.elim
    · obtain ⟨a, ha⟩ := h
      exact (gl k _ i j' a ha rfl).symm.trans (gr k _ i j' a ha rfl)
    · obtain ⟨a, ha⟩ := h
      exact (gr k _ i' j a ha rfl).symm.trans (gl k _ i' j a ha rfl)
    · exact h.elim
  have walk : ∀ k u v, (colorGraph K k).Walk u v → g k u = g k v := by
    intro k u v p
    induction p with
    | nil => rfl
    | cons h _ ih => exact (step k _ _ h).trans ih
  refine ⟨fun k => SimpleGraph.ConnectedComponent.lift (g k) fun u v p _ => walk k u v p, ?_⟩
  funext i j a
  change z i j a + g (K i j a) (.inl i) = z' i j a
  rw [← gl (K i j a) _ i j a rfl rfl]
  exact add_sub_cancel _ _

/-- **Sufficiency for the involution.** If every row and column orbit has two slots of each
colour and every component has even label sum, a legal lift exists. -/
theorem exists_legal (row : ∀ i k, Nat.card (RowSlots K i k) = 2)
    (col : ∀ j k, Nat.card (ColSlots K j k) = 2)
    (even : ∀ k c, [DecidablePred fun i => (colorGraph K k).connectedComponentMk (.inl i) = c] →
      labelSum K k c = 0) : ∃ z, Legal K z := by
  classical
  have solve : ∀ k, ∃ w : Fin m → Fin m → ZMod 2 → ZMod 2,
      (∀ i, ∑ e : RowSlots K i k, w i e.1.1 e.1.2 = 1) ∧
      ∀ j, ∑ e : ColSlots K j k, w e.1.1 j e.1.2 = 1 + ∑ e : ColSlots K j k, e.1.2 := by
    intro k
    let E := {e : Fin m × Fin m × ZMod 2 // K e.1 e.2.1 e.2.2 = k}
    let M : (E → ZMod 2) →ₗ[ZMod 2] (Fin m ⊕ Fin m → ZMod 2) :=
      ∑ e : E, (LinearMap.proj e).smulRight
        (Pi.single (.inl e.1.1) 1 + Pi.single (.inr e.1.2.1) 1)
    have Mapply : ∀ x v, M x v = ∑ e : E, x e *
        ((Pi.single (.inl e.1.1) 1 : Fin m ⊕ Fin m → ZMod 2) v +
          (Pi.single (.inr e.1.2.1) 1 : Fin m ⊕ Fin m → ZMod 2) v) := by
      intro x v
      simp [M, LinearMap.sum_apply, mul_add]
    have rowsum : ∀ (x : E → ZMod 2) i, M x (.inl i) =
        ∑ s : RowSlots K i k, x ⟨(i, s.1.1, s.1.2), s.2⟩ := by
      intro x i
      rw [Mapply]
      refine (Fintype.sum_of_injective (fun s : RowSlots K i k => (⟨(i, s.1.1, s.1.2), s.2⟩ : E))
        (fun s t h => ?_) _ _ (fun e he => ?_) fun s => ?_).symm
      · have := Subtype.ext_iff.1 h
        exact Subtype.ext (Prod.mk.inj this).2
      · have ne : e.1.1 ≠ i := by
          rintro rfl
          exact he ⟨⟨(e.1.2.1, e.1.2.2), e.2⟩, rfl⟩
        simp [Ne.symm ne]
      · simp
    have colsum : ∀ (x : E → ZMod 2) j, M x (.inr j) =
        ∑ s : ColSlots K j k, x ⟨(s.1.1, j, s.1.2), s.2⟩ := by
      intro x j
      rw [Mapply]
      refine (Fintype.sum_of_injective (fun s : ColSlots K j k => (⟨(s.1.1, j, s.1.2), s.2⟩ : E))
        (fun s t h => ?_) _ _ (fun e he => ?_) fun s => ?_).symm
      · have := Subtype.ext_iff.1 h
        simp only [Prod.mk.injEq, true_and] at this
        exact Subtype.ext (Prod.ext this.1 this.2)
      · have ne : e.1.2.1 ≠ j := by
          rintro rfl
          exact he ⟨⟨(e.1.1, e.1.2.2), e.2⟩, rfl⟩
        simp [Ne.symm ne]
      · simp
    let b : Fin m ⊕ Fin m → ZMod 2 :=
      Sum.elim (fun _ => 1) fun j => 1 + ∑ e : ColSlots K j k, e.1.2
    have mem : b ∈ LinearMap.range M := by
      by_contra h
      obtain ⟨f, fb, fbot⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
      let y : Fin m ⊕ Fin m → ZMod 2 := fun v => f (Pi.single v 1)
      have expand : ∀ x : Fin m ⊕ Fin m → ZMod 2, f x = ∑ v, x v * y v := by
        intro x
        conv_lhs => rw [pi_eq_sum_univ' x]
        simp [y, map_sum]
      have zero : ∀ x, f (M x) = 0 := fun x => by
        have : f (M x) ∈ (LinearMap.range M).map f :=
          Submodule.mem_map_of_mem (LinearMap.mem_range_self M x)
        rwa [fbot, Submodule.mem_bot] at this
      have edge : ∀ e : E, y (.inl e.1.1) = y (.inr e.1.2.1) := by
        intro e
        have image : M (Pi.single e 1) =
            Pi.single (.inl e.1.1) 1 + Pi.single (.inr e.1.2.1) 1 := by
          funext v
          rw [Mapply, sum_eq_single e (fun e' _ ne => by simp [ne]) (by simp)]
          simp
        have := zero (Pi.single e 1)
        rw [image, map_add] at this
        exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ this
      have step : ∀ u v, (colorGraph K k).Adj u v → y u = y v := by
        intro u v h
        rcases u with i | j <;> rcases v with i' | j'
        · exact h.elim
        · obtain ⟨a, ha⟩ := h
          exact edge ⟨(i, j', a), ha⟩
        · obtain ⟨a, ha⟩ := h
          exact (edge ⟨(i', j, a), ha⟩).symm
        · exact h.elim
      have walk : ∀ u v, (colorGraph K k).Walk u v → y u = y v := by
        intro u v p
        induction p with
        | nil => rfl
        | cons h _ ih => exact (step _ _ h).trans ih
      let Y : (colorGraph K k).ConnectedComponent → ZMod 2 :=
        SimpleGraph.ConnectedComponent.lift y fun u v p _ => walk u v p
      have : Fintype (colorGraph K k).ConnectedComponent := Fintype.ofFinite _
      apply fb
      rw [expand, Fintype.sum_sum_type,
        ← sum_fiberwise univ (fun i => (colorGraph K k).connectedComponentMk (.inl i)),
        ← sum_fiberwise univ (fun j => (colorGraph K k).connectedComponentMk (.inr j)),
        ← sum_add_distrib]
      refine sum_eq_zero fun c _ => ?_
      have left : ∑ i ∈ univ.filter (fun i => (colorGraph K k).connectedComponentMk (.inl i) = c),
          b (.inl i) * y (.inl i) =
          #(univ.filter fun i => (colorGraph K k).connectedComponentMk (.inl i) = c) * Y c := by
        rw [← nsmul_eq_mul, ← sum_const]
        refine sum_congr rfl fun i hi => ?_
        rw [mem_filter] at hi
        rw [← hi.2]
        exact one_mul _
      have right : ∑ j ∈ univ.filter (fun j => (colorGraph K k).connectedComponentMk (.inr j) = c),
          b (.inr j) * y (.inr j) =
          (∑ j ∈ univ.filter (fun j => (colorGraph K k).connectedComponentMk (.inr j) = c),
            (1 + ∑ e : ColSlots K j k, e.1.2)) * Y c := by
        rw [sum_mul]
        refine sum_congr rfl fun j hj => ?_
        rw [mem_filter] at hj
        rw [← hj.2]
        rfl
      have size := card_rows_cols K two_pos k (fun i => row i k) (fun j => col j k) c
      have labels : ∑ j ∈ univ.filter (fun j => (colorGraph K k).connectedComponentMk (.inr j) = c),
          ∑ e : ColSlots K j k, e.1.2 = 0 := by
        rw [← sum_rows_cols K k c (fun _ _ a => a)]
        exact even k c
      rw [left, right, sum_add_distrib, labels, add_zero, sum_const, nsmul_one, ← size, ← add_mul,
        CharTwo.add_self_eq_zero, zero_mul]
    obtain ⟨x, hx⟩ := mem
    let w : Fin m → Fin m → ZMod 2 → ZMod 2 :=
      fun i j a => if h : K i j a = k then x ⟨(i, j, a), h⟩ else 0
    have wval : ∀ i j a (h : K i j a = k), w i j a = x ⟨(i, j, a), h⟩ :=
      fun i j a h => dite_eq_left h
    refine ⟨w, fun i => ?_, fun j => ?_⟩
    · refine (sum_congr rfl fun s _ => wval i s.1.1 s.1.2 s.2).trans ?_
      rw [← rowsum, hx]
      rfl
    · refine (sum_congr rfl fun s _ => wval s.1.1 j s.1.2 s.2).trans ?_
      rw [← colsum, hx]
      rfl
  choose w wrow wcol using solve
  refine ⟨fun i j a => w (K i j a) i j a, fun i k => ?_, fun j k => ?_⟩
  · have e : (fun e : RowSlots K i k => w (K i e.1.1 e.1.2) i e.1.1 e.1.2) =
        fun e : RowSlots K i k => w k i e.1.1 e.1.2 := by
      funext s; rw [s.2]
    rw [e]
    exact bijective_of_sum (by rw [← Nat.card_eq_fintype_card, row]) _ (wrow k i)
  · have e : (fun e : ColSlots K j k => w (K e.1.1 j e.1.2) e.1.1 j e.1.2 - e.1.2) =
        fun e : ColSlots K j k => w k e.1.1 j e.1.2 - e.1.2 := by
      funext s; rw [s.2]
    rw [e]
    refine bijective_of_sum (by rw [← Nat.card_eq_fintype_card, col]) _ ?_
    rw [sum_sub_distrib, wcol k j, add_sub_cancel_right]

/-- **Exact count for the involution.** A skeleton whose orbits have two slots of each colour
has `2 ^ components` lifts if every component has even label sum, and none otherwise. -/
theorem card_lifts_two (row : ∀ i k, Nat.card (RowSlots K i k) = 2)
    (col : ∀ j k, Nat.card (ColSlots K j k) = 2) :
    open Classical in
    Nat.card {z // Legal K z} =
      if ∀ k c, labelSum K k c = 0 then 2 ^ components K else 0 := by
  classical
  split_ifs with h
  · obtain ⟨z, L⟩ := exists_legal K row col fun k c _ => by
      have := h k c
      convert this
    rw [← card_phases K]
    refine (Nat.card_eq_of_bijective (fun t => (⟨shift K t z, L.shift K t⟩ : {z // Legal K z}))
      ⟨fun t t' e => shift_injective K L (Subtype.ext_iff.1 e), fun z' => ?_⟩).symm
    obtain ⟨t, ht⟩ := shift_surjective K L z'.2
    exact ⟨t, Subtype.ext ht⟩
  · have : IsEmpty {z // Legal K z} :=
      ⟨fun z => h fun k c => labelSum_eq_zero K z.2 k c⟩
    exact Nat.card_of_isEmpty

end AutotopismStrata
