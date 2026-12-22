import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Algebra.BigOperators.Fin

/-!
# Volkmann's small Davenport formula for `E_2 × C_3^r` is false in high rank

Let `E_s` be the extraspecial group of order `3^(2s+1)` and exponent three. The small Davenport
constant `d(G)` is the largest length of a list of elements of `G`, repetitions allowed, such that
no nonempty subcollection can be ordered to have product the identity. A. Volkmann proposed
`d(E_2 × C_3^r) = 2r + 10` for all `r ≥ 0` (arXiv 2609.37262, formula (1)).

This file constructs a list of 3,357 elements of `E_2 × C_3^1673` with the avoidance property, so
the formula fails at `r = 1673` (and at every larger rank). It also proves the propagation
`d(E_s × C_3^r) ≥ 4s + 2r + 3` for `s ≥ 2` and `s + r ≥ 1675`. Equality is stated only under
Volkmann's upper bound (arXiv 2611.31324, Theorem 1) as an explicit hypothesis.

Volkmann independently disproved his own formula and later gave certificates already at rank 31
(Zenodo, doi 10.5281/zenodo.25222814); those certificates are not used here.

The finite certificate is checked by kernel reduction. The 3,739 Boolean solutions of 1,646
ternary equations are numbered along their branching tree, so that every solution that splits is
an interval of numbers. Vectors indexed by the solutions are pairs of bit masks, and all linear
forms are evaluated on all solutions at once by bitwise operations.
-/

namespace ExtraspecialDavenport

/-! ## The extraspecial groups -/

/-- The symplectic coordinates: `s` hyperbolic planes over the field with three elements. -/
abbrev Sp (s : ℕ) := Fin s → ZMod 3 × ZMod 3

/-- The standard alternating form. -/
def omega {s : ℕ} (v w : Sp s) : ZMod 3 := ∑ i, ((v i).1 * (w i).2 - (v i).2 * (w i).1)

/-- The extraspecial group `E_s` of order `3^(2s+1)` and exponent three, in the coordinates
`(v, h)` with product `(v, h) (w, k) = (v + w, h + k + 2 ω(v, w))`. -/
@[ext] structure Extraspecial (s : ℕ) where
  /-- the symplectic coordinates -/
  vec : Sp s
  /-- the central height -/
  ht : ZMod 3
deriving DecidableEq

section omega
variable {s : ℕ}

lemma omega_add_left (u v w : Sp s) : omega (u + v) w = omega u w + omega v w := by
  simp only [omega, Pi.add_apply, Prod.fst_add, Prod.snd_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma omega_add_right (u v w : Sp s) : omega u (v + w) = omega u v + omega u w := by
  simp only [omega, Pi.add_apply, Prod.fst_add, Prod.snd_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma omega_swap (u v : Sp s) : omega u v = -omega v u := by
  simp only [omega, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

@[simp] lemma omega_zero_left (v : Sp s) : omega 0 v = 0 := by simp [omega]
@[simp] lemma omega_zero_right (v : Sp s) : omega v 0 = 0 := by simp [omega]

@[simp] lemma omega_self (v : Sp s) : omega v v = 0 :=
  Finset.sum_eq_zero fun i _ => by ring

lemma omega_neg_left (u v : Sp s) : omega (-u) v = -omega u v := by
  have h := omega_add_left (-u) u v
  rw [neg_add_cancel, omega_zero_left] at h
  exact eq_neg_of_add_eq_zero_left h.symm

lemma omega_neg_right (u v : Sp s) : omega u (-v) = -omega u v := by
  rw [omega_swap, omega_neg_left, ← omega_swap]

end omega

lemma three_eq_zero : (3 : ZMod 3) = 0 := rfl

namespace Extraspecial
variable {s : ℕ}

instance : Mul (Extraspecial s) := ⟨fun g k => ⟨g.vec + k.vec, g.ht + k.ht + 2 * omega g.vec k.vec⟩⟩
instance : One (Extraspecial s) := ⟨⟨0, 0⟩⟩
instance : Inv (Extraspecial s) := ⟨fun g => ⟨-g.vec, -g.ht⟩⟩

@[simp] lemma mul_vec (g k : Extraspecial s) : (g * k).vec = g.vec + k.vec := rfl
@[simp] lemma mul_ht (g k : Extraspecial s) :
    (g * k).ht = g.ht + k.ht + 2 * omega g.vec k.vec := rfl
@[simp] lemma one_vec : (1 : Extraspecial s).vec = 0 := rfl
@[simp] lemma one_ht : (1 : Extraspecial s).ht = 0 := rfl
@[simp] lemma inv_vec (g : Extraspecial s) : (g⁻¹).vec = -g.vec := rfl
@[simp] lemma inv_ht (g : Extraspecial s) : (g⁻¹).ht = -g.ht := rfl

instance : Group (Extraspecial s) where
  mul_assoc a b c := by
    ext1
    · simp [add_assoc]
    · simp only [mul_ht, mul_vec, omega_add_left, omega_add_right]; ring
  one_mul a := by ext1 <;> simp
  mul_one a := by ext1 <;> simp
  inv_mul_cancel a := by ext1 <;> simp [omega_neg_left]

/-- The coordinates as a bijection. -/
def equivProd (s : ℕ) : Extraspecial s ≃ Sp s × ZMod 3 where
  toFun g := (g.vec, g.ht)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (Extraspecial s) := Fintype.ofEquiv _ (equivProd s).symm

/-- `E_s` has order `3^(2s+1)`. -/
theorem card_eq (s : ℕ) : Fintype.card (Extraspecial s) = 3 ^ (2 * s + 1) := by
  rw [Fintype.card_congr (equivProd s)]
  simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [pow_succ, pow_mul]; norm_num

lemma pow_three (g : Extraspecial s) : g ^ 3 = 1 := by
  have h3 : ∀ a : ZMod 3, a + a + a = 0 := by decide
  rw [pow_succ, pow_two]
  ext1
  · funext i
    exact Prod.ext (h3 (g.vec i).1) (h3 (g.vec i).2)
  · simp only [mul_ht, mul_vec, omega_add_left, omega_self, one_ht]
    simpa using h3 g.ht

/-- `E_s` has exponent three. -/
theorem exponent_eq (s : ℕ) : Monoid.exponent (Extraspecial s) = 3 := by
  have hd : Monoid.exponent (Extraspecial s) ∣ 3 :=
    Monoid.exponent_dvd_of_forall_pow_eq_one pow_three
  rcases (Nat.dvd_prime Nat.prime_three).1 hd with h | h
  · exfalso
    have := Monoid.pow_exponent_eq_one (⟨0, 1⟩ : Extraspecial s)
    rw [h, pow_one] at this
    have h2 := congrArg Extraspecial.ht this
    exact absurd h2 (by decide : ¬ ((1 : ZMod 3) = 0))
  · exact h

lemma mul_comm_iff (g k : Extraspecial s) : g * k = k * g ↔ omega g.vec k.vec = 0 := by
  have key : ∀ a b c : ZMod 3, a + b + 2 * c = b + a + 2 * -c ↔ c = 0 := by decide
  constructor
  · intro h
    have := congrArg Extraspecial.ht h
    rw [mul_ht, mul_ht, omega_swap k.vec g.vec] at this
    exact (key _ _ _).1 this
  · intro h
    ext1
    · simp [add_comm]
    · rw [mul_ht, mul_ht, omega_swap k.vec g.vec]
      exact (key _ _ _).2 h

lemma omega_single_left (i : Fin s) (a : ZMod 3 × ZMod 3) (w : Sp s) :
    omega (Pi.single i a) w = a.1 * (w i).2 - a.2 * (w i).1 := by
  rw [omega, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

lemma mem_center_iff (g : Extraspecial s) : g ∈ Subgroup.center (Extraspecial s) ↔ g.vec = 0 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    funext i
    have h1 := (mul_comm_iff _ _).1 (h ⟨Pi.single i (1, 0), 0⟩)
    have h2 := (mul_comm_iff _ _).1 (h ⟨Pi.single i (0, 1), 0⟩)
    simp only [omega_single_left] at h1 h2
    refine Prod.ext ?_ ?_
    · simpa using h2
    · simpa using h1
  · intro h k
    rw [mul_comm_iff, h, omega_zero_right]

/-- The centre of `E_s` has order three. -/
theorem card_center (s : ℕ) : Nat.card (Subgroup.center (Extraspecial s)) = 3 := by
  have e : Subgroup.center (Extraspecial s) ≃ ZMod 3 :=
    { toFun := fun g => g.1.ht
      invFun := fun z => ⟨⟨0, z⟩, (mem_center_iff _).2 rfl⟩
      left_inv := fun g => Subtype.ext (Extraspecial.ext ((mem_center_iff _).1 g.2).symm rfl)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_zmod]

open scoped commutatorElement in
/-- For `s ≥ 1` the commutator subgroup of `E_s` equals its centre. -/
theorem commutator_eq_center (s : ℕ) (hs : 1 ≤ s) :
    commutator (Extraspecial s) = Subgroup.center (Extraspecial s) := by
  apply le_antisymm
  · rw [commutator_def, Subgroup.commutator_le]
    intro g _ k _
    rw [mem_center_iff, commutatorElement_def]
    simp
  · intro g hg
    have hv := (mem_center_iff g).1 hg
    have hc : g = ⁅(⟨Pi.single ⟨0, hs⟩ (g.ht, 0), 0⟩ : Extraspecial s),
        (⟨Pi.single ⟨0, hs⟩ (0, 1), 0⟩ : Extraspecial s)⁆ := by
      rw [commutatorElement_def]
      ext1
      · simp [hv]
      · simp only [mul_ht, mul_vec, inv_vec, inv_ht, omega_add_left, omega_neg_right, omega_neg_left,
          omega_single_left, Pi.single_eq_same]
        generalize g.ht = z
        revert z
        decide
    rw [hc, commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

end Extraspecial

/-- The direct product of `E_s` with `r` copies of the cyclic group of order three. -/
abbrev Grp (s r : ℕ) := Extraspecial s × Multiplicative (Fin r → ZMod 3)

/-! ## Product-one-free lists and the small Davenport constant -/

/-- A finite list of group elements, with repetitions and without a distinguished order, is
*product-one-free* if no nonempty subcollection has an ordering whose product is the identity. -/
def ProductOneFree {G : Type*} [Group G] (S : Multiset G) : Prop :=
  ∀ l : List G, l ≠ [] → (l : Multiset G) ≤ S → l.prod ≠ 1

/-- The small Davenport constant: the largest length of a product-one-free list. -/
noncomputable def smallDavenport (G : Type*) [Group G] : ℕ :=
  sSup {n | ∃ S : Multiset G, S.card = n ∧ ProductOneFree S}

section davenport
variable {G H : Type*} [Group G] [Group H]

/-- A product-one-free list in a finite group is shorter than the group order. -/
theorem ProductOneFree.card_lt [Fintype G] {S : Multiset G} (hS : ProductOneFree S) :
    S.card < Fintype.card G := by
  by_contra hlt
  push Not at hlt
  induction S using Quotient.inductionOn with
  | _ L =>
  change ProductOneFree (L : Multiset G) at hS
  change _ ≤ (L : Multiset G).card at hlt
  rw [Multiset.coe_card] at hlt
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (L.length + 1) => (L.take i).prod) (by simpa using Nat.lt_succ_of_le hlt)
  wlog hl : a < b generalizing a b
  · exact this b a hab.symm he.symm (lt_of_le_of_ne (not_lt.1 hl) hab.symm)
  have hl' : (a : ℕ) < b := hl
  have hb := b.2
  refine hS ((L.take b).drop a) ?_ ?_ ?_
  · intro h0
    have := congrArg List.length h0
    simp only [List.length_drop, List.length_take, List.length_nil] at this
    omega
  · exact Multiset.coe_le.2 ((List.drop_sublist _ _).trans (List.take_sublist _ _)).subperm
  · have h1 : (L.take b) = L.take a ++ (L.take b).drop a := by
      conv_lhs => rw [← List.take_append_drop a (L.take b)]
      rw [List.take_take, min_eq_left hl'.le]
    have h2 : (L.take a).prod = (L.take b).prod := he
    rw [h1, List.prod_append] at h2
    exact (mul_eq_left.1 h2.symm)

/-- The supremum in the definition of the small Davenport constant is over a bounded set. -/
theorem smallDavenport_bddAbove (G : Type*) [Group G] [Fintype G] :
    BddAbove {n | ∃ S : Multiset G, S.card = n ∧ ProductOneFree S} :=
  ⟨Fintype.card G, by rintro n ⟨S, rfl, hS⟩; exact hS.card_lt.le⟩

theorem ProductOneFree.card_le [Fintype G] {S : Multiset G} (hS : ProductOneFree S) :
    S.card ≤ smallDavenport G :=
  le_csSup (smallDavenport_bddAbove G) ⟨S, rfl, hS⟩

/-- The small Davenport constant is attained. -/
theorem exists_card_eq_smallDavenport (G : Type*) [Group G] [Fintype G] :
    ∃ S : Multiset G, S.card = smallDavenport G ∧ ProductOneFree S := by
  have hne : Set.Nonempty {n | ∃ S : Multiset G, S.card = n ∧ ProductOneFree S} :=
    ⟨0, (0 : Multiset G), rfl, fun l hl h => absurd (by simpa using h) hl⟩
  exact Nat.sSup_mem hne (smallDavenport_bddAbove G)

lemma exists_list_of_le_map {α β : Type*} (f : α → β) (S : Multiset α) (l : List β)
    (h : (l : Multiset β) ≤ S.map f) : ∃ l' : List α, (l' : Multiset α) ≤ S ∧ l'.map f = l := by
  induction l generalizing S with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons b l ih =>
    have hb : b ∈ S.map f := Multiset.mem_of_le h (by simp)
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hb
    obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem ha
    rw [Multiset.map_cons, ← Multiset.cons_coe, Multiset.cons_le_cons_iff] at h
    obtain ⟨l', h1, h2⟩ := ih T h
    refine ⟨a :: l', ?_, by simp [h2]⟩
    rw [← Multiset.cons_coe, Multiset.cons_le_cons_iff]
    exact h1

lemma ProductOneFree.map {S : Multiset G} (hS : ProductOneFree S) (f : G →* H)
    (hf : Function.Injective f) : ProductOneFree (S.map f) := by
  intro l hl hle h1
  obtain ⟨l', h2, rfl⟩ := exists_list_of_le_map f S l hle
  refine hS l' (by rintro rfl; exact hl rfl) h2 (hf ?_)
  rw [map_list_prod, h1, map_one]

/-- An injective homomorphism does not decrease the small Davenport constant. -/
lemma smallDavenport_mono [Fintype G] [Fintype H] (f : G →* H) (hf : Function.Injective f) :
    smallDavenport G ≤ smallDavenport H := by
  obtain ⟨S, h1, h2⟩ := exists_card_eq_smallDavenport G
  rw [← h1, ← Multiset.card_map f S]
  exact (h2.map f hf).card_le

/-- Two copies of an element outside the kernel of a character of order three may be added to a
product-one-free list lying in the kernel. -/
lemma smallDavenport_add_two [Fintype G] [Fintype H] (f : G →* H) (hf : Function.Injective f)
    (χ : H →* Multiplicative (ZMod 3)) (hχ : ∀ x, χ (f x) = 1) (g : H)
    (hg : χ g = Multiplicative.ofAdd 1) : smallDavenport G + 2 ≤ smallDavenport H := by
  classical
  obtain ⟨S, h1, h2⟩ := exists_card_eq_smallDavenport G
  have hfree : ProductOneFree (g ::ₘ g ::ₘ S.map f) := by
    intro l hl hle hp
    have hker : ∀ x ∈ l, x ≠ g → χ x = 1 := by
      intro x hx hne
      have := Multiset.mem_of_le hle (Multiset.mem_coe.2 hx)
      simp only [Multiset.mem_cons, hne, false_or, Multiset.mem_map] at this
      obtain ⟨y, _, rfl⟩ := this
      exact hχ y
    have hgS : g ∉ S.map f := by
      intro h
      obtain ⟨y, _, rfl⟩ := Multiset.mem_map.1 h
      rw [hχ] at hg
      exact absurd hg (by decide)
    have hc : l.count g ≤ 2 := by
      have := Multiset.count_le_of_le g hle
      rw [Multiset.count_cons_self, Multiset.count_cons_self, Multiset.count_eq_zero_of_notMem hgS,
        Multiset.coe_count] at this
      omega
    have hprod : ∀ m : List H, (∀ x ∈ m, x ≠ g → χ x = 1) →
        χ m.prod = Multiplicative.ofAdd (m.count g : ZMod 3) := by
      intro m
      induction m with
      | nil => intro _; simp
      | cons x m ih =>
        intro hm
        rw [List.prod_cons, map_mul, ih fun y hy => hm y (List.mem_cons_of_mem _ hy)]
        by_cases hx : x = g
        · subst hx
          rw [hg, List.count_cons_self, ← ofAdd_add]
          push_cast
          rw [add_comm]
        · rw [hm x List.mem_cons_self hx, one_mul, List.count_cons_of_ne hx]
    have h0 := hprod l hker
    rw [hp, map_one] at h0
    have h0' : ((l.count g : ℕ) : ZMod 3) = 0 := (Multiplicative.ofAdd.injective h0).symm
    have h0'' : l.count g = 0 := by
      have := (ZMod.natCast_eq_zero_iff _ _).1 h0'
      omega
    have hgl : g ∉ (l : Multiset H) := by
      rw [Multiset.mem_coe]; exact List.count_eq_zero.1 h0''
    have hle' : (l : Multiset H) ≤ S.map f :=
      (Multiset.le_cons_of_notMem hgl).1 ((Multiset.le_cons_of_notMem hgl).1 hle)
    exact h2.map f hf l hl hle' hp
  have h := hfree.card_le
  rwa [Multiset.card_cons, Multiset.card_cons, Multiset.card_map, h1] at h

end davenport

/-! ## Propagation -/

/-- A fresh radical direction adds two terms. -/
theorem smallDavenport_radical (s r : ℕ) :
    smallDavenport (Grp s r) + 2 ≤ smallDavenport (Grp s (r + 1)) := by
  refine smallDavenport_add_two
    (f := { toFun := fun g => (g.1, Multiplicative.ofAdd
              (Fin.cons 0 (Multiplicative.toAdd g.2) : Fin (r + 1) → ZMod 3))
            map_one' := ?_
            map_mul' := ?_ }) ?_
    (χ := { toFun := fun g => Multiplicative.ofAdd (Multiplicative.toAdd g.2 0)
            map_one' := rfl
            map_mul' := fun _ _ => rfl }) (fun x => rfl)
    (1, Multiplicative.ofAdd (fun _ => 1)) rfl
  · refine Prod.ext rfl ?_
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd _
    refine congrArg _ (funext fun i => ?_)
    refine Fin.cases rfl (fun j => rfl) i
  · intro x y
    refine Prod.ext rfl ?_
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd _
    refine congrArg _ (funext fun i => ?_)
    refine Fin.cases ?_ (fun j => rfl) i
    exact (add_zero (0 : ZMod 3)).symm
  · intro x y h
    have h1 := congrArg Prod.fst h
    have h2 : (Fin.cons 0 (Multiplicative.toAdd x.2) : Fin (r + 1) → ZMod 3) =
      Fin.cons 0 (Multiplicative.toAdd y.2) := congrArg (fun z => Multiplicative.toAdd z.2) h
    refine Prod.ext h1 ?_
    exact Multiplicative.toAdd.injective (Fin.cons_injective2 h2).2

lemma omega_cons {s : ℕ} (a b : ZMod 3 × ZMod 3) (v w : Sp s) :
    omega (Fin.cons a v : Sp (s + 1)) (Fin.cons b w) = a.1 * b.2 - a.2 * b.1 + omega v w := by
  simp only [omega, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- A radical direction can be used as the first axis of a new hyperbolic plane, whose second
axis adds two terms. -/
theorem smallDavenport_plane (s r : ℕ) :
    smallDavenport (Grp s (r + 1)) + 2 ≤ smallDavenport (Grp (s + 1) r) := by
  refine smallDavenport_add_two
    (f := { toFun := fun g => (⟨Fin.cons (Multiplicative.toAdd g.2 0, 0) g.1.vec, g.1.ht⟩,
              Multiplicative.ofAdd (fun i => Multiplicative.toAdd g.2 i.succ))
            map_one' := ?_
            map_mul' := ?_ }) ?_
    (χ := { toFun := fun g => Multiplicative.ofAdd (g.1.vec 0).2
            map_one' := rfl
            map_mul' := fun _ _ => rfl }) (fun x => rfl)
    (⟨fun _ => (0, 1), 0⟩, 1) rfl
  · refine Prod.ext ?_ rfl
    refine Extraspecial.ext ?_ rfl
    funext i
    exact Fin.cases rfl (fun j => rfl) i
  · intro x y
    refine Prod.ext ?_ rfl
    refine Extraspecial.ext ?_ ?_
    · funext i
      refine Fin.cases ?_ (fun j => rfl) i
      exact Prod.ext rfl (add_zero (0 : ZMod 3)).symm
    · change _ = _ + _ + 2 * omega (Fin.cons _ _ : Sp (s + 1)) (Fin.cons _ _)
      rw [omega_cons]
      simp
  · intro x y h
    have h1 : (⟨Fin.cons (Multiplicative.toAdd x.2 0, 0) x.1.vec, x.1.ht⟩ : Extraspecial (s + 1)) =
      ⟨Fin.cons (Multiplicative.toAdd y.2 0, 0) y.1.vec, y.1.ht⟩ := congrArg Prod.fst h
    have h2 : (fun i : Fin r => Multiplicative.toAdd x.2 i.succ) =
      fun i => Multiplicative.toAdd y.2 i.succ := congrArg (fun z : Grp (s + 1) r => Multiplicative.toAdd z.2) h
    have h5 : (Fin.cons (Multiplicative.toAdd x.2 0, 0) x.1.vec : Sp (s + 1)) =
      Fin.cons (Multiplicative.toAdd y.2 0, 0) y.1.vec := congrArg Extraspecial.vec h1
    obtain ⟨h3, h4⟩ := Fin.cons_injective2 h5
    refine Prod.ext (Extraspecial.ext h4 (congrArg (fun z : Extraspecial (s + 1) => z.ht) h1)) ?_
    refine Multiplicative.toAdd.injective (funext fun i => ?_)
    refine Fin.cases ?_ (fun j => congrFun h2 j) i
    exact congrArg Prod.fst h3

/-- Propagation of a lower bound to all larger ranks and all larger symplectic ranks. -/
theorem lower_bound_propagation {r₀ N : ℕ} (h : N ≤ smallDavenport (Grp 2 r₀))
    (s r : ℕ) (hs : 2 ≤ s) (hsr : r₀ + 2 ≤ s + r) :
    N + 2 * (s + r - 2 - r₀) + 2 * (s - 2) ≤ smallDavenport (Grp s r) := by
  have h1 : ∀ k, N + 2 * k ≤ smallDavenport (Grp 2 (r₀ + k)) := by
    intro k
    induction k with
    | zero => simpa using h
    | succ k ih =>
      have := smallDavenport_radical 2 (r₀ + k)
      rw [← add_assoc]
      omega
  have h2 : ∀ k r, r₀ ≤ k + r →
      N + 2 * (k + r - r₀) + 2 * k ≤ smallDavenport (Grp (2 + k) r) := by
    intro k
    induction k with
    | zero =>
      intro r hr
      have := h1 (r - r₀)
      rw [Nat.add_sub_cancel' (by omega)] at this
      simpa using this
    | succ k ih =>
      intro r hr
      have h3 := ih (r + 1) (by omega)
      have h4 := smallDavenport_plane (2 + k) r
      rw [show k + 1 + r - r₀ = k + (r + 1) - r₀ by omega, ← add_assoc 2 k 1]
      omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  have := h2 k r (by omega)
  rw [show 2 + k + r - 2 - r₀ = k + r - r₀ by omega, show 2 + k - 2 = k by omega]
  exact this
/-! ## Turning labels into group elements -/

/-- The quadratic correction of an ordered list of symplectic vectors. -/
def cor {s : ℕ} : List (Sp s) → ZMod 3
  | [] => 0
  | v :: l => 2 * omega v l.sum + cor l

lemma prod_eq {s : ℕ} (l : List (Extraspecial s)) :
    l.prod = ⟨(l.map (·.vec)).sum, (l.map (·.ht)).sum + cor (l.map (·.vec))⟩ := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    rw [List.prod_cons, ih]
    ext1
    · simp
    · simp only [Extraspecial.mul_ht, List.map_cons, List.sum_cons, cor]; ring

/-- The order test for a label `(b, h)`: whenever each type `t i` is used exactly `b i ∈ {0,1,2}`
times, no ordering gives height zero. -/
def Allowed {m : ℕ} (t : Fin m → Sp 2) (b : Fin m → ZMod 3) (h : ZMod 3) : Prop :=
  ∀ w : List (Fin m), (∀ i, w.count i = (b i).val) → h + cor (w.map t) ≠ 0

section transfer
variable {m k : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
  (t : Fin m → Sp 2) (piv : Fin 4 → Fin m) (b : J → Fin m → ZMod 3) (h : J → ZMod 3)
  (u : J → Fin 4 → ZMod 3) (z : J → Fin k → ZMod 3)

/-- The listed group elements: each type twice, each column once. -/
def term : (Fin m × Fin 2) ⊕ J → Extraspecial 2 × Multiplicative (Fin m ⊕ Fin k → ZMod 3)
  | .inl (i, _) => (⟨t i, 0⟩, Multiplicative.ofAdd (Sum.elim (Pi.single i 1) 0))
  | .inr j => (⟨0, h j⟩, Multiplicative.ofAdd
      (Sum.elim (-b j + ∑ p, u j p • Pi.single (piv p) 1) (z j)))

/-- The type of a noncentral listed element. -/
def left? : (Fin m × Fin 2) ⊕ J → Option (Fin m)
  | .inl (i, _) => some i
  | .inr _ => none

omit [Fintype J] [DecidableEq J] in
lemma term_vec (l : List ((Fin m × Fin 2) ⊕ J)) :
    (l.map fun x => (term t piv b h u z x).1.vec).sum = ((l.filterMap left?).map t).sum ∧
    cor (l.map fun x => (term t piv b h u z x).1.vec) = cor ((l.filterMap left?).map t) := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := ih
    rcases x with ⟨i, e⟩ | j
    · rw [show ((.inl (i, e) :: l : List ((Fin m × Fin 2) ⊕ J)).filterMap left?) =
        i :: l.filterMap left? from rfl]
      simp only [List.map_cons, List.sum_cons, cor, h1, h2]
      exact ⟨rfl, rfl⟩
    · rw [show ((.inr j :: l : List ((Fin m × Fin 2) ⊕ J)).filterMap left?) =
        l.filterMap left? from rfl]
      have h0 : (term t piv b h u z (.inr j)).1.vec = 0 := rfl
      simp only [List.map_cons, List.sum_cons, cor, h1, h2, h0, zero_add, omega_zero_left,
        mul_zero, and_self]

/-- The transfer from labels to product-one-free lists. -/
theorem transfer
    (hpiv : ∀ c : Fin 4 → ZMod 3, ∑ p, c p • t (piv p) = 0 → c = 0)
    (hker : ∀ j, ∑ i, b j i • t i = 0)
    (hall : ∀ X : Finset J, X.Nonempty → ∑ j ∈ X, u j = 0 → ∑ j ∈ X, z j = 0 →
      Allowed t (∑ j ∈ X, b j) (∑ j ∈ X, h j)) :
    ProductOneFree ((Finset.univ : Finset ((Fin m × Fin 2) ⊕ J)).val.map
      (term t piv b h u z)) := by
  classical
  intro l hl hle hp
  obtain ⟨l, hle', rfl⟩ := exists_list_of_le_map _ _ _ hle
  have hne : l ≠ [] := by rintro rfl; exact hl rfl
  have hnd : l.Nodup := Multiset.coe_nodup.1 (Multiset.nodup_of_le hle' Finset.univ.nodup)
  set X : Finset ((Fin m × Fin 2) ⊕ J) := l.toFinset with hX
  set XB : Finset J := Finset.univ.filter fun j => Sum.inr j ∈ X with hXB
  set XA : Finset (Fin m × Fin 2) := Finset.univ.filter fun j => Sum.inl j ∈ X with hXA
  have hsplit : ∀ {M : Type} [AddCommMonoid M] (φ : (Fin m × Fin 2) ⊕ J → M),
      (l.map φ).sum = ∑ x ∈ XA, φ (.inl x) + ∑ j ∈ XB, φ (.inr j) := by
    intro M _ φ
    rw [← List.sum_toFinset φ hnd, ← hX]
    have hXe : X = XA.disjSum XB := by
      ext x; rcases x with x | x <;> simp [hXA, hXB]
    rw [hXe, Finset.sum_disjSum]
  -- the multiplicity of each type
  set w := l.filterMap left? with hw
  have hcount : ∀ i, w.count i = (XA.filter fun x => x.1 = i).card := by
    intro i
    have h1 : ∀ l' : List ((Fin m × Fin 2) ⊕ J), (l'.filterMap left?).count i =
        (l'.map fun x => if left? x = some i then 1 else 0).sum := by
      intro l'
      induction l' with
      | nil => rfl
      | cons x l' ih =>
        rcases x with ⟨i', e⟩ | j
        · rw [show ((.inl (i', e) :: l' : List ((Fin m × Fin 2) ⊕ J)).filterMap left?) =
            i' :: l'.filterMap left? from rfl, List.count_cons, ih]
          simp [left?, add_comm]
        · rw [show ((.inr j :: l' : List ((Fin m × Fin 2) ⊕ J)).filterMap left?) =
            l'.filterMap left? from rfl, ih]
          simp [left?]
    rw [hw, h1, hsplit, Finset.card_filter]
    simp only [left?, Option.some.injEq, reduceCtorEq, ite_false, Finset.sum_const_zero, add_zero]
  have hle2 : ∀ i, w.count i ≤ 2 := by
    intro i
    rw [hcount]
    calc _ ≤ ((Finset.univ : Finset (Fin 2)).map
        ⟨fun e => (i, e), fun _ _ h => (Prod.mk.inj h).2⟩).card := by
          apply Finset.card_le_card
          rintro ⟨i', e⟩ hx
          simp only [Finset.mem_filter] at hx
          rw [Finset.mem_map]
          exact ⟨e, Finset.mem_univ _, Prod.ext hx.2.symm rfl⟩
      _ = 2 := by simp
  -- the coordinates of the product
  have hfst : ((l.map (term t piv b h u z)).map Prod.fst).prod = 1 := by
    have := congrArg (MonoidHom.fst (Extraspecial 2) (Multiplicative (Fin m ⊕ Fin k → ZMod 3))) hp
    rwa [map_list_prod, map_one] at this
  have hsnd : (l.map fun x => Multiplicative.toAdd (term t piv b h u z x).2).sum = 0 := by
    have h1 := congrArg (MonoidHom.snd (Extraspecial 2)
      (Multiplicative (Fin m ⊕ Fin k → ZMod 3))) hp
    rw [map_list_prod, map_one, List.map_map] at h1
    have h2 := congrArg Multiplicative.toAdd h1
    rw [toAdd_list_sum, List.map_map] at h2
    exact h2
  rw [List.map_map, prod_eq, List.map_map, List.map_map] at hfst
  have hvec := congrArg Extraspecial.vec hfst
  have hht := congrArg Extraspecial.ht hfst
  change (l.map fun x => (term t piv b h u z x).1.vec).sum = 0 at hvec
  change (l.map fun x => (term t piv b h u z x).1.ht).sum +
    cor (l.map fun x => (term t piv b h u z x).1.vec) = 0 at hht
  rw [(term_vec t piv b h u z l).2, hsplit] at hht
  have hht' : ∑ j ∈ XB, h j + cor (w.map t) = 0 := by
    simpa [term] using hht
  rw [hsplit] at hvec
  have hvec' : ∑ i, (w.count i : ZMod 3) • t i = 0 := by
    have h1 : ∑ x ∈ XA, t x.1 = 0 := by simpa [term] using hvec
    rw [← h1, ← Finset.sum_fiberwise XA (fun x => x.1)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcount, Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.1 hx).2] :
      ∀ x ∈ XA.filter (fun x => x.1 = i), t x.1 = t i), Finset.sum_const, Nat.cast_smul_eq_nsmul]
  rw [hsplit] at hsnd
  have hz : ∑ j ∈ XB, z j = 0 := by
    funext c
    have := congrFun hsnd (.inr c)
    simpa [term, Finset.sum_apply] using this
  have hrad : ∀ c, (w.count c : ZMod 3) =
      (∑ j ∈ XB, b j) c - (∑ p, (∑ j ∈ XB, u j) p • (Pi.single (piv p) 1 : Fin m → ZMod 3)) c := by
    intro c
    have h1 := congrFun hsnd (.inl c)
    have h2 : (∑ x ∈ XA, (Pi.single x.1 1 : Fin m → ZMod 3) c) = (w.count c : ZMod 3) := by
      rw [hcount, Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x.1 = c
      · subst hx; simp
      · rw [Pi.single_eq_of_ne (Ne.symm hx), ite_eq_right hx]
    have h3 : (∑ p, (∑ j ∈ XB, u j) p • (Pi.single (piv p) 1 : Fin m → ZMod 3)) c =
        ∑ j ∈ XB, (∑ p, u j p • (Pi.single (piv p) 1 : Fin m → ZMod 3)) c := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_comm
    rw [h3, ← h2, Finset.sum_apply]
    simp only [term, Pi.add_apply, Finset.sum_apply, toAdd_ofAdd, Sum.elim_inl, Pi.neg_apply,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, Pi.zero_apply] at h1 ⊢
    linear_combination h1
  have hU : ∑ j ∈ XB, u j = 0 := by
    apply hpiv
    have h1 : ∑ i, (∑ j ∈ XB, b j) i • t i = 0 := by
      simp only [Finset.sum_apply, Finset.sum_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ => hker j
    have h2 : ∑ i, (∑ p, (∑ j ∈ XB, u j) p • (Pi.single (piv p) 1 : Fin m → ZMod 3)) i • t i =
        ∑ p, (∑ j ∈ XB, u j) p • t (piv p) := by
      have h3 : ∀ i, (∑ p, (∑ j ∈ XB, u j) p • (Pi.single (piv p) 1 : Fin m → ZMod 3)) i • t i =
          ∑ p, ((∑ j ∈ XB, u j) p • (Pi.single (piv p) 1 : Fin m → ZMod 3) i) • t i := by
        intro i
        rw [Finset.sum_apply, Finset.sum_smul]
        rfl
      rw [Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single (piv p)]
      · simp
      · intro i _ hi
        simp [Pi.single_eq_of_ne hi]
      · simp
    simp only [hrad, sub_smul, Finset.sum_sub_distrib, h1, h2, zero_sub, neg_eq_zero] at hvec'
    exact hvec'
  have hb : ∀ c, w.count c = ((∑ j ∈ XB, b j) c).val := by
    intro c
    have h1 := hrad c
    rw [hU] at h1
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero] at h1
    rw [← h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := hle2 c; omega)]
  by_cases hXBe : XB.Nonempty
  · exact hall XB hXBe hU hz w hb hht'
  · rw [Finset.not_nonempty_iff_eq_empty] at hXBe
    apply hne
    rw [List.eq_nil_iff_forall_not_mem]
    rintro (⟨i, e⟩ | j) hx
    · have h1 := hb i
      rw [hXBe] at h1
      simp only [Finset.sum_empty, Pi.zero_apply, ZMod.val_zero] at h1
      exact List.count_eq_zero.1 h1 (List.mem_filterMap.2 ⟨_, hx, rfl⟩)
    · have : j ∈ XB := by simp [hXB, hX, hx]
      rw [hXBe] at this
      exact absurd this (Finset.notMem_empty j)

end transfer

/-! ## The finite certificate -/

/-- A binary tree with natural-number leaves. -/
inductive Tr | l (c : ℕ) | n (a b : Tr)

namespace Data
open Tr

set_option maxRecDepth 100000 in
/-- Interval data: leaf `i` codes the triples `(l,b,r)` for the ternary vector `i`. -/
noncomputable def rangeTree : Tr :=
 n (n (n (n (n (n (n (n (n (n (n (l 0xe9be9be97d6fd6fd6bd26d26d1e276276001)
 (l 0x6d56d26cf23a237234))
 (n (l 0xb8cb88b51a26a1d9b2)
 (l 0xa7fa7da7c6e06de6dd155153152)))
 (n (n (l 0x6c06bd6ba467404400)
 (l 0x76476276154a548547544542541))
 (n (l 0xb18b17b16144143142)
 (l 0))))
 (n (n (n (l 0x6786766730af0ac0aa)
 (l 0x779778777575574573))
 (n (l 0x7d67c97545dc5cf54e)
 (l 0)))
 (n (n (l 0xc12c0fc093ab3a83a7)
 (l 0x62e62c62b38238037f37a378377))
 (n (l 0xc2dc2bc2a3ce3cc3cb)
 (l 0)))))
 (n (n (n (n (l 0xde1d73d70d64d5ad59)
 (l 0xe60e5fe5eccbccacc9))
 (n (l 0xe91e8ee88a33a30a2d)
 (l 0xcf3cf2cf153f53e53d0d20d10d0)))
 (n (n (l 0x6b86b56ae2b52b22ad)
 (l 0xd84d83d829b29b19b0944943942))
 (n (l 0xda8da6da59af9ad9ac)
 (l 0))))
 (n (n (n (l 0x6fa6f66914c44ae276)
 (l 0xcfecfccfb1ac1aa1a916e16c16b))
 (n (l 0xd81d80d7f424423422)
 (l 0)))
 (n (n (l 0xaf4af3af048e48c489)
 (l 0x4b34b24b147c47b47a273272271))
 (n (l 0x894893892513512511)
 (l 0))))))
 (n (n (n (n (n (l 0xc3ac312761f91f5001)
 (l 0x79b7997985a35a15a0))
 (n (l 0x9dd9d49b23583542f5)
 (l 0x7e97e87e75e75e65e5446445444)))
 (n (n (l 0xcf1cd9cd68b88b08ae)
 (l 0xe07e05e048e28e08df108106105))
 (n (l 0x5395375360b20b00af)
 (l 0))))
 (n (n (n (l 0x8e58e2898524521520)
 (l 0x8dc8da8d96c96c76c6))
 (n (l 0x79278f78c5a059d59a)
 (l 0)))
 (n (n (l 0xbecbeabe836035e358)
 (l 0x7c77c67c55c45c35c200e00d00c))
 (n (l 0x81181080f60a609608)
 (l 0)))))
 (n (n (n (n (l 0x97a97196c27026b269)
 (l 0xc1dc1cc1b7017006ff))
 (n (l 0x82a82882661c61a612)
 (l 0xa56a53a527cd7ca7c95d35d05cf)))
 (n (n (l 0x4003fd3fb20b208205)
 (l 0xdfadf9df8df7df6df5bbcbbbbba))
 (n (l 0x3f33f13f0263261260)
 (l 0))))
 (n (n (n (l 0x6ba6b86ae4aa4a8472)
 (l 0xa92a90a8fa3fa3da3c10d10b10a))
 (n (l 0xa83a82a811e11e01df)
 (l 0)))
 (n (n (l 0xbd0bcabc947e47c479)
 (l 0x41f41d41a06406205f02e02c029))
 (n (l 0x52852652509e09c09b)
 (l 0)))))))
 (n (n (n (n (n (n (l 0xe66e62e0a27325124e)
 (l 0xa20a1ea1d124122121))
 (n (l 0x37737236f18c18917e)
 (l 0x5f35f15f05a059e59d127125124)))
 (n (n (l 0x68d68067a465450430)
 (l 0xe2ee2ce2b90d90b90a4003fe3fd))
 (n (l 0xd43d42d418c48c38c2)
 (l 0))))
 (n (n (n (l 0x93893590601e01b01a)
 (l 0xd0ed0cd0b276274273))
 (n (l 0x7b87b67b440f40c407)
 (l 0)))
 (n (n (l 0x49549448038e38c389)
 (l 0xb6db69b679f99f59f39ec9e89e6))
 (n (l 0x83f83e83d634633632)
 (l 0)))))
 (n (n (n (n (l 0xe5ae58e45e38e0de0a)
 (l 0x19519319217a178177))
 (n (l 0x85485184b64364063d)
 (l 0x9e49e39e2745744743739738737)))
 (n (n (l 0x20d20b20103a02001e)
 (l 0xbb5bb4bb3a7ca7ba7a8ee8ed8ec))
 (n (l 0x83082f82e465464463)
 (l 0))))
 (n (n (n (l 0x6f66ba6914ae4aa276)
 (l 0xc7fc7ec7d1f11f01ef118117116))
 (n (l 0x87e87d87c4c44c34c2)
 (l 0)))
 (n (n (l 0xdd9dd7dd419518c17a)
 (l 0xd8ad88d87a60a5ea5da16a14a13))
 (n (l 0xd4fd4ed4dd18d17d16)
 (l 0))))))
 (n (n (n (n (n (l 0xae0ad72761e51e1001)
 (l 0xa88a86a85293291290))
 (n (l 0xad3acbac434333f339)
 (l 0x7e07df7de59d59c59b11e11d11c)))
 (n (n (l 0x2a32a029612712111b)
 (l 0xc17c15c1470b70970840c40a409))
 (n (l 0xb31b2fb2eab4ab2ab1)
 (l 0))))
 (n (n (n (l 0xd3dd31d2e4f34ed4da)
 (l 0x54d54b54a0d80d60d5))
 (n (l 0x76776175656255954e)
 (l 0)))
 (n (n (l 0xb35b31b25096080051)
 (l 0xe0ae08e07a33a31a30a29a27a26))
 (n (l 0xb35b33b32096094093)
 (l 0)))))
 (n (n (n (n (l 0x68e67a678673670657)
 (l 0x83683583445f45e45d))
 (n (l 0x8067fd7f8377374372)
 (l 0xdd7dd6dd5655654653004003002)))
 (n (n (l 0xda1da0d9d66c66a669)
 (l 0xcdccdacd9caccaaca9bc6bc4bc3))
 (n (l 0x9029008ff01201000f)
 (l 0))))
 (n (n (n (l 0x3f83e13de2e92e82e5)
 (l 0x8fe8fc8fb6c66c46c347247046f))
 (n (l 0xcbbcbacb9bd5bd4bd3)
 (l 0)))
 (n (n (l 0xba6b9eb51a4da499b2)
 (l 0x5f85f75f62c72c62c52c32c22c1))
 (n (l 0x46c46b46a06f06e06d)
 (l 0))))))))
 (n (n (n (n (n (n (n (l 0xd68d65d64d22d1fd1e)
 (l 0x8a18a089f427426425))
 (n (l 0xa8aa88a85a16a10a0c)
 (l 0xb00afeafdaf7af5af46f36f16f0)))
 (n (n (l 0x54a5475441bc1a916e)
 (l 0x8288278266026016005ae5ad5ac))
 (n (l 0x9a59a49a3006005004)
 (l 0))))
 (n (n (n (l 0xe0ae07e04528525524)
 (l 0x3f63f43f33ef3ed3ec))
 (n (l 0x5c75c45c028328027b)
 (l 0)))
 (n (n (l 0xe2ee2be29c02bffbfc)
 (l 0xddcddadd9ba9ba7ba6673671670))
 (n (l 0x42d42c42b3d23d13d0)
 (l 0)))))
 (n (n (n (n (l 0xe60e5de3814414212d)
 (l 0x75475375233c33b33a))
 (n (l 0x8598547543022f72f5)
 (l 0xbacbaaba936c36a36904003e03d)))
 (n (n (l 0x8f88f58ee74574273a)
 (l 0xc34c33c329959949931dc1db1da))
 (n (l 0x46f46d46c3b83b63b5)
 (l 0))))
 (n (n (n (l 0x8e28ad89e13e13012d)
 (l 0xabdabcabb87c87b87a4df4de4dd))
 (n (l 0xc7dc7cc7b19c19b19a)
 (l 0)))
 (n (n (l 0xaa0a9da9708007d07c)
 (l 0x77277076f58858658532f32d32c))
 (n (l 0x17717517215f15d15a)
 (l 0))))))
 (n (n (n (n (n (l 0xb18b142761ed1e9001)
 (l 0x7a179f79e5ac5aa5a9))
 (n (l 0x9cd9ca9c6127124121)
 (l 0x7b17b07af79279179059a599598)))
 (n (n (l 0xdc5dc2dbe4a049d498)
 (l 0x87687487376a76876758057e57d))
 (n (l 0xd14d12d1197196f96e)
 (l 0))))
 (n (n (n (l 0x89488c69151350f276)
 (l 0xcd9cd7cd6c8fc8dc8c))
 (n (l 0x77d77b77957d57b575)
 (l 0)))
 (n (n (l 0x44d44a4493cb3c53c3)
 (l 0x1bc1bb1ba168167166162161160))
 (n (l 0x767766765562561560)
 (l 0)))))
 (n (n (n (n (l 0xe32e13e1095d95a94a)
 (l 0xc55c54c51458457454))
 (n (l 0x94a94494181a817814)
 (l 0x5ca5c95c8135134133009008007)))
 (n (n (l 0xc29c25b513be3b82e9)
 (l 0x8ca8c98c88bb8ba8b943a439438))
 (n (l 0x3fb3f93f82e32e12e0)
 (l 0))))
 (n (n (n (l 0x8c48c28ae4723fb2e9)
 (l 0xe94e93e92572571570318317316))
 (n (l 0xc61c60c5f3fd3fc3fb)
 (l 0)))
 (n (n (l 0xbbcbb5bb2ab1aaeaac)
 (l 0xe8ee8be88e88e85e82e7ee7be78))
 (n (l 0xd94d91d8ed79d76d73)
 (l 0)))))))
 (n (n (n (n (n (n (l 0xc85c82c5f23022d22c)
 (l 0x2f02ee2ed18c18a189))
 (n (l 0xb74b71b5d9e19de9dd)
 (l 0x4a84a64a52b22b02af183181180)))
 (n (n (l 0x92a92792442a427424)
 (l 0xad0aceacdac8ac6ac51a119f19e))
 (n (l 0x93893693501e01c01b)
 (l 0))))
 (n (n (n (l 0x9028ff8e501200f00e)
 (l 0xaddadbada23d23b23a))
 (n (l 0x7a179b7545ac5a354e)
 (l 0)))
 (n (n (l 0x64d64854e3692f22eb)
 (l 0x7d27d17d06466456445d65d55d4))
 (n (l 0xdcadc9dc8c92c91c90)
 (l 0)))))
 (n (n (n (n (l 0x9a89a59a11031000f9)
 (l 0x4c24c04bf4b64b44b3))
 (n (l 0x63162e62b37f37c37a)
 (l 0x7be7bc7bb66966766631030e30d)))
 (n (n (l 0xc2db48b2567066d66c)
 (l 0xb07b05b0414e14c14b0b60b40b3))
 (n (l 0x83983883762b62a629)
 (l 0))))
 (n (n (n (l 0xcbcca0c934eb4e84e5)
 (l 0x2252242232152142131fc1fb1fa))
 (n (l 0xe70e6fe6e2012001ff)
 (l 0)))
 (n (n (l 0x17e17c17a059057051)
 (l 0x7207006f06b06906803a038037))
 (n (l 0x4c74c64c518f18e18d)
 (l 0))))))
 (n (n (n (n (n (l 0x21f2152121c015a157)
 (l 0x53d53b53a0d00ce0cd))
 (n (l 0x93593192b32f327324)
 (l 0xcb8cb5cb250b5085055055024ff)))
 (n (n (l 0x74571c71649548047e)
 (l 0xa5aa59a58a10a0fa0e404403402))
 (n (l 0xe41e40e3fcc5cc4cc3)
 (l 0))))
 (n (n (n (l 0x74571170e4ed4eb4da)
 (l 0x64b64a6492f52f42f3))
 (n (l 0x75c75a759758757756)
 (l 0)))
 (n (n (l 0xc47c44c40ab49b29ac)
 (l 0xdc5dc4dc3a30a2fa2e92e92d92c))
 (n (l 0x7ab7aa7a95b05af5ae)
 (l 0)))))
 (n (n (n (n (l 0x53d53a5390d00cd0bd)
 (l 0x2b92b82b7289288287))
 (n (l 0x7f27ef7e65f65f35f0)
 (l 0)))
 (n (n (l 0xc25c20c123b83b53ab)
 (l 0xca9ca7ca684e84c84b80b809808))
 (n (l 0xd0ad09d0824e24d24c)
 (l 0))))
 (n (n (n (l 0xabdabaab72d42cf283)
 (l 0xa6aa68a678c28c08bf3c83c63c5))
 (n (l 0x3bc3bb3ba374373372)
 (l 0)))
 (n (n (l 0xb94b90b51a45a369b2)
 (l 0xc6ec6cc6bc6bc69c681df1dd1dc))
 (n (l 0x2d22d12d027e27d27c)
 (l 0)))))))))
 (n (n (n (n (n (n (n (n (l 0xe94d70d6fd6fd6dd6b)
 (l 0x6d56d46d323a239238))
 (n (l 0xb88b85b80a1da1aa19)
 (l 0x6d86d66d524524324224224023f)))
 (n (n (l 0x8d98d28cf467422414)
 (l 0xba1b9fb9e83c83a839689687686))
 (n (l 0x864863862146145144)
 (l 0))))
 (n (n (n (l 0x52d5242760a601e001)
 (l 0xc74c72c7125b259258))
 (n (l 0x7d37d27c9037036033)
 (l 0)))
 (n (n (l 0xc09c06c053a73a439e)
 (l 0x66666466339439239131e31c31b))
 (n (l 0x8e58e48e3524523522)
 (l 0)))))
 (n (n (n (n (l 0x99b99899214a147146)
 (l 0x879878877336335334))
 (n (l 0xa6da6aa6730d30a306)
 (l 0x68c68a68968368168068067e67d)))
 (n (n (l 0x88888787e736735732)
 (l 0xa3ca3ba3a82d82c82b69c69b69a))
 (n (l 0xb80b7eb7da19a17a16)
 (l 0))))
 (n (n (n (l 0xe94e73e70deedebde8)
 (l 0xcd0cb0ca0ca0c80c70c20c00bf))
 (n (l 0xa8fa8ea8d4dc4db4da)
 (l 0)))
 (n (n (l 0xb2db29b25ab1aa5aa3)
 (l 0x76c76b76a582581580329328327))
 (n (l 0xdc2dbfdbea2da2aa29)
 (l 0))))))
 (n (n (n (n (n (l 0xc31b182761f51ed001)
 (l 0x7c47c27c15c05be5bd))
 (n (l 0x9d49d39d035435334d)
 (l 0x8a48a38a243d43c43b42a429428)))
 (n (n (l 0x4a347e4722b52aa293)
 (l 0xd03d01d004eb4e94e815a158157))
 (n (l 0x87086e86d33233032f)
 (l 0))))
 (n (n (n (l 0x89889589452051d513)
 (l 0x8bf8bd8bc3c33c13c0))
 (n (l 0x78377d75458b57d54e)
 (l 0)))
 (n (n (l 0xbe8be5bd709a097096)
 (l 0xdd3dd1dcfb29b27b2565164f64d))
 (n (l 0x9c69c59c4349348347)
 (l 0)))))
 (n (n (n (n (l 0xe58e55e45965963960)
 (l 0xd99d98d95414413410))
 (n (l 0x61060d60a46545f45c)
 (l 0x7a77a57a473072e72d618616615)))
 (n (n (l 0xc2dc29b513ce3be2e9)
 (l 0x35b35a3592e82e72e6054053052))
 (n (l 0xc85c83c8223022e22d)
 (l 0))))
 (n (n (n (l 0xb0bb03af04722e92e5)
 (l 0xc5bc59c58c58c56c55113111110))
 (n (l 0xb25b24b236dd6dc6db)
 (l 0)))
 (n (n (l 0xbc3bc0bbfa75a72a67)
 (l 0x42242041f03603403303102f02e))
 (n (l 0xd73d71d7021221020f)
 (l 0)))))))
 (n (n (n (n (n (n (l 0xd06c85276234230001)
 (l 0x7f27f07ef5f65f45f3))
 (n (l 0xb03afdafa37f37a377)
 (l 0xd64d62d618d98d78d64a049e49d)))
 (n (n (l 0x93592b92a263260258)
 (l 0x5df5de5dd53052f52e0e00df0de))
 (n (l 0x7bb7b97b85ba5b85b7)
 (l 0))))
 (n (n (n (l 0x90690269101a012001)
 (l 0xc3ac38c371f91f71f6))
 (n (l 0x7ab7a17545b05ac54e)
 (l 0)))
 (n (n (l 0x2cc2c92c521b219216)
 (l 0xb6cb6bb6a9f89f79f69eb9ea9e9))
 (n (l 0xca3ca2ca1ca0c9fc9e)
 (l 0)))))
 (n (n (n (n (l 0xac2ac0ab498097b96c)
 (l 0xd31d2fd2e0af0ad0ac))
 (n (l 0xcb9cb8cb263a637634)
 (l 0x65f65d65c5bd5bb5ba14113f13e)))
 (n (n (l 0xe31e2ee292c12bf2bc)
 (l 0xde4de3de26f06ef6ee6e96e86e7))
 (n (l 0xc4ac49c48a09a08a07)
 (l 0))))
 (n (n (n (l 0x13813513204604203c)
 (l 0xe22e21e2078077f77e569568567))
 (n (l 0x19e19d19c07a079078)
 (l 0)))
 (n (n (l 0x1b91b41af072066059)
 (l 0xda5da3da24864844833b53b33b2))
 (n (l 0x74d74c74b1af1ae1ad)
 (l 0))))))
 (n (n (n (n (n (l 0xad7ad5ad31e11df1d9)
 (l 0x9749729710f70f50f4))
 (n (l 0x879876870336333332)
 (l 0xcdfcddcdccafcadcac9c09be9bd)))
 (n (n (l 0xd8dd7fd7c669659657)
 (l 0x2a62a42a32a029e29d29c29a299))
 (n (l 0x7da7d97d85e45e35e2)
 (l 0))))
 (n (n (n (l 0xdbed79d73d3dd35d31)
 (l 0x7d67d47d35dc5da5d9))
 (n (l 0x55f55c559557554551)
 (l 0)))
 (n (n (l 0x2bc2b92b608a087084)
 (l 0xac0abfabe5e25e15e0049048047))
 (n (l 0xb78b76b75a009fe9fd)
 (l 0)))))
 (n (n (n (n (l 0x54d54a53d0d80d50d0)
 (l 0xe91e90e8fe78e77e76))
 (n (l 0x8ad8a48a144943a437)
 (l 0)))
 (n (n (l 0x98a985984657652651)
 (l 0x9bd9ba9b84ff4fc4fa4fa4f74f5))
 (n (l 0xbbfbbdbbca67a65a64)
 (l 0))))
 (n (n (n (l 0x3da3d62e92d7278276)
 (l 0x8248228218148128116cf6cd6cc))
 (n (l 0xbd7bd6bd596a969968)
 (l 0)))
 (n (n (l 0xb9eb9bb94a49a46a45)
 (l 0xc31c2fc2eb48b46b45b23b21b20))
 (n (l 0xb3cb3ab3991d91b91a)
 (l 0))))))))
 (n (n (n (n (n (n (n (l 0xe0ae04d70d48d2ed26)
 (l 0x89e89c89b437435434))
 (n (l 0xb78b74b51a009e19b2)
 (l 0xb0eb0cb0b8458438420bd0bb0ba)))
 (n (n (l 0xcf5cf1cd68e28df8dc)
 (l 0x55755555430d30b30a2fd2fb2fa))
 (n (l 0x97d97c97b52d52c52b)
 (l 0))))
 (n (n (n (l 0xd48d3fd3dd14d11d0e)
 (l 0x6a56a36a23e63e43e3))
 (n (l 0x7c47c17bb5c05bd5ba)
 (l 0)))
 (n (n (l 0xbf8bf4b5139136f2e9)
 (l 0xaacaaaaa967066e66d65c65a659))
 (n (l 0x9d09cf9ce34d34c34b)
 (l 0)))))
 (n (n (n (n (l 0xe5de5ae39ddedc5dbe)
 (l 0xe1ce1be1a91090f90e))
 (n (l 0xcb9cb2ca964864654e)
 (l 0xb2db2ab29aa9aa6aa599098d98c)))
 (n (n (l 0x91a91291054454153d)
 (l 0xc78c77c76c37c36c35998997996))
 (n (l 0x4e84e74e645b45a459)
 (l 0))))
 (n (n (n (l 0xdbed9dd9ac78c74c68)
 (l 0xe69e67e66ccecccccbab7ab5ab4))
 (n (l 0xacdaccacb9a19a099f)
 (l 0)))
 (n (n (l 0xa95a92a8f2aa2a72a6)
 (l 0xd3ad39d388858848834b04af4ae))
 (n (l 0x92a9289274cd4cb4ca)
 (l 0))))))
 (n (n (n (n (n (l 0xb14b12ae01e91e71e5)
 (l 0x90690490301a018017))
 (n (l 0xbcfbccbcab55b52b51)
 (l 0x7e37e27e112a12912812112011f)))
 (n (n (l 0xce2cdccd924b245242)
 (l 0xc1ac18c1748348148040f40d40c))
 (n (l 0x77577377256c56a569)
 (l 0))))
 (n (n (n (l 0x88c88988850f50c4f5)
 (l 0xc09c07c063a73a53a4))
 (n (l 0x77576775456c56654e)
 (l 0)))
 (n (n (l 0xdf4df1deeb40b35b25)
 (l 0xcf9cf7cf675174f74e343341340))
 (n (l 0xbfcbfabf939a398397)
 (l 0)))))
 (n (n (n (n (l 0x93b93868e0e60e40d8)
 (l 0x97797697551b51a519))
 (n (l 0x81180e80860a607604)
 (l 0x78678578471f71e71d5a65a55a4)))
 (n (n (l 0xdb0dabd9d45b458450)
 (l 0xd68d66d6544d44b44a3cb3c93c8))
 (n (l 0xae0adeadd1e51e31e2)
 (l 0))))
 (n (n (n (l 0xaf0aedae76ab6a86a0)
 (l 0xc71c6fc6ea9aa98a97489487486))
 (n (l 0xb10b0fb0e17e17d17c)
 (l 0)))
 (n (n (l 0xa60a5aa5616515f15a)
 (l 0xe8ee8de8ce88e87e86e7ee7de7c))
 (n (l 0xd94d93d92d79d78d77)
 (l 0)))))))
 (n (n (n (n (n (n (l 0xe6ee6be69c5cc4ac3e)
 (l 0x795793792597595594))
 (n (l 0xc25c24c20b63b60b5d)
 (l 0x6b56b36b22b52b32b2186184183)))
 (n (n (l 0x8c28bf8bc1bc1af1ac)
 (l 0xe26e24e23873871870327325324))
 (n (l 0xbf0beebed369367366)
 (l 0))))
 (n (n (n (l 0x4603c03a00e006001)
 (l 0x6cc6ca6c90b90b70b6))
 (n (l 0x79b7987955a35a0597)
 (l 0)))
 (n (n (l 0xbf0becb513693602f5)
 (l 0x8068058047fd7fc7fb72a729728))
 (n (l 0xbd3bd2bd1a79a78a77)
 (l 0)))))
 (n (n (n (n (l 0x9ac9aa9a8273270263)
 (l 0xdabda9da8953951950))
 (n (l 0x68968668362862561c)
 (l 0x9fd9fc9fb08e08d08c084083082)))
 (n (n (l 0xc71c6ec6bc58c50c4f)
 (l 0xb0bb0ab096ed6ec6eb152151150))
 (n (l 0xb7cb7bb7aa0ca0ba0a)
 (l 0))))
 (n (n (n (l 0xdbedb9d9d11311010d)
 (l 0xd8dd8cd8b2a32a22a1299298297))
 (n (l 0xc66c65c64a85a84a83)
 (l 0)))
 (n (n (l 0xa7fa7ca796dd6db6d8)
 (l 0x41741641505c05b05a026025024))
 (n (l 0xe38e37e36e13e12e11)
 (l 0))))))
 (n (n (n (n (n (l 0x99f99b27615714a001)
 (l 0x19a199198172171170))
 (n (l 0x93593493132131e31b)
 (l 0xcb8cb7cb650b50a509505504503)))
 (n (n (l 0x8fe8f88ee3f03e63e1)
 (l 0xdbedbddbcdb6db5db4db0dafdae))
 (n (l 0xd3dd3bd3a4b94b74b6)
 (l 0))))
 (n (n (n (l 0x4eb4e34dc0ba0b90b6)
 (l 0x93493293193192f92e927925924))
 (n (l 0x9b89b79b69b49b39b2)
 (l 0)))
 (n (n (l 0xb03afaaf06a069c696)
 (l 0x9a89a79a698097f97e366365364))
 (n (l 0x7487477464da4d94d8)
 (l 0)))))
 (n (n (n (n (l 0xd1bd15d14cd5cd0cce)
 (l 0x91791691528e28d28c))
 (n (l 0x97a9779745ed5ea5e4)
 (l 0)))
 (n (n (l 0x6e96e06cc1d61cf1cc)
 (l 0xce7ce5ce48b58b38b267d67b67a))
 (n (l 0xbdabd8bd78a78a58a4)
 (l 0))))
 (n (n (n (l 0xdcbdcadc68e28d98c4)
 (l 0x9d39d19d03053033021ec1ea1e9))
 (n (l 0xba3ba2ba1a4fa4ea4d)
 (l 0)))
 (n (n (l 0xa42a3fa3c94a94193f)
 (l 0x6ae6ac6ab69669469349148f48e))
 (n (l 0x7f87f67f56005fe5fd)
 (l 0))))))))))
 (n (n (n (n (n (n (n (n (n (l 0xe9be9be97e97e97d6fd6fd6fd6bd6bd6bd26)
 (l 0x6d26d16d0237236235))
 (n (l 0xa23a20a1d2a029d29c)
 (l 0x9da9d89d76e66e46e363a638637)))
 (n (n (l 0x3f83f33f02cf293290)
 (l 0xdcfdcddcccedcebceac89c87c86))
 (n (l 0xdd9dd8dd7992991990)
 (l 0))))
 (n (n (n (l 0x53553352d0aa0a80a6)
 (l 0x86886786631b31a319))
 (n (l 0x5d95d35cf03a037033)
 (l 0)))
 (n (n (l 0x9589559506d86d56cc)
 (l 0x73d73b73a72d72b72a719717716))
 (n (l 0x6ba6b96b84aa4a94a8)
 (l 0)))))
 (n (n (n (n (l 0xde1ddedbed64d61d5d)
 (l 0xe31e30e2fcbfcbecbd))
 (n (l 0x864862860312310306)
 (l 0x85f85d85c547545544353351350)))
 (n (n (l 0xaedaeaae774573272a)
 (l 0xa42a41a40a39a38a37516515514))
 (n (l 0x70e70c70b4d64d44d3)
 (l 0))))
 (n (n (n (l 0xdfedfdde84c24bf4ae)
 (l 0x1d91d71d61cf1cd1cc1cb1c91c8))
 (n (l 0x6936926911d11d01cf)
 (l 0)))
 (n (n (l 0xb31b2eb2dab4ab1aa0)
 (l 0xa72a71a709249239223ae3ad3ac))
 (n (l 0xb9eb9db9ca49a48a47)
 (l 0))))))
 (n (n (n (n (n (l 0xc37c34c3122521f1fc)
 (l 0xcf1cefceec8cc8ac89))
 (n (l 0x9da9d79d41d41d11cf)
 (l 0x7ec7eb7ea5ea5e95e8449448447)))
 (n (n (l 0xcf1cedce224223f23a)
 (l 0xaa3aa1aa043042e42d363361360))
 (n (l 0x94d94b94a1c51c31c2)
 (l 0))))
 (n (n (n (l 0x91090d90a21e216215)
 (l 0x6b16af6ae4a34a14a0))
 (n (l 0x78c78978359158e58b)
 (l 0)))
 (n (n (l 0x8fe8fb8f809b09a051)
 (l 0x71671571471171070f2fa2f92f8))
 (n (l 0x854853852643642641)
 (l 0)))))
 (n (n (n (n (l 0x9689602760ee0ea001)
 (l 0xc20c1fc1e704703702))
 (n (l 0x82681175461260a54e)
 (l 0xa56a55a547cd7cc7cb5d35d25d1)))
 (n (n (l 0x91a91891271c719716)
 (l 0xdf1df0defdebdeade9248247246))
 (n (l 0x3ec3ea3e93e13df3de)
 (l 0))))
 (n (n (n (l 0x6ae6936914722e3276)
 (l 0xc4fc4dc4ca95a93a92699697696))
 (n (l 0x518517516059058057)
 (l 0)))
 (n (n (l 0x92191f91d0c30bf0bd)
 (l 0x41d41c41b06206106002c02b02a))
 (n (l 0x21e21c21b1b21b01af)
 (l 0)))))))
 (n (n (n (n (n (n (l 0xd0ad07d0624e24b234)
 (l 0x7e67e47e35f05ee5ed))
 (n (l 0x9f39ef9e107206f06c)
 (l 0x7ae7ac7ab78f78d78c498496495)))
 (n (n (l 0x93592491019c19a172)
 (l 0xd34d33d32d28d27d260ac0ab0aa))
 (n (l 0xac2ac1ac094194093f)
 (l 0))))
 (n (n (n (l 0xc7fc68c5f93590a908)
 (l 0x99b99999814a148147))
 (n (l 0x7b47b17ab5b65b35b0)
 (l 0)))
 (n (n (l 0x45044d430389384382)
 (l 0xb6db6cb699f99f89f59ec9eb9e8))
 (n (l 0xca6ca5ca4c9dc9cc9b)
 (l 0)))))
 (n (n (n (n (l 0xe45e44e3911b108103)
 (l 0xc7bc79c784f14ef4ee))
 (n (l 0x84b83f75463d63454e)
 (l 0x7357347335d95d85d708a089088)))
 (n (n (l 0x2c12bc2b603a023020)
 (l 0xbb9bb8bb7afdafcafb637636635))
 (n (l 0xc47c46c45a06a05a04)
 (l 0))))
 (n (n (n (l 0x8e28ae8ad6f36c96ba)
 (l 0xe19e18e17e10e0fe0e95094f94e))
 (n (l 0xb5db5cb5b74a749748)
 (l 0)))
 (n (n (l 0xa85a819b2074059051)
 (l 0xdb9db7db694794594457b579578))
 (n (l 0xd52d51d50d1bd1ad19)
 (l 0))))))
 (n (n (n (n (n (l 0xb10ae4ae3addadaad7)
 (l 0x8c78c58c44ca4c84c7))
 (n (l 0xacbac5ac46f06ed6e9)
 (l 0xc0cc0bc0a55f55e55d3a13a039f)))
 (n (n (l 0xcedceace22b52ad2aa)
 (l 0xb55b53b525785765752aa2a82a7))
 (n (l 0xd06d04d03234232231)
 (l 0))))
 (n (n (n (l 0x9a59a39a10e00db0d8)
 (l 0x98898698571c71a719))
 (n (l 0x76175d75655955154e)
 (l 0)))
 (n (n (l 0xbe1bdebdd09308a080)
 (l 0x90a9099080e60e50e40e40e30e2))
 (n (l 0xb74b72b719e19df9de)
 (l 0)))))
 (n (n (n (n (l 0xe55e49e4568e68d67a)
 (l 0xc5fc5ec5d22c22b22a))
 (n (l 0x7f87f57f26005fd5f6)
 (l 0)))
 (n (n (l 0x99098c9841a419e19c)
 (l 0xc96c94c93bcfbcdbccbc9bc7bc6))
 (n (l 0x84b84984863d63b63a)
 (l 0))))
 (n (n (n (l 0x3de3db3da2df2dc2d7)
 (l 0x8fb8f98f86c36c16c06bd6bb6ba))
 (n (l 0xbccbcbbca17c17b17a)
 (l 0)))
 (n (n (l 0xcbbca9ca6ba3ba1b9e)
 (l 0xb1eb1cb1b5fd5fb5fa27b279278))
 (n (l 0xc44c42c41833831830)
 (l 0))))))))
 (n (n (n (n (n (n (n (l 0xd59d56d48d1ed1bd0e)
 (l 0x89b899898434432431))
 (n (l 0xb7cb79b78a0ca09a00)
 (l 0xb03b01b00afaaf8af7af3af1af0)))
 (n (n (l 0x1f11ef1ed16b168165)
 (l 0x5cd5cc5cb5c75c65c5138137136))
 (n (l 0xd6fd6ed6d64d64c64b)
 (l 0))))
 (n (n (n (l 0xb25b23b2011811610a)
 (l 0x6a56a26a03e63e33e1))
 (n (l 0xb1eb1bb187d27cf7cd)
 (l 0)))
 (n (n (l 0xbfcbf9bf839a397391)
 (l 0xb63b61b609ef9ed9ec30a308307))
 (n (l 0x98498398212d12c12b)
 (l 0)))))
 (n (n (n (n (l 0x98498198012d12a11b)
 (l 0xabaab9ab84e24e14e0))
 (n (l 0xcbbcb9ca92ff2fa2f7)
 (l 0x7c17bf7be39739539432131f31e)))
 (n (n (l 0x74274173d6b26b16ae)
 (l 0x2692682672542532520f10f00ef))
 (n (l 0x494493492033032031)
 (l 0))))
 (n (n (n (l 0xd9ad94d7c13e13b139)
 (l 0x33f33e33d3393383371a71a61a5))
 (n (l 0x4f54f44f347e47d47c)
 (l 0)))
 (n (n (l 0xa97a8f9b207c078051)
 (l 0x8838818804be4bc4bb219217216))
 (n (l 0x17517417315d15c15b)
 (l 0))))))
 (n (n (n (n (n (l 0xcf5ccecbc1ed1ec1e9)
 (l 0xb88b86b85a1da1ba1a))
 (n (l 0x9c69c39b8349346345)
 (l 0xa23a22a217dd7dc7db798797796)))
 (n (n (l 0x2cf2cc2b620d2011ff)
 (l 0xa20a009f05104f04e04e04c04b))
 (n (l 0xe4fe4de4ccc2cc0cbf)
 (l 0))))
 (n (n (n (l 0xdfede8de489188e88c)
 (l 0x8b88b68b5686684683))
 (n (l 0x77977677557557256c)
 (l 0)))
 (n (n (l 0xe88e82e78d3dd38d35)
 (l 0x1bf1be1bd16b16a169165164163))
 (n (l 0x86c86a869324322321)
 (l 0)))))
 (n (n (n (n (l 0xe32e31e13e04e01dfe)
 (l 0xc54c53c52457456455))
 (n (l 0xd84d81d7f82181e81b)
 (l 0x79e79d79c58e58d58c554553552)))
 (n (n (l 0xe94e88e753bc3ba3b8)
 (l 0xd61d5fd5e9ca9c89c78d68d48d3))
 (n (l 0x8eb8e98e88df8dd8dc)
 (l 0))))
 (n (n (n (l 0x8c28bb8ae006004001)
 (l 0x2cf2cd2cc2cc2ca2c92bc2ba2b9))
 (n (l 0xa81a80a7f48e48d48c)
 (l 0)))
 (n (n (l 0xbb2baeb51a63a569b2)
 (l 0xe8be8ae89e85e84e83e7be7ae79))
 (n (l 0xd91d90d8fd76d75d74)
 (l 0)))))))
 (n (n (n (n (n (n (l 0xc5fc3e27622c228001)
 (l 0xd6bd69d68d26d24d23))
 (n (l 0xb71b6db679e69e49e1)
 (l 0xd5dd5bd5a8d28d08cf49b499498)))
 (n (n (l 0x88887e87c19a196172)
 (l 0xad3ad1ad0acbac9ac81a41a21a1))
 (n (l 0xe9be99e98e97e95e94)
 (l 0))))
 (n (n (n (l 0x9f09e04e04904603a)
 (l 0x6db6d96d820b209208))
 (n (l 0x7e37dd7da5a95a65a3)
 (l 0)))
 (n (n (l 0x3692f52f22f02ed2eb)
 (l 0x8038028017fa7f97f8727726725))
 (n (l 0xbf8bf7bf639139038f)
 (l 0)))))
 (n (n (n (n (l 0x27326325421220f1ff)
 (l 0x8cf8ce8cd1b41b31b2))
 (n (l 0x83983682a62b62861c)
 (l 0x9fd9fa9f908e08b08a084081080)))
 (n (n (l 0xb51b4db482a029c296)
 (l 0xb0bb08b076ed6ea6e915214f14e))
 (n (l 0xb94b93b92a45a44a43)
 (l 0))))
 (n (n (n (l 0xca0c9dc9611310d10a)
 (l 0xde1de0ddfb58b57b56296295294))
 (n (l 0xc22c21c20914913912)
 (l 0)))
 (n (n (l 0xbd7bd3b51a81a799b2)
 (l 0x41f41741406405c05902e026023))
 (n (l 0xaeaae9ae8192191190)
 (l 0))))))
 (n (n (n (n (n (l 0xb10ae7ae41d91d61c0)
 (l 0x19a19719617216f16e))
 (n (l 0x86c86875432431b2f5)
 (l 0xcb5cb4cb3508507506502501500)))
 (n (n (l 0xc92c8cc8974572571f)
 (l 0xdbedbbdbadb6db3db2db0daddac))
 (n (l 0xe5de5ce5be55e54e53)
 (l 0))))
 (n (n (n (l 0x70e70b6fe4d64d34d2)
 (l 0x7b67b57b411b11a11910a109108))
 (n (l 0x756755754535534533)
 (l 0)))
 (n (n (l 0x6a0696693491489486)
 (l 0xd56d55d54d4bd4ad49d11d10d0f))
 (n (l 0x82a82982861c61b61a)
 (l 0)))))
 (n (n (n (n (l 0xd1bd14d0e0ca0c40bd)
 (l 0xb45b44b432bf2be2bd))
 (n (l 0x7e67da7545f05e454e)
 (l 0)))
 (n (n (l 0xc1ac17c120c40c30bd)
 (l 0x85c85a85955c55a55935034e34d))
 (n (l 0x6f66f56f44ae4ad4ac)
 (l 0))))
 (n (n (n (l 0xdcfdcbdc646f46c467)
 (l 0xbffbfdbfc64063e63d607605604))
 (n (l 0xce4ce3ce2384383382)
 (l 0)))
 (n (n (l 0xa42a3ca3694a93f93e)
 (l 0xc64c62c6126025e25d258256255))
 (n (l 0xb1bb19b18286284283)
 (l 0)))))))))
 (n (n (n (n (n (n (n (n (l 0xd6bd68d59d26d23d22)
 (l 0xbe1be0bdf443442441))
 (n (l 0xb80b7cb51a19a0c9b2)
 (l 0x82181f81e81a81881761060e60d)))
 (n (n (l 0x29028e2861bc16b165)
 (l 0x7cf7ce7cd09008f08e00b00a009))
 (n (l 0xd6dd6cd6bbaebadbac)
 (l 0))))
 (n (n (n (l 0x11b10a1080a204901e)
 (l 0x6ab6a96a83e93e73e6))
 (n (l 0x7c97c77c45cf5cd5c0)
 (l 0)))
 (n (n (l 0xc05bfcb5139e39a2e9)
 (l 0xb9bb99b9874173f73e2da2d82d7))
 (n (l 0xbe8be7be609a099098)
 (l 0)))))
 (n (n (n (n (l 0x99298427614612d001)
 (l 0xa8da8ca8b1c81c71c6))
 (n (l 0x86085f859306305302)
 (l 0x63162f62e38c38a38937237036f)))
 (n (n (l 0xcc5cc2cbf74573a739)
 (l 0xb51b50b4fb4db4cb4baf0aefaee))
 (n (l 0xbb2bb0bafa63a61a60)
 (l 0))))
 (n (n (n (l 0x4b34b04ae14214112d)
 (l 0xb85b84b837d87d77d6017016015))
 (n (l 0x9a39a29a148047f47e)
 (l 0)))
 (n (n (l 0xab1aacaa949d49b498)
 (l 0x76f76d76c58558358232c32a329))
 (n (l 0xdc2dc1dc0a2da2ca2b)
 (l 0))))))
 (n (n (n (n (n (l 0xe94e70e6ec31b1eb18)
 (l 0x78c78a78959158f58e))
 (n (l 0x9d09c69b234d3492f5)
 (l 0xbe5be4be37ef7ee7ed5ed5ec5eb)))
 (n (n (l 0x4a34a047e2aa296293)
 (l 0xe58e56e55e1fe1de1ce0de0be0a))
 (n (l 0xd48d46d4552b529528)
 (l 0))))
 (n (n (n (l 0x95a95894d51d518516)
 (l 0xcd3cd1cd0676674673))
 (n (l 0xe6be6ae6958858057d)
 (l 0)))
 (n (n (l 0xda8da5da2be5be2bdd)
 (l 0xdd3dd2dd1b29b28b2765165064f))
 (n (l 0x88c88b88a50f50e50d)
 (l 0)))))
 (n (n (n (n (l 0x96095d68e0ea0e70e6)
 (l 0xd98d97d96413412411))
 (n (l 0x82181a8111c51c21c0)
 (l 0x7a97a87a773273173061a619618)))
 (n (n (l 0x68d68c6833cb3c33be)
 (l 0xae7ae6ae5ae3ae2ae1208207206))
 (n (l 0xaa0a9ea9d08007e07d)
 (l 0))))
 (n (n (n (l 0x8e28c48ae6ae6ab693)
 (l 0x91a91991829028f28e28b28a289))
 (n (l 0x25d25c25b23f23e23d)
 (l 0)))
 (n (n (l 0xbbfbb2b51a67a639b2)
 (l 0x97a978977628626625116114113))
 (n (l 0xd9dd9bd9a023021020)
 (l 0)))))))
 (n (n (n (n (n (n (l 0xe94e69e66d03cfbc85)
 (l 0xa6da6ba6a8cd8cb8ca))
 (n (l 0x9ec9e69e118618317e)
 (l 0x4a84a44a32b22ae2ad18317f17e)))
 (n (n (l 0x42d4244223d23ce2e9)
 (l 0x8428418403b23b13b01d41d31d2))
 (n (l 0x96095e95d0ea0e80e7)
 (l 0))))
 (n (n (n (l 0x1cc1cb1c0017015012)
 (l 0x48c48a4890f40f20f1))
 (n (l 0x8067fe7fd7a97a47a1)
 (l 0)))
 (n (n (l 0xbf4bf1bf036f36c2eb)
 (l 0xb60b5fb5e093092091087086085))
 (n (l 0xba6ba5ba4a4da4ca4b)
 (l 0)))))
 (n (n (n (n (l 0xe35e10e0dab49ac9a1)
 (l 0xe35e33e32cc8cc6cc5))
 (n (l 0x83f83975463462b54e)
 (l 0x72572372266366166013012e12d)))
 (n (n (l 0xe26e1ce1903102e023)
 (l 0x8f88f78f68f58f48f38e88e78e6))
 (n (l 0x89889789652051f51e)
 (l 0))))
 (n (n (n (l 0x6c66c36c027026e26b)
 (l 0x2222212201ff1fe1fd1b91b81b7))
 (n (l 0x6f86f76f669e69d69c)
 (l 0)))
 (n (n (l 0x18c17e17a07206b068)
 (l 0xb5bb59b5894a94894761f61d61c))
 (n (l 0xe2be2ae291a91a81a7)
 (l 0))))))
 (n (n (n (n (n (l 0xad399f2761d9157001)
 (l 0x6fe6fc6fb4d24d04cf))
 (n (l 0x87086c7543323242f5)
 (l 0xce2ce0cdfcb2cb0caf9c39c19c0)))
 (n (n (l 0xc9dc9ac97669663660)
 (l 0xa5aa58a56a10a0ea0c404402400))
 (n (l 0xbc3bc2bc1a75a74a73)
 (l 0))))
 (n (n (n (l 0x74870e6914da4d6276)
 (l 0x7c97c87c75cf5ce5cd))
 (n (l 0x75c75875655054f54e)
 (l 0)))
 (n (n (l 0xc4ac47c3e09309008e)
 (l 0xe6ee6de6ce66e65e640c70c60c5))
 (n (l 0xbf4bf2bf136f36d36c)
 (l 0)))))
 (n (n (n (n (l 0xe55e4fe4c0d50d40d0)
 (l 0xe81e80e7faedaecaeb))
 (n (l 0x95595395044944343d)
 (l 0)))
 (n (n (l 0x8f58f28f109e05104e)
 (l 0x9bd9bb9ba4ff4fd4fc4fa4f84f7))
 (n (l 0x826825824612611610)
 (l 0))))
 (n (n (n (l 0x2d42832781c01bf165)
 (l 0x6b86b66b5475473472189187186))
 (n (l 0xcd5cd4cd33ba3b93b8)
 (l 0)))
 (n (n (l 0xb97b96b940a60a30a2)
 (l 0xc82c80c7f96396196025124f24e))
 (n (l 0x2d42d22cf28027e27b)
 (l 0))))))))
 (n (n (n (n (n (n (n (l 0xd0ed0a27627624e001)
 (l 0x8ad8ab8aa44043e43d))
 (n (l 0x9fd9f39e107206c06b)
 (l 0x84884684535e35c35b057055054)))
 (n (n (l 0x46746542d3d63d43d2)
 (l 0xe73e71e70ceace8ce7388386385))
 (n (l 0x3c03bf3be0fb0fa0f9)
 (l 0))))
 (n (n (n (l 0x93869168e04e04b049)
 (l 0x9689669650ee0ec0eb))
 (n (l 0x7bb7b47545ba5b654e)
 (l 0)))
 (n (n (l 0xcbccbbca338e37f36f)
 (l 0xab1aafaae72272071f13e13c13b))
 (n (l 0xb8cb8bb8aa26a25a24)
 (l 0)))))
 (n (n (n (n (l 0x98096c27611b0f9001)
 (l 0xe04e03e0295d95c95b))
 (n (l 0xa56a52a4f64664354e)
 (l 0xb2db2cb2baa9aa8aa799098f98e)))
 (n (n (l 0x88788087e28e28b286)
 (l 0xadaad9ad88178168156e36e26e1))
 (n (l 0xa03a02a01462461460)
 (l 0))))
 (n (n (n (l 0xc7dc7bc78c78c75c74)
 (l 0x2662642631000fe0fd0db0d90d8))
 (n (l 0x20d20c20b076075074)
 (l 0)))
 (n (n (l 0xa8fa8da85078076074)
 (l 0xd87d85d84a5da5ba5aa13a11a10))
 (n (l 0xd52d4fd4cd1bd18d15)
 (l 0))))))
 (n (n (n (n (n (l 0xcceccbcc5c5cc5bc4c)
 (l 0xb90b8eb8da36a34a33))
 (n (l 0x9b89b69b4345343336)
 (l 0x9cd9cc9cb5b35b25b1594593592)))
 (n (n (l 0xdcfdccdcb47e479476)
 (l 0xc17c14c1270b70870640c409407))
 (n (l 0x78378178058b589588)
 (l 0))))
 (n (n (n (l 0x8887486914f54da276)
 (l 0xc12c10c0f3ab3a93a8))
 (n (l 0x76775675456656254e)
 (l 0)))
 (n (n (l 0xb3fb36b3546c469467)
 (l 0xe52e50e4fe4ce4ae49e44e42e41))
 (n (l 0x3de3dc3db2df2dd2dc)
 (l 0)))))
 (n (n (n (n (l 0x67354d2760d80b2001)
 (l 0x45345245111010f10e))
 (n (l 0x8087f875460460054e)
 (l 0x89189088f7897887875a95a85a7)))
 (n (n (l 0xda2da1d9d1a91a719c)
 (l 0x47947747645044e44d2ad2ab2aa))
 (n (l 0x9dd9db9da358356355)
 (l 0))))
 (n (n (n (l 0x3fb3de2e92e32df276)
 (l 0xa9da9ba9a6a86a66a526e26c26b))
 (n (l 0x49d49c49b2e52e42e3)
 (l 0)))
 (n (n (l 0xbaebacba6a56a4fa4d)
 (l 0xb39b38b3756f56e56d315314313))
 (n (l 0xd7fd7ed7d407406405)
 (l 0)))))))
 (n (n (n (n (n (n (l 0xc3ec3bc3a2282251f9)
 (l 0x7b47b27b15b65b45b3))
 (n (l 0xb5bb58b51b3fb3eb3c)
 (l 0x7ec7e97e65ea5e75e4449446443)))
 (n (n (l 0xc66c61c5f5054ff4fa)
 (l 0xe01dffdfe93e93c93b93b939938))
 (n (l 0xd59d57d56d1ed1cd1b)
 (l 0))))
 (n (n (n (l 0xc7fc7dc6800e00b009)
 (l 0xdfddfbdfa24b249248))
 (n (l 0x79578c75459759154e)
 (l 0)))
 (n (n (l 0x918917914366363360)
 (l 0x8018007ff7a47a37a2615614613))
 (n (l 0xc05c04c0339e39d39c)
 (l 0)))))
 (n (n (n (n (l 0x2702662630f90f10ee)
 (l 0xc20c1dc1a7047016fe))
 (n (l 0x83383082d62261f61c)
 (l 0xb71b6fb6eb67b65b649f39f19f0)))
 (n (n (l 0xe23e1fe1cd35d34d31)
 (l 0x9d79d69d581e81d81c60d60c60b))
 (n (l 0x3da3d83d72d72d52d4)
 (l 0))))
 (n (n (n (l 0xdb6db1d9db0eb0bae7)
 (l 0xda0d9fd9ed7cd7bd7a622621620))
 (n (l 0xc24c23c22965964963)
 (l 0)))
 (n (n (l 0xbd3bd0bc3a79a76a75)
 (l 0x41a41841705f05d05c029027026))
 (n (l 0xe49e47e46e3ee3ce3b)
 (l 0))))))
 (n (n (n (n (n (l 0xc5bc4fc4c15515214a)
 (l 0xe29e28e27e16e15e14))
 (n (l 0x86886586431b318312)
 (l 0xc9ac99c9885185084f80e80d80c)))
 (n (n (l 0x65f65c6593ef3ec3e6)
 (l 0xa52a51a50958957956625624623))
 (n (l 0xc3ec3cc3b228226225)
 (l 0))))
 (n (n (n (l 0x6fe6fb6fa4d24cf4c4)
 (l 0xd38d36d35d2bd29d2869168f68e))
 (n (l 0xe5ae59e58d00cffcfe)
 (l 0)))
 (n (n (l 0xdd9dd3dcfafaaf4af0)
 (l 0xb83b82b81533532531015014013))
 (n (l 0x859858857302301300)
 (l 0)))))
 (n (n (n (n (l 0x5395352760b20aa001)
 (l 0x7f57f47f3283282281))
 (n (l 0x7da7d87d65e45e25dc)
 (l 0)))
 (n (n (l 0xd2ed2bd286e66e36e0)
 (l 0x37f37d37c3773753740a60a40a3))
 (n (l 0xbddbdbbda8aa8a88a7)
 (l 0))))
 (n (n (n (l 0x8d98c78c404203d03c)
 (l 0xc0fc0dc0cc02c00bff3a43a23a1))
 (n (l 0x98a98998867a679678)
 (l 0)))
 (n (n (l 0xb90b8db8ca36a33a26)
 (l 0xdf4df2df1deedecdebd22d20d1f))
 (n (l 0x8f18ef8ee6c06be6bd)
 (l 0)))))))))))
 (n (n (n (n (n (n (n (n (n (n (l 0xe9be9be97e97e97d6fd26d26d1ed1ed1e276)
 (l 0x6d26d06cf237235234))
 (n (l 0xb8cb89b88a26a23a1d)
 (l 0xa7fa7ea7d6e06df6de155154153)))
 (n (n (l 0x8d98ca8c73f83f03e1)
 (l 0x76476376254a549548544543542))
 (n (l 0x862861860046045044)
 (l 0))))
 (n (n (n (l 0x53552d2760aa0a6001)
 (l 0x86886686531b319318))
 (n (l 0x7d67d37c95dc5d95cf)
 (l 0)))
 (n (n (l 0xc0fc0cc096e06d86cc)
 (l 0x62e62d62c38238138037a379378))
 (n (l 0xc2dc2cc2b3ce3cd3cc)
 (l 0)))))
 (n (n (n (n (l 0xde1dbed73d64d5dd5a)
 (l 0xe31e2fe2ecbfcbdcbc))
 (n (l 0x8648607543123062f5)
 (l 0xcf5cf4cf354154053f0d40d30d2)))
 (n (n (l 0x74572a7256b56b26ae)
 (l 0xa42a40a3fa39a37a36516514513))
 (n (l 0xda8da7da69af9ae9ad)
 (l 0))))
 (n (n (n (l 0x6fa6f86f64c44c24ae)
 (l 0xcfecfdcfc1ac1ab1aa16e16d16c))
 (n (l 0x2782772761c21c11c0)
 (l 0)))
 (n (n (l 0xb31b2db25ab4aa09b2)
 (l 0xa72a70a6f9249229213ae3ac3ab))
 (n (l 0xb9eb9cb9ba49a47a46)
 (l 0))))))
 (n (n (n (n (n (l 0xc3ac37c311f91f61f5)
 (l 0x79b79a7995a35a25a1))
 (n (l 0x9dd9da9d4358355354)
 (l 0x7ec7ea7e95ea5e85e7449447446)))
 (n (n (l 0xcf1ce2cd9046044042)
 (l 0xe07e06e058e28e18e0108107106))
 (n (l 0x5395385370b20b10b0)
 (l 0))))
 (n (n (n (l 0x93591090a8e289e898)
 (l 0x8dc8db8da6c96c86c7))
 (n (l 0x78c78375459158b54e)
 (l 0)))
 (n (n (l 0x35e35b35809e09b051)
 (l 0x71671471371170f70e2fa2f82f7))
 (n (l 0x854852851643641640)
 (l 0)))))
 (n (n (n (n (l 0xddedcfdc696c96a968)
 (l 0xc20c1ec1d704702701))
 (n (l 0x98a98898561a615612)
 (l 0xa56a54a537cd7cb7ca5d35d15d0)))
 (n (n (l 0x72572271f669666663)
 (l 0xdf1defdeedebde9de8248246245))
 (n (l 0x3f33f23f1263262261)
 (l 0))))
 (n (n (n (l 0xcbcca3ca04a84a3472)
 (l 0xa92a91a90a3fa3ea3d10d10c10b))
 (n (l 0xc40c3fc3e9ac9ab9aa)
 (l 0)))
 (n (n (l 0xbc9bc6bc392492191d)
 (l 0x41d41b41a06206005f02c02a029))
 (n (l 0x52852752609e09d09c)
 (l 0)))))))
 (n (n (n (n (n (n (l 0xd0ad0627624e234001)
 (l 0xa20a1fa1e124123122))
 (n (l 0xc58c55c5018918617e)
 (l 0x5f35f25f15a059f59e127126125)))
 (n (n (l 0x4f34f14ee1a919c172)
 (l 0xe2ee2de2c90d90c90b4003ff3fe))
 (n (l 0xd41d40d3f96e96d96c)
 (l 0))))
 (n (n (n (l 0x93590890611b119118)
 (l 0xd0ed0dd0c276275274))
 (n (l 0x7b47ab7545b65b054e)
 (l 0)))
 (n (n (l 0x68067d67a38938237f)
 (l 0xb69b68b679f59f49f39e89e79e6))
 (n (l 0xca6ca4ca3c9dc9bc9a)
 (l 0)))))
 (n (n (n (n (l 0xe38e35e0dac2ab49a1)
 (l 0x19519419317a179178))
 (n (l 0x85184e84b6a069e69c)
 (l 0x7357337325d95d75d608a088087)))
 (n (n (l 0x2c52c12b620b203201)
 (l 0xbb9bb7bb6afdafbafa637635634))
 (n (l 0xc47c45c44a06a04a03)
 (l 0))))
 (n (n (n (l 0x6f66f36ba4ae4ab4aa)
 (l 0xe19e17e16e10e0ee0d95094e94d))
 (n (l 0x4f34f24f1074073072)
 (l 0)))
 (n (n (l 0x4ca4c74c417a177172)
 (l 0xd8ad89d88a60a5fa5ea16a15a14))
 (n (l 0xd52d50d4fd1bd19d18)
 (l 0))))))
 (n (n (n (n (n (l 0xae0addad71e51e21e1)
 (l 0xa88a87a86293292291))
 (n (l 0xad3acdacb33f33c339)
 (l 0xc0cc0ac0955f55d55c3a139f39e)))
 (n (n (l 0x49849547e12111e11b)
 (l 0xc17c16c1570b70a70940c40b40a))
 (n (l 0xb31b30b2fab4ab3ab2)
 (l 0))))
 (n (n (n (l 0x4f34ee4ed0e40e00d8)
 (l 0x54d54c54b0d80d70d6))
 (n (l 0x76776476156255f559)
 (l 0)))
 (n (n (l 0xb35b32b31096093080)
 (l 0xe0ae09e08a33a32a31a29a28a27))
 (n (l 0xb35b34b33096095094)
 (l 0)))))
 (n (n (n (n (l 0xe41e3ee3965764d54d)
 (l 0xc5fc5dc5c22c22a229))
 (n (l 0x7f87f27546005f654e)
 (l 0)))
 (n (n (l 0x25d25b2581a71a419c)
 (l 0xcdccdbcdacaccabcaabc6bc5bc4))
 (n (l 0x902901900012011010)
 (l 0))))
 (n (n (n (l 0x3de3da2e92df2d7276)
 (l 0x8fe8fd8fc6c66c56c4472471470))
 (n (l 0xddedddddc99d99c99b)
 (l 0)))
 (n (n (l 0xba6ba3b9ea4da4aa49)
 (l 0x5fa5f95f82c92c82c72c52c42c3))
 (n (l 0xc4cc4bc4a4e54e44e3)
 (l 0))))))))
 (n (n (n (n (n (n (n (l 0xd59d48d26d1ed0e276)
 (l 0x89e89b898437434431))
 (n (l 0xb7cb78b51a0ca009b2)
 (l 0xb00affafeaf7af6af56f36f26f1)))
 (n (n (l 0xe66e63e6241440f404)
 (l 0x5cd5cb5ca5c75c55c4138136135))
 (n (l 0x4b04a04903c03b03a)
 (l 0))))
 (n (n (n (l 0xc2eb25b2011b11810a)
 (l 0x3f63f53f43ef3ee3ed))
 (n (l 0x5cd5ca5c75c45c15c0)
 (l 0)))
 (n (n (l 0xbfcbf8b5139a3912e9)
 (l 0xddcddbddaba9ba8ba7673672671))
 (n (l 0x98498298112d12b12a)
 (l 0)))))
 (n (n (n (n (l 0x98498027612d11b001)
 (l 0xabaab8ab74e24e04df))
 (n (l 0x8598568543022ff2f7)
 (l 0xbacbabbaa36c36b36a04003f03e)))
 (n (n (l 0xd00cfecfb74273d73a)
 (l 0x2692672662542522510f10ef0ee))
 (n (l 0x46f46e46d3b83b73b6)
 (l 0))))
 (n (n (n (l 0xdbed9ad7c13e139130)
 (l 0x33f33d33c3393373361a71a51a4))
 (n (l 0x4ed4ec4eb345344343)
 (l 0)))
 (n (n (l 0xa9da9aa972aa2a62a3)
 (l 0x77277177058858758632f32e32d))
 (n (l 0x17517317215d15b15a)
 (l 0))))))
 (n (n (n (n (n (l 0xcf5cbcc85b18b16b14)
 (l 0x7a17a079f5ac5ab5aa))
 (n (l 0x9c69b89b23493452f5)
 (l 0xa23a21a207dd7db7da798796795)))
 (n (n (l 0xe26e19e132cf2b62b5)
 (l 0x87687587476a76976858057f57e))
 (n (l 0xd14d13d1297197096f)
 (l 0))))
 (n (n (n (l 0x89489188c51351050f)
 (l 0xcd9cd8cd7c8fc8ec8d))
 (n (l 0x77977575457556c54e)
 (l 0)))
 (n (n (l 0xe88e78e753cb3c83c5)
 (l 0x1bf1bd1bc16b169168165163162))
 (n (l 0x2f22f12f0044043042)
 (l 0)))))
 (n (n (n (n (l 0xc31c2eb2094a93b68e)
 (l 0xc54c52c51457455454))
 (n (l 0x94a94794482181b81a)
 (l 0x79e79c79b58e58c58b554552551)))
 (n (n (l 0xc29c27c253be3bc3b8)
 (l 0xd61d5ed5d9ca9c79c68d68d38d2))
 (n (l 0x3fb3fa3f92e32e22e1)
 (l 0))))
 (n (n (n (l 0x47246f3fb1c016515a)
 (l 0xe75e74e739129119102c12c02bf))
 (n (l 0x27026f26e1e71e61e5)
 (l 0)))
 (n (n (l 0xbbcbb6bb5b45b42b40)
 (l 0xe8be89e88e85e83e82e7be79e78))
 (n (l 0xd91d8fd8ed76d74d73)
 (l 0)))))))
 (n (n (n (n (n (n (l 0xe94e6ee69c82c7fc5f)
 (l 0x2f02ef2ee18c18b18a))
 (n (l 0xb71b67b5d476475472)
 (l 0x4a84a74a62b22b12b0183182181)))
 (n (n (l 0x88887c74a46545c45b)
 (l 0xad0acfaceac8ac7ac61a11a019f))
 (n (l 0x93893793601e01d01c)
 (l 0))))
 (n (n (n (l 0x8ff8ee8e504903a01e)
 (l 0xaddadcadb23d23c23b))
 (n (l 0x7a179e79b5ac5a95a3)
 (l 0)))
 (n (n (l 0x64d64b6482f22f02eb)
 (l 0x8068038017fd7fa7f872a727725))
 (n (l 0xbf8bf6bf539138f38e)
 (l 0)))))
 (n (n (n (n (l 0x273254251103101100)
 (l 0x4c24c14c04b64b54b4))
 (n (l 0x83982a75462b61c54e)
 (l 0x7be7bd7bc66966866731030f30e)))
 (n (n (l 0xc2db51b4892491d91a)
 (l 0xb07b06b0514e14d14c0b60b50b4))
 (n (l 0xb94b92b91a45a43a42)
 (l 0))))
 (n (n (n (l 0xca0c96c9311611310a)
 (l 0xde1ddfddeb58b56b55296294293))
 (n (l 0xde8de7de66fa6f96f8)
 (l 0)))
 (n (n (l 0x1cb1c81c5057054051)
 (l 0x7207107006b06a06903a039038))
 (n (l 0xaeaae8ae719219018f)
 (l 0))))))
 (n (n (n (n (n (l 0xe62e60e3821f21e215)
 (l 0x53d53c53b0d00cf0ce))
 (n (l 0xe19e16e1393192e92b)
 (l 0xcb5cb3cb25085065055025004ff)))
 (n (n (l 0xc92c89c8674571f71c)
 (l 0xdbedbadb9db6db2db1db0dacdab))
 (n (l 0xe5de5be5ae55e53e52)
 (l 0))))
 (n (n (n (l 0x70e6fe6914d64d2276)
 (l 0x76176075f559558557))
 (n (l 0x75c75b75a0fd0fb0f9)
 (l 0)))
 (n (n (l 0xc44c41c404bf4bb4b9)
 (l 0xd56d54d53d4bd49d48d11d0fd0e))
 (n (l 0x808807806604603602)
 (l 0)))))
 (n (n (n (n (l 0xe3ee3ae390cd0ca0bd)
 (l 0xb45b43b422bf2bd2bc))
 (n (l 0x7ef7ec7e644344043d)
 (l 0)))
 (n (n (l 0xd34d32d31c20c1ac12)
 (l 0xca9ca8ca784e84d84c80b80a809))
 (n (l 0x6f66f46f34ae4ac4ab)
 (l 0))))
 (n (n (n (l 0x46f4674002cf286283)
 (l 0xa6aa69a688c28c18c03c83c73c6))
 (n (l 0x8b28b18b037c37b37a)
 (l 0)))
 (n (n (l 0xb94b91b90a45a42a36)
 (l 0xc6ec6dc6cc6bc6ac691df1de1dd))
 (n (l 0x2d42d32d228027f27e)
 (l 0)))))))))
 (n (n (n (n (n (n (n (n (l 0xd6bd59d26d26d22d1e)
 (l 0xbe1bdfbde443441440))
 (n (l 0xb85b83b804e34e24df)
 (l 0x6d86d76d6245244243242241240)))
 (n (n (l 0x42241f4141bf1bc165)
 (l 0xba1ba0b9f83c83b83a689688687))
 (n (l 0x6486476460dd0dc0db)
 (l 0))))
 (n (n (n (l 0x52d52b5240a60a201e)
 (l 0xc74c73c7225b25a259))
 (n (l 0x7c97c47545cf5c054e)
 (l 0)))
 (n (n (l 0x6d56cf6cc3a43a139e)
 (l 0x66666566439439339231e31d31c))
 (n (l 0xbe8be6be509a098097)
 (l 0)))))
 (n (n (n (n (l 0xac4ac29a1998995992)
 (l 0xa8da8ba8a1c81c61c5))
 (n (l 0x8608597543063022f5)
 (l 0x68c68b68a68368268168067f67e)))
 (n (n (l 0x74573973623f23d23a)
 (l 0xb51b4fb4eb4db4bb4aaf0aeeaed))
 (n (l 0xb80b7fb7ea19a18a17)
 (l 0))))
 (n (n (n (l 0xdfddf7dee4bf4b94b3)
 (l 0xcd0cc0cb0ca0c90c80c20c10c0))
 (n (l 0x8878868850a80a70a6)
 (l 0)))
 (n (n (l 0xab1aa9aa56e06dd6d8)
 (l 0x77276f76c58858558232f32c329))
 (n (l 0xdc2dc0dbfa2da2ba2a)
 (l 0))))))
 (n (n (n (n (n (l 0x22522221f1f51f31ed)
 (l 0x7c47c37c25c05bf5be))
 (n (l 0xa6fa6da6735335034d)
 (l 0xbe5be3be27ef7ed7ec5ed5eb5ea)))
 (n (n (l 0x50c50b50547e476472)
 (l 0xd03d02d014eb4ea4e915a159158))
 (n (l 0x87086f86e332331330)
 (l 0))))
 (n (n (n (l 0x95a94d94a51d516513)
 (l 0x8bf8be8bd3c33c23c1))
 (n (l 0x78378077d58b58857d)
 (l 0)))
 (n (n (l 0xbe5bddbd797a974971)
 (l 0xdd1dd0dcfb27b26b2564f64e64d))
 (n (l 0x88c88a88950f50d50c)
 (l 0)))))
 (n (n (n (n (l 0x96068e2760ea0e6001)
 (l 0xd98d96d95413411410))
 (n (l 0x82482181146546245f)
 (l 0x7a77a67a573072f72e618617616)))
 (n (n (l 0xc2dc2ac293ce3cb3be)
 (l 0xae7ae5ae4ae3ae1ae0208206205))
 (n (l 0xc85c84c8323022f22e)
 (l 0))))
 (n (n (n (l 0xb0bb07b036f06e96c9)
 (l 0xc5bc5ac59c58c57c56113112111))
 (n (l 0xad5ad4ad3a6fa6ea6d)
 (l 0)))
 (n (n (l 0xa72a6fa670c30c20bf)
 (l 0x42242142003603503403103002f))
 (n (l 0xd73d72d71212211210)
 (l 0)))))))
 (n (n (n (n (n (n (l 0xd06d03c85234231230)
 (l 0x7f27f17f05f65f55f4))
 (n (l 0xb03b00afd75475174d)
 (l 0xd64d63d628d98d88d74a049f49e)))
 (n (n (l 0x68d68368046545b450)
 (l 0x84284083f3b23b03af1d41d21d1))
 (n (l 0x7bb7ba7b95ba5b95b8)
 (l 0))))
 (n (n (n (l 0x90690390201a017012)
 (l 0xc3ac39c381f91f81f7))
 (n (l 0x7ab7a97a15b05ae5ac)
 (l 0)))
 (n (n (l 0xbf4bf0b5136f2eb2e9)
 (l 0xb60b5eb5d093091090087085084))
 (n (l 0xba6ba4ba3a4da4ba4a)
 (l 0)))))
 (n (n (n (n (l 0xac0abdab497b97a96c)
 (l 0xd31d30d2f0af0ae0ad))
 (n (l 0x84884283f30a307306)
 (l 0x65f65e65d5bd5bc5bb14114013f)))
 (n (n (l 0x88588388003a033031)
 (l 0x8f88f68f58f58f38f28e88e68e5))
 (n (l 0x89889689552051e51d)
 (l 0))))
 (n (n (n (l 0xd94d8dd7c6c66c06ba)
 (l 0x22222021f1ff1fd1fc1b91b71b6))
 (n (l 0xe62e61e6051d51c51b)
 (l 0)))
 (n (n (l 0x1b91b61b4072068066)
 (l 0xda5da4da34864854843b53b43b3))
 (n (l 0xb42b41b406a069f69e)
 (l 0))))))
 (n (n (n (n (n (l 0x21f2121ff1df1dc1d9)
 (l 0x9749739720f70f60f5))
 (n (l 0xa09a06a03876873870)
 (l 0xcdfcdecddcafcaecad9c09bf9be)))
 (n (n (l 0xd8dd8ad7f669660659)
 (l 0x2a62a52a42a029f29e29c29b29a))
 (n (l 0xbc3bc1bc0a75a73a72)
 (l 0))))
 (n (n (n (l 0xdbed7cd7967066c657)
 (l 0x7d67d57d45dc5db5da))
 (n (l 0x75d75c75655155054e)
 (l 0)))
 (n (n (l 0x1bc1b91af09308e08a)
 (l 0xe6ee6ce6be66e64e630c70c50c4))
 (n (l 0xb78b77b76a009ff9fe)
 (l 0)))))
 (n (n (n (n (l 0xe55e4ce4954a54453d)
 (l 0xe81e7fe7eaedaebaea))
 (n (l 0x8ad8aa8a444943d43a)
 (l 0)))
 (n (n (l 0x8f58f18ee657655652)
 (l 0x9ba9b99b84fc4fb4fa4f74f64f5))
 (n (l 0xbbfbbebbda67a66a65)
 (l 0))))
 (n (n (n (l 0x3da3d73d62d72d4278)
 (l 0x8248238228148138126cf6ce6cd))
 (n (l 0xc27c26c2599f99e99d)
 (l 0)))
 (n (n (l 0xb9bb97b94389388384)
 (l 0xc31c30c2fb48b47b46b23b22b21))
 (n (l 0xb3cb3bb3a91d91c91b)
 (l 0))))))))
 (n (n (n (n (n (n (n (l 0xd53d52d48d2ed28d26)
 (l 0x89e89d89c437436435))
 (n (l 0xb78b75b74a009fd9e1)
 (l 0xb0eb0db0c8458448430bd0bc0bb)))
 (n (n (l 0x46742d4223d63d22e9)
 (l 0x55755655530d30c30b2fd2fc2fb))
 (n (l 0x92192091f0fd0fc0fb)
 (l 0))))
 (n (n (n (l 0x97196e96c0a209f04e)
 (l 0x6a56a46a33e63e53e4))
 (n (l 0x7c17be7bb40f407404)
 (l 0)))
 (n (n (l 0xbf8bf5bf439138e36f)
 (l 0xaacaabaaa67066f66e65c65b65a))
 (n (l 0xb8cb8ab89a26a24a23)
 (l 0)))))
 (n (n (n (n (l 0xddedc6dc5d52d4bd48)
 (l 0xe04e02e0195d95b95a))
 (n (l 0xcb2cacca93af3ae3ab)
 (l 0xb2db2bb2aaa9aa7aa699098e98d)))
 (n (n (l 0xe94e75e738b88b58b2)
 (l 0xadaad8ad78178158146e36e16e0))
 (n (l 0xa03a01a0046246045f)
 (l 0))))
 (n (n (n (l 0xcbcc93c85c74c6bc68)
 (l 0xe69e68e67cceccdcccab7ab6ab5))
 (n (l 0x1f51f41f31d61d51d4)
 (l 0)))
 (n (n (l 0xa8fa859b2078074051)
 (l 0xd8ad87d84a60a5da5aa16a13a10))
 (n (l 0x92a9299284cd4cc4cb)
 (l 0))))))
 (n (n (n (n (n (l 0xccecc5cbcb12b10ae0)
 (l 0x90690590401a019018))
 (n (l 0x9b89b49b23453362f5)
 (l 0x9cd9cb9ca5b35b15b0594592591)))
 (n (n (l 0x3f83f63f324b248245)
 (l 0xc1ac19c1848348248140f40e40d))
 (n (l 0x77577477356c56b56a)
 (l 0))))
 (n (n (n (l 0xcd5cd3cd050c4fa4f5)
 (l 0xc09c08c073a73a63a5))
 (n (l 0x77577276756c569566)
 (l 0)))
 (n (n (l 0xd3dd3ad38b40b3fb35)
 (l 0xcf9cf8cf775175074f343342341))
 (n (l 0xbfcbfbbfa39a399398)
 (l 0)))))
 (n (n (n (n (l 0xddeddcdcf68e678673)
 (l 0x45345145011010e10d))
 (n (l 0x8ad8a189e80e80b808)
 (l 0x89188f88e7897877865a95a75a6)))
 (n (n (l 0xdabda2d9d458453450)
 (l 0xd68d67d6644d44c44b3cb3ca3c9))
 (n (l 0xae0adfade1e51e41e3)
 (l 0))))
 (n (n (n (l 0xc93c92c866a86a56a0)
 (l 0xc71c70c6fa9aa99a98489488487))
 (n (l 0xbecbebbeab12b11b10)
 (l 0)))
 (n (n (l 0xbaeba6b51a56a4d9b2)
 (l 0xb39b37b3656f56d56c315313312))
 (n (l 0xd7fd7dd7c407405404)
 (l 0)))))))
 (n (n (n (n (n (n (l 0xc3ec3a2762281f9001)
 (l 0x795794793597596595))
 (n (l 0xc24c22c20b5db5bb51)
 (l 0x6b56b46b32b52b42b3186185184)))
 (n (n (l 0x50c5054fa26025d258)
 (l 0xe26e25e24873872871327326325))
 (n (l 0xbf0befbee369368367)
 (l 0))))
 (n (n (n (l 0xf90f70f400e009006)
 (l 0x6cc6cb6ca0b90b80b7))
 (n (l 0x7e37e07dd5a059a597)
 (l 0)))
 (n (n (l 0xbf0bedbec369366360)
 (l 0x8017ff7fe7a47a27a1615613612))
 (n (l 0xc05c03c0239e39c39b)
 (l 0)))))
 (n (n (n (n (l 0x96c9682760f90ee001)
 (l 0xdabdaada9953952951))
 (n (l 0x83683382d62562261c)
 (l 0xb71b6eb6db67b64b639f39f09ef)))
 (n (n (l 0xb48b45b2574173e73d)
 (l 0x9d79d59d481e81c81b60d60b60a))
 (n (l 0xb4ab49b48b3eb3db3c)
 (l 0))))
 (n (n (n (l 0xdb9db6d9db10b0eae7)
 (l 0xda0d9ed9dd7cd7ad7962262061f))
 (n (l 0xc68c67c66955954953)
 (l 0)))
 (n (n (l 0xbd3bc3b51a79a759b2)
 (l 0x41f41a41706405f05c02e029026))
 (n (l 0xe49e46e45e3ee3be3a)
 (l 0))))))
 (n (n (n (n (n (l 0x99f99d99b15715514a)
 (l 0xe29e27e26e16e14e13))
 (n (l 0x86886475431b3122f5)
 (l 0xc9ac98c9785184f84e80e80c80b)))
 (n (n (l 0x66065f6593f03ef3e6)
 (l 0xa52a50a4f958956955625623622))
 (n (l 0xd3dd3cd3b4b94b84b7)
 (l 0))))
 (n (n (n (l 0x6fe6fa6914d24c4276)
 (l 0x93493393293193092f927926925))
 (n (l 0x95a9599582eb2ea2e9)
 (l 0)))
 (n (n (l 0xb4db4ab4869c699696)
 (l 0xb83b81b80533531530015013012))
 (n (l 0x8598578563023002ff)
 (l 0)))))
 (n (n (n (n (l 0xdfede4de10bd0ba0b2)
 (l 0x7f57f37f2283281280))
 (n (l 0x7da7d67545e45dc54e)
 (l 0)))
 (n (n (l 0x7057046fe6e96e66e0)
 (l 0xce7ce6ce58b58b48b367d67c67b))
 (n (l 0xbdabd9bd88a78a68a5)
 (l 0))))
 (n (n (n (l 0xdcadc7dc68e28dc8d9)
 (l 0x9d39d29d13053043031ec1eb1ea))
 (n (l 0x38e38d38c132131130)
 (l 0)))
 (n (n (l 0xb90b8cb51a36a269b2)
 (l 0x6ae6ad6ac69669569449149048f))
 (n (l 0x7f87f77f66005ff5fe)
 (l 0))))))))))
 (n (n (n (n (n (n (n (n (n (l 0xe9be98e97e97e94d6f)
 (l 0x6d56d36d223a238237))
 (n (l 0xb88b80b51a1da199b2)
 (l 0x9da9d99d86e66e56e463a639638)))
 (n (n (l 0x8d98cf8ca467414404)
 (l 0xdcfdcedcdcedceccebc89c88c87))
 (n (l 0xaa5aa4aa3657656655)
 (l 0))))
 (n (n (n (l 0xd52d4cd4b53353052d)
 (l 0x26b26a2690f90f80f7))
 (n (l 0x9b29af9ac5d95d65d3)
 (l 0)))
 (n (n (l 0xc09c05b513a739e2e9)
 (l 0x73d73c73b72d72c72b719718717))
 (n (l 0x8e58e38e2524522521)
 (l 0)))))
 (n (n (n (n (l 0x99b99227614a146001)
 (l 0x879877876336334333))
 (n (l 0x8cf8cd8ca31030d306)
 (l 0x85f85e85d547546545353352351)))
 (n (n (l 0x87c74d74a745736732)
 (l 0xa3ca3aa3982d82b82a69c69a699))
 (n (l 0x70e70d70c4d64d54d4)
 (l 0))))
 (n (n (n (l 0xdfddeede84bf4b34ae)
 (l 0x1d91d81d71cf1ce1cd1cb1ca1c9))
 (n (l 0xa8aa89a880aa0a90a8)
 (l 0)))
 (n (n (l 0xdd9dd4dd3ab1aa3aa0)
 (l 0x77276c76a58858258032f329327))
 (n (l 0x9089079060e20e10e0)
 (l 0))))))
 (n (n (n (n (n (l 0xc5cc4cc4a21f1ff1fc)
 (l 0xcf1cf0cefc8cc8bc8a))
 (n (l 0x9d49d09b235434d2f5)
 (l 0x8a48a28a143d43b43a42a428427)))
 (n (n (l 0xcf1ceeced2cf2b5293)
 (l 0xaa3aa2aa143042f42e363362361))
 (n (l 0x94d94c94b1c51c41c3)
 (l 0))))
 (n (n (n (l 0x898894691520513276)
 (l 0x6b16b06af4a34a24a1))
 (n (l 0xbbcbb9bb6789786783)
 (l 0)))
 (n (n (l 0xbe8bd7b5109a096051)
 (l 0x88e88d88c75f75e75d2ff2fe2fd))
 (n (l 0x9c69c49c3349347346)
 (l 0)))))
 (n (n (n (n (l 0x9689659600ee0eb0ea)
 (l 0xd99d95d9441441040f))
 (n (l 0x82682481161261060a)
 (l 0x7a97a77a473273072d61a618615)))
 (n (n (l 0x9189149128ee8eb8e8)
 (l 0x35b3593582e82e62e5054052051))
 (n (l 0x3ec3eb3ea3e13e03df)
 (l 0))))
 (n (n (n (l 0xb0baf0ae74722e52e3)
 (l 0xc4fc4ec4da95a94a93699698697))
 (n (l 0xa97a96a9536035f35e)
 (l 0)))
 (n (n (l 0xbc3bbfb51a75a679b2)
 (l 0x41f41e41d06406306202e02d02c))
 (n (l 0x21e21d21c1b21b11b0)
 (l 0)))))))
 (n (n (n (n (n (n (l 0xe62e38e0a24b23a234)
 (l 0x7e67e57e45f05ef5ee))
 (n (l 0x9ef9ec9e13b23af3ab)
 (l 0x7ae7ad7ac78f78e78d498497496)))
 (n (n (l 0x93592a924263258255)
 (l 0x5df5dd5dc53052e52d0e00de0dd))
 (n (l 0xd45d44d43d2dd2cd2b)
 (l 0))))
 (n (n (n (l 0xc68c66c5f1d61cc1c0)
 (l 0x99b99a99914a149148))
 (n (l 0xde8de6de47b17ae7ab)
 (l 0)))
 (n (n (l 0x44d43143021e21b216)
 (l 0xb6cb6ab699f89f69f59eb9e99e8))
 (n (l 0xca3ca1ca0ca0c9ec9d)
 (l 0)))))
 (n (n (n (n (l 0xe44e41e39108105103)
 (l 0xc7bc7ac794f14f04ef))
 (n (l 0x84b84883f63d63a634)
 (l 0xb96b95b946596586572dc2db2da)))
 (n (n (l 0x20b20520303a031023)
 (l 0xde4de2de16f06ee6ed6e96e76e6))
 (n (l 0xc4ac48c47a09a07a06)
 (l 0))))
 (n (n (n (l 0x6c96c66ba138132130)
 (l 0xe22e20e1f78077e77d569567566))
 (n (l 0x57d57c57b078077076)
 (l 0)))
 (n (n (l 0xa85a83a81074072059)
 (l 0xdb9db8db794794694557b57a579))
 (n (l 0x74d74b74a1af1ad1ac)
 (l 0))))))
 (n (n (n (n (n (l 0xad7ad32761e11d9001)
 (l 0x8c78c68c54ca4c94c8))
 (n (l 0x8798707543363322f5)
 (l 0xce2cdfcdccb2cafcac9c39c09bd)))
 (n (n (l 0xceace4ce266c669657)
 (l 0xb55b54b535785775762aa2a92a8))
 (n (l 0xd06d05d04234233232)
 (l 0))))
 (n (n (n (l 0xe00dd0db0ba0b60b2)
 (l 0x98898798671c71b71a))
 (n (l 0x76175f75d559557551)
 (l 0)))
 (n (n (l 0x49449248608a084080)
 (l 0xac0abeabd5e25e05df049047046))
 (n (l 0xb74b73b729e19e09df)
 (l 0)))))
 (n (n (n (n (l 0x54d53d2760d80d00b2)
 (l 0xe91e8fe8ee78e76e75))
 (n (l 0x5fd5fa5f6449437431)
 (l 0)))
 (n (n (l 0x98c98a98465765164d)
 (l 0xc96c95c94bcfbcebcdbc9bc8bc7))
 (n (l 0x84b84a84963d63c63b)
 (l 0))))
 (n (n (n (l 0xd94d8ed8d2dc2da2d7)
 (l 0x8fb8fa8f96c36c26c16bd6bc6bb))
 (n (l 0xbeabe9be8678677676)
 (l 0)))
 (n (n (l 0xb9eb94b51a49a459b2)
 (l 0xb1eb1db1c5fd5fc5fb27b27a279))
 (n (l 0xc44c43c42833832831)
 (l 0))))))))
 (n (n (n (n (n (n (n (l 0xe66e0ad70d56d53d48)
 (l 0x89b89a899434433432))
 (n (l 0xa09a03a0016516215f)
 (l 0xb03b02b01afaaf9af8af3af2af1)))
 (n (n (l 0xcf5cd6cd51bc1ac1a9)
 (l 0x856855854713712711042041040))
 (n (l 0x566565564312311310)
 (l 0))))
 (n (n (n (l 0xd48d3dd2e0a204e049)
 (l 0x6a26a16a03e33e23e1))
 (n (l 0x7c47bb7545c05ba54e)
 (l 0)))
 (n (n (l 0xd9ad99d94397394391)
 (l 0xb63b62b619ef9ee9ed30a309308))
 (n (l 0x9d09ce9cd34d34b34a)
 (l 0)))))
 (n (n (n (n (l 0xe5de39e3812a12711b)
 (l 0xe1ce1ae1991090e90d))
 (n (l 0xc92c8fc8c2ff2fd2fa)
 (l 0x7c17c07bf39739639532132031f)))
 (n (n (l 0x92491a91073272d72a)
 (l 0xc78c76c75c37c35c34998996995))
 (n (l 0x4e84e64e545b459458)
 (l 0))))
 (n (n (n (l 0xc7dc78c68139138130)
 (l 0xd3fd3ed3d4cf4ce4cd105104103))
 (n (l 0xac4ac3ac202001f01e)
 (l 0)))
 (n (n (l 0xa97a95a8f07c07a078)
 (l 0x8838828814be4bd4bc219218217))
 (n (l 0x17717617515f15e15d)
 (l 0))))))
 (n (n (n (n (n (l 0xb14ae02761e91e5001)
 (l 0xb88b87b86a1da1ca1b))
 (n (l 0xbd0bcfbca9c39bd9b8)
 (l 0x7e37e17e012a12812712111f11e)))
 (n (n (l 0xe31e29e262cc2c52b6)
 (l 0xa20a10a005105004f04e04d04c))
 (n (l 0xe4fe4ee4dcc2cc1cc0)
 (l 0))))
 (n (n (n (l 0x88c88869150f4f5276)
 (l 0x8b88b78b6686685684))
 (n (l 0x57b57857557256f56c)
 (l 0)))
 (n (n (l 0xe82e81e78df7df4dee)
 (l 0xcf9cf6cf575174e74d34334033f))
 (n (l 0x86c86b86a324323322)
 (l 0)))))
 (n (n (n (n (l 0x68e6732760e60d8001)
 (l 0x97797597451b519518))
 (n (l 0x81180875460a60454e)
 (l 0x78678478371f71d71c5a65a45a3)))
 (n (n (l 0xe94e91e88db1db0d9d)
 (l 0xd61d60d5f9ca9c99c88d68d58d4))
 (n (l 0x8eb8ea8e98df8de8dd)
 (l 0))))
 (n (n (n (l 0x8bb8b88ae46f4003fb)
 (l 0x2cf2ce2cd2cc2cb2ca2bc2bb2ba))
 (n (l 0xad7ad6ad5157156155)
 (l 0)))
 (n (n (l 0xbb2bafbaea63a60a56)
 (l 0xe8ee8ce8be88e86e85e7ee7ce7b))
 (n (l 0xd94d92d91d79d77d76)
 (l 0)))))))
 (n (n (n (n (n (n (l 0xc5fc5cc3e22c229228)
 (l 0xd6bd6ad69d26d25d24))
 (n (l 0xb67b63b5db3fb3cb39)
 (l 0xd5dd5cd5b8d28d18d049b49a499)))
 (n (n (l 0x8c28bc8bb196195172)
 (l 0xad3ad2ad1acbacaac91a41a31a2))
 (n (l 0xe9be9ae99e97e96e95)
 (l 0))))
 (n (n (n (l 0xd48d45d3f8ee8e88e5)
 (l 0x6db6da6d920b20a209))
 (n (l 0x79b7957545a359754e)
 (l 0)))
 (n (n (l 0x98097d97b486483480)
 (l 0x8068048037fd7fb7fa72a728727))
 (n (l 0xbd3bd1bd0a79a77a76)
 (l 0)))))
 (n (n (n (n (l 0xabdab7ab4263255254)
 (l 0x2052042031b61b51b4))
 (n (l 0x83682d82a4bf4be4bb)
 (l 0x9fd9fb9fa08e08c08b084082081)))
 (n (n (l 0xc5bc58c4f29c299296)
 (l 0xb0bb09b086ed6eb6ea15215014f))
 (n (l 0xb7cb7ab79a0ca0aa09)
 (l 0))))
 (n (n (n (l 0xc9dc97c9694a93e93b)
 (l 0xd8dd8bd8a2a32a12a0299297296))
 (n (l 0xb20b1fb1e77b77a779)
 (l 0)))
 (n (n (l 0xbd7bd5bd3a81a7fa79)
 (l 0x41741541405c05a059026024023))
 (n (l 0xe38e36e35e13e11e10)
 (l 0))))))
 (n (n (n (n (n (l 0xe04dfed70ad3ac49a1)
 (l 0x19a19819717217016f))
 (n (l 0x86c86986832432131b)
 (l 0xcb8cb6cb550b509508505503502)))
 (n (n (l 0x8ff8fe8ee716713711)
 (l 0xdbedbcdbbdb6db4db3db0daedad))
 (n (l 0x4bb4ba4b921b21a219)
 (l 0))))
 (n (n (n (l 0x70b7056fe4eb4dc4da)
 (l 0x91f91e91d7b87b77b6103102101))
 (n (l 0x9b69b59b42f72f62f5)
 (l 0)))
 (n (n (l 0x49148e4893ec3e93e6)
 (l 0x9a89a69a598097e97d366364363))
 (n (l 0x7487467454da4d84d7)
 (l 0)))))
 (n (n (n (n (l 0xcf5cd5cce0ca0c70c4)
 (l 0x91791591428e28c28b))
 (n (l 0x7e67e37da5f05ed5e4)
 (l 0)))
 (n (n (l 0x6e96cc6c93b53b23ab)
 (l 0x85c85b85a55c55b55a35034f34e))
 (n (l 0xbddbdabd78aa8a78a4)
 (l 0))))
 (n (n (n (l 0x4cd4ca4c42cf290286)
 (l 0xbffbfebfd64063f63e607606605))
 (n (l 0x9e69e59e496c96b96a)
 (l 0)))
 (n (n (l 0xe81e7ee78a3ca39a36)
 (l 0xc64c63c6226025f25e258257256))
 (n (l 0xb1bb1ab19286285284)
 (l 0)))))))))
 (n (n (n (n (n (n (n (n (l 0xe94e66d70d68d64d59)
 (l 0x8a189f89e427425424))
 (n (l 0xb80b7db7ca19a16a0c)
 (l 0x82182081f81a81981861060f60e)))
 (n (n (l 0xd03d00cfb1bc16e16b)
 (l 0xaaeaadaac66c66b66a13b13a139))
 (n (l 0x5645635622ed2ec2eb)
 (l 0))))
 (n (n (n (l 0xe55e52e4f52b528524)
 (l 0x6ab6aa6a93e93e83e7))
 (n (l 0x7d27cd7c95cd5c75c0)
 (l 0)))
 (n (n (l 0xc05c02bfc39e39b39a)
 (l 0xb9bb9ab9974174073f2da2d92d8))
 (n (l 0x42d42b42a3d23d03cf)
 (l 0)))))
 (n (n (n (n (l 0x99299098414614412d)
 (l 0x75475275133c33a339))
 (n (l 0x85f85c8593c33c03be)
 (l 0x63163062f38c38b38a372371370)))
 (n (n (l 0xcfbcf9cf587c75474d)
 (l 0xc34c32c319959939921dc1da1d9))
 (n (l 0xbb2bb1bb0a63a62a61)
 (l 0))))
 (n (n (n (l 0x24b24223a14113e12d)
 (l 0xabdabbaba87c87a8794df4dd4dc))
 (n (l 0x1f31f21f11ef1ee1ed)
 (l 0)))
 (n (n (l 0xaa0a979b208007c051)
 (l 0x76f76e76d58558458332c32b32a))
 (n (l 0x3d43d33d20bf0be0bd)
 (l 0))))))
 (n (n (n (n (n (l 0xc31b20b1e1f31f11ed)
 (l 0x78c78b78a59159058f))
 (n (l 0x9d09cd9c634d34a349)
 (l 0x7b17af7ae79279078f59a598597)))
 (n (n (l 0x8d98d68d24a049847e)
 (l 0xe58e57e56e1fe1ee1de0de0ce0b))
 (n (l 0xd48d47d4652b52a529)
 (l 0))))
 (n (n (n (l 0xe31e26e1351d51b518)
 (l 0xcd3cd2cd1676675674))
 (n (l 0x77d77975457d57554e)
 (l 0)))
 (n (n (l 0xbe2be1bdd44d449431)
 (l 0x1bc1ba1b916816616516216015f))
 (n (l 0x76776576456256055f)
 (l 0)))))
 (n (n (n (n (l 0x95d94a68e1000fd0f9)
 (l 0xc55c51c50458454453))
 (n (l 0x84884584281a814811)
 (l 0x5ca5c85c7135133132009007006)))
 (n (n (l 0xb45b40b2568c689683)
 (l 0x8ca8c88c78bb8b98b843a438437))
 (n (l 0xaa0a9fa9e08007f07e)
 (l 0))))
 (n (n (n (l 0xc74c71c6b6ab6a0693)
 (l 0xe94e92e9157257056f318316315))
 (n (l 0x3f83f73f61e91e81e7)
 (l 0)))
 (n (n (l 0xbbfbbcbb2a67a64a63)
 (l 0x97a979978628627626116115114))
 (n (l 0xd9dd9cd9b023022021)
 (l 0)))))))
 (n (n (n (n (n (n (l 0xc85c5f27623022c001)
 (l 0xa6da6ca6b8cd8cc8cb))
 (n (l 0xb74b5db519e19dd9b2)
 (l 0x4a84a54a42b22af2ae18318017f)))
 (n (n (l 0x42d42a4243d23cf3ce)
 (l 0xad3ad0acdacbac8ac51a41a119e))
 (n (l 0x96095f95e0ea0e90e8)
 (l 0))))
 (n (n (n (l 0x9028e569101200e001)
 (l 0x48c48b48a0f40f30f2))
 (n (l 0x8068017fe19218f18c)
 (l 0)))
 (n (n (l 0x49448648036c3692eb)
 (l 0x7d27d07cf6466446435d65d45d3))
 (n (l 0xdcadc8dc7c92c90c8f)
 (l 0)))))
 (n (n (n (n (l 0xe35e32e109ac9a89a1)
 (l 0xe35e34e33cc8cc7cc6))
 (n (l 0x83f83c83963463162b)
 (l 0x72572472366366266113012f12e)))
 (n (n (l 0xe26e23e1cc2ec2db25)
 (l 0xb07b04b0314e14b14a0b60b30b2))
 (n (l 0x83983783662b629628)
 (l 0))))
 (n (n (n (l 0x6f36f06c94eb4e54e3)
 (l 0x2252232222152132121fc1fa1f9))
 (n (l 0x20320220107c07b07a)
 (l 0)))
 (n (n (l 0x1b41b21af066064059)
 (l 0xb5bb5ab5994a94994861f61e61d))
 (n (l 0x4c74c54c418f18d18c)
 (l 0))))))
 (n (n (n (n (n (l 0xad39a199f1d91c0157)
 (l 0x6fe6fd6fc4d24d14d0))
 (n (l 0x87086d86c33232f324)
 (l 0xce2ce1ce0cb2cb1cb09c39c29c1)))
 (n (n (l 0xd8ad84d7f745716711)
 (l 0xa58a57a56a0ea0da0c402401400))
 (n (l 0xe41e3fe3ecc5cc3cc2)
 (l 0))))
 (n (n (n (l 0x74874570e4da4d74d6)
 (l 0x64b6496482f52f32f2))
 (n (l 0xd43d41d3f75c759758)
 (l 0)))
 (n (n (l 0xc47c40c3e492491486)
 (l 0xdc5dc3dc2a30a2ea2d92e92c92b))
 (n (l 0xbf4bf3bf236f36e36d)
 (l 0)))))
 (n (n (n (n (l 0x53d5392760d00bd0b2)
 (l 0x2b92b72b6289287286))
 (n (l 0x7f27e67545f65f054e)
 (l 0)))
 (n (n (l 0xc25c12b513b83ab2e9)
 (l 0x9bd9bc9bb4ff4fe4fd4fa4f94f8))
 (n (l 0xd0ad08d0724e24c24b)
 (l 0))))
 (n (n (n (l 0x28327b2781cb1c51c0)
 (l 0x6b86b76b6475474473189188187))
 (n (l 0xb16b15b143be3bd3bc)
 (l 0)))
 (n (n (l 0xb9bb98b97388385384)
 (l 0xc82c81c8096396296125125024f))
 (n (l 0x2d22d02cf27e27c27b)
 (l 0))))))))
 (n (n (n (n (n (n (n (l 0xd0ed0bd0a27627324e)
 (l 0x8ad8ac8ab44043f43e))
 (n (l 0x9fd9f99f337f37736f)
 (l 0x84884784635e35d35c057056055)))
 (n (n (l 0x46543042d1a917216e)
 (l 0xe73e72e71ceace9ce8388387386))
 (n (l 0x8b08af8ae3c53c43c3)
 (l 0))))
 (n (n (n (l 0x93890669101e01a001)
 (l 0x9689679660ee0ed0ec))
 (n (l 0x7bb7b87b45ba5b75b6)
 (l 0)))
 (n (n (l 0x38e38937f0e40e20e0)
 (l 0xab1ab0aaf72272172013e13d13c))
 (n (l 0x83f83d83c634632631)
 (l 0)))))
 (n (n (n (n (l 0xe5ae45e3911b1030f9)
 (l 0x4674664653d63d53d4))
 (n (l 0x85484b75464363d54e)
 (l 0x9e49e29e1745743742739737736)))
 (n (n (l 0x88788588028b289286)
 (l 0xbb5bb3bb2a7ca7aa798ee8ec8eb))
 (n (l 0x83082e82d465463462)
 (l 0))))
 (n (n (n (l 0xc93c86c8520f20d1ff)
 (l 0x2662652641000ff0fe0db0da0d9))
 (n (l 0x88087f87e20f20e20d)
 (l 0)))
 (n (n (l 0xa8da8aa8519517a172)
 (l 0xd87d86d85a5da5ca5ba13a12a11))
 (n (l 0xd4fd4dd4cd18d16d15)
 (l 0))))))
 (n (n (n (n (n (l 0xcc5cbfcbcb10ae3ae0)
 (l 0xb90b8fb8ea36a35a34))
 (n (l 0x87c879754343339336)
 (l 0x7e07de7dd59d59b59a11e11c11b)))
 (n (n (l 0xd45d43d3f2aa2a3296)
 (l 0xc14c13c12708707706409408407))
 (n (l 0x78378278158b58a589)
 (l 0))))
 (n (n (n (l 0x88874a7484f54f34da)
 (l 0xc12c11c103ab3aa3a9))
 (n (l 0x77276a767566564562)
 (l 0)))
 (n (n (l 0xd2ed2dd2bb3fb39b36)
 (l 0xe52e51e50e4ce4be4ae44e43e42))
 (n (l 0x3de3dd3dc2df2de2dd)
 (l 0)))))
 (n (n (n (n (l 0xddcdd9dcf67365754d)
 (l 0x83683483345f45d45c))
 (n (l 0x8088067f8604602600)
 (l 0xdd7dd5dd4655653652004002001)))
 (n (n (l 0xdabda8da295895094d)
 (l 0x47947847745044f44e2ad2ac2ab))
 (n (l 0x9dd9dc9db358357356)
 (l 0))))
 (n (n (n (l 0x3fb3f83de2e32e02df)
 (l 0xa9da9ca9b6a86a76a626e26d26c))
 (n (l 0xcd0ccfcceb14b13b12)
 (l 0)))
 (n (n (l 0xcbbca6ca3bacba9ba6)
 (l 0x5fa5f85f62c92c72c52c52c32c1))
 (n (l 0x46c46a46906f06d06c)
 (l 0)))))))
 (n (n (n (n (n (n (l 0xcfbcf5c852251fc1f9)
 (l 0x7b47b37b25b65b55b4))
 (n (l 0xb58b55b511d61d41cf)
 (l 0x7e97e77e65e75e55e4446444443)))
 (n (n (l 0xc66c64c614e34df4dc)
 (l 0xe01e00dff93e93d93c93b93a939))
 (n (l 0xd59d58d57d1ed1dd1c)
 (l 0))))
 (n (n (n (l 0x8e5898691524520276)
 (l 0xdfddfcdfb24b24a249))
 (n (l 0x79579278c597594591)
 (l 0)))
 (n (n (l 0xbecbe8b513603582f5)
 (l 0x7c77c57c45c45c25c100e00c00b))
 (n (l 0x81180f80e60a608607)
 (l 0)))))
 (n (n (n (n (l 0x2702692660f90f40f1)
 (l 0xc1dc1bc1a7016ff6fe))
 (n (l 0x82a82675461c61254e)
 (l 0xb71b70b6fb67b66b659f39f29f1)))
 (n (n (l 0xe23e22e1fdfddfadf7)
 (l 0xdfadf8df7df7df5df4bbcbbabb9))
 (n (l 0x3da3d93d82d72d62d5)
 (l 0))))
 (n (n (n (l 0x6ba6ae6914aa472276)
 (l 0x469468467068067066066065064))
 (n (l 0x9aa9a99a877d77c77b)
 (l 0)))
 (n (n (l 0xbd0bc9bc34b94b64b3)
 (l 0x41a41941805f05e05d029028027))
 (n (l 0xe49e48e47e3ee3de3c)
 (l 0))))))
 (n (n (n (n (n (l 0xdfede1d7015214e14a)
 (l 0xe60e5ee5dccbcc9cc8))
 (n (l 0xa33a2da29318315312)
 (l 0xcf5cf3cf154153f53d0d40d20d0)))
 (n (n (l 0xceace7ce48b88b28b0)
 (l 0xd84d82d819b29b09af944942941))
 (n (l 0xc3ec3dc3c228227226)
 (l 0))))
 (n (n (n (l 0x70b7067054cf4cd4c4)
 (l 0xd38d37d36d2bd2ad2969169068f))
 (n (l 0xde6de5de4cfbcfacf9)
 (l 0)))
 (n (n (l 0xccbcc8cc5afaaf7af4)
 (l 0x4b34b14b047c47a479273271270))
 (n (l 0x894892891513511510)
 (l 0)))))
 (n (n (n (n (l 0x5395365350b20af0aa)
 (l 0x779777776575573572))
 (n (l 0x5e25df5dc19519218c)
 (l 0)))
 (n (n (l 0xc12c09b513ab3a72e9)
 (l 0x37f37e37d3773763750a60a50a4))
 (n (l 0xbddbdcbdb8aa8a98a8)
 (l 0))))
 (n (n (n (l 0x64d54e54d04204003d)
 (l 0xc0fc0ec0dc02c01c003a43a33a2))
 (n (l 0xc29c28c2798c98b98a)
 (l 0)))
 (n (n (l 0xb51b4eb4da33a29a26)
 (l 0xdf4df3df2deededdecd22d21d20))
 (n (l 0x8f18f08ef6c06bf6be)
 (l 0)))))))))))

set_option maxRecDepth 100000 in
/-- The 1,646 ternary equations, one code per equation. -/
noncomputable def eqCodes : List (ℕ × ℕ) := [
(0x0, 0x3002),
(0x0, 0x4003001),
(0x3, 0x2001),
(0x0, 0x6),
(0x7006003, 0x5002),
(0x8003, 0x6005002),
(0x2, 0x6003),
(0x0, 0xa),
(0x8006, 0xb00a007001),
(0xa, 0xc00b002),
(0xd00c, 0x0),
(0xa001, 0x6003),
(0x0, 0xf),
(0x1000f00c001, 0xb00a006003),
(0xf, 0x0),
(0x0, 0x12),
(0x13012011010, 0xf001),
(0x12, 0x0),
(0x0, 0x15),
(0x1601501200a006, 0xf008007001),
(0x15, 0x0),
(0x0, 0x18),
(0x15, 0x19018017016001),
(0x18, 0x0),
(0x0, 0x1b),
(0x1a018, 0x1c01b019001),
(0x1b, 0x0),
(0x0, 0x1e),
(0x1801200a006, 0x1f01e01b01701500f008007001),
(0x1e, 0x0),
(0x0, 0x21),
(0x2202101e01801200a006, 0x2001b01701500f008007001),
(0x1b01a018, 0x2302202101e01d019001),
(0x21, 0x0),
(0x23021, 0x25022001),
(0x2502101b018, 0x1e01a019001),
(0x2301b018, 0x2702602202101e01a019001),
(0x25, 0x0),
(0x2902502001f, 0x2101e001),
(0x0, 0x2a029),
(0x29, 0x0),
(0x0, 0x2c),
(0x2b029, 0x2d02c001),
(0x25021, 0x2e02d02c029024023022001),
(0x2e, 0x0),
(0x2c, 0x0),
(0x0, 0x31),
(0x3002e02c, 0x3203102d001),
(0x31, 0x0),
(0x0, 0x34),
(0x3503403102902402101b01a018, 0x2c02501e01d019001),
(0x34, 0x0),
(0x0, 0x37),
(0x38037036035, 0x34001),
(0x3903803703402c02501e018013, 0x3102902101b015014012001),
(0x37034031, 0x38033032001),
(0x3803102902101b01500f00d00a, 0x3703402c02501e018012),
(0x37, 0x0),
(0x0, 0x3d),
(0x3e03d03703102f02c, 0x3402e02d001),
(0x3c03803102f02c, 0x3f03703402e02d001),
(0x2f02501e018012008005001, 0x4003f02e02d02c02902101b01500f002),
(0x0, 0x41),
(0x0, 0x42),
(0x3d, 0x0),
(0x0, 0x44),
(0x3c03703102902101b01500f00d00a, 0x4504403d03402c02501e018012),
(0x44, 0x0),
(0x0, 0x47),
(0x4804704403a039038, 0x3d037001),
(0x47, 0x0),
(0x0, 0x4a),
(0x4b04a049048, 0x47001),
(0x4c04b04a04704103d03402c02501e018012008005001, 0x4404304203703102902101b01500f002),
(0x4d04b04a04703d03402c02501e01801200e00d001, 0x4c04403703102902101b01500f00c00b00a006003),
(0x4a, 0x0),
(0x4704103d03402c02501e018012008005001, 0x4f04d04a04404304203703102902101b01500f002),
(0x5004703d03402c02501e018014013, 0x4f04a04403703102902101b015012001),
(0x47046044, 0x5105004f04a045001),
(0x50, 0x1),
(0x53, 0x0),
(0x0, 0x5205105004f),
(0x55, 0x0),
(0x52, 0x0),
(0x57, 0x3),
(0x57052, 0x58051050001),
(0x5905705205105004703d03402c02501e01801201100c001, 0x5804f04a04403703102902101b01500f00b00a006003),
(0x5a05705204703d035, 0x5905805105004f04a044037036034001),
(0x5604703d035, 0x5b05505205105004f04a044037036034001),
(0x5b05805705204703d035, 0x5105004f04a044037036034001),
(0x4f, 0x0),
(0x5805705204f, 0x5e05d051050001),
(0x0, 0x5f),
(0x5f05d058057056052, 0x6005505105004f),
(0x5e04f04e04703d03402c02501e01801200e00d001, 0x4a04403703102902101b01500f00c00b00a006003),
(0x5e, 0x0),
(0x0, 0x63),
(0x4f04703d03402c02501e018014013, 0x6406305e05104a04403703102902101b015012001),
(0x63, 0x0),
(0x0, 0x66),
(0x5e05905705204f, 0x67066063058051050001),
(0x59058, 0x68),
(0x6805905705204703d03402c025023021, 0x5805105004f04a044037031029028026022001),
(0x5905705204703d038037, 0x6906805805105004f04a04403c001),
(0x66, 0x0),
(0x6a06304f04703d03402c025023021, 0x6c06605e04a044037031029028026022001),
(0x6c066, 0x6306205e001),
(0x6c, 0x0),
(0x6f06e, 0x6c001),
(0x0, 0x7006e003),
(0x7006e06c06605e05305004f, 0x63054001),
(0x6e06c066065063, 0x71070064001),
(0x6f, 0x1),
(0x0, 0x74),
(0x7507406e, 0x7307107006f06c001),
(0x75, 0x76),
(0x74, 0x0),
(0x0, 0x78),
(0x7207006e, 0x7907807406f06c001),
(0x7006c06605e04a04403703102902101b01500f00b, 0x7a07206e06304f04703d03402c02501e01801200a002),
(0x7b02101b01500f00b, 0x2b02902501e01801200a002),
(0x7c, 0x7b),
(0x7406605e04a04403703102f02c, 0x7806f06c06304f04704003f03d03402e02d001),
(0x7806f, 0x74),
(0x0, 0x7f),
(0x8007f06f06e066, 0x6c06306205e001),
(0x7f, 0x0),
(0x0, 0x82),
(0x6f06605e04b, 0x8308207f06c06304f04e04d04c04a001),
(0x82, 0x0),
(0x0, 0x85),
(0x8608508206f06605e05004f, 0x7f06c063053001),
(0x86085082075, 0x7f078077074001),
(0x6605e04a04403703102902101b01500f00a, 0x8807707507406f06c06304f04703d03402c02501e01801200d),
(0x8708608508206f06a06806605e05905705204f, 0x7f06c063058051050001),
(0x8a, 0x0),
(0x8705004703d03402c02501e018012001, 0x5304f04a04403703102902101b01500f00d00c00b00a006003),
(0x8707b07207006e06c06605e05004f, 0x8c07a063053001),
(0x8c05f05805705204703d03402c02501e018012001, 0x6106005d05105004f04a04403703102902101b01500f00d00c00b00a006003),
(0x6d06304f04703d03402c02501e018012001, 0x8c06c06605e04a04403703102902101b01500f00d00c00b00a006003),
(0x8507f07806c06304f04703d03402c02501e018012001, 0x8f08c08207406f06605e04a04403703102902101b01500f00d00c00b00a006003),
(0x0, 0x90),
(0x9109008f08a06a06805905705204703d03402c02501e018012001, 0x8c05805105004f04a04403703102902101b01500f00d00c00b00a006003),
(0x9208a06a06805905705204703d03402c02501e01a018015, 0x5805105004f04a04403703102902101b017016001),
(0x9309208a06a06805905705204703d034031, 0x5805105004f04a04403b037033032001),
(0x90, 0x0),
(0x0, 0x95),
(0x9309208f08a06a06805905705204703d03402c02501e018012001, 0x9609509409008c05805105004f04a04403703102902101b01500f00d00c00b00a006003),
(0x95, 0x0),
(0x0, 0x98),
(0x9909809508c05004703d03402c02501e018012001, 0x9008f08705304f04a04403703102902101b01500f00d00c00b00a006003),
(0x9a09909809508e05f05805705204703d03402c02501e018012001, 0x9008f08c06106005d05105004f04a04403703102902101b01500f00d00c00b00a006003),
(0x9a07b07207006e06c06605e05004f, 0x8d08707a063053001),
(0x9508e05f05805705204703d03402c02501e018012001, 0x9b09809008f08c06106005d05105004f04a04403703102902101b01500f00d00c00b00a006003),
(0x9b08e061, 0x9d060),
(0x9e09208a06a06805f05905705204f, 0x9306005e058051050001),
(0x98090085, 0x95),
(0x0, 0xa0),
(0xa10a009809309008507f07806c06304f04703d03402c02501e01a018015, 0x9508207406f06605e04a04403703102902101b017016001),
(0xa10a009809008507f07806c06304f04703d03402c02501e018013, 0xa209508207406f06605e04a04403a03703102902101b015014012001),
(0xa0, 0x0),
(0x0, 0xa4),
(0x9809008507f07806c06906305204f047046044, 0xa50a40a009508207406f06605e05805704a045001),
(0x0, 0xa6),
(0xa709809008507f07806c06b06304f04703d038037, 0xa60a50a40a009508207406f06605e04a04403c001),
(0xa4, 0x0),
(0x0, 0xa9),
(0xaa0a90a409809008507f078, 0xa009508207e),
(0xa9, 0x0),
(0x0, 0xac),
(0xa409809008507f07a07807207006e, 0xad0ac0a90a009508207d07b07406f06c001),
(0xac, 0x0),
(0x0, 0xaf),
(0xa90a008c08708206f06605e05004f, 0xb00af0ac0a408507f06c063053001),
(0x8c08706a05004703d03402c025023021, 0xb106d05304f04a044037031029028026022001),
(0xb208c059053050, 0xb1087),
(0xb305904304204002f02501e018012008005001, 0x7e05004d04103f02e02d02c02902101b01500f002),
(0xa90a008206f06605e04a04404003703102f02c, 0xb10b00af0ac0a408507f06c06304f04704204103f03d03402e02d001),
(0xa90a008207106f066, 0xb50b10b00af0ac0a408507f06e06c06306205e001),
(0xaf, 0x0),
(0x0, 0xb7),
(0xb80b70b10af0a90a008c08708206f06605e05004f, 0xac0a408507f06c063053001),
(0xb7, 0x0),
(0x0, 0xba),
(0xb7066063, 0xbb0ba0b90b8),
(0xbb0ba0b70b40b30ac0a409809008507f07806c06305904f04704103d03402c02501e018012008005001, 0xbc0af0a90a009508207406f06605e05004d04a04404304203703102902101b01500f002),
(0xba, 0x0),
(0x0, 0xbe),
(0xbf0be0ba0b7066063, 0xbc0b90b8),
(0xbe, 0x0),
(0x0, 0xc1),
(0xc20c10be0b70ac0a9066063, 0xba0af0ab0aa),
(0xc3, 0x0),
(0xc30aa0a90a409809008507f07806c06304f04703d03402c, 0xc40ab0a009508207406f06605e04a044037031029027025001),
(0x0, 0xc4),
(0xc30ba0af0a90a008206f06605e04a04403a039038, 0xc40c20c10be0b70ac0a408507f06c06304f04904703d037001),
(0xc30ba0af0a90a008206f06605e04a04403703102902101b015014011010, 0xc70c40c20c10be0b70ac0a408507f06c06304f04703d03402c02501e01801200f001),
(0x1a014011010, 0xc80a209301701601501200f001),
(0xc907105e04f04703d03402c02501e01a018015, 0xb60a209306e06204a04403703102902101b017016001),
(0xca, 0x1),
(0xca09f09e06e060, 0xb607106205f05e),
(0xcc, 0xca001),
(0xc902a02902501e01a018015, 0xcd0ca0a209302101b017016001),
(0xcd, 0xcc0ca001),
(0xce0c905a05705204703d03402c02501e01a018015, 0xcd0ca0a209305b05905805105004f04a04403703102902101b017016001),
(0xc1, 0x0),
(0x0, 0xd1),
(0xd20d10c90c10ba0af0a90a008206f06605e04a04403703102902101b015014011010, 0xc80be0b70ac0a408507f06c06304f04703d03402c02501e01801200f001),
(0xd309f09e06004a04403703102902101b015014011010, 0xcc0c90c805f05e04f04703d03402c02501e01801200f001),
(0xd40d309d09501401101000f001, 0xc90c809809008f08c00d00c00b00a006003),
(0xcb09f09e06e060, 0xd40cc0ca0b607106205f05e),
(0xca07106105e055, 0xd60cb0b606e06205604f001),
(0xb40b305904d04101401000f008005001, 0xd30c90c80bd050043042011002),
(0xcd, 0xd80d30ce0ca0c9),
(0xd908a08708608508206f06605e04a04403703102902101b015014011010, 0xd80d30c90c808b07f06c06304f04703d03402c02501e01801200f001),
(0x0, 0xda001),
(0xd90d30c902301b015014011010, 0xdb0da0d80c806a02802602202101e01801200f001),
(0xcd0cc08a08708608508207106f066, 0xdb0da0ca0b608b07f06e06c06306205e001),
(0xdd08a08708608508206f06605e04a044, 0xdb0da08b07f06c06304f04703d03b038037001),
(0xde, 0x0),
(0xd1, 0x0),
(0x0, 0xe0),
(0xd30c90c10ba0af0a90a008206f06605e04a04403703102902101b015014011010, 0xe10e00d90d80d10c80be0b70ac0a408507f06c06304f04703d03402c02501e01801200f001),
(0xe0, 0x0),
(0xe30e00de0c10ba0af0a90a008206f06605e04a044, 0xdf0d10be0b70ac0a408507f06c06304f04703d03b038037001),
(0x0, 0xe4),
(0xe50de0d80b40b304103703402c02501e018012008005001, 0xe40df0bd05905004d04304203b03803102902101b01500f002),
(0xe30e00d1066063, 0xd30d2),
(0xd30d20d10c10ba0af0a90a008206f06605e04a04403703102a, 0xe70ce0be0b70ac0a408507f06c06304f04703d03402c029001),
(0xe70e5, 0xe40e3),
(0xe90d10be0b70ac0a409809008507f07806c06304f04703d039036035, 0xe70e30e00c10ba0af0a90a009508207406f06605e04a044037034001),
(0xe50e30e00c10ba0af0a90a009d08206f06605f05e05805705204f, 0xe90e40d10be0b70ac0a409b08e08507f06c06306106005d051050001),
(0xeb0ea05f05805705204703d039036035, 0x9d09b08e06106005d05105004f04a044037034001),
(0xe40e30e00c10ba0af0a90a008206f06605e04a04403703102a, 0xe80d10ce0be0b70ac0a408507f06c06304f04703d03402c029001),
(0xed0e40e30e00c10ba0af0a90a008206f06605e05a05705204f, 0xd10d00be0b70ac0a408507f06c06305b059058051050001),
(0xe90e7066063, 0xe3),
(0x0, 0xef),
(0xf00ef0e90e7, 0xe50e40e3),
(0xef, 0x0),
(0x0, 0xf2),
(0xf30f20ef0d10be0b70ac0a409f09e09809008507f07806c06305f05e, 0xe90e70e30e00d60d40cc0c10ba0af0a90a009508207406f066060001),
(0xf2, 0x0),
(0x0, 0xf5),
(0xf60f50f20e7066063, 0xef0ea0e90e3),
(0xea0e70e30e00c10ba0af0a90a0096, 0xf70e90d10be0b70ac0a4098097095001),
(0xea0e90d10be0b70ac0a409809008507f07806c06304f04703d035, 0xf70e70e30e00c10ba0af0a90a009508207406f06605e05c05b04a044037036034001),
(0xf90eb05f05d05c05805705204703d035, 0xec09d09b08e06106005b05105004f04a044037036034001),
(0xf906205e04f04703d035, 0xfa05c05b04a044037036034001),
(0xc00bc0b90b80b70af0a90a009d08206f06605f05e05805705204f, 0xfa0ec0eb0ac0a409b08e08507f06c06306106005d051050001),
(0xfb0fa0f90e70d10be0b70ac0a409809008507f07806c06304f04703d035, 0xe30e00c10ba0af0a90a009508207406f06605e05c05b04a044037036034001),
(0x0, 0xfd003),
(0xfd0fb0f90d40d305b03503403102902101b015014011010, 0xfa0d50c90c805c03602c02501e01801200f001),
(0xff0fd0fb0f907205305004703d035, 0xfa05c05b05404f04a044037036034001),
(0xfa0f90d60ca07105e04f04703d035, 0xcb0b606e06205c05b04a044037036034001),
(0xff0e30e00c90c10ba0af0a90a008206f06605e04a04403703102902101b015014011010, 0xf10e50e40d50d40d30d10c80be0b70ac0a408507f06c06304f04703d03402c02501e01801200f001),
(0xff0c90c00bc0b90b80b70af0a90a008206f06605e04a04403703102902101b015014011010, 0x1020fc0d50d40d30c80ac0a408507f06c06304f04703d03402c02501e01801200f001),
(0x1020e30e00ca0c10ba0af0a90a008207106f066, 0x1010f10e50e40d60d10cb0be0b70b60ac0a408507f06e06c06306205e001),
(0x0, 0x104),
(0x1051040ef0e00ca0c10ba0af0a90a008207106f066, 0x1010f70f60f50f20e30d60d10cb0be0b70b60ac0a408507f06e06c06306205e001),
(0x1051040fc0ca0c00bc0b90b80b70af0a90a008207106f066, 0x1061010d60cb0b60ac0a408507f06e06c06306205e001),
(0xac0a408507f06c06304f04703d03402c02501e01801701200a006, 0x1070fc0c00bc0b90b80b70af0a90a008206f06605e04a04403703102902101b01500f008007001),
(0x7607307107006304f04703d03402c02501e01801701200a006, 0x10806e06c06605e04a04403703102902101b01500f008007001),
(0x1041020e30e00c10ba0af0a90a008206f06605e04a04403703102902101b015010, 0xf10e50e40d10be0b70ac0a408507f06c06304f04703d03402c02501e01801201100f001),
(0xfc0c00bc0b90b80b70af0a90a008206f06605e04a04403703102902101b018, 0x1070ac0a408507f06c06304f04703d03402c02802702501e01a019001),
(0x10907b07307106c06605e04a04403703102902101b01500f00b, 0x7c07607006e06304f04703d03402c02501e01801200a002),
(0x1090fd0e70d10be0b70ac0a409809008507f07807606e, 0x10c0fe0e30e00c10ba0af0a90a009508207407307107006f06c001),
(0x1040f50ef0e00ca0c10ba0af0a90a008207106f066, 0x1051010f20e30d60d10cb0be0b70b60ac0a408507f06e06c06306205e001),
(0x0, 0x10e),
(0x10f10e1091041010cb07606c066, 0x1050d60ca0b6073071),
(0x109073, 0x110076003),
(0x1101050d60ca07106a05e04f04703d03402c025023021, 0x10f10e1041010cb0b60b206e06d06204a044037031029028026022001),
(0xa20a10a009809008507f07806c06a06304f04703d03402c025023021, 0x1120b209508207406f06d06605e04a044037031029028026022001),
(0x6a05c05604703d03402c025023021, 0x1131120b206d05505205105004f04a044037031029028026022001),
(0x0, 0x114),
(0x0, 0x111),
(0x10e, 0x0),
(0x0, 0x117),
(0x11811711410e0f50ef0e00c10ba0af0a90a008206f06605e05c05604f, 0xf20e30d10be0b70ac0a408507f06c063055052051050001),
(0x1160af0ac0a409809008507f07807606e, 0x1111101090b00a90a009508207407307107006f06c001),
(0x11a1160a20a10a009809008507f07807606e, 0x11311111010909508207407307107006f06c001),
(0x11606e06c06605f05e05805705204f, 0x11b11a1111101090eb09d09b08e07607307107006306106005d051050001),
(0x11107b07307106c06605e04a04403703102902101b01500f00b, 0x11c11b11a11611010c10907c07607006e06304f04703d03402c02501e01801200a002),
(0x7006e06c06605e05c05604f, 0x1151140ae07d07b07a072063055052051050001),
(0x11e09405c05604703d034031, 0x11511405505205105004f04a04403b037033032001),
(0x11e0bd0b40b305c055, 0x11f115114059056052051050001),
(0x10d0fd0ec0e70d10be0b70ac0a409809008507f07806c06304f04703d039036035, 0xfe0ea0e30e00c10ba0af0a90a009508207406f06605e04a044037034001),
(0xec0ea0d50d40d303903603503403102902101b015014011010, 0x1210c90c802c02501e01801200f001),
(0xd40d30c8, 0x1220d50c9),
(0xd50d40d30c8, 0x1231031020ff0c9),
(0x1240e20c8, 0x1230d90d80d30c9),
(0x1251240c30ba0af0a90a008206f06605e05c05604f, 0x12311e1151140c80c70c40c20c10be0b70ac0a408507f06c063055052051050001),
(0xe00d1, 0x125),
(0x1271251050e30e20e00d30c90c10ba0af0a90a008206f06605e04a04403703102902101b015014011010, 0x1041020f10e50e40d90d80d10c80be0b70ac0a408507f06c06304f04703d03402c02501e01801200f001),
(0x1051020e30e00c10ba0af0a90a008206f06605e04d04b, 0x1281040f10e50e40d10be0b70ac0a408507f06c06304f04c04a001),
(0x1240c80c70c30c20c10be0b70ac0a80a70a5066063, 0x1230c40ba0af0a90a60a4),
(0xce0cd0c90a80a70a209809309008507f07806c06304f04703d03402c02501e01a018015, 0x12a0d00ca0a60a50a40a009508207406f06605e04a04403703102902101b017016001),
(0x12b0ce0cd0c90a70a209809309008507f07806c06304f04703d03402c02501e01a018015, 0xd00ca0a80a60a50a40a009508207406f06605e04a04403703102902101b017016001),
(0xd50c901200f, 0x1220d40d30c8),
(0x12d1220d50c90c00bc0b90b80b70af0a90a008206f06605e04a04403703102902101b015014011010, 0x1030fc0d40d30c80ac0a408507f06c06304f04703d03402c02501e01801200f001),
(0xf9, 0x12611e1151140fb0fa05c),
(0x1240c30ba0af0a90a009c09a08206f06605e05004f, 0x1271251230c80c70c40c20c10be0b70ac0a408708507f06c063053001),
(0x13009c09a053049048, 0x8705004f04c04a047001),
(0x1301281051020e30e00c10ba0af0a90a009c09a08206f06605e05004f, 0x1311040f10e50e40d10be0b70ac0a408708507f06c063053001),
(0x1230e20c8, 0x1250d90d80d30c9),
(0x1330e20d30c90b60a90a008206f06605e04a04403703102902101b015014011010, 0x1250d90d80c80b50b10b00af0ac0a408507f06c06304f04703d03402c02501e01801200f001),
(0x1341330e20d609f09e06004a04403703102902101b015014011010, 0x1250d90d80d40d30cc0c90c805f05e04f04703d03402c02501e01801200f001),
(0x0, 0x135),
(0x1361341330e20dc0d30c902301b015014011010, 0x1351250d90d80c806a02802602202101e01801200f001),
(0xd60d40b109f09e08c08705f05004f, 0x1361350cc0b906005e053001),
(0x1321300d60d409f09e09c09a05f05004f, 0x1381361351310cc08706005e053001),
(0x1391321300ee0ed0e40e30e00c10ba0af0a90a009c09a08206f06605e05004f, 0x1310d10be0b70ac0a408708507f06c063053001),
(0x0, 0x13a),
(0x1380d60d409f09e05f05004f, 0x1361350cc09a08706005e053001),
(0x13c1381020d60d4, 0x1361350ff0d5001),
(0x13c138136, 0x13d),
(0x13e, 0x0),
(0x12110d0fd0e30e00c10ba0b0066063, 0x1340fe0e70d10be0b70b60b50b10af),
(0x1331230c80c70c30c2066063, 0xe10e00d10c40c1),
(0x13b1391321301230c30ba0af0a90a009c09a08206f06605e05004f, 0x14113a1331310c80c70c40c20c10be0b70ac0a408708507f06c063053001),
(0x1420ed0e80c30ba0af0a90a008206f06605e04a04403703102a, 0x1411331230ce0c80c70c40c20c10be0b70ac0a408507f06c06304f04703d03402c029001),
(0x11a1160ed06e06c06605e04a04403703102a, 0x1431111101090e80ce07607307107006304f04703d03402c029001),
(0x1160a20a10a009809008507f07807606e, 0x14411b11a11311111010909508207407307107006f06c001),
(0x12311a1160d50d40d306e06c06605e04a04403703102902101b015014011010, 0x1441221111101090c90c807607307107006304f04703d03402c02501e01801200f001),
(0x1231220d50d40d303002e02b02101b015014011010, 0x1460c90c802902501e01801200f001),
(0xed02902501f, 0x1441430e80ce02a02102001e001),
(0x13d1020d40d303002e02b02101b015014011010, 0x1470ff0d50c90c802902501e01801200f001),
(0x14913d1081071020ff0fc0c90c00bc0b90b80b70af0a90a008206f06605e04a04403703102902101b015014011010, 0xd50d40d30c80ac0a408507f06c06304f04703d03402c02501e01801200f001),
(0x14a13b1321081070fc0c00bc0b90b80b70af0a90a009c09a08206f06605e05004f, 0x14213a1391311300ac0a408708507f06c063053001),
(0x1431130ed06a02a029025023021, 0x1120e80ce0b206d028026022001),
(0x14c1430ed07606e06c06605e04a04403703102a, 0xe80ce07307107006304f04703d03402c029001),
(0xc40b00af0ac0a9066063, 0x1401340c50c30b60b50b10ab0aa),
(0x1451161101061051041010cb07606c066, 0x14411a1111091070d60ca0b6073071),
(0x66063, 0x14f),
(0x12b12a0a80a70a50a40a0098, 0xa609a099001),
(0xa70a50a40a0098, 0x15112c0a80a609a099001),
(0x15101e01b, 0x152),
(0x153152, 0x1),
(0x15112b, 0x15312c001),
(0x15415215014f14512c1160a709809008507f07807606e, 0x14411a1111101090a80a60a50a40a009508207407307107006f06c001),
(0x12c12a1240c80c70c30c20c10be0b70ac0a70a5066063, 0x1541521230c40ba0af0a90a80a60a4),
(0x15715212c0a7098090087086, 0x1540a80a60a50a40a009508a085001),
(0x1581570b60b00af0ac0a70a5066063, 0x15415212c0b50b10a90a80a60a4),
(0xed0e80a90a008206f06605e04a04403703102a, 0x15914c1430ce0b60b50b10b00af0ac0a408507f06c06304f04703d03402c029001),
(0x15a1431310ed04904804704403703102a, 0x14c0e80ce04c03d03402c029001),
(0x15b15a1430ed03e03d03703102a, 0x14c0e80ce03f03402c029001),
(0x14c0e8018015, 0x15c15b15a1430ed),
(0x15913b1391321300a90a009c09a08206f06605e05004f, 0x14b14213a1310b60b50b10b00af0ac0a408708507f06c063053001),
(0x1580b508708608508206f06605e04a04404003703102f02c, 0x8a07f06c06304f04704204103f03d03402e02d001),
(0xc60ba0b50af0a90a008206f06605e04a04404003703102f02c, 0x15f0c40c30c20c10be0b70ac0a408507f06c06304f04704204103f03d03402e02d001),
(0x1531520ec09d09b09909809508e05f05805705204703d03402c02501e018012001, 0x1541510eb09a09008f08c06106005d05105004f04a04403703102902101b01500f00d00c00b00a006003),
(0x13913213009c05004703d03402c025023021, 0x13b13a1371310dc09a08706a05304f04a044037031029028026022001),
(0x13913213009c09a07607306e06c06605e05004f, 0x14d131087071070063053001),
(0x13109c, 0x163139132130002),
(0x10e0f50ef0ed0e80e00c10ba0af0a90a008206f06605e04a04403703102a, 0x15a14c1431170f20e30d10ce0be0b70ac0a408507f06c06304f04703d03402c029001),
(0x0, 0x165),
(0x11110e0f50ef0e00c10ba0af0a90a008207306f066065063, 0x1661651171160f20e30d10be0b70ac0a408507f06c064001),
(0x16715e13b13913213010e0f50ef0e00c10ba0af0a90a009c09a08206f06605e05004f, 0x16616514b14213a1311170f20e30d10be0b70ac0a408708507f06c063053001),
(0x165, 0x0),
(0x0, 0x169),
(0x16a1691651401340ed0e80b60a90a008206f06605e04a04403703102a, 0x15a14e14c1430ce0b50b10b00af0ac0a408507f06c06304f04703d03402c029001),
(0x16a16916515a1430ed0de0dd0db0da08a08708608508206f06605e04a04403703102a, 0x16b14c0e80df0ce08b07f06c06304f04703d03402c029001),
(0x16c16a1691651430ed06e06c06605e04a04403703102a, 0x16b15a14c1161111101090e80ce07607307107006304f04703d03402c029001),
(0x16d, 0x0),
(0x16d16c16a16916515a1431120ed06a02a029025023021, 0x16e16b14c0e80ce0b206d028026022001),
(0x16e16d16c16a1691651430ed06905204603703102a, 0x16b15a14c0e80ce0a70a605805704504403d03402c029001),
(0x16f1331120e206a02301b015014011010, 0x1341250d90d80d30c90c80b206d02802602202101e01801200f001),
(0x16d16c16a1691651430ed07d07207006e06c06605e04a04403703102a, 0x16f16e16b15a14c11e0e80ce0ae07b07a06304f04703d03402c029001),
(0x7207006e06c06605e04a047, 0x17211e0ae07d07b07a06304f048001),
(0x17317211e07a, 0xae07d07b072003),
(0x174047044, 0x0),
(0x17414905305004703d03403002e02c02b029, 0x17514707205404f04a044037031001),
(0x17409b09a09909809505305004703d03402c02501e018012001, 0x17617509008f08c07205404f04a04403703102902101b01500f00d00c00b00a006003),
(0x169, 0x0),
(0x0, 0x178),
(0x16515f15a1581430ed08708608508206f06605e04a04403703102a, 0x17917816914c0e80ce08a07f06c06304f04703d03402c029001),
(0x17a08708608508206f06605e04a04403703102902101b01500f00b, 0x15f15808a07f07b06c06304f04703d03402c02501e01801200a002),
(0x16510e0f50ef0e50e00de0c10ba0af0a90a008206f06605e04a044, 0x1791781691170f20e60e40e30df0d10be0b70ac0a408507f06c06304f04703d03b038037001),
(0x1651170f20e30d10be0b70ac0a409409309208a08206f06a06806605e05905705204f, 0x17c17917816910e0f50ef0e00c10ba0af0a90a008507f06c063058051050001),
(0xbc0ac0a409409309208a08206f06a06806605e05905705204f, 0x17d0b90b80b70af0a90a008507f06c063058051050001),
(0x17e0bc0ac0a408507f06c06304f04703d03402c02501e01801200e00c00a008006, 0xb90b80b70af0a90a008206f06605e04a04403703102902101b01500f007001),
(0x178, 0x0),
(0x0, 0x180),
(0x18118017d1781651170f20e30d10be0b70ac0a409409309208a08206f06a06806605e05905705204f, 0x16910e0f50ef0e00c10ba0af0a90a008507f06c063058051050001),
(0x17016c16a025021, 0x18218118017816e16d16b169),
(0x180, 0x0),
(0x0, 0x184),
(0x18518418017016c16a025021, 0x18317816e16d16b169),
(0x184, 0x0),
(0x0, 0x187),
(0x18818718417816515112a1170f20e30d10be0b70ac0a80a70a5066063, 0x18016915515312b10e0f50ef0e00c10ba0af0a90a60a4),
(0x187, 0x0),
(0x0, 0x18a),
(0x18417816510e0f50ef0e00cb0ca0c10ba0af0a90a008207106f066, 0x18b18a1871801691170f20e30d10be0b70b60ac0a408507f06e06c06306205e001),
(0x18a, 0x0),
(0x0, 0x18d),
(0x18e18d18a1841781650ed0e80e20c10ba0af0a90a008206f06605e04a04403703102a, 0x18718016915a14c1430e10e00d10ce0be0b70ac0a408507f06c06304f04703d03402c029001),
(0xc10ba0b20af0a90a008c08708206f06605e05004f, 0x18f0e20e10e00d10be0b70b10ac0a408507f06c063053001),
(0xd60d40b209f09e08c08705f05004f, 0x1901391381361350cc0b106005e053001),
(0x19008c08707306e06c06605e05004f, 0x1111101090b20b1076071070063053001),
(0x111, 0x192),
(0x1110a30a10a009809008507f07807606e, 0x1931921101090a209508207407307107006f06c001),
(0x1110a709809008507f07807606e, 0x19419319212c1101090a80a60a50a40a009508207407307107006f06c001),
(0x18d, 0x0),
(0x0, 0x196),
(0x19118a18417816510e0f50ef0e00c10ba0b20af0a90a008c08708206f06605e05004f, 0x19719619018d1871801691170f20e30d10be0b70b10ac0a408507f06c063053001),
(0x1981910fd0fb0f90b208c08705004703d035, 0x1901000ff0fa0b105c05b05304f04a044037036034001),
(0x6f06c, 0x199),
(0x0, 0x19a199),
(0x19818a18417816510e0f50ef0e00c10ba0af0a90a008206f06605e05504f, 0x19719618d1871801691170f20e30d10be0b70ac0a408507f06c063052051050001),
(0x19b19a19819619118a18417816510e0f50ef0e00c10ba0b20af0a90a008c08708206f06605e05004f, 0x19919018d1871801691170f20e30d10be0b70b10ac0a408507f06c063053001),
(0x0, 0x19d),
(0x19919819108d08c08707b07207006e06c06605e05004f, 0x19e19d19b19a1901640b20b109c07a063053001),
(0x19d, 0x0),
(0x0, 0x1a0),
(0x1a11a019d19618a18417817717416510e0f50ef0e00c10ba0af0a90a008206f06605e05305004f, 0x18d1871801761751691170f20e30d10be0b70ac0a408507f07206c063054001),
(0x1a11a019d19618a18417816510e0ff0f50ef0e00c90c10ba0af0a90a008206f06605e04a04403703102902101b015014011010, 0x1a218d18718016913d1171020f20e30d50d40d30d10c80be0b70ac0a408507f06c06304f04703d03402c02501e01801200f001),
(0x19d19618a18417816510e0ff0f50ef0e00c90c10ba0af0a90a008206f06605e04a04403703102902101b015014011010, 0x1a31a018d18718016913d1171020f20e30d50d40d30d10c80be0b70ac0a408507f06c06304f04703d03402c02501e01801200f001),
(0x0, 0x1a4),
(0x1a51a419d19618a18417816510e0f50ef0e00c10ba0af0a90a008206f06606105f05e05805705204f, 0x1a018d1871801691170f20e30d10be0b70ac0a408507f06c06306005d051050001),
(0x6906005d, 0x1a61700a70a606105f058003),
(0x1a71700a30a10a009809008507f07806c06906305204f047046044, 0x1940a70a60a209508207406f06605e05805704a045001),
(0x1a81a717011607306906505204f047046044, 0x1671110a70a606406305e05805704a045001),
(0x1a91a717016b16a1691651430ed06905204603703102a, 0x1a815a14c0e80ce0a70a605805704504403d03402c029001),
(0x1a706905204604003703102f02c, 0x1aa1a91a81700b50a70a605805704504404204103f03d03402e02d001),
(0x1ab0ba0af0a90a008206f06605e04a04404003703102f02c, 0xc60c40c30c20c10be0b70b50ac0a408507f06c06304f04704204103f03d03402e02d001),
(0x1ab16816710e0f50ef0e00c10ba0af0a90a008206f06605e04a04404003703102f02c, 0x1ac1661651170f20e30d10be0b70b50ac0a408507f06c06304f04704204103f03d03402e02d001),
(0x1ad, 0x1ac1ab002),
(0x1ae1a71700fb06906205e05204f047046044, 0x1ab1aa1a91a80a70a605805704a045001),
(0xfb0b90b80b70af0a90a008206f066062, 0x1af17f17e0bc0ac0a408507f06c06305e001),
(0x1ad1ab19d19618a18417816510e0f50ef0e00c10ba0af0a90a008206f06605e04a04404003703102f02c, 0x1ac1a41a018d1871801691170f20e30d10be0b70b50ac0a408507f06c06304f04704204103f03d03402e02d001),
(0x0, 0x1b1),
(0x19d19618a1841781651170f20e30d10be0b70ac0a40a20a0066063, 0x1b21b11a81a41a019418d18718016910e0f50ef0e00c10ba0af0a90a30a1),
(0x19818a1841781651170f20e30d10be0b70ac0a40a20a0066063, 0x1b31a819719619418d18718016910e0f50ef0e00c10ba0af0a90a30a1),
(0x1b419818a18417816515315112a1170f20e30d10be0b70ac0a80a70a5066063, 0x19719618d18718016912b10e0f50ef0e00c10ba0af0a90a60a4),
(0x1b31a811c11a1160a30a10a009809008507f07807606e, 0x19411d11b1111101090a209508207407307107006f06c001),
(0x1b611606e06c06605e04a04403703102902101d01b01a018, 0x11d11c11b11a11111010907607307107006304f04703d03402c02501e019001),
(0x1b71b41a811c11a1160a30a10a009809008507f07807606e, 0x1b61b319411d11b1111101090a209508207407307107006f06c001),
(0x1b41a80a30a10a009809008507f07806c06305705204f047046044, 0x1b81b31940a209508207406f06605e04a045001),
(0x1b90c40c30aa0a90a409809008507f07806c06305705204f047046044, 0xc60ab0a009508207406f06605e04a045001),
(0x1b81b71b61160e806e06c06605e04a04403703102a, 0x11d11c11b11a1111101090ce07607307107006304f04703d03402c029001),
(0x13e13c1380e80d60d409f09e05f04a04403703102a, 0x1bb13f13d1361350ce0cc06005e04f04703d03402c029001),
(0x1b81b71b611b1161100de06e06c06605e04a044, 0x1bb11d11c11a1111090e50e40df07607307107006304f04703d03b038037001),
(0x1bd15b1310de049048047044, 0xe50e40df04c03d03b038037001),
(0x1bd1b81b711d111109073, 0x1bb1b611c11b11a116110076071070003),
(0x7006f06c06304f04703d03402f02c025021, 0x1bf06605e04a044037031029024023022001),
(0x1bf1bc13e13c1380d60d409f09e07006f06c06305f05e, 0x13f13d1361350cc066060001),
(0x1b31b119d19618a1841781651170f20e30d10be0b70ac0a40a20a0066063, 0x1b91b81b41a81a41a019418d18718016910e0f50ef0e00c10ba0af0a90a30a1),
(0x0, 0x1c2),
(0x1c31c21bb1b901b018, 0x1bf1bd1b8),
(0x1c41bb1b901b018, 0x1c21bf1bd1b8),
(0x1c21811801781651170f20e30d10be0b70ac0a40a20a0066063, 0x1c51b91b81b41b31a819418216910e0f50ef0e00c10ba0af0a90a30a1),
(0x18218118017816512910e0f50ef0e00c10ba0af0a90a008206f06605e04d04b, 0x1c61691170f20e30d10be0b70ac0a408507f06c06304f04c04a001),
(0x1c21b1, 0x0),
(0x0, 0x1c8),
(0x1c91c81c21b11a419d19618a18417816510e0f50ef0e00c10ba0af0a90a009c09a08206f06605e05004f, 0x1a018d1871801691301170f20e30d10be0b70ac0a408708507f06c063053001),
(0x1c8, 0x0),
(0x0, 0x1cb),
(0x1c8, 0x1cc1cb1ca1c9001),
(0x1cb, 0x0),
(0x0, 0x1ce),
(0x1cf1ce1cb1c21b11a419d19618a18417816510e0f50ef0eb0e00c10ba0af0a90a009d08206f06605f05e05805705204f, 0x1c81a018d18718016911c1170f20e30d10be0b70ac0a409b08e08507f06c06306106005d051050001),
(0x1d01cf1ce1cb1c3025021, 0x1c81c41c2),
(0x1cf1ce1cb1c21b11a419d19618a18417816510e0fc0f50ef0e00c10ba0af0a90a009d08206f06605f05e05805705204f, 0x1d01c81a018d1871801691170fa0f20ec0eb0e30d10be0b70ac0a409b08e08507f06c06306106005d051050001),
(0x1ce, 0x0),
(0x0, 0x1d3),
(0x1cb1c21b61b119d19618a1841781651170f20e30d10be0b70ac0a40a20a0066063, 0x1d41d31ce1c81b31a81a41a019418d18718016910e0f50ef0e00c10ba0af0a90a30a1),
(0x0, 0x1d5),
(0x1d51cb1c3025021, 0x1d61d41d31d11ce1c81c41c2),
(0x1d5, 0x0),
(0x1d51d4, 0x1d71d61d3001),
(0x1d91d71d61cb1c21b119d19618a18417816510e0f20e7066063, 0x1d51d41d31ce1c81a41a018d1871801691170f80f70f50ef0ea0e90e3),
(0x1d31cb1c21b11a4, 0x1ce1c8),
(0x0, 0x1db),
(0x1ce1c81c61c51c2, 0x1dc1db1d31cb),
(0x1db, 0x0),
(0x0, 0x1de),
(0x1df1de1db1d31cb1c21b119d19618a1841781651170f20e30d10be0b70ac0a9066063, 0x1ce1c81a41a018d18718016910e0f50ef0e00c60c40c30c10ba0af0ab0aa),
(0xf90c60c40c30aa0a90a409809008507f07806c06304f04703d035, 0x1e012f0fb0fa0ab0a009508207406f06605e05c05b04a044037036034001),
(0xb60b00af0ac0a9066063, 0x1e015a1590c60c40c30b50b10ab0aa),
(0x15f1580c60c40c30aa0a90a4098090087086, 0x1e21e017b17a0ab0a009508a085001),
(0x1de, 0x0),
(0x0, 0x1e4),
(0x1e31e21db1d31cb1c21b119d19618a1841781651170f20e30d10be0b70ac0a9066063, 0x1e51e41e01de1ce1c81a41a018d18718016910e0f50ef0e00c60c40c30c10ba0af0ab0aa),
(0x1e4, 0x0),
(0x0, 0x1e7),
(0x1e81e71e41db1d31cb1c71c21b119d19618a18417816512910e0f50ef0e00c10ba0af0a90a008206f06605e04d04b, 0x1de1ce1c81a41a018d1871801691170f20e30d10be0b70ac0a408507f06c06304f04c04a001),
(0x1e916712910e0f50ef0e00c10ba0af0a90a008206f06605e04d04b, 0x1c71681661651170f20e30d10be0b70ac0a408507f06c06304f04c04a001),
(0x1e7, 0x0),
(0x0, 0x1eb),
(0x1e41db1d31cb1c21b119d19618a1841781651170f20ea0e7066063, 0x1ec1eb1e71de1ce1c81a41a018d18718016910e0f50ef0e90e3),
(0x1eb, 0x0),
(0x0, 0x1ee),
(0x1ef1ee1eb1e41db1d31cb1b11a018f18e025021, 0x1e71de1ce1c81c21a419d19618d),
(0x1ee, 0x0),
(0x0, 0x1f1),
(0x1ee025021, 0x1f21f11f01ef),
(0x1f1, 0x0),
(0x0, 0x1f4),
(0x1f51f41f11eb1e41db1d31cb1c21b119d19618a18417816510e0f50ef0e00c10ba0af0a90a008207306f066065063, 0x1ee1e71de1ce1c81a41a019318d1871801691171110f20e30d10be0b70ac0a408507f06c064001),
(0x1f611108508207306f066065063, 0x19308607f06c064001),
(0x25021, 0x1f6),
(0x1f4, 0x0),
(0x0, 0x1f9),
(0x1f11eb1e41db1d31cb1c21b119d19618a18417816510e0f50ef0e00d90d30c90c10ba0af0a90a008206f06605e04a04403703102902101b015014011010, 0x1fa1f91f41ee1e71de1ce1c81a41a018d1871801691170f20e30dc0db0da0d80d10c80be0b70ac0a408507f06c06304f04703d03402c02501e01801200f001),
(0x1fb1ac0d90d30c90c60c40c30ba0af0a90a008206f06605e04a04403703102902101b015014011010, 0xdc0db0da0d80c80c20c10be0b70ac0a408507f06c06304f04703d03402c02501e01801200f001),
(0x0, 0x1fb),
(0x1f9, 0x0),
(0x0, 0x1fe),
(0x1ff1fe1f91f11eb1e41db1a41311020d40d304904804704403703102902101b015014011010, 0x1f41ee1e71de1a315b13d0ff0d50c90c804c03d03402c02501e01801200f001),
(0x1fe, 0x0),
(0x0, 0x201),
(0x1f91f11eb1e41db1d31cb1c21b11a018d18718016915a10e0f50ef0ed0e80e00c10ba0af0a90a008206f06605e04a04403703102a, 0x2022011fe1f41ee1e71de1ce1c81a419d19618a18417816515b14c1431170f20e30d10ce0be0b70ac0a408507f06c06304f04703d03402c029001),
(0x201, 0x0),
(0x0, 0x204),
(0x2052042011f91f11eb1e41db1d31cb1b119d19618a18417816511e10e0f50ef0e00c10ba0af0a90a008206f06605e05c05604f, 0x1fe1f41ee1e71de1ce1c81c21a41a018d18718016912011f1171151140f20e30d10be0b70ac0a408507f06c063055052051050001),
(0x204, 0x0),
(0x0, 0x207),
(0x2082072041fe1f41ee1e71de1d31cb1c21b11a419d19618a18417816510e0f50ef0eb0e00c10ba0af0a90a009d08206f06605f05e05805705204f, 0x2011f91f11eb1e41db1d01ce1c81a018d18718016911c1170f20e30d10be0b70ac0a409b08e08507f06c06306106005d051050001),
(0x207, 0x0),
(0x0, 0x20a),
(0x20b20a2072011f91f11ed1ec025021, 0x2041fe1f41ee1eb),
(0x20a, 0x0),
(0x0, 0x20d),
(0x2072011f91f11eb1e41db1d31cb1c3025021, 0x20e20d20a2041fe1f41ee1e71de1d71d11ce1c81c41c2),
(0x1d71d11b41a81940e10e00d10be0b70ac0a40a20a0066063, 0x20f1c41c31c21b91b81b318f0e20c10ba0af0a90a30a1),
(0x210, 0x20f1d7),
(0x2111d71d11a81940e80e70be0b70ac0a40a20a0066063, 0x21020f1c41c31c21b91b81b41b315d0d30d20d10c10ba0af0a90a30a1),
(0x20f, 0x1),
(0x2132072011f91f11eb1e41db1d31cb1b119d19618a18417c17816510e0f50ef0e50e00de0c10ba0af0a90a008206f06605e04a044, 0x20f20e20d20a2041fe1f41ee1e71de1ce1c81c21a41a018d1871801691170f20e60e40e30df0d10be0b70ac0a408507f06c06304f04703d03b038037001),
(0x21020f1d71c31c21bd1bb1b901b018, 0x1d11c41b8),
(0x1d71b41a80a30a10a009809008507f07806c06304f04703d03402c02501f, 0x21521020f1d11c41c31c21b91b81b31941480a209508207406f06605e04a04403703102902102001e001),
(0x17c0e80e60e50de0d30d20d10c10ba0af0a90a008206f06605e04a044, 0x21421215d0e70e40df0be0b70ac0a408507f06c06304f04703d03b038037001),
(0x20d, 0x0),
(0x0, 0x218),
(0x21921820d2072011f91f11eb1e41db1d31cb1b119d19618a18417816512610e0f50ef0e00c10ba0af0a90a008206f06605e05c05604f, 0x20a2041fe1f41ee1e71de1ce1c81c21a41a018d18718016911e1171151140f20e30d10be0b70ac0a408507f06c063055052051050001),
(0x1260e80d30d20d10c10ba0af0a90a008206f06605e05c05604f, 0x21a21721215d11e1151140e70be0b70ac0a408507f06c063055052051050001),
(0x21a1260b90b80b70af0a90a008206f06605e05c05604f, 0x1b017f17e11e1151140bc0ac0a408507f06c063055052051050001),
(0x21c1791651430ed0e80b90b80b70af0a90a008206f06605e04a04403703102a, 0x1b017f17e17816915a14c0ce0bc0ac0a408507f06c06304f04703d03402c029001),
(0x21d21c20d2072011f91f11eb1e41db1a417e1020ff0c90b90b80b70af0a90a008206f06605e04a04403703102902101b015014011010, 0x21820a2041fe1f41ee1e71de1b01a317f13d0d50d40d30c80bc0ac0a408507f06c06304f04703d03402c02501e01801200f001),
(0x21e21d21c1591581570b60b00af0ac0a70a5066063, 0x15415212c0b50b10a90a80a60a4),
(0x17d17c16512610e0f50ef0e00c10ba0af0a90a008206f06605e05c05604f, 0x21f21c21a17917816911e1171151140f20e30d10be0b70ac0a408507f06c063055052051050001),
(0x21820a2041fe1f41ee1e71de1d31cb1c21b11a41a0, 0x20d2072011f91f11eb1e41db1ce1c8),
(0x0, 0x221),
(0x21f20d2072011f91f11eb1e41db1d31cb1b119d19618a18417816512610e0f50ef0e00c10ba0af0a90a008206f06605e05c05604f, 0x22222122021c21a21820a2041fe1f41ee1e71de1ce1c81c21a41a018d18718016911e1171151140f20e30d10be0b70ac0a408507f06c063055052051050001),
(0x221, 0x0),
(0x0, 0x224),
(0x22522422120d2072011f91f11eb1e61e41e31e21db1d31cb1c21b119d19618a1841781651170f20e30d10be0b70ac0a9066063, 0x21820a2041fe1f41ee1e71e01de1ce1c81a41a018d18718016910e0f50ef0e00c60c40c30c10ba0af0ab0aa),
(0x224, 0x0),
(0x0, 0x227),
(0x22121820a2041fe1f41ee1e71de1d31cb1c21b11a419d19618a18417816513113010e0f50ef0e00c10ba0af0a90a009c09a08206f06605e05004f, 0x22822722420d2072011f91f11eb1e41db1ce1c81a018d1871801691170f20e30d10be0b70ac0a408708507f06c063053001),
(0x227, 0x0),
(0x0, 0x22a),
(0x22b22a22722119d19b19a1981910f90b208c08705004703d035, 0x2241e11a019919012f0fb0fa0b105c05b05304f04a044037036034001),
(0x22b22a2272211a019b19a19819117d17c16510e0f50ef0e00c10ba0b20af0a90a008c08708206f06605e05004f, 0x22c22422019d1991901791781691170f20e30d10be0b70b10ac0a408507f06c063053001),
(0x22a, 0x0),
(0x0, 0x22e),
(0x22722119d19b19a1981910b208c08705004703d03402c02501f, 0x22f22e22a2241a01991901480b105304f04a04403703102902102001e001),
(0x1f01e01b01500f00d00a, 0x23014803c020018012),
(0x37034, 0x231),
(0xe50de03703402c02501f, 0x2312301480e60e40df03b03803102902102001e001),
(0x22f037034, 0x23022e),
(0x0, 0x234),
(0x23523423022f22e22a22420c1ec1eb1e71de1d31cb1c21b11a41a0, 0x2272211ed1e41db1ce1c8),
(0x234, 0x0),
(0x0, 0x237),
(0x23823723423022722119d19b19a198191115112, 0x22f22e22a2241a01991901141130b2),
(0x23923823723422722119d19b19a19819112a0c30ba0b20af0a90a008c08708206f06605e05004f, 0x23022f22e22a2241a01991901241230c80c70c40c20c10be0b70b10ac0a408507f06c063053001),
(0x237, 0x0),
(0x0, 0x23b),
(0x23c23b238066063, 0x239237),
(0x23b, 0x0),
(0x0, 0x23e),
(0x23f23e23b23423022722119d19b19a1981911310b208c087053049048, 0x23722f22e22a2242001a019919015b0b105004f04c04a047001),
(0x23f23e23b2342302272211a019b19a19819116c0de0dd08c08a, 0x24023722f22e22a22419d1991900df0db0da0b20b108b087),
(0x23e, 0x0),
(0x0, 0x242),
(0x24324223e23722e22722120d2072011f91f11eb1e41db1d31cb1c21b119d19618a1841781651170f50ef0e00ca0c10ba0af0a90a008207106f066, 0x23b23422a22421820a2041fe1f41ee1e71de1ce1c81a41a018d18718016910e1041010f20e30d60d10cb0be0b70b60ac0a408507f06e06c06306205e001),
(0x22622522422120d2072011f91f11eb1e41db1d31cb1c21b119d19618a1841781651170f50ef0e00ca0c10ba0af0a90a008207106f066, 0x24421820a2041fe1f41ee1e71de1ce1c81a41a018d18718016910e1041010f20e30d60d10cb0be0b70b60ac0a408507f06e06c06306205e001),
(0x242, 0x0),
(0x0, 0x246),
(0x23e23722e22722120d2072011f91f11eb1e41db1d31cb1c21b119d19618a18417816716511110e0f50ef0e00c10ba0af0a90a008207306f066065063, 0x24724624223b23422a22421820a2041fe1f41ee1e71de1ce1c81a41a018d1871801691171160f20e30d10be0b70ac0a408507f06c064001),
(0x246, 0x0),
(0x0, 0x249),
(0x24a24924623e23722a22421820a2041fe1f41f1025021, 0x24223b23422e22722120d2072011f91f31f2),
(0x1eb1e41db1a413a1020ff0ee0ed0e40e30e00c90c10ba0af0a90a008206f06605e04a04403703102902101b015014011010, 0x24b1f31f21f11ee1e71de1a313d13b0d50d40d30d10c80be0b70ac0a408507f06c06304f04703d03402c02501e01801200f001),
(0x24b24a24924623e23722e22722121820a2041fe1f41ee1e71de1d31cb1c21b11a419d19919819619118a18417816510e0f50ef0e00c10ba0b20af0a90a008c08708206f06605e05004f, 0x24223b23422a22420d2072011f91f11eb1e41db1ce1c81a019018d1871801691170f20e30d10be0b70b10ac0a408507f06c063053001),
(0x24d21421320e20d20a2041fe1f41ee1e71de1d31cb1c21b11a419d19919819619118a18417816510e0f50ef0e00c10ba0b20af0a90a008c08708206f06605e05004f, 0x20f2072011f91f11eb1e41db1ce1c81a019018d1871801691170f20e30d10be0b70b10ac0a408507f06c063053001),
(0x24b24a24924623e23722a22421820a2041fe1f4025021, 0x24d24223b23422e22722120d2072011f91f11ef1ee),
(0x24623e23722a22421820a2041fe1f4025021, 0x24f24924223b23422e22722120d2072011f91f11ef1ee),
(0x0, 0x250),
(0x24623e23722e22722120d2072011f91f11eb1e41db1d31cb1bd1b119d19618a1841781651170f20e00de0c10ba0af0a90a008206f06605e04a044, 0x25125024924223b23422a22421820a2041fe1f41ee1e71de1ce1c81c21a41a018d18718016910e0f50ef0e50e40e30df0d10be0b70ac0a408507f06c06304f04703d03b038037001),
(0x250, 0x0),
(0x0, 0x253),
(0x25425325024623e23722e22722121820a2041fe1f41ee1e71de1d31cb1c21b11a419d19919819619118a18417816510e0f50ef0e00c10ba0b20af0a90a008c08708206f06605e05004f, 0x24d24924223b23422a22420d2072011f91f11eb1e41db1ce1c81a019018d1871801691170f20e30d10be0b70b10ac0a408507f06c063053001),
(0x24521820a2041fe1f4025021, 0x25425325024f22622522422120d2072011f91f11ef1ee),
(0x253, 0x0),
(0x0, 0x257),
(0x2582572531ee1eb1e41db1b81b71b61a41161020d40d306e06c06605e04a04403703102902101b015014011010, 0x25024f2151ef1e71de1bd1bb1a313d11d11c11b11a1111101090ff0d50c90c807607307107006304f04703d03402c02501e01801200f001),
(0x257, 0x0),
(0x0, 0x25a),
(0x25b25a25725024f1ee1eb1e41db1b91a41020d40d304603703102902101b015014011010, 0x2531ef1e71de1ba1a313d0ff0d50c90c805705204504403d03402c02501e01801200f001),
(0x25b25a25725024623e23722e22722121820a2041fe1f41ee1e71de1ce1c81c21a419d19618a18417816816515e13b13913213010e0f50ef0e00c10ba0af0a90a009c09a08206f06605e05004f, 0x25324924223b23422a22420d2072011f91f11eb1e41db1d31cb1b11a018d18718016914b14213a1311170f20e30d10be0b70ac0a408708507f06c063053001),
(0x25d1b916815e14b14213b13213009c09a057052050047046044, 0x25c1ba13a13913108705304f04a045001),
(0x25e, 0x0),
(0x25a, 0x0),
(0x0, 0x260),
(0x2572501ee1eb1e41db1a417311e1020d40d307207006e06c06605e04a04403703102902101b015014011010, 0x26126025a25324f1ef1e71de1a317517417213d0ff0d50c90c80ae07d07b07a06304f04703d03402c02501e01801200f001),
(0x260, 0x0),
(0x0, 0x263),
(0x25a25324924223b23422e22722120d2072011f91f11eb1e41db1d31cb1c21b119d19618a1841781651170f20e30d10be0b70b00af066063, 0x26426326025725024623e23722a22421820a2041fe1f41ee1e71de1ce1c81a41a018d18718016911a10e0f50ef0e00c10ba),
(0x264, 0x265),
(0x26626525a25324924223b23422e22722120d2072011f91f11eb1e41db1d31cb1c21b119d19618a18417816510e0f80f20e7066063, 0x26426326025725024623e23722a22421820a2041fe1f41ee1e71de1ce1c81a41a018d1871801691170f70f50ef0ea0e90e3),
(0x26722622522422120d2072011f91f11eb1e41db1d31cb1c21b119d19618a18417816510e0f80f20e7066063, 0x25624521820a2041fe1f41ee1e71de1ce1c81a41a018d1871801691170f70f50ef0ea0e90e3),
(0x26825622622522422120d2072011fd1f91f11eb1e41db1d31cb1c21b119d19618a18417816510e0f50ef0e00d90d30c90c10ba0af0a90a008206f06605e04a04403703102902101b015014011010, 0x24521820a2041fe1fb1f41ee1e71de1ce1c81a41a018d1871801691170f20e30dc0db0da0d80d10c80be0b70ac0a408507f06c06304f04703d03402c02501e01801200f001),
(0x26822622522422120d2072011f91f11eb1e41db1d31cb1c21b119d19618a18417816510e0f80f20e7066063, 0x26926725624521820a2041fe1f41ee1e71de1ce1c81a41a018d1871801691170f70f50ef0ea0e90e3),
(0x26a26825622522422121820a2041fe1f41ee1e71de1d31cb1c21b11a419d19618a18417816513810e0f50ef0e00c10ba0b90b10af0a90a008c08708206f06605e05004f, 0x26924522620d2072011f91f11eb1e41db1ce1c81a018d1871801691170f20e30d10be0b70ac0a408507f06c063053001),
(0x263, 0x0),
(0x0, 0x26c),
(0x26025725024623e23722e22722120d2072011f91f11eb1e41db1d31cb1c21b119d19618a18417816510e0f50ef0e00c10ba0af0a90a008206f06605e04a04403703102902101b015014011010, 0x26d26c26325a25324924223b23422a22421820a2041fe1f41ee1e71de1ce1c81a41a018d1871801691170f20e30d10c90c80be0b70ac0a408507f06c06304f04703d03402c02501e01801200f001),
(0x26c, 0x0),
(0x0, 0x26f),
(0x27026f26c26025725024f1ef1e71de1d61cb1c21b11a4, 0x26325a2532111ee1eb1e41db1d71d51d41d31ce1c8),
(0x26f, 0x0),
(0x0, 0x272),
(0x26c26025725024f1ef1e71de1a81a41701020d40d306905805704603703102902101b015014011010, 0x27327226f26325a2531ee1eb1e41db1a71a313d0ff0d50c90c80a70a605204504403d03402c02501e01801200f001),
(0x27427327226f26c066063, 0x26e26d),
(0x0, 0x275),
(0x27627427327226f26325a25324f1ee1eb1e41db18318218118017816510e0ff0f50ef0e00c90c10ba0af0a90a008206f06605e04a04403703102902101b015014011010, 0x27526c2602572501ef1e71de1a41a316913d1171020f20e30d50d40d30d10c80be0b70ac0a408507f06c06304f04703d03402c02501e01801200f001),
(0x272, 0x0),
(0x0, 0x278),
(0x26f26325a25324f1ee1eb1e41db18318218118017816510e0ff0f50ef0e00c90c10ba0af0a90a008206f06605e04a04403703102902101b015014011010, 0x27927827727226c2602572501ef1e71de1a41a316913d1171020f20e30d50d40d30d10c80be0b70ac0a408507f06c06304f04703d03402c02501e01801200f001),
(0x278, 0x0),
(0x0, 0x27b),
(0x27226c26025725024f1ee1eb1e41db1a4, 0x27c27b27826f26325a2531ef1e71de1a61a5001),
(0x27b, 0x0),
(0x0, 0x27e),
(0x27826f26325a25324623e23722a22420d2072011f91f11eb1e41db1d31d11cb1c3025021, 0x27f27e27b27226c26025725024924223b23422e22722121820a2041fe1f41ee1e71de1ce1c81c41c2),
(0x27e, 0x0),
(0x0, 0x281),
(0x27b27226c2602572501ee1eb1e41db1a415615014f14411a1161020d40d306e06c06605e04a04403703102902101b015014011010, 0x28228127e27826f26325a25324f1ef1e71de1a314513d1111101090ff0d50c90c807607307107006304f04703d03402c02501e01801200f001),
(0x2831b91b41a815615014f1451160a30a10a009809008507f07807606e, 0x1b81b319414411a1111101090a209508207407307107006f06c001),
(0x283282, 0x0),
(0x281, 0x0),
(0x0, 0x286),
(0x287286282066063, 0x285283281),
(0x28228127e27826f26325a25324f1ee1eb1e41db1a41a313d1020ff0c901401101000f001, 0x28828528327b27226c2602572501ef1e71de0f80d50d40d30c809709609509008f08c00d00c00b00a006003),
(0x28928828228127e27826f26325a25324f1ee1eb1e41db1a41a313d1020ff0c901401101000f001, 0x28528327b27226c2602572501ef1e71de0f80d50d40d30c809709609509008f08c00d00c00b00a006003),
(0x28728628127b27226c26025725024623e23722a22420d2072011f91f11eb1e41db1ce1c81c21a018d18718016910e0f50ef0e00c10ba0af0a90a008206f06605e04a04403703102902702101b018, 0x28827e27826f26325a25324924223b23422e22722121820a2041fe1f41ee1e71de1d31cb1b11a419d19618a1841781651170f20e30d10be0b70ac0a408507f06c06304f04703d03402c02501e01a019001),
(0x286, 0x0),
(0x0, 0x28c),
(0x28127b27226c26025725024623e23722e22722120d2072011f91f11eb1e41db1d31cb1c21b119d19618a18417816510e10a0f50ef0e00c10ba0af0a90a008206f06605e04a04403703102902101b015010, 0x28d28c28627e27826f26325a25324924223b23422a22421820a2041fe1f41ee1e71de1ce1c81a41a018d1871801691170f20e30d10be0b70ac0a408507f06c06304f04703d03402c02501e01801201100f001),
(0x28c, 0x0),
(0x0, 0x28f),
(0x28e28c066063, 0x29028f28d),
(0x28f, 0x0),
(0x0, 0x292),
(0x29329228f28627e27826f26325a25324924223b23422e22722120d2072011f91f11eb1e41db1d31cb1c21b119d19618a1841781651170f20e30d10be0b70ac0ab0a9066063, 0x28c28127b27226c26025725024623e23722a22421820a2041fe1f41ee1e71de1ce1c81a41a018d18718016910e0f50ef0e00c10ba0af0aa),
(0x292, 0x0),
(0x0, 0x295),
(0x29629529228c28127b27227126c26025725024f1ef1e71de1d61cb1c21b11a4, 0x28f28627e27826f26325a2532111ee1eb1e41db1d71d51d41d31ce1c8),
(0x28f28628027f066063, 0x29729629529228c28127e),
(0x295, 0x0),
(0x0, 0x299),
(0x29a29929528f28627e27b066063, 0x29228c28127c),
(0x299, 0x0),
(0x0, 0x29c),
(0x29d29c29a066063, 0x29b299),
(0x29c, 0x0),
(0x0, 0x29f),
(0x29e29a066063, 0x2a029f29c29b299),
(0x29f, 0x0),
(0x0, 0x2a2),
(0x29c29528f28627e27826f26325a25324f1ee1eb1e41db16710e0ff0f50ef0e00c90c10ba0af0a90a008206f06605e04a04403703102902101b015014011010, 0x2a32a229f29929228c28127b27226c2602572501ef1ea1e71de1a41a316816616513d1171020f20e30d50d40d30d10c80be0b70ac0a408507f06c06304f04703d03402c02501e01801200f001),
(0x2a2, 0x0),
(0x0, 0x2a5),
(0x29f29929228c28127b27226c26025725024f1ee1eb1e41db1a41020d40d301d015014011010, 0x2a62a52a229c29528f28627e27826f26325a2531ef1e71de1a313d0ff0d50c90c801c01b01801200f001),
(0x2a5, 0x0),
(0x0, 0x2a8),
(0x2a8, 0x0),
(0x0, 0x2aa),
(0x2ab2aa2a9066063, 0x2a8),
(0x2aa, 0x0),
(0x0, 0x2ad),
(0x2ad, 0x0),
(0x2ad066063, 0x2af2ae),
(0x66063, 0x2af),
(0x0, 0x2b1),
(0x2b1, 0x0),
(0x0, 0x2b3),
(0x2b42b32b2066063, 0x2b1),
(0x2b3, 0x0),
(0x2b6, 0x0),
(0x2b72b62b12aa2a529f29929228c28127b27226c26025725024f1ee1eb1e41db1a41a31301241020d50d40d30c8, 0x2b32af2ad2a82a229c29528f28627e27826f26325a2531ef1e71de13d1271251230ff0c9),
(0x2b62b12aa2a529f29929228c28127b27226c26025725024f1ee1eb1e41db1a41a31301241020d50d40d30c8, 0x2b82b72b32af2ad2a82a229c29528f28627e27826f26325a2531ef1e71de13d1271251230ff0c9),
(0x2b62b12aa2a529f29929228c28127b27226c26025725024f1ee1eb1e41db1a41020d40d305e04a04403703102902101b015014011010, 0x2b92b72b32af2ad2a82a229c29528f28627e27826f26325a2531ef1e71de1a313d0ff0d50c90c806806706606304f04703d03402c02501e01801200f001),
(0x2af2aa2a529f29929228c28127b27226c26025725024f1ee1eb1e41db1a41020d40d308306f06605e04a04403703102902101b015014011010, 0x2ad2a82a229c29528f28627e27826f26325a2531ef1e71de1a313d0ff0d50c90c808207f06c06304f04703d03402c02501e01801200f001),
(0x24924223b23423022f, 0x24623e237),
(0x22f22e037034, 0x0),
(0x19618a1841781651430ed0a706905204603703102a, 0x18d18718016915a14c0e80ce0a605805704504403d03402c029001),
(0x14913d1020d40d3051014, 0x14a0ff0d50c90c8001),
(0x29428c28127b27226c26025725024623e23722e22722120d2072011f91f11eb1e41db1d31cb1c21b119d19618a18417816514414310e0f50ef0ed0e80e00c10ba0af0a90a008206f06605e04a04403703102a, 0x29329228f28627e27826f26325a25324924223b23422a22421820a2041fe1f41ee1e71de1ce1c81a41a018d1871801691481170f20e30d10ce0be0b70ac0a408507f06c06304f04703d03402c029001),
(0x26b22522422121820a2041fe1f41ee1e71de1d31cb1c21b11a419d19618a184178165117, 0x26a26926825624522620d2072011f91f11eb1e41db1ce1c81a018d187180169),
(0x26726526426326025725024924223b23422e22722121820a2041fe1f41ee1e71de1d31cb1c21b11a419d19618a18417816510e0f5, 0x26625a25324623e23722a22420d2072011f91f11eb1e41db1ce1c81a018d187180169117),
(0x22321820a2041fe1f41ee1e71de1d31cb1c21b11a419d19618a1841781651170f20e3, 0x22222120d2072011f91f11eb1e41db1ce1c81a018d18718016910e0f50ef),
(0x2092011f91f11eb1e41db1d31cb1c21b119d19618a18417816510e0f50ef0e00c10ba0af0a90a0, 0x2082072041fe1f41ee1e71de1ce1c81a41a018d1871801691170f20e30d10be0b70ac0a4085083082001),
(0x1ce1cb1c21b119d19618a1841781651170f20e30d10be0ba066063, 0x1cf1c81a41a018d18718016910e0f50ef0e00c10bc0bb),
(0x14f14411a11608308207f07807606e, 0x15014511111010907407307107006f06c001),
(0x1390d60d40b309f09e08c08705f05004f, 0x1381361350cc0b20b106005e053001),
(0x10b0fc0c00bc0b90b80b70af0a90a008206f06605e04a04403703102902802101b018, 0x1070ac0a408507f06c06304f04703d03402c02702501e01a019001),
(0x0, 0x1130cf0cd0ca0c90a2),
(0x22f22722119d19b19a1981910b90b80b70b20af0a90a008c08708206f06605e05004f, 0x22e22a2241a01991900b10ac0a408507f06c063053001),
(0x1e10af0ac0a9066063, 0x1e00c60c40c30b00ab0aa),
(0x12b0a80a709809008507f07806c06304f047044, 0x15112a0a60a50a40a009508207406f06605e04a046045001),
(0x23223103102902101b01500f00d00a, 0x3c03803703402c02501e018012),
(0x22021f21a12605c05604703d03402c026025023021, 0x21c11e11511405505205105004f04a044037031029022001),
(0x1c81b11ad15109909809504002f02501e018012001, 0x1cf1ce1cb1ac1ab0b509a09008f08c04204103f02e02d02c02902101b01500f00d00c00b00a006003),
(0x14f1071060d60ce0cd, 0x1051041010d00cb0ca),
(0x11b1130c10be0b70ac0a40a0066063, 0xc20ba0af0a90a20a1),
(0x1d41cb1c21b11a419d19618a18417816511710e0e90e70e5, 0x1d31ce1c81a018d18718016911211010f0e40e3),
(0x21d21c17e0bc0b90af066063, 0x21e1b017f0b80b70b0),
(0x2a82a529f29929228c28127b27226c26025725024924223b23422e22722120d2072011f91f11eb1e41db, 0x2a92a229c29528f28627e27826f26325a25324623e23722a22421820a2041fe1f41ee1e71de1d31cf1ce001),
(0x1c21b119d19618a18417816510e0f50ef0e00c10ba0af0a90a008206f06605e04a047, 0x1cc1cb1c81a41a018d1871801731691170f20e30d10be0b70ac0a408507f06c06304f048001),
(0x6b039, 0xa803c03a038001),
(0x25225125024924223b23422e22722120d2072011f91f11eb1e41db1d31cb1c21b119d19618a1841781651170f20e30d10c1066063, 0x24623e23722a22421820a2041fe1f41ee1e71de1ce1c81a41a018d18718016910e0f50ef0e00c2),
(0x1cc1c21b119d19618a1841781651521170f20e30d10be0b70ac0a70a5066063, 0x1cb1c81a41a018d18718016912c10e0f50ef0e00c10ba0af0a90a80a60a4),
(0xa80a709809008507f07806c06304f04703d03402c027, 0x12b12a0a60a50a40a009508207406f06605e04a044037031029025001),
(0x29329228f28627e27826f26325a25324924223b23422e22722120d2072011f91f11eb1e41db1d31cb1c21b119d19618a1841781651170f20e30d10c20c1066063, 0x29428c28127b27226c26025725024623e23722a22421820a2041fe1f41ee1e71de1ce1c81a41a018d18718016910e0f50ef0e0),
(0x21e20d2072011f91f11eb1e41db1a41641020d40d307b07207006e06c06605e04a04403703102902101b015014011010, 0x21820a2041fe1f41ee1e71de1a313d0ff0d50c90c809c08d07a06304f04703d03402c02501e01801200f001),
(0x2a92a82a529f29929228c28127b27226c26025725024f1ee1eb1e41db1020d40d302802301b015014011010, 0x2a229c29528f28627e27826f26325a2531ef1e71de1a41a313d0ff0d50c90c802602202101e01801200f001),
(0x1d41cb1b1120050043, 0x1d31ce1c81ad1ac1ab0bd0b50b40b305904d042002),
(0x27526c26025725024f1ee1eb1e41db1a41020d40d302902101b015014011010, 0x27727627427327226f26325a2531ef1e71de1a313d0ff0d50c90c809403b03303203102c02501e01801200f001),
(0x20d2072011f91f11eb1e41db1a41020d40d3014, 0x21e21820a2041fe1f41ee1e71de1a313d0ff0d50c90c8065051001),
(0x2a82a529f29929228c28127b27226c26025725024f1ee1eb1e41db1a41020d40d305d03503403102902101b015014011010, 0x2a92a229c29528f28627e27826f26325a2531ef1e71de1a313d0ff0d50c90c805b03602c02501e01801200f001),
(0x1d41d31ce1c81ad1ab04003403102f02c, 0x1cb1b11ac0b504204103f03502e02d001),
(0x1b81b41a80a10a009809008507f07806c06305b04f04703d035, 0x1b31940a30a209508207406f06605e05d04a044037036034001),
(0x1d71d61cb1c21b119d19618a1841781651170f20e30d10be0b70ac0a5066063, 0x1d91d51d41d31ce1c81a41a018d18718016910e0f50ef0e00c10ba0af0a90a70a60a4),
(0x1cb1c81ad1ab1a019d19618a18417816510e0f50ef0e00c10ba0af0a90a008206f06605e04a04404003703102f02c, 0x1cc1b11ac1a118d1871801691170f20e30d10be0b70b50ac0a408507f06c06304f04704204103f03d03402e02d001),
(0x1ce1c81c21a018d1871801691170f20e30d10be0b70ac0a408206f06a06806605e05905705204f, 0x1dd1dc1db1d31cb1b11a419d19618a18417816510e0f50ef0e00c10ba0af0a90a008b08a08507f06c063058051050001),
(0x22522422120d2072011f91f11eb1e41db1d31cb1c21b119d19618a18417816510e0f50ef0e00c10ba0af0a90a008206f06605e04a044037034, 0x22621820a2041fe1f41ee1e71de1ce1c81a41a018d1871801691170f20e30d10be0b70ac0a408507f06c06304f04703d035001),
(0x17216d16c16a16916514614414311a1160ed06e06c06605e04a04403703102a, 0x16f16e16b15a14c1111101090e80ce07607307107006304f04703d03402c029001),
(0x12d1220d50d40d302c02902101b015014011010, 0x12e0c90c802d02501e01801200f001),
(0x16115315211f11e11511409909809505c05604703d03402c02501e018012001, 0x15415109a09008f08c05505205105004f04a04403703102902101b01500f00d00c00b00a006003),
(0xd70ca07105e04f04703d03402d, 0xd60cb0b606e06204a04403703102c001),
(0x1dc1d31cb1c21bf1b119d19618a18417816510e0f50ef0e00c10ba0af0a90a0082070, 0x1db1ce1c81c11a41a018d1871801691170f20e30d10be0b70ac0a408507f06f001),
(0x3d037035034, 0x3e001),
(0x1d91ce1c81b11ab08a08708608508206f06605e04a04404003703102f02c, 0x1d31cb1ad1ac0de0dd0db0da0b508b07f06c06304f04704204103f03d03402e02d001),
(0x1a019d19b19a1981910b208c08705004703d03402c02b029, 0x1a11991900b105304f04a04403703102e001),
(0x1c61821811801781651170f20e40e00de0c10ba0af0a90a008206f06605e04a044, 0x1c716910e0f50ef0e30df0d10be0b70ac0a408507f06c06304f04703d03b038037001),
(0x7d07207006e06c06605e04a04403703102d02c, 0x7b07a06304f04703d034001),
(0x24a24924623e23722a22421820a2041fe1f41ee1e71de1db025021, 0x24b24223b23422e22722120d2072011f91f11eb1e41dc),
(0x6c06605e04a04403d, 0x6e06304f04703e001),
(0x1ce1c81ad1ab17d17c16510e0f50ef0e00c10ba0af0a90a008206f06605e04a04404003703102f02c, 0x22d2201d91d31cb1b11ac1791781691170f20e30d10be0b70b50ac0a408507f06c06304f04704204103f03d03402e02d001),
(0x1a11a019d19b19a1981910b208c08708007f06f06605e05004f, 0x1991900b108106c063053001),
(0x1dc1a41020d40d306204e01401101000f00e00d001, 0x1db1a313d0ff0d50c90c800c00b00a006003),
(0x16a16916510e0f50ef0e00c10ba0af0a90a008206f06605e04a04403e03d, 0x1170f20e30d10be0b70ac0a408507f06c06304f047001),
(0xb00af0ad066063, 0x16b14e1401340b60b50b10ae0ac),
(0x1691651430ed02a, 0x16a15a14c0e80ce),
(0x27126325a25324f1ee1eb1e41db1a41401020ff0c90b60a90a008206f06605e04a04403703102902101b015014011010, 0x27026f26c2602572501ef1e71de1a316b14e13d1340d50d40d30c80b50b10b00af0ac0a408507f06c06304f04703d03402c02501e01801200f001),
(0x25925825725324f1ee1eb1e41db1a41020ff0c90b60a90a008206f06605e04a04403703102902101b015014011010, 0x2501ef1e71de1a314013d1340d50d40d30c80b50b10b00af0ac0a408507f06c06304f04703d03402c02501e01801200f001),
(0x1931341110b60a90a008207306f066065063, 0xb50b10b00af0ac0a408507f06c064001),
(0x21b12605c05604e04703d03402c02501e01801200e00d001, 0x21a11e11511406205505205105004f04a04403703102902101b01500f00c00b00a006003),
(0x1ef, 0x1f31f0),
(0xd60d4, 0x191139138136135),
(0x2572501ee1eb1e41db1a41020d40d307106e06c06605e04a04403703102902101b015014011010, 0x26226126025a25324f1ef1e71de1a313d0ff0d50c90c807006304f04703d03402c02501e01801200f001),
(0x16916510e0f50ef0e00c10ba0af0a90a008206f06605e05305004f, 0x17416a1170f20e30d10be0b70ac0a408507f07206c063054001),
(0x4903a03803703402c02502001f, 0x3903102a02902101e001),
(0x23b23423022722119d19b19a1981910ec0ea0b208c08705004703d039036035, 0x24324223e23722f22e22a2241a01991901221210b105304f04a044037034001),
(0x1d01cf1ce1cb1c21b119d19618a18417816510e0f50ef0e00c10ba0af0a90a008206f06605e04a048047, 0x1d11c81a41a018d1871801691170f20e30d10be0b70ac0a408507f06c06304f001),
(0x1c51c21b41a81470a30a10a009809008507f07806c06304f04703d03403002e02c02b029, 0x1b91b81b31941761490a209508207406f06605e04a044037031001),
(0x24323b23423022722119d19b19a1981910b208c087050, 0x24223e23722f22e22a2241a01991900b105304f04a048047001),
(0x24b24a24924623e23722e22722120d2072011f91f11eb1e41db1d31cb1c21b119d19618a18417816510e0f50ef0e00c10ba0af0a90a008206f06605e04a04403703102f02c, 0x24d24223b23422a22421820a2041fe1f41ee1e71de1ce1c81a41a018d1871801691170f20e30d10be0b70b40ac0a408507f07e06c06304f04704003f03d03402e02d001),
(0x1ef1e71de1ce1c81a41a018d1871801691170f20e30d10be0b70ac0a408507f06c06304f04703d03402c02501e018012006, 0x1ee1eb1e41db1d31cb1c21b119d19618a18417816510e0f50ef0e00c10ba0af0a90a008206f06605e04a04403703102902101b01500f00a005004002001),
(0x2b02ae2ad2aa2a529f29929228c28127b27226c26025725024f1ee1eb1e41db1a41a3102, 0x2a82a229c29528f28627e27826f26325a2531ef1e71de19b19913d1000ff),
(0xe50e30e00c10ba0af0a90a008c08708206f06605e05004f, 0xeb0e90e40d10be0b70b30b20b10ac0a408507f06c063053001),
(0x95, 0x9d09809008f001),
(0x19a1000fb0fa05c05b03602c02501e018012006005, 0x1990ff0fd0f903503403102902101b01500f00a004002001),
(0x2ae2ad2aa2a529f29929228c28127b27226c26025725024223e23722a22421820a2041fe1f4025021, 0x2b02a82a229c29528f28627e27826f26325a25324f24323b23422e22722120d2072011f91f11ef1ee),
(0x19c19818a18417816510e0f50ef0e00c10ba0af0a90a0086085, 0x19719618d1871801691170f20e30d10be0b70ac0a4001),
(0x2ba2b62b12aa2a529f29929228c28127b27226c26025725024f1ee1eb1e41db1a41a317a15f1020d40d308708608508206f06605e04a04403703102902101b015014011010, 0x2b92b72b32af2ad2a82a229c29528f28627e27826f26325a2531ef1e71e31de17b15813d0ff0d50c90c808a07f06c06304f04703d03402c02501e01801200f001),
(0x2b62b12aa2a529f29929228c28127b27226c26025725023e23722a22421820a2041fe1f4025021, 0x2ba2b92b72b32af2ad2a82a229c29528f28627e27826f26325a25324f24824724624223b23422e22722120d2072011f91f11ef1ee),
(0x1a81a717012110d0fd0e70d10be0b70ac0a409809008507f07806c06906305204f047046044, 0x1a90fe0e30e00c10ba0af0a90a70a60a009508207406f06605e05805704a045001),
(0x2b32af2ad2a82a229c29528f28627e27826f26325a25324f1ee1eb1e41db1a40ff0e90e50e30e00c90c10ba0af0a90a008206f06605e04a04403703102902101b015014011010, 0x2b82b72b62b12aa2a529f29929228c28127b27226c2602572501ef1e71de1a313d1020e40d50d40d30d10c80be0b70ac0a408507f06c06304f04703d03402c02501e01801200f001),
(0x2b82b72b62b12aa2a529f29929228c28127b27226c26025725024f1ee1eb1e41db1a41020d40d308e08c01401101000f001, 0x2b32af2ad2a82a229c29528f28627e27826f26325a2531ef1e71de1a313d0ff0d50c90c800d00c00b00a006003),
(0xdb0da0d904f04a04403703102902101b015014011010, 0x1fd1fb0dc0d80d30c90c805504703d03402c02501e01801200f001),
(0x1b01240fb0c30ba0af0a90a008206f066062, 0x1af1301271251230c80c70c40c20c10be0b70ac0a408507f06c06305e001),
(0x0, 0x290),
(0x0, 0x315),
(0x0, 0x67),
(0x0, 0x317),
(0x0, 0x91),
(0x0, 0x319),
(0x0, 0x4),
(0x0, 0x31b),
(0x0, 0x19e),
(0x0, 0x31d),
(0x0, 0xb),
(0x0, 0x31f),
(0x0, 0x80),
(0x0, 0x321),
(0x26625a25324924223b23422e22722120d2072011f91f11eb1e41db1d31cb1c21b119d19618a1841781651170f20e30d10be0b70ac0a60a5066063, 0x26726526426326025725024623e23722a22421820a2041fe1f41ee1e71de1ce1c81a41a018d18718016910e0f50ef0e00c10ba0af0a90a4),
(0x0, 0x323),
(0x0, 0x238),
(0x0, 0x325),
(0x9a08807706605e05004f, 0x9c08707507406f06c063053001),
(0x0, 0x327),
(0x0, 0x8e08d08c),
(0x0, 0x329),
(0x1471230d50d40d307706605e04a04403703102902101b015014011010, 0x1461220c90c807507406f06c06304f04703d03402c02501e01801200f001),
(0x0, 0x32b),
(0x0, 0x2ae),
(0x0, 0x32d),
(0x0, 0x2a6),
(0x0, 0x32f),
(0x0, 0x1c3),
(0x0, 0x331),
(0x0, 0x16),
(0x0, 0x333),
(0x0, 0x27f),
(0x0, 0x1e5),
(0x0, 0x336),
(0x1230d50d40d307006e06c06605e04a04403703102902101b015014011010, 0x1471461220c90c807206304f04703d03402c02501e01801200f001),
(0x0, 0x338),
(0x7f07806c06304f04d04704103d03402c02501e018012008005001, 0x8808608508207406f06605e04a04404304203703102902101b01500f002),
(0x0, 0x33a),
(0x1ba1b91950a709809008507f07806c06305705204f047046044, 0x12c0a80a60a50a40a009508207406f06605e04a045001),
(0x1df1de1db1ce1c81c21ab19d19618a18417816510e0f50ef0e00c10ba0af0a90a008206f06605e04a04404003703102f02c, 0x1e01d31cb1b11ae1ad1ac1a41a018d1871801691170f20e30d10be0b70b50ac0a408507f06c06304f04704204103f03d03402e02d001),
(0x0, 0x33d),
(0x0, 0x1f),
(0x0, 0x33f),
(0x28428315615014f14411a11606e06c06606105f05e05805705204f, 0x1a71a614511111010907607307107006306005d051050001),
(0x0, 0x341),
(0x0, 0xbb),
(0x0, 0x343),
(0x0, 0x208),
(0x0, 0x345),
(0x0, 0x1ec),
(0x0, 0x347),
(0x17916510e0f50ef0e00c10ba0af0a90a008206f066062, 0x1781691170fb0f20e30d10be0b70ac0a408507f06c06305e001),
(0x0, 0x349),
(0x1a815014f1451160a30a10a009809008507f07807606e, 0x1b41b319415614411a1111101090a209508207407307107006f06c001),
(0x16c16a1691651430ed0d9, 0x16d16b15a14c0e80ce),
(0x0, 0x34c),
(0x25a2531ee1ed1ec025021, 0x26626426326025725024f20c1ef1eb),
(0x0, 0x34e),
(0x26426326025e25c25725024f1ee1eb1e41db1b91a41020d40d304603703102902101b015014011010, 0x26625f25a2531ef1e71de1ba1a313d0ff0d50c90c805705204504403d03402c02501e01801200f001),
(0x0, 0x350),
(0x23523423022f22e22a22419d19b19a1981910b208c087057052050047046044, 0x2362272211b91a01991900b105304f04a045001),
(0x0, 0x352),
(0x22722119d19919819111108c08707306e06c06605e05004f, 0x23623523423022f22e22a2241b71b61a019b19a19011d11c11b11a1161101090b20b1076071070063053001),
(0x0, 0x354),
(0x0, 0xa5),
(0x0, 0x356),
(0x0, 0x25b),
(0x0, 0x358),
(0x0, 0x1fa),
(0x0, 0x35a),
(0x0, 0x20b),
(0x0, 0x35c),
(0x21f21e21d21c1be0de0b90b80b70af0a90a008206f06605e04a044, 0x1bd1b017f17e0e50e40df0bc0ac0a408507f06c06304f04703d03b038037001),
(0x0, 0xf6),
(0x0, 0x35f),
(0x1151030c00bc0b90b80b70af0a90a008206f06605e05c05604f, 0x1140fc0ac0a408507f06c063055052051050001),
(0x0, 0x361),
(0x1bc0f10e80e30e00c10ba0af0a90a008206f06605e04a04403703102a, 0x1bb0e50e40d10ce0be0b70ac0a408507f06c06304f04703d03402c029001),
(0x0, 0x363),
(0x0, 0x19),
(0x0, 0x365),
(0x0, 0x1c9),
(0x0, 0x367),
(0x0, 0xf0),
(0x0, 0x369),
(0x16416313913213010d10909c09a07306e06c06605e05004f, 0x13110c087076071070063053001),
(0x0, 0x36b),
(0x0, 0x32),
(0x0, 0x36d),
(0x0, 0x222),
(0x0, 0x36f),
(0x0, 0x99),
(0x0, 0x371),
(0x0, 0x254),
(0x0, 0x373),
(0x0, 0x1e8),
(0x0, 0x375),
(0x0, 0x264),
(0x0, 0x13),
(0x0, 0x378),
(0x0, 0xd2),
(0x0, 0x37a),
(0x27627526e26025725024623e23722e22722120d2072011f91f11eb1e41db1d31cb1c21b119d19618a18417816510e0f50ef0e00c10ba0af0a90a008206f06606105f05e05805705204f, 0x26d26c26325a25324924223b23422a22421820a2041fe1f41ee1e71de1ce1c81a61a41a018d1871801691170f20e30d10be0b70ac0a408507f06c06306005d051050001),
(0x37c, 0x0),
(0x0, 0x37d),
(0x0, 0x37c),
(0x0, 0x37f),
(0x0, 0x166),
(0x0, 0x381),
(0x0, 0xe1),
(0x0, 0xa1),
(0x0, 0x384),
(0x0, 0x1a5),
(0x0, 0x386),
(0x0, 0x118),
(0x0, 0x388),
(0x0, 0x4b),
(0x0, 0x38a),
(0x0, 0x228),
(0x0, 0x38c),
(0x0, 0x202),
(0x0, 0x38e),
(0x0, 0x258),
(0x0, 0x390),
(0x1f01ef1ee1eb1e41db1d31cb1c21b119d19618a18417816513713613413310e0f50ef0e20e00d30c90c10ba0af0a90a008206f06605e04a04403703102902101b015014011010, 0x1e71de1ce1c81a41a018d1871801691351251170f20e30d90d80d10c80be0b70ac0a408507f06c06304f04703d03402c02501e01801200f001),
(0x0, 0x392),
(0xdb0d90d30c90c10ba0af0a90a008206f06605e04a04403703102902101b015014011010, 0xe20e10e00da0d80d10c80be0b70ac0a408507f06c06304f04703d03402c02501e01801200f001),
(0x0, 0x394),
(0x0, 0x1f2),
(0x0, 0x396),
(0x1eb1e41db1a41020ff0fb0f90d40d305b03503403102902101b015014011010, 0x24c24b1f31f21f11ee1e71de1a313d0fe0fd0fa0d50c90c805c03602c02501e01801200f001),
(0x0, 0x398),
(0x0, 0x18e),
(0x0, 0x39a),
(0x0, 0x1df),
(0x0, 0x39c),
(0x0, 0x188),
(0x0, 0x39e),
(0x0, 0x26d),
(0x0, 0x3a0),
(0x0, 0x251),
(0x0, 0x3a2),
(0x0, 0x22b),
(0x0, 0x3a4),
(0x0, 0xad),
(0x0, 0x3a6),
(0x0, 0x2b2),
(0x0, 0x3a8),
(0x1981911220ec0ea0b208c08705004703d039036035, 0x19a1991901210b105304f04a044037034001),
(0x0, 0x23c),
(0x0, 0x3ab),
(0x0, 0x18b),
(0x0, 0x3ad),
(0x0, 0xf3),
(0x0, 0x3af),
(0x0, 0x1b2),
(0x0, 0x3b1),
(0x0, 0x219),
(0x0, 0x3b3),
(0x0, 0x20e),
(0x0, 0x3b5),
(0x0, 0x197),
(0x0, 0x3b7),
(0x0, 0x296),
(0x0, 0x270),
(0x0, 0x261),
(0x0, 0xb8),
(0x0, 0x3bc),
(0x0, 0x24a),
(0x0, 0x3be),
(0x0, 0xaa),
(0x0, 0x3c0),
(0x0, 0x1f5),
(0x0, 0x3c2),
(0x18f0e10e00d10be0b70ac0a408a08206f06a06806605e05905705204f, 0x1900e20c10ba0af0a90a009208507f06c063058051050001),
(0x24023f23e23b23422722119d19b19a1981291051020e30e00c10ba0b20af0a90a008c08708206f06605e05004f, 0x23723022f22e22a2241a01991911901281040f10e50e40d10be0b70b10ac0a408507f06c063053001),
(0x0, 0x3c5),
(0x0, 0x3c6),
(0x1e21e010f10e0f20e30d10be0b70ac0a9066063, 0x1e30f50ef0e00c60c40c30c10ba0af0ab0aa),
(0x1ec1eb1e71de1d31cb1c21b11a419d19618a18417816510e0fc0f50ef0e00c10ba0af0a90a009d08206f06605f05e05805705204f, 0x1ed1e41db1d21ce1c81a018d1871801691170fa0f20ec0eb0e30d10be0b70ac0a409b08e08507f06c06306106005d051050001),
(0x3c9, 0x0),
(0x0, 0x3ca),
(0x0, 0x3c9),
(0x11811710e0f50ef0e00c10ba0af0a90a009d08206f06605f05e05805705204f, 0x1190fc0fa0f20ec0eb0e30d10be0b70ac0a409b08e08507f06c06306106005d051050001),
(0x0, 0x3cd),
(0x8407c07b06f06605e04a04403703102902101b01500f00b, 0x8308207f07d06c06304f04703d03402c02501e01801200a002),
(0x3cf, 0x0),
(0x0, 0x3d0),
(0x0, 0x3cf),
(0x0, 0x3d2),
(0x11d1160ed06e06c06605e04a04403703102a, 0x14414311c11b11a1111101090e80ce07607307107006304f04703d03402c029001),
(0x0, 0x3d4),
(0x25224623e23722e22722120d2072011f91f11eb1ea1e91e41db1d31cb1c71c21b119d19618a18417816512910e0f50ef0e00c10ba0af0a90a008206f06605e04d04b, 0x25125024924223b23422a22421820a2041fe1f41ee1e71de1ce1c81a41a018d1871801691170f20e30d10be0b70ac0a408507f06c06304f04c04a001),
(0x18918016f16e16c16a025021, 0x18818718417816d16b169),
(0x29729629529228c28127b27226c26025725024f1ef1e71de1d21d01cf1ce1cb1c21b11a4, 0x29828f28627e27826f26325a2531ee1eb1e41db1c8),
(0x0, 0x3d8),
(0x29729629529228c28127b27226c26025725024f1ee1eb1e41db1a41a31431411231020d50d40d30c8, 0x29828f28627e27826f26325a2531ef1e71de14213d1330ff0c9),
(0x0, 0x3da),
(0x59058052, 0x69068057003),
(0x0, 0x3dc),
(0x7306e, 0x7a07907807407107006f06c001),
(0x0, 0x3de),
(0x0, 0x3df),
(0x1a21a11a019d19618a18417816510e0f50ef0e00c10ba0af0a90a008206f06605e04a04403703102902101b01500f00a, 0x18d1871801691170f20e30d10be0b70ac0a408908507f06c06304f04703d03402c02501e01801200d),
(0x0, 0x3e1),
(0x1d51b61a8, 0x1d81b3194),
(0x0, 0x3e3),
(0x5b05a05905705205105004703d03402c02501e018012008005001, 0x5804f04a04404103703102902101b01500f002),
(0x0, 0x3e5),
(0x1520cc09909809507105e04f04703d03402c02501e018012001, 0x1531510cd0ca0b609a09008f08c06e06204a04403703102902101b01500f00d00c00b00a006003),
(0x0, 0x3e7),
(0xf40e90e70e30e00c10ba0b50b0066063, 0xf30f20ef0d10be0b70b10af),
(0x3e9, 0x0),
(0x0, 0x3ea),
(0x0, 0x3e9),
(0x0, 0x3ec),
(0x28e28127b27226c26025725024623e23722e22722120d2072011f91f11eb1e41db1d31cb1c21b119d19618a18417816513513413310e0f50ef0e20e00d30c90c10ba0af0a90a008206f06605e04a04403703102902101b015014011010, 0x28d28c28627e27826f26325a25324924223b23422a22421820a2041fe1f41ee1e71de1ce1c81a41a018d1871801691251170f20e30d90d80d10c80be0b70ac0a408507f06c06304f04703d03402c02501e01801200f001),
(0x0, 0x3ee),
(0x21320f1d71b91af1ae1a91a8025021, 0x1d11c41c31c21b81b41b31ab1aa),
(0x0, 0x3f0),
(0xd802401b015014011010, 0xd30c90c802302202101e01801200f001),
(0x25f25e, 0x25c1ba),
(0x0, 0x3f3),
(0x21a15a1260a90a008206f06605e05c05604f, 0x21c15911e1151140b60b50b10b00af0ac0a408507f06c063055052051050001),
(0x0, 0x3f5),
(0x28928828527b27226c26025725024f1ee1eb1e41db1a41020d40d305b03503403102902101b015014011010, 0x28328228127e27826f26325a2531ef1e71de1a313d0ff0f90d50c90c805c03602c02501e01801200f001),
(0x3f7, 0x0),
(0x0, 0x3f8),
(0x0, 0x3f7),
(0x28b28728628127b27226c26025725024623e23722e22722121820a2041fe1f41ee1e71de1d31cb1c21b11a419d19618a1841781651170fa0f50ef0e00c10ba0af0a90a009d08206f06605f05e05805705204f, 0x28827e27826f26325a25324924223b23422a22420d2072011f91f11eb1e41db1ce1c81a018d18718016910e0f20ec0eb0e30d10be0b70ac0a409b08e08507f06c06306106005d051050001),
(0x0, 0x3fb),
(0x0, 0x273),
(0x0, 0x3fd),
(0x1761740fa0f905305004703d035, 0x17510107205c05b05404f04a044037036034001),
(0x0, 0x3ff),
(0x18617816510e0f50ef0e00c10ba0af0a90a008206f06605e04a04403703102902101b015011010, 0x1851841801691170f20e30d10be0b70ac0a408507f06c06304f04703d03402c02501e01801401200f001),
(0x401, 0x0),
(0x0, 0x402),
(0x0, 0x401),
(0x0, 0x404),
(0x27927827226c26025725024f1ee1eb1e41db1b31a4, 0x27a26f26325a2531ef1e71de1b21b1),
(0x0, 0x406),
(0x26025725024623e23722e22722120d2072011f91f11eb1e41db1d31cb1b119d19618a18417816511410e0f50ef0e00c10ba0af0a90a008206f06605e05c05604f, 0x26e26d26c26325a25324924223b23422a22421820a2041fe1f41ee1e71de1ce1c81c21a41a018d1871801691191170f20e30d10be0b70ac0a408507f06c063055052051050001),
(0x0, 0x408),
(0x27426c26025725024f1ee1eb1e41db1a41020d30c90a201a014011010, 0x27327226f26325a2531ef1e71de1a313d0ff0d50d40c809301701601501200f001),
(0x40a, 0x0),
(0x0, 0x40b),
(0x0, 0x40a),
(0x0, 0x40d),
(0x27526f26c066063, 0x27a27927827627226e26d),
(0x0, 0x40f),
(0x22822722420d2072032011f91f11eb1e41db1d31cb1c21b11a018d18718016915a10e0f50ef0ed0e80e00c10ba0af0a90a008206f06605e04a04403703102a, 0x22922121820a2041fe1f41ee1e71de1ce1c81a419d19618a18417816515b14c1431170f20e30d10ce0be0b70ac0a408507f06c06304f04703d03402c029001),
(0x0, 0x411),
(0x0, 0x27c),
(0x0, 0x413),
(0x0, 0x279),
(0x0, 0x415),
(0x244, 0x245),
(0x0, 0x417),
(0x2101d71b41a819b1940ff0fb0f90a10a009809008507f07806c06304f04703d035, 0x21120f1d11c41c31c21b91b81b31991000fd0fa0a30a209508207406f06605e05c05b04a044037036034001),
(0x0, 0x419),
(0x0, 0x7),
(0x0, 0x41b),
(0x0, 0x2a0),
(0x0, 0x41d),
(0x0, 0x293),
(0x0, 0x41f),
(0x0, 0x29d),
(0x0, 0x421),
(0x13b13a0ff0ee0ed0e40e30e00c90c10ba0af0a90a008206f06605e04a04403703102902101b015014011010, 0x1241031020d50d40d30d10c80be0b70ac0a408507f06c06304f04703d03402c02501e01801200f001),
(0x0, 0x423),
(0x0, 0x28d),
(0x0, 0x425),
(0x0, 0x2a3),
(0x0, 0x427),
(0x0, 0x29a),
(0x0, 0x429),
(0x0, 0x205),
(0x0, 0x42b),
(0x0, 0x96),
(0x0, 0x42d),
(0x0, 0x1ff),
(0x0, 0x42f),
(0x2011f91f11eb1e41db1d31cb1c21b119d19618a18417816510e1031020ff0f50ef0e00c90c10ba0af0a90a008206f06605e04a04403703102902101b015014011010, 0x2092082072041fe1f41ee1e71de1ce1c81a41a018d1871801691170f20e30d50d40d30d10c80be0b70ac0a408507f06c06304f04703d03402c02501e01801200f001),
(0x0, 0x431),
(0x1cf1ce1cb1c21b119d19618a18417816510e0f50ef0e00c90c10ba0af0a90a008206f06605e04a04403703102902101b015014011010, 0x1d21d01c81a41a018d1871801691170ff0f20e30d50d40d30d10c80be0b70ac0a408507f06c06304f04703d03402c02501e01801200f001),
(0x0, 0x433),
(0x1a619d19618a18417816510e0f50ef0e00c10ba0af0a90a008206f06605f05e05805705204f, 0x1a51a41a018d1871801691170f20e30d10be0b70ac0a409e09d09b08e08507f06c06306106005d051050001),
(0x0, 0x435),
(0x0, 0xbf),
(0x0, 0x437),
(0x0, 0x79),
(0x0, 0x439),
(0x116, 0x11b11a111110001),
(0x0, 0x43b),
(0x0, 0x43c),
(0x23a23823723423022722119d19b19a19819112c12b0ce0c90b208c08705004703d03402c02501e01a018015, 0x23922f22e22a2241a01991900d00cd0ca0b10a209305304f04a04403703102902101b017016001),
(0x0, 0x43e),
(0x7006f06c06304f048, 0x1c01bf06605e04a049047001),
(0x0, 0x440),
(0x15515315112b0a80a709809008507f07806c06304f04703d03402e02c02b029, 0x12a0a60a50a40a009508207406f06605e04a044037031030001),
(0x0, 0x442),
(0x0, 0x235),
(0x0, 0x444),
(0x1d91d71d51d01cb1c21b11a419d19618a18417816510e0f50ef0eb0e00c10ba0af0a90a009d08206f06605f05e05805705204f, 0x1da1d61d41d31ce1c81a018d18718016911c1170f20e30d10be0b70ac0a409b08e08507f06c06306106005d051050001),
(0x0, 0x446),
(0x2321d71b41a81480a30a10a009809008507f07806c06304f04703d03402c02501f, 0x23123021621521020f1d11c41c31c21b91b81b31940a209508207406f06605e04a04403703102902102001e001),
(0x0, 0x448),
(0x2052042011f91f11eb1e41db1d31cb1c21b119d19618a18417816510e0f90f70f20e7066063, 0x2061fe1f41ee1e71de1ce1c81a41a018d1871801691170f50ef0ea0e90e3),
(0x0, 0x44a),
(0x15715212c0a80a70a309809008507f07806c06304f04703d03402c02501e018013, 0x1540a60a50a40a009508207406f06605e04a04403a03703102902101b015014012001),
(0x0, 0x44c),
(0x0, 0x6b069),
(0x0, 0x44e),
(0x0, 0x10f),
(0x28027f27e27b27226c26025725024623e23722e22722121820a2041fe1f41ee1e71de1d31d21cb1c21b11a419d19618a18417816510e0fc0f50ef0e00c10ba0af0a90a009d08206f06605f05e05805705204f, 0x27826f26325a25324924223b23422a22420d2072011f91f11eb1e41db1ce1c81a018d1871801691170fa0f20ec0eb0e30d10be0b70ac0a409b08e08507f06c06306106005d051050001),
(0x0, 0x451),
(0x1121050d60cf, 0x11010f10e1041010cd0cb0ca),
(0x0, 0x453),
(0xb10a90a008208106f06e066, 0xb00af0ac0a408507f06c06306205e001),
(0x0, 0x455),
(0x1c007006f06c06305805204f047046044, 0x1bf06605e05704a045001),
(0x0, 0x457),
(0x1e01df1de1db1d31cb1c21b119d19618a1841781651170f20e30d10c30be0b70ac0a9066063, 0x1ce1c81a41a018d18718016910e0f50ef0e00c10ba0af0ab0aa),
(0x0, 0x459),
(0x23b23422e22722120d2072011f91f11eb1e41db1d81d51d31cb1c21b61b119d19618a1841781651170f20e30d10be0b70ac0a40a20a0066063, 0x24424324223e23722a22421820a2041fe1f41ee1e71de1ce1c81b31a81a41a019418d18718016910e0f50ef0e00c10ba0af0a90a30a1),
(0x1d61d51b31a81941530a30a2098, 0x1b61541521510a10a009a099001),
(0x27526c26025725024f1ef1e71de1a41020d40d306905805704603703102902101b015014011010, 0x27727627427327226f26325a2531ee1eb1e41db1a317013d0ff0d50c90c80a70a605204504403d03402c02501e01801200f001),
(0x0, 0x45d),
(0x17e17a15f158093, 0x17d09409208a),
(0x45f, 0x0),
(0x0, 0x460),
(0x0, 0x45f),
(0x0, 0x462),
(0x18c18417816510e0f50ef0e00c10ba0af0a90a008206f06605e04a04403703102902101b015010, 0x18b18a18718016911710a0f20e30d10be0b70ac0a408507f06c06304f04703d03402c02501e01801201100f001),
(0x0, 0x464),
(0x465, 0x0),
(0x0, 0x466),
(0x2122112101d71b41a816e16d0a30a10a009809008507f07807606e, 0x20f1d11c41c31c21b91b81b31941161111101090a209508207407307107006f06c001),
(0x0, 0x468),
(0x469, 0x0),
(0x0, 0x46a),
(0x27d27226c26025725024f1ee1eb1e41db1a41020d40d30a803803102902101b015014011010, 0x27c27b27826f26325a2531ef1e71de1a313d0ff0d50c90c806b03c03703402c02501e01801200f001),
(0x0, 0x46c),
(0x16e1101090dd0cc0ca07606c066, 0x16d1161110cd0b6073071),
(0x0, 0x46e),
(0x26426326025725024623e23722e22722121820a2041fe1f41ee1e71de1ce1c81c21a419d19618a18417816816515e13b13913213010e0f50ef0e00c10ba0af0a90a009c09a08206f06605e05004f, 0x26525e25d25a25324924223b23422a22420d2072011f91f11eb1e41db1d31cb1b11a018d18718016914b14213a1311170f20e30d10be0b70ac0a408708507f06c063053001),
(0x0, 0x470),
(0x0, 0x1c),
(0x0, 0x472),
(0x23f23e23b2342302272211aa1a719d19b19a1981911700b208c087069052050047046044, 0x24124023722f22e22a2241a91a81a01991900b10a70a605805705304f04a045001),
(0x0, 0x474),
(0x1fb1411230db0da0d90c8, 0x1fc1431421330dc0d80d30c9),
(0x0, 0x476),
(0x1b51b418a18417816514f1171071051040f50ef0e00ca0c10ba0af0a90a008207106f066, 0x19819719618d18718016915010e1061010f20e30d60d10cb0be0b70b60ac0a408507f06e06c06306205e001),
(0x0, 0x478),
(0x15512b1290ce0c904d04b04a04703d03402c02501e01a018015, 0x1ea1e91c712c0d00cd0ca0a209304c04403703102902101b017016001),
(0x0, 0x47a),
(0x19f19919819114411a11108c08707306e06c06605e05004f, 0x19e19d19b19a19014f1451161101090b20b1076071070063053001),
(0x0, 0x47c),
(0x28928228127e278272066063, 0x28828528327b273),
(0x0, 0x47e),
(0x0, 0x2ab),
(0x0, 0x480),
(0x0, 0x23f),
(0x0, 0x482),
(0x9b08e061, 0x9e09d),
(0x17216f16d16c16a1691651430ed, 0x16e16b15a14c0e8),
(0x0, 0x485),
(0x1bc0ed0e80e40e30e00c10ba0af0a90a008206f06605e04a04403703102a, 0x1bb0d10ce0be0b70ac0a408507f06c06304f04703d03402c029001),
(0x0, 0x487),
(0x13f13e13c13812e12d1220d60d50d4, 0x13d136135001),
(0x0, 0x489),
(0x13d13c1380ee0d60d409f09e05f05a05705204f, 0x1361350d00cc06005e05b059058051050001),
(0x48b, 0x0),
(0x0, 0x48b),
(0x0, 0x48d),
(0x0, 0x64),
(0x0, 0x48f),
(0x0, 0x10),
(0x0, 0x491),
(0x0, 0x45),
(0x0, 0x493),
(0x0, 0x22),
(0x0, 0x495),
(0x1c11bf07006f06c06306005f05e, 0x66001),
(0x0, 0x497),
(0x11a11606e06c06605e04a04403703103002e02c, 0x14614411111010907607307107006304f04703d03403302d001),
(0x0, 0x499),
(0x1dc1db1d31cb1c21b11a419d19618a1841781651611170f50ef0ec0e00c10ba0af0a90a009d08206f06605f05e05805705204f, 0x1dd1ce1c81a018d18718016910e0f20eb0e30d10be0b70ac0a409b08e08507f06c06306106005d051050001),
(0x0, 0x49b),
(0x17c1651170f20e30d10be0bc0ba066063, 0x17917816910e0f50ef0e00c10bd0bb),
(0x0, 0x49d),
(0x16012e0c00bc0b90b80b70b50af0a90a008206f06605e04a04404003703102f02c, 0x15f1030fc0ac0a408507f06c06304f04704204103f03d03402e02d001),
(0x0, 0x49f),
(0xfe0fd0e70d40d10be0b70ac0a409f09e09809008507f07806c06305f05e, 0xe30e00cc0c10ba0af0a90a009508207406f066060001),
(0x0, 0x4a1),
(0x1271081070fc0e20d30c90c00bc0b90b80b70af0a90a008206f06605e04a04403703102902101b015014011010, 0x14b14a1250d90d80c80ac0a408507f06c06304f04703d03402c02501e01801200f001),
(0x0, 0x4a3),
(0x23e23722e22722120d2072011f91f11eb1e41db1d31cb1c21b119d19618a18417816510e10c0f50ef0e00c10ba0af0a90a008207b06f06605e04a04403703102902101b01500f00b, 0x24824724624223b23422a22421820a2041fe1f41ee1e71de1ce1c81a41a018d18718016911d1170f20e30d10be0b70ac0a408507f07c06c06304f04703d03402c02501e01801200a002),
(0x0, 0x4a5),
(0xae0a4098090085081080, 0xad0ac0a90a009508207f001),
(0x0, 0x4a7),
(0x24c1eb1e41db1a41211020ec0ea0d40d303903603503403102902101b015014011010, 0x24b1f31f21f11ee1e71de1a313d0ff0d50c90c802c02501e01801200f001),
(0x0, 0x4a9),
(0x25324924223b23422e22722120d2072011f91f11eb1e41db1d31cb1c21b119d19618a1841781651170f20e30d10c40be0b70ac0a9066063, 0x25d25b25a25725024623e23722a22421820a2041fe1f41ee1e71de1ce1c81a41a018d18718016914e10e0f50ef0e00c50c30c10ba0af0ab0aa),
(0x0, 0x4ab),
(0x0, 0x185),
(0x0, 0x4ad),
(0x0, 0x181),
(0x0, 0x4af),
(0x0, 0x75),
(0x0, 0x4b1),
(0x2622572501ee1eb1e41db1a41020d40d307606e06c06605e04a04403703102902101b015014011010, 0x26126025a25324f1ef1e71de1a316314d13d0ff0d50c90c807307107006304f04703d03402c02501e01801200f001),
(0x0, 0x4b3),
(0x0, 0x282),
(0x0, 0x4b5),
(0x0, 0x287),
(0x19b19a, 0x0),
(0x0, 0x4b8),
(0x0, 0x2b4),
(0x29128127b27226c26025725024623e23722e22722121820a2041fe1f41ee1e71de1d31cb1c21b11a419d19618a18417816510e0f50ef0e00c10ba0af0a90a008607f07806c06304f04703d03402c02501e018012001, 0x28e28d28c28627e27826f26325a25324924223b23422a22420d2072011f91f11eb1e41db1ce1c81a018d1871801691170f20e30d10be0b70ac0a409209109008f08c08708207406f06605e04a04403703102902101b01500f00d00c00b00a006003),
(0x28127b27226c26025725024623e23722e22722121820a2041fe1f41ee1e71e31de1d31cb1c21b11a419d19618a18417b17816515f10e0f50ef0e00c10ba0af0a90a008708607f07806c06305a04f04703d03402c02501e01801201100c001, 0x29128e28d28c28627e27826f26325a25324924223b23422a22420d2072011f91f11eb1e41db1ce1c81a018d18718017a1691581170f20e30d10be0b70ac0a408a08207406f06605e04a04403703102902101b01500f00b00a006003),
(0x23d23c23b23722e22722120d2072011f91f11eb1e41db1d31cb1c21b119d19618a18417816512a11910e1040cb0c30ba0af0a90a008207106f066, 0x23a23422a22421820a2041fe1f41ee1e71de1ce1c81a41a018d1871801691241231181051010d60ca0c80c70c40c20c10be0b70b60ac0a408507f06e06c06306205e001),
(0x0, 0x4bd),
(0x1ab1aa1a91a81a717e1700bc0ac0a70a60a408f08206f06906605e05204a04603d03402c02501e018012001, 0x17f0b90b80b70af0a90a008c08507f06c06305805704f04704503703102902101b01500f00d00c00b00a006003),
(0x0, 0x4bf),
(0x14a14913d10c1020d40d307c07b01401101000f00b00a008007006003002001, 0x1080ff0d50c90c8017),
(0x0, 0x4c1),
(0x1d91d51cb1c21b11a018d18718017d1791651430ed03b02a, 0x1da1d71d61d41d31ce1c81a419d19618a18417c16915a14c0e80ce03303203102c029001),
(0x0, 0x4c3),
(0x1e61db1d31cb1c21b119d19618a18417816510e0f50ef0e00c10ba0af0a90a008207a07207006f06e06304f04703d03402c029, 0x1e51e41de1ce1c81a41a018d1871801691170f20e30d10be0b70ac0a408507f07c06605e04a04403703102b001),
(0x0, 0x4c5),
(0x27826f26325a25324f1ee1eb1e41db1a413d11e1020ff0c909709309208a06a06805705504603703102902101b015014011010, 0x27f27e27b27226c2602572502061ef1e71de1a312011f1151140d50d40d30c809405c05905805604504403d03402c02501e01801200f001),
(0x23022f22e22a22419d19b19a19819111e1151140ea0e90d10be0b70b20ac0a409809008c08708507f07806c06305c05505305104f04704103d03402c02501e018012008005001, 0x2272211a019919012011f0f90f70e70e30e00c10ba0b10af0a90a009508207406f06605e05605204d04a04404304203703102902101b01500f002),
(0x0, 0x4c8),
(0x22722119d19919819117208c08707207006e06c06605e05004f, 0x23223122f22e22a2241a019b19a19011e0b20b10ae07d07b07a063053001),
(0x0, 0x4ca),
(0xbc0b90b80b70af0a90a008d08207006f06305405004f04704103d03402c02501e018012008005001, 0xc00ac0a408507f07b07a07206e06605e05304d04a04404304203703102902101b01500f002),
(0x5c03503403102f02901e018017015, 0x5b03602c02502402302201b016001),
(0x0, 0x4cd),
(0x6805904f04704103d03402c02501e018012008005001, 0xb306706606305f05004d04a04404304203703102902101b01500f002),
(0x0, 0x4cf),
(0x10b0fc0c00bc0b90b80b70af0a90a008b08a08708607f07806c06305f05e, 0x1070ac0a409f09e08207406f066060001),
(0x23923022f22e22a22419d19b19a19119017016e16d16c16a1691651430ed0b208c08705305205104102a02902501e018012008005001, 0x23a2382372342272211a019919816b15a14c0e80ce0b105704d04304202101b01500f002),
(0x0, 0x4d2),
(0x2ae2ad2aa2a229c29528f28627e27826f26325a25324f1ee1eb1e41db1a41020ff0c90c40c30ba0af0a90a008206f06605e04a04403703102902101b015014011010, 0x2a82a629f29929228c28127b27226c2602572501ef1e71de1a316013d0d50d40d30c80c60c20c10be0b70ac0a408507f06c06304f04703d03402c02501e01801200f001),
(0x0, 0x4d4),
(0x1d51b30a10a009809008507f07806c06304f04703d03402c02101b01a018, 0x1d61b61a81940a30a209508207406f06605e04a04403703102902602401e01d019001),
(0x0, 0x4d6),
(0x3102902602001e01801200a006, 0x3903803703402c02101b01701500f008007001),
(0x0, 0x4d8),
(0x22017d17c16512712410e0f50ef0e00c40be0b70ac0a409809008507f07806c06304f04704304103d03402c02501e018012008005001, 0x1791781691251231170f20e30d10c80c70c30c20ba0af0a90a009508207406f06605e04a04404203703102902101b01500f002),
(0x0, 0x4da),
(0x1360d60d409f09e05f04a04904803e, 0x15c1351310cc06005e04f04c04403f03d001),
(0x0, 0x4dc),
(0x25f25e25d16815e14b14213b1341330e20b609c09a07105e05004a04403703102902101b015014011010, 0x17113a1391321311301250d90d80d30c90c808706e06205304703d03402c02501e01801200f001),
(0x0, 0x4de),
(0x1d81b31ae1a91a8025021, 0x1d61b61af1ab1aa),
(0x1fa1f91f41ee1e71de1d31cb1c91b11ab0db08a08708608508206f06605e04a04404003703102f02c, 0x1fd1fb1f11eb1e41db1ce1cd1ca1ad1ac0da0b508b07f06c06304f04704204103f03d03402e02d001),
(0x0, 0x4e1),
(0x1cd1c91c81c21b119d19618a18417816515b13110e0f50ef0e00c10ba0af0a90a008206f06605e04a04904803f03e, 0x1ca1be1a41a018d1871801691170f20e30d10be0b70ac0a408507f06c06304f04c04403d001),
(0x0, 0x4e3),
(0x2122112101d71b415b15a0ed0e80dd0ce0cd0cc0a30a10a009809008507f07807106c06304a04403703102a, 0x20f1d11c41c31c21b91b81b31a819415c14c1430ca0b60a209508207406f06e06606204f04703d03402c029001),
(0x0, 0x4e5),
(0x15014f1391320fc0c00bc0b90b80b70af0a90a009c09a08206f06605e05004f, 0x1631311300ac0a408708507f06c063053001),
(0x2ac2a92a82a529f29929228c28127b27226c26025725024624023e23722a22421820a2042001fe1f41ee1e71de1ce1c81c21a41a018d18718016915b13110e0f50ef0e00de0dd0c10ba0af0a90a008a08708607f07806c06304f049048, 0x2a229c29528f28627e27826f26325a25324924223b23422e22722120d2072011f91f11eb1e41db1d31cb1b119d19618a18417816c1651170f20e30df0db0da0d10be0b70ac0a408b08207406f06605e04c04a047001),
(0x0, 0x4e8),
(0x14e14d12b0ce0c90b60a90a20a008206f06e06304f04703d03402c02501e01a018015, 0x15514013412c0d00cd0ca0b50b10b00af0ac0a409308507f07607307107006605e04a04403703102902101b017016001),
(0x1b51b419518a18417816511111010e0f50ef0e00ce0c90c10ba0af0a90a20a008207606f06e06304f04703d03402c02501e01a018015, 0x19819719619419319218d18718016912b1171090f20e30d10d00cd0ca0be0b70ac0a409308507f07307107006605e04a04403703102902101b017016001),
(0x0, 0x4eb),
(0x1ca1bb15c15a0ed0d30d20d10c10ba0af0a90a009c09a08206f06605e05004f, 0x15d15b14c1431300e70be0b70ac0a408708507f06c063053001),
(0x0, 0x4ed),
(0xca09c09a07106205e05a05905705305205104f04704103d03402c02501e018012008005001, 0x1ca1300ee0d70d60d00cb0b608706e05b05804d04a04404304203703102902101b01500f002),
(0x0, 0x4ef),
(0x1a11a019d19618a1841781651170f50ef0e00d70c10ba0af0a90a008206f06606105e05504703d039036035, 0x1a31a218d18718016910e0f20ea0e30d10be0b70ac0a408507f06c06305604a044037034001),
(0x0, 0x4f1),
(0x1a31a11a019d19618a1841781651170fa0f90f50ef0e00c10ba0af0a90a008206f06605e05504703d035, 0x1a218d18718016910e1010f20e30d70d10be0b70ac0a408507f06c06306105c05b05604a044037036034001),
(0x0, 0x4f3),
(0x26525a25625324623e23722a2262211a019b19a19819117816510e0f50ef0e00c10ba0b20af0a90a008c08708206f06605e05004f, 0x26826626426326025725024924524223b23422e22722519d1991901861851841801691170f20e30d10be0b70b10ac0a408507f06c063053001),
(0x0, 0x4f5),
(0x21921820d2072011f91f11eb1e41db1d31cb1c21b119d19618a1841781651331231170f20e80e70e30c80c70c30c2066063, 0x21a21220a2041fe1f41ee1e71de1ce1c81a41a018d18718016915d14110e0f50ef0e00d30d20c40c1),
(0x0, 0x4f7),
(0x24516a16916514310c1040ed0d60ca0b607c07b07106205e04f04703d03402c02a02101b01500f00b, 0x2441aa16b15a14c11d1010e80ce0cb06e04a04403703102501e01801200a002),
(0x0, 0x4f9),
(0x26025724924223b23422e22722120d2072011f91f11eb1e41db1d31cb1c21b119d19618a18417816515112a1170f20e30d10be0b70ac0a80a70a5066063, 0x26d26c26325a25325124623e23722a22421820a2041fe1f41ee1e71de1ce1c81a41a018d18918718016915515312b10e0f50ef0e00c10ba0af0a90a60a4),
(0x0, 0x4fb),
(0x23e23722f22e22a22120d2072011f91f11eb1e41db1d31cb1c21b119d19618a18417816510e0f50ef0e00c10ba0af0a90a008206f06605e04a04403703102b, 0x24724624223b23423022722521820a2041fe1f41ee1e71de1ce1c81a41a018d1871801691170f20e30d10be0b70ac0a408507f06c06304f04703d03402c02a029001),
(0x0, 0x4fd),
(0x18618316e16d16c16a16916515315112b0ed0e80ce0a80a609509409308a08507f07806c06a06806305905705204a04403703102a, 0x18918217d17016b15a15514c14312a0a70a50a40a009809209008207406f06605e05805105004703d03402c029001),
(0x0, 0x4ff),
(0x2b22b12af2ad2a82a229c29528f28627e27826f26325a2531ef1e71de1a314d13d1090ff0e80d50ce0c90c802a02101b01701500a006, 0x2aa2a529f29929228c28127b27226c26025725024f1ee1eb1e41db1a414c1431081020ed0d40d302902501e018014012011010008007001),
(0x0, 0x501),
(0x13a0e209c09a05c05505305104d04101401000f008005001, 0x13913313213113012f12612511e1151140d90d80d30c90c8087056052043042011002),
(0x0, 0x503),
(0x25d25b25a2531f31ef025021, 0x25825024f1f0),
(0x0, 0x505),
(0x28b08a06805905705204703d03402c02702501e01d018015, 0x1b709f09309206a05805105004f04a04403703102902101b017016001),
(0x1e81e71e41db1ce1c81c21a018d18718016911210e0f50ef0e00cb0ca0c90c10ba0af0a90a20a008206f06a06605e04a04403703102902301e01a018015, 0x1e91de1d31cb1b11a419d19618a18417817116f1651170f20e30d10be0b70b20ac0a409308507f06d06c06304f04703d03402c02802602502201b017016001),
(0x29629529228c28127b272270263260066063, 0x28f28627e27826c261),
(0x28228127e27826f26325a2531ee1eb1e41db1a413d0ff047044, 0x28a28828528327b27226c26025725024f1ef1e71de1a31020d5),
(0x0, 0x50a),
(0x24223b23423022722119d19b19a19819113c1000b208c08608508207206f06605e05305004f, 0x24a24924623e23722f22e22a2241a01991900b109a07f06c063054001),
(0x2b52b22b12ad2a82a229c29528f28627e27826f26325a25324624523e23722a22622119d19b19a19819113a0ee0ed0e40e30e00c10ba0b20af0a90a008c08708206f06605e05004f, 0x2af2aa2a529f29929228c28127b27226c26025725024c24924223b23422e2272251a019919013b0d10be0b70b10ac0a408507f06c063053001),
(0x0, 0x50d),
(0x19314010d0fd0e70d10c50c30be0b70ac0aa0a008207306f066065063, 0x1f81f61211110fe0e30e00c40c10ba0af0ab0a408507f06c064001),
(0x0, 0x50f),
(0x18918818718417816515315210e0f50ef0e00c10ba0af0a90a30a009008206f06605e04a04403703102902101b015013001, 0x1801691611541511170f20e30d10be0b70ac0a409a09909809508f08c08507f06c06304f04703d03a03402c02501e01801400f00d00c00b00a006003),
(0x0, 0x511),
(0x17a17917816915a14c0e80ce08106204a04403703102501e01801200c00a008006, 0x1651430ed06e05e04f04703d03402c02a02101b01500f00e007001),
(0x2801d11c41b41a80b40a30a10a009809008508407f07806c06304f04d04b04403703102f02c, 0x1c31c21b91b81b31940a209508207e07406f06605e04e04c04704003f03d03402e02d001),
(0x0, 0x514),
(0x25622522421320e20d20a2041fe1f41ee1e71de1d31cb1c21b11a41a0, 0x24522622322221420f2072011f91f11eb1e41db1ce1c8),
(0x0, 0x516),
(0x2332311730e50df03d03c03102902101b01500f00d00a, 0x2320e60e40de04804704403b03803402c02501e018012),
(0x518, 0x0),
(0x0, 0x519),
(0x0, 0x518),
(0x0, 0x51b),
(0x23920c1ed1ec1eb1e71de1d31cb1c21b11a419d19618a18417816511410e0f50ef0e00c10ba0af0a90a008a08708607f07806c06a06304f04703d03402c025023021, 0x2361e41db1ce1c81a018d1871801691581171151131120f20e30d10be0b70b20ac0a408207406f06d06605e04a044037031029028026022001),
(0x0, 0x51d),
(0xd906d06b06305905705205104a04403703102902101b015014011010, 0xdc0db0da0d80d30c90c806c06906806605e05805004703d03402c02501e01801200f001),
(0x0, 0x51f),
(0x10907707107006305004f04704103d03402c02501e018012008005001, 0x10d10c08908807607507407306f06e06605e05405304d04a04404304203703102902101b01500f002),
(0x0, 0x521),
(0x1c41bf1bd1b81b711b1111050d60cb0b608d07b07a070, 0x1bb1b619f16411d11c11a11610f10e1041010ca09c07207106e003),
(0x0, 0x523),
(0x1080fc0c90c00bc0b90b80b70af0a90a20a008206f06605e04a04403703603502c02501e01a018015, 0x1070d90ce0cd0ca0ac0a409308507f06c06304f04703d03903102902101b017016001),
(0x0, 0x525),
(0xb506505104a04404003703102f02c, 0x15f06406305e05004704204103f03d03402e02d001),
(0x0, 0x527),
(0x2b02aa2a529f29929228c28127b27226c26025725024924223b23623422e22722121820c20a2041fe1f41ee1ed1ec1e41db1a41020d40d301d015014011010, 0x2af2ad2a82a72a229c29528f28627e27826f26325a25324623e23722a22420d2072011f91f11e71de1a313d0ff0d50c90c801c01b01801200f001),
(0x0, 0x529),
(0x17717408f08e06d06306105f05805705405205104f04704103d03402c02501e018012008005001, 0x17617507206c06606005e05d05304d04a04404304203703102902101b01500f002),
(0x0, 0x52b),
(0x29028f28c28127b27226c26025725024f1ef1e71de1a419c1020d40d305505104703d03402c02501e01801401201000b, 0x29128627e27826f26325a2531ee1eb1e41db1a317b13d0ff0d50c90c807b05205004f04a04403703102902101b01501100a002),
(0x0, 0x52d),
(0x29128627e27826f26325a25324f1ee1eb1e41db1a417b13d1020ff0c90c00b70ac0a409809008507f07b07806c06304f04703d03402c02501e01801401201000b, 0x29028f28c28127b27226c2602572501ef1e71de1a30d50d40d30c80bf0be0ba0af0a90a009508207406f06605e04a04403703102902101b01501100a002),
(0x52f, 0x0),
(0x0, 0x52f),
(0x0, 0x531),
(0x2ac2a529f29929228c28127b27226c26025725022d22b22a2272211ef1e71de1cc1cb1c81ad1ab1a41a319d19b19a1981911020d50d40d30b50b208c08705004704003d03402f02902101b015014011010, 0x2ab2aa2a82a229c29528f28627e27826f26325a25324f22c2241ee1eb1e41db1cd1b11ac1a019919013d0ff0c90c80b105304f04a04404204103f03703102e02d02501e01801200f001),
(0x0, 0x533),
(0x1f91f11eb1e41db1d31cb1ca1c91ad1ab040, 0x2032022011fe1f41ee1e71de1ce1b11ac15c0b504204103f001),
(0x0, 0x535),
(0x2091ed1d011c1010eb0e90d10ca0be0b70ac0a409809008507f07807106c06306005805705204f, 0xea0e70e30e00d60cb0c10ba0b60af0a90a009d09b09508e08207406f06e06606206105f05d051050001),
(0x537, 0x0),
(0x0, 0x537),
(0x1101090df0de0cc0ca07606c066, 0x16d1161110cd0b6073071),
(0x0, 0x53a),
(0x0, 0x53b),
(0x0, 0x53c),
(0x25e25c24f24d24223b23422a22420d2072011f91f11eb1e41db1d31cb1c21b91b11a018d1871821781651430ed05705204603703102a, 0x24b24a24924623e23722e22722121820a2041fe1f41ee1e71de1ce1c81ba1a419d19618a18418318116915a14c0e80ce04504403d03402c029001),
(0x0, 0x53e),
(0x2831fd15615014f14411a1160d906e06c06605e04a04403703102902101b015014011010, 0x28426b26a1fb1451111101090dc0db0da0d80d30c90c807607307107006304f04703d03402c02501e01801200f001),
(0x0, 0x540),
(0x1fd1fc1f11eb1e41db1d31cb1c21b11ac19d19618a18417816510e0f50ef0e00c60c40c30be0b70ac0a60a409809008507f07806c06906305204f047046044, 0x1fb1fa1f91f41ee1e71de1ce1c81a41a018d1871801691170f20e30d10c20ba0af0a90a009508207406f06605e05805704a045001),
(0x0, 0x542),
(0x1be1b91ac15b1310c60c40c30ba0af0a90a008206f06605e05705204a049048046044, 0x25c1fc1ba0c20c10be0b70ac0a408507f06c06304f04c045001),
(0x0, 0x544),
(0x1f41ee1e71de1a40de0d40d303703402c02a02101b015014011010, 0x2001ff1fe1f91f11eb1e41db1be1bd1a313d1020ff0ed0e80e50e40df0d50ce0c90c803b03803102501e01801200f001),
(0x0, 0x546),
(0x3601d01901801500f00d008007006003002001, 0x4603c02402302001a01701200a),
(0x0, 0x548),
(0x6005705204f, 0x5e05a059058051050001),
(0x0, 0x54a),
(0xcc0ca06e04a04604403703102902302101b01500f00d008007006003002001, 0xcf0b607106205e04f04703d03c03402c02502001e01801701200a),
(0x0, 0x54c),
(0x1fb0dc0db0da0d80d30c90c802d02c02902101b01501100e00c00a008006, 0x2691fd17f0d903303002e02501e018014012010007001),
(0x0, 0x54e),
(0x1e91c71c21b31a81631321311301290a30a10a009c09809008507f07806c06305304d04b, 0x1dd1c61c51b91b81b41941641390a209a09508708207406f06605e05004c04a001),
(0x0, 0x550),
(0x2a429c29528f28627e27826f26325a25324f21520f1ee1eb1e41db1d71b41a41a319919819113d1020ff0d50c90b20a30a10a009809008c08708507f07806c06305004a04403703102902101b015014011010, 0x2a32a229f29929228c28127b27226c26025725525024d2101ef1e71de1d11c41c31c21b91b81b31a81941900d40d30c80b10a209508207406f06605e05304703d03402c02501e01801200f001),
(0x0, 0x552),
(0x23323117e1480b90b80b70af0a90a008207e07806c06304f04703d03402c02501f, 0x2300bc0ac0a408507f07406605e04a04403703102902102001e001),
(0x0, 0x554),
(0x17714709b09a09909809508d07b07207006e06c06605e04a04403703103002e02b02501e018012001, 0x14909c09008f08c07a06304f04703d03402c02101b01500f00d00c00b00a006003),
(0x0, 0x556),
(0xe60d8, 0xbd07e040001),
(0x0, 0x558),
(0x0, 0x559),
(0xd80b40b305904104003803102902101f018012008005001, 0x2332312301480e60bd05004d04304203c03703402c02502001b01500f002),
(0x0, 0x55b),
(0x0, 0x55c),
(0x26b26521f21a1381261151140b90b10af0ac0a409809008c08708507f07806c06305c05505305104f04704103d03402c02501e018012008005001, 0x22322021c11e11a0b00a90a009508207406f06605e05605204d04a04404304203703102902101b01500f002),
(0x0, 0x55e),
(0x29c29528f28627e27826f26325a25324f1ee1eb1e41db1ab1a416015f1020ff0c90a90a008206f06605e04a04403703102902101b015014011010, 0x2a42a32a229f29929228c28127b27226c2602572501ef1e71de1ac1a313d0d50d40d30c80b10b00af0ac0a408507f06c06304f04703d03402c02501e01801200f001),
(0x0, 0x560),
(0x1ad16716616510e1030f50ef0e00c50c10c00bc0ba0b90b80ac0a409809008507f07806c06304f04703d03402c, 0x16812e1170fc0f20e30d10be0af0a90a009508207406f06605e04a044037031029027025001),
(0x0, 0x562),
(0x1a21771740f80f10ea0e50e30e00c10ba0af0a90a008206f06605e05305004f, 0x1da1761750f70f00ef0e40d10be0b70ac0a408507f07206c063054001),
(0x0, 0x564),
(0xec0eb05f04703d03b03102e02c, 0x16109d09b08e06106005d05805705205105004f04a04403803403002d001),
(0x0, 0x566),
(0x26e26025725024623e23722e22722120d2072011f91f11eb1e41db1d31cb1c21b119d19618a18417816510e0f50f10ef0ec0ea0d10be0b70ac0a409809008507f07806c06304f04703d039036035, 0x27526d26c26325a25324924223b23422a22421820a2041fe1f41ee1e71de1ce1c81a41a018d1871801691171020f20e50e40e00c10ba0af0a90a009508207406f06605e04a044037034001),
(0x0, 0x568),
(0x2291311301271250e209c09a05004704304204003d03402f02902101b015014011010, 0x1280d90d80d30c90c808705304f04a04404103f03703102e02d02501e01801200f001),
(0x0, 0x56a),
(0x0, 0x56b),
(0x1a916b16a1691671651431160ed07306504f04703d03402c02a02101b01500f00a009006, 0x1aa15a14c1110e80ce06406305e04a04403703102501e018012),
(0x0, 0x56d),
(0x19312f1231111100f90c30ba0af0a90a008207606f06e06304f04703d035, 0x1921331090fb0fa0c80c70c40c20c10be0b70ac0a408507f07307107006605e05c05b04a044037036034001),
(0x0, 0x56f),
(0x24e20f2072011f91f11eb1e41db1ce1c81c21a018d18718016912d1170f20e30d10c70c30c20ba0b60b0066063, 0x21421320e20d20a2041fe1f41ee1e71e21de1d31cb1b11a419d19618a18417816515a15910e0f50ef0e00c80c40be0b70b50b10af),
(0x0, 0x571),
(0x22d1e217d17c16515a15910e0f50ef0e00da0c10ba0ac0a409809008a087086, 0x2201791781691170f20e30d10be0b70b60b50b10b00a90a009508b085001),
(0x0, 0x573),
(0x22c0f90ae09407207006e06c06605e04a044037035031, 0x1e112f11f0fb0fa07d07b07a06305c05b04f04703d03b036033032001),
(0x575, 0x0),
(0x0, 0x575),
(0x0, 0x577),
(0x26e2521f31f21f11ee1e71de1a40de0d40d303703402c02501e01a018015, 0x1eb1e41db1bd1a313d1020ff0e50e40df0d50a209303b03803102902101b017016001),
(0x0, 0x579),
(0x2b52af2ad2a82a229c29528f28627e27826f26325a25324f2261ee1eb1e41e01db1a416713d1161020ff0c90c60c40c30aa0a90a409809008507f07807306c06505e04a04403703102902101b015014011010, 0x2b42b32b12aa2a529f29929228c28127b27226c2602572502481ef1e71e61e31e21de1a31110d50d40d30c80ab0a009508207406f06606404f04703d03402c02501e01801200f001),
(0x0, 0x57b),
(0x19210d0fd0e70d10c30be0b70b20ac0aa0a008c08708206f06605e05004f, 0x19014e1401210fe0e30e00c50c40c10ba0b10af0ab0a408507f06c063053001),
(0x0, 0x57d),
(0x26325a25825024623e23722e22722120d2072011f91f71f11eb1e41db1d31cb1c21b119d19618a18417816510e0f50ef0e00c10ba0af0a90a008207306f066065063, 0x27127026f26c26025925324924223b23422a22421820a2041fe1f61f41ee1e71de1ce1c81a41a019318d1871801691171110f20e30d10be0b70ac0a408507f06c064001),
(0x0, 0x57f),
(0x1d71b41a81941921110a30a10a009809008507f07807606e, 0x25921020f1d11c41c31c21b91b81b31101090a209508207407307107006f06c001),
(0x0, 0x581),
(0x1121081070b20ac0a408206f06e06d06a06304f04703d03402c025023021, 0x16314d14c14a1130fc0c00bc0b90b80b70af0a90a008507f07607307107006605e04a044037031029028026022001),
(0x0, 0x583),
(0x23823723423022722119d19b19a19818c1621321300cb0ca0b209a08c08608508207106f066, 0x23d23922f22e22a2241a019919119013b13a1391310b60b109c07f06e06c06306205e001),
(0x0, 0x585),
(0x1f81f51f41f11eb1e41db1ce1c81c21a018d18718016915e15910e0f50f40ef0e00d60c10ba0ac0a409f09e09809008507f07806c06305f05e, 0x1f61ee1e71de1d31cb1b11a419d19618a1841781651170f20e30d40d10cc0be0b70b60b50b10b00a90a009508207406f066060001),
(0x0, 0x587),
(0x1f018e18d18a1841781651430ed07106f06c06304a04403703102a, 0x18f18718016915a14c0e80ce07006e06606204f04703d03402c029001),
(0x0, 0x589),
(0x25625425325024f21d1ef1e71de1a41791651431020ed0e50de0d40d303703402c02a02101b015014011010, 0x2141ee1eb1e41db1a317c17816915a14c13d0ff0e80e60e40df0d50ce0c90c803b03803102501e01801200f001),
(0x0, 0x58b),
(0x1c715815213e13413312c0e20d30c90a80a709809008507f07806c06304f04d04b04403703102902101b015014011010, 0x15915715413f1361351291250d90d80c80a60a50a40a009508207406f06605e04c04703d03402c02501e01801200f001),
(0x0, 0x58d),
(0x1e91e81e71e41db1d31cb1c21b119d19618a1841781651621170f20e30d10ca0c90be0b70ac0a409308206f06605e04a04403703102902301e01a018015, 0x1de1ce1c81a41a018d18718016913710e0f50ef0e00dc0cb0c10ba0af0a90a20a008507f06c06a06304f04703d03402c02802602502201b017016001),
(0x0, 0x58f),
(0x21b18f17c0e50de0c10ba0af0a90a008206f06605e04a044, 0x2142100e60e40e20e10e00df0d10be0b70ac0a408507f06c06304f04703d03b038037001),
(0x591, 0x0),
(0x0, 0x591),
(0x593, 0x0),
(0x0, 0x594),
(0x21d1b717916515114c12b0ed0e80ce0a80a709809008507f07806c06304f04703d03402c02a02101d01b01a018, 0x1b517816915a15314312a0a60a50a40a009508207406f06605e04a04403703102501e019001),
(0x0, 0x596),
(0x28b1ef1e71de1b91b41b31a813d1020ff0c90a30a10a009809008507f07806c06304f04703d03402c02702501e015014011010, 0x28424f1ee1eb1e41db1b81a41a31940d50d40d30c80a209508207406f06605e04a04403703102902101b01a01901200f001),
(0x0, 0x598),
(0x29827f27e27b27227126c26025725024623e23722e22722120d2072011f91f11eb1e41db1d71d51ce1c81ad1ac1ab1230c40ba0af0a90a008206f06605e04a04404003703102f02c, 0x28027826f26325a25324924223b23422a22421821120a2041fe1f41ee1e71de1d61d41cb1b11421411330c80c70c30c20c10be0b70b50ac0a408507f06c06304f04704204103f03d03402e02d001),
(0x59a, 0x0),
(0x0, 0x59a),
(0x0, 0x59c),
(0x27827126f26326225a25324924223b23422e22722120d2072011f91f11eb1e41db1d71d51ce1c81ad1ab17307207006e06c06605e04a04404003703102f02c, 0x29829728027f27e27b27226c26025725024623e23722a22421821120a2041fe1f41ee1e71de1d61d41cb1b11ac17517417211e0b50ae07d07b07a06304f04704204103f03d03402e02d001),
(0x0, 0x59e),
(0x28a28227b27226c26025725024924223b23422e22722120d2072011f91f11eb1e41db1d31cb1c21b119d19618a1841781651170f20e30d10be0b70ac0a409208a08206f06a06806605e05905705204f, 0x28828728628528327e27826f26325a25324623e23722a22421820a2041fe1f41ee1e71de1ce1c81a41a018d18718016910e0f50ef0e00c10ba0af0a90a009f09308507f06c063058051050001),
(0x0, 0x5a0),
(0x24b1eb1e41db1a41a313d13c1020d40d30b90b108c08608508206f06605e04a04403703102902101b015014011010, 0x1f31f21f11ee1e71de0ff0d50c90c809a07f06c06304f04703d03402c02501e01801200f001),
(0x0, 0x5a2),
(0x2b42b32b12af2aa2a529f29929228c28127b27226c26025725024c24623e23722e22722120d2072011f91f11eb1e41db1d31cb1c21b119d19618a18417816513a10e0f50ef0ee0ed0e40d10be0b70ac0a409809008507f078, 0x2ad2a82a229c29528f28627e27826f26325a25324924223b23422a22421820a2041fe1f41ee1e71de1ce1c81a41a018d18718016913b1170f20e00c10ba0af0ab0a90a009508207e),
(0x1c517417317211e07a072070, 0x1c40ae07d07b),
(0x5a5, 0x0),
(0x0, 0x5a5),
(0x20b20a2072011f91f11eb1e41db1b61a813d1020ff0c90a30a10a009809008507f07806c06304f04703d03402c02501e015014011010, 0x20c2041fe1f41ee1e71de1b31a41a319410b0d50d40d30c80a209508207406f06605e04a04403703102902802702101b01a01901200f001),
(0x0, 0x5a8),
(0x20c20b20a2072011f91f11eb1e41db1061020d60d30ca07105e04f04703d03402c02501e015014011010, 0x2041fe1f41ee1e71de1a41a313d10b1051041010ff0d50d40cb0c90c80b606e06204a04403703102902802702101b01a01901200f001),
(0x0, 0x5aa),
(0x1d71b91b41a81481441430ed0e80a30a10a009809008507f07806c06304f04703d03402c02a02101b01500f00d00a, 0x23121621521020f1d11c41c31c21b81b31940ce0a209508207406f06605e04a04403c03703102501e018012),
(0x0, 0x5ac),
(0x0, 0x5ad),
(0x8808608508207807506605e05405305004f, 0x7f07606f06c063001),
(0x0, 0x5af),
(0x24120016c15b0de0dd08a08808707f07707507406c06304f049048, 0x1310df0db0da08b08908608508206605e04c04a047001),
(0x0, 0x5b1),
(0x18f0e10e00d10be0b70ac0a408206f06d06a06605e04a04403703102902301e01a018015, 0x1900e20c10ba0af0a90a009308507f06c06304f04703d03402c02802602502201b017016001),
(0x1d11b91b41a80a30a10a009b09809008507f07806c06305f05605504f047046044, 0x2801c41c31c21b81b31940a209508e08207406f06606106005e05d05805704a045001),
(0x0, 0x5b4),
(0x1041020e30e00c10ba0af0a90a008206f06605e04a04403703102501e01b, 0x10a0f10e50e40d10be0b70ac0a408507f07c06c06304f04703d03402c02b02101d01c001),
(0x0, 0x5b6),
(0x24116c12a1051020e30e00de0dd0c30be0b70ac0a409809008a087086, 0x23a1291281241231040f10e50e40df0db0da0d10c80c70c40c20ba0af0a90a009508b085001),
(0x0, 0x5b8),
(0x8c05004f04c04703d03402c02501e01801200a008006, 0x8d08705304e04d04b04403703102902101b01500f00c007001),
(0x0, 0x5ba),
(0x19f19818a18417816510e0f50ef0e00c10ba0af0a90a008207207006f06304f04704103d03402c02501e018012008005001, 0x19c19719618d1871801691641170f20e30d10be0b70ac0a409c08d08507f07b07a06e06605e05905004d04a04404304203703102902101b01500f002),
(0x0, 0x5bc),
(0x20611e09309208a06a06805c05805504b04a047046044, 0x12011f11511409709408405905705604e04d04c045001),
(0x0, 0x5be),
(0x1e10c70c60c40c30aa0a90a409809008507f07806c06305d05805705204a04403a039038, 0x1e00ab0a009508207406f06605e05105004904703d037001),
(0x0, 0x5c0),
(0x24e24d199198191, 0x1e61e319015a1590b60b50b20b1),
(0x0, 0x5c2),
(0x2aa2a72a529f29929228c28127b27226c26025725024623e23923722a22420d2072011f91f11eb1e41db1ce1c81c21a018d18718016911410e0f50ef0e00c10ba0af0a90a008206f06a06605e04a04403703102902301e01d01b, 0x2b02af2ad2a82a229c29528f28627e27826f26325a25324924223b23422e22722121820a2041fe1f41ee1e71de1d31cb1b11a419d19618a1841781651171151131120f20e30d10be0b70b20ac0a408507f06d06c06304f04703d03402c02802602502201c001),
(0x5c4, 0x0),
(0x0, 0x5c4),
(0x5c6, 0x0),
(0x0, 0x5c7),
(0x0, 0x5c6),
(0x0, 0x5c9),
(0x25c25b25a25725024f1ee1eb1e41db1a41a319515612b1020d50d30d00ce0cd, 0x2531ef1e71de15415213d0ff0d40ca0c9),
(0x0, 0x5cb),
(0x1ae1ab15615415212c0c70a709809008507f07806c06304f04704003d03a03903803102f02c, 0x1ad1ac0b50a80a60a50a40a009508207406f06605e04a04904404204103f03402e02d001),
(0x1d011c0eb0e90d10be0b90b70b10ac0a409b09809008e08c08708507f07806c06306105f05805705305205104f04704103d03402c02501e018012008005001, 0x2091ed1380ea0e70e30e00c10ba0af0a90a009d09508207406f06606005e05d04d04a04404304203703102902101b01500f002),
(0x5ce, 0x0),
(0x0, 0x5cf),
(0x0, 0x5ce),
(0x0, 0x5d1),
(0x2ac2ab2aa2a82a229c29528f28627e27826f26a26325a25324f1ef1e71de1a413d1020f80f70ea0e90d10c90be0b70ac0a409809008507f07806c06304f04703d03102902101b015014011010, 0x2a529f29929228c28127b27226c2672602572501ee1eb1e41db1a30ff0e70e30e00de0d50d40d30c80c10ba0af0a90a009508207406f06605e04a04403b03803402c02501e01801200f001),
(0x0, 0x5d3),
(0x1a70e60e50de06105f, 0x1a619c17c0e40df06005d05805705504604504403d03b038037001),
(0x0, 0x5d5),
(0x26725f25d21c21a16815e13b1391321261151140f70ea0e90d10be0b70ac0a409c09809008507f07806c06305c05505305104f04704103d03402c02501e018012008005001, 0x26a25e21f14b14213a13113011e0f80e70e30e00c10ba0af0a90a009a09508708207406f06605e05605204d04a04404304203703102902101b01500f002),
(0x0, 0x5d7),
(0x27b27226c26025725024f20f1ef1e71de1d61cb1c21b11a4, 0x28328228127e27826f26325a2532131ee1eb1e41db1d51d41d31ce1c8),
(0x0, 0x5d9),
(0x1d51cb1c21b119d19618a1841781651170f70f20e90e70e30e00c80c70c30c2066063, 0x1d81d41d31ce1c81a41a018d18718016915712a12412310e1060f60ef0d10c40c1),
(0x5db, 0x0),
(0x0, 0x5dc),
(0x0, 0x5db),
(0x5de, 0x0),
(0x0, 0x5df),
(0x0, 0x5de),
(0x5e1, 0x0),
(0x0, 0x5e2),
(0x0, 0x5e1),
(0x28228127e27826f26325a25324924223b23422e22722120d2072011f91f11eb1e41db1d31cb1c21b119d19618a1841781651571171060f70f20e90e70e30e00c80c70c30c2066063, 0x28527b27226c26025725024623e23722a22421820a2041fe1f41ee1e71de1ce1c81a41a018d18718016912a12412310e0f60ef0d10c40c1),
(0x0, 0x5e5),
(0x27d27c27b27826f26325d25a25324f1ee1eb1e41db1a41a316815e13d13b1391321301020ff0da0d90d50d40d20d10c10ba0af0a90a009c09a08206f06605e05004f, 0x27226c2602572501ef1e71de14b14213a1310d80be0b70ac0a408708507f06c063053001),
(0x0, 0x5e7),
(0x24123f23e23b2342302272211fb19d19b19a1981910db0da0d90d80b50b208c08705004704003d03402f02902101b015014011010, 0x24023722f22e22a2241fc1ab1a01991900dc0d30c90c80b105304f04a04404204103f03703102e02d02501e01801200f001),
(0x5e9, 0x0),
(0x0, 0x5ea),
(0x0, 0x5e9),
(0x0, 0x5ec),
(0x2a92a82a529f29929228c28127b27226c26025725024623e23722e22722120d2072011f91f11eb1e41db1d31cb1c21b11b019d19618a18417816513110e0f50ef0e00c10ba0b90b80ac0a409809008507f07806c06304f049048, 0x2ac2a229c29528f28627e27826f26325a25324924224023b23422a22421820a2042001fe1f41ee1e71de1ce1c81a41a018d18718017f17e16915b1170f20e30d10be0bc0af0a90a009508207406f06605e04c04a047001),
(0x0, 0x5ee),
(0x1a719517011109909809506e06c06906605e05204a04603d03402c02501e018012001, 0x2741a81941931921521511101090a70a609a09008f08c07607307107006305805704f04704503703102902101b01500f00d00c00b00a006003),
(0x5f0, 0x0),
(0x0, 0x5f0),
(0x28728628127b27427226c26025725024623e23722e22722121820a2041fe1f41ee1e71de1d31cb1c21b11a71a419d19618a18417817016510e0f80f50ef0e00c10ba0af0a90a009609509008206f06906605e05204a04603d03402c02501e018012001, 0x28b28827e27826f26325a25324924223b23422a22420d2072011f91f11eb1e41db1ce1c81a81a018d1871801691170f20e30d10be0b70ac0a70a60a409708f08c08507f06c06305805704f04704503703102902101b01500f00d00c00b00a006003),
(0x0, 0x5f3),
(0x15e14b14213b13213009c09a08b05004703d03402c025023021, 0x13a13913108a08705304f04a044037031029028026022001),
(0x0, 0x5f5),
(0x6501701401300c001, 0x5101a01601501100f00b00a006003),
(0x0, 0x5f7),
(0x15d15b15a14c1430ed01a, 0x15c0e80cd0ca0c90a209303602401d),
(0x0, 0x5f9),
(0x1201130bd0b407b07207006d06c06a06605e05904a04404103703102902301e018012008005001, 0x11e1141120b30b20ae07d07a06e06305004f04d04704304203d03402c02802602502201b01500f002),
(0x0, 0x5fb),
(0x1bb1b81b71b613e13c11c11a1160e70d60d30d20d10c10ba0af0a90a009f08207606f06e06305f05e, 0x1bc13f13d13813613511d11b1111101090d40cc0be0b70ac0a409e08507f073071070066060001),
(0x0, 0x5fd),
(0x16816710e0f50ef0e00c10ba0af0a90a008206f06605e04a04403703102902701e018012005001, 0x1ad1661651170f20e30d10c50be0b70ac0a408507f06c06304f04703d03402c02101b01500f009008002),
(0x0, 0x5ff),
(0x18218118017816510e0f50ef0e00c10ba0af0a90a008206f06605e04a04403f03703102f02c, 0x1dd1691170f20e30d10be0b70ac0a408507f06c06304f04703d03402e02d001),
(0x0, 0x601),
(0x22322021f21a19919819112608c05504d04100c008, 0x25524d21c19017f11e1151140b20b108705c05605305205104304200e),
(0x0, 0x603),
(0x16e16d16c16a1691651431231210ed0ec0ea03903603503403102a, 0x18317016b15a14c12d0e80ce02c029001),
(0x0, 0x605),
(0x1fd1380db0da0d90d80d30c90b90b10af0ac0a409809008c08708507f07806c06305004a04403703102902101b015014011010, 0x26b2692651fb11a0dc0c80b00a90a009508207406f06605e05304703d03402c02501e01801200f001),
(0x0, 0x607),
(0x2161c01480b40b305904101f018012008005001, 0xd80bd05004d04304202f02402302202102001b01500f002),
(0x0, 0x609),
(0x1c11bc14813e13c1380d60d409f09e05f04a04403703102901f, 0x2161c013f13d1361350cc06005e04f04703d03402f02c02502402302202001e001),
(0x0, 0x60b),
(0xf80f70ea0e90d10be0b70ac0a409809008507f07e07806c06304f04703d03102f02c, 0x2682670e70e30e00df0de0c10ba0af0a90a009508207406f06605e04a04404003f03b03803402e02d001),
(0x0, 0x60d),
(0x26817617405305004703d03402c02501e018012001, 0x2671da1a217717509709609509008f08c07205404f04a04403703102902101b01500f00d00c00b00a006003),
(0x0, 0x60f),
(0x2a129929228c28127b27926f26325a25322922822722421820a2041fe1f4025021, 0x2a029f29c29528f28627e27226c26025725024f22120d2072011f91f11ef1ee),
(0x0, 0x611),
(0x2a129e29a29929529428f28627e27826f26325a25324f1ee1eb1e41db1a41a31301020ff0c90ab0aa0a90a409c09809008507f07806c06305004a04403703102902101b015014011010, 0x29b29228c28127b27226c2602572501ef1e71de13d1321310d50d40d30c80a009a09508708207406f06605e05304703d03402c02501e01801200f001),
(0x0, 0x613),
(0x1281271250e204d04b04a04704204003d03402f02902101b015014011010, 0x1290d90d80d30c90c804c04404304103f03703102e02d02501e01801200f001),
(0x0, 0x615),
(0x17c1410e60e50e20e10e00de0d30d10c90be0b70ac0a409809008507f07806c06304f04703d03102902101b015014011010, 0x2172140e40df0d90d80c80c10ba0af0a90a009508207406f06605e04a04403b03803402c02501e01801200f001),
(0x0, 0x617),
(0x0, 0x618),
(0x0, 0x619),
(0x1c71821811801781651171020f50f10ef0d10be0b70ac0a409809008507f07806c06304f04704204103d03402c02501e018012008005001, 0x1c616910e1051040f20e50e40e00c10ba0af0a90a009508207406f06605e04a04403703102902101b01500f002),
(0x0, 0x61b),
(0x21717c13b1391300e50e10e00de0d10be0b70ac0a409c09809008507f07806c06305004a044, 0x21414214113a1321310e60e40df0c10ba0af0a90a009a09508708207406f06605e05304703d03b038037001),
(0x0, 0x61d),
(0x27d27626c26025725024f1ee1eb1e41db1a4, 0x27a27527427327226f26325a2531ef1e71de1a61a5001),
(0x61f, 0x0),
(0x0, 0x620),
(0x0, 0x61f),
(0x0, 0x622),
(0x26e26025725024623e23722e22722120d2072011f91f11eb1e41db1d31cb1b119d19618a18417816511911410e0f50ef0e00c10ba0af0a90a008206f06605e05c05604f, 0x27626d26c26325a25324924223b23422a22421820a2041fe1f41ee1e71de1ce1c81c21a41a018d1871801691170f20e30d10be0b70ac0a408507f06c063055052051050001),
(0x0, 0x624),
(0x2771a71a51a41a018d1871831821781701651430ed06905204603703102a, 0x27d27a1a619d19618a18418116915a14c0e80ce0a70a605805704504403d03402c029001),
(0x0, 0x626),
(0x2a129529428f28627e27826f26325a25324924223b23422e22722120d2072011f91f11eb1e41db1d31cb1c21b119d19618a1841781651170f20e30d10be0b70ac0ab0a9066063, 0x29d29c29929228c28127b27226c26025725024623e23722a22421820a2041fe1f41ee1e71de1ce1c81a41a018d18718016910e0f50ef0e00c10ba0af0aa),
(0x0, 0x628),
(0x29b29a29228c28127b27226c26025725024623e23722a22420d2072011f91f11eb1e41db1d31cb1c21b11a018d18718016915a10e0f50ef0ed0e80e00c10ba0af0a90a008206f06605e04a04403703102a, 0x29d29c29528f28627e27826f26325a25324924223b23422e22722121820a2042031fe1f41ee1e71de1ce1c81a419d19618a18417816515b14c1431170f20e30d10ce0be0b70ac0a408507f06c06304f04703d03402c029001),
(0x0, 0x62a),
(0x29d29c29929228c28127b27226c26025725024623e23722e22722120d2072011f91f11eb1e41db1d31cb1c21b119d19618a18417816512810e1051020f50f10ef0d10be0b70ac0a409809008507f07806c06304f04c049048, 0x29e29528f28627e27826f26325a25324924223b23422a22421820a2041fe1f41ee1e71de1ce1c81a41a018d1871801691321171040f20e50e40e00c10ba0af0a90a009508207406f06605e04a047001),
(0x0, 0x62c),
(0x2a029f29c29529328c28127b27226c26025725024623e23722e22722121820a2041fe1f41ee1e71de1d31cb1c21b11a419d19618a18417816513113010e0f50ef0e00c10ba0af0a90a009c09a08206f06605e05004f, 0x29928f28627e27826f26325a25324924223b23422a22922420d2072011f91f11eb1e41db1ce1c81a018d1871801691170f20e30d10be0b70ac0a408708507f06c063053001),
(0x0, 0x62e),
(0x2a029f29929228c28127b27226c2602572501ee1eb1e41db1a4132104066063, 0x2a129e29d29528f28627e27826f26325a25324f1ef1e71de1a313d128105102),
(0x0, 0x630),
(0x2af2ad2a82a229c29528f28627e27826f26325a25324f1ee1eb1e41db1a418217d17016e16d16c16a16916513d1020ff0ed0e80ce0c909409309208a06a06805905705205104703d03402c02a02101b015014011010, 0x2b52b42b32b12aa2a529f29929228c28127b27226c2602572501ef1e71de1a318618316b15a14c1430d50d40d30c805805004f04a04403703102501e01801200f001),
(0x0, 0x632),
(0x2142132072011f91f11eb1e41e11db1d31cb1c21b119d19618a1841781651170f90f50ef0e00c80c30be0b70ac0a409809008507f07806c06304f04703d035, 0x24e22c20f20e20d20a2041fe1f41ee1e71de1ce1c81a41a018d18718016912f12d10e0fb0fa0f20e30d10c70c40c20ba0af0a90a009508207406f06605e05c05b04a044037036034001),
(0x634, 0x0),
(0x0, 0x635),
(0x0, 0x634),
(0x0, 0x637),
(0x25525425325024623e23722e22722120d2072011f91f11eb1e41db1d31cb1c21b119d19618a18417816512612512410e0f50ef0e00c30be0b70ac0a409809409008507f07806c06304f04703d034031, 0x24924223b23422a22421820a2041fe1f41ee1e71de1ce1c81a41a018d18718016912311f1170f20e30d10c80c70c40c20ba0af0a90a009508207406f06605e04a04403b037033032001),
(0x639, 0x0),
(0x0, 0x63a),
(0x0, 0x639),
(0x0, 0x63c),
(0x1361341330e20de03703402c02501e01a018015, 0x26e2521bd1371351250e50e40df0d90d80d30a209303b03803102902101b017016001),
(0x0, 0x63e),
(0x14d14310d0fd0ed0e30e00c10ba0af0a90a009809008207807506605e04a04403703102a, 0x14c0fe0e80e70d10ce0be0b70ac0a409508507f07707606f06c06304f04703d03402c029001),
(0x640, 0x0),
(0x0, 0x640),
(0x2261e31e21111090ab0a009508207406f06606404f04703d03402c02501e01801701200a006, 0x2481e61e01671161080c60c40c30aa0a90a409809008507f07807306c06505e04a04403703102902101b01500f008007001),
(0x0, 0x643),
(0x19015e14b14213b1321300b209a08c08608508207306f066065063, 0x19216813a1391311161110b109c07f06c064001),
(0x0, 0x645),
(0x2592111d71d61cb1c21bb1b71b119d19619118a18417816513811c11b11a11611010e0f50ef0e00d60c10ba0af0a90a009f08207606f06e06305f05e, 0x2151d51d41d31ce1c81bd1b81b61a41a018d18718016913913613511d1171111090f20e30d40d10cc0be0b70ac0a409e08507f073071070066060001),
(0x0, 0x647),
(0x19819119018e18d18a1841781651431000ed0b208c08707205004102a02902501e018012008005001, 0x1f018f18718016915a14c0e80ce0b105404d04304202101b01500f002),
(0x0, 0x649),
(0x23d23823723423022722119d19b19a19819110a0cb0ca0b208c08707105e05304a04403703102902101b015010, 0x28e23922f22e22a2241a019919018c0b60b106e06205004703d03402c02501e01801201100f001),
(0x0, 0x64b),
(0x1bd1bb1b81b71b618218118017817216511c11b11a11611010e0f50ef0e00c10ba0af0a90a008207a076072, 0x1c61c51c41bf17316911e11d1171111090f20e30d10be0b70ae0ac0a408507f07d07b07307106f001),
(0x0, 0x64d),
(0x0, 0x64e),
(0x14914612611511410209d09505c05604703d03402c02501e018012001, 0x21b21a13d12312211e0ff09809008f08c05505205105004f04a04403703102902101b01500f00d00c00b00a006003),
(0x0, 0x650),
(0x1b91b41a815112b11b0a80a70a309809309008507f07806c06304f04703d03402c02501e01a018015, 0x2841b81b51b319415314512a1130a60a50a40a009508207406f06605e04a04403703102902101b017016001),
(0x0, 0x652),
(0x1f71350ca08508207106f066, 0xf40cb0b608607f06e06c06306205e001),
(0x28d28c28627e27826f26325a25324f1ee1eb1e41db1a41341331020ff0e20d20d10c80c10ba0af0a90a008206f06605e04a04403703102902101b015014011010, 0x28127b27226c2602572501ef1e71de1a313f13e13d1361351250d90d80d50d40be0b70ac0a408507f06c06304f04703d03402c02501e01801200f001),
(0x0, 0x655),
(0x1361341330e2, 0x1621351250d90d80d30c9001),
(0x0, 0x657),
(0x28e1321301040d60ca09c09a07105e05304a04403703102902101b015010, 0x24416213b13a13913110a1010cb0b608706e06205004703d03402c02501e01801201100f001),
(0x0, 0x659),
(0x18f18a18417816511c11b11a11611010e0f50ef0d10be0b70ac0a409809008507f07807606e, 0x2101b61b419819719618d18718016911d1171111090f20e30e20e10c10ba0af0a90a009508207407307107006f06c001),
(0x0, 0x65b),
(0x0, 0x65c),
(0x21c21b2122072011f91f11eb1e41db1d31cb1c21b119d19618a1841781651170f20e80e70e30c10bc0ba0b7066063, 0x21721320f20e20d20a2041fe1f41ee1e71de1ce1c81b01a41a018d18718017f17e16915d10e0f50ef0e00d30d20be0b90b8),
(0x0, 0x65e),
(0x0, 0x65f),
(0x28828728628127b27226c26025725024d24b24a24223b23423022722119d19919819115014f14411a11108c08707306e06c06605e05004f, 0x28327e27826f26325a25324f24623e23722f22e22a2241a019b19a1901561451161101090b20b1076071070063053001),
(0x0, 0x661),
(0x0, 0x662),
(0x2622111d51d41d31ce1c81c21a018d1871801731721691170f20e30d10be0b70b20ae0ac0a408207207006f06e06d06a06304f04703d03402c025023021, 0x2972711d71d61cb1b11a419d19618a18417817517416514c11e11311210e0f50ef0e00c10ba0af0a90a008507f07d07b07a06605e04a044037031029028026022001),
(0x664, 0x0),
(0x0, 0x665),
(0x0, 0x664),
(0x28a2890f809e09d09008507f07806c06305f05e, 0xd509809709608207406f066060001),
(0x0, 0x668),
(0x2b52af2aa2a52a329c299066063, 0x2b22b12ad2a829f29a),
(0x0, 0x66a),
(0x2a427226c26025725024924223b23422a22421820a2041fe1f41ee1e71de1ce1c81c21a41a018d18718016916716613a0ee0ed, 0x29b27c27b27826f26325a25324623e23722e22722120d2072011f91f11eb1ea1e41db1d31cb1b119d19618a18417816815a14c143),
(0x0, 0x66c),
(0x2a427c27b27826f26325a25324924223b23422a22420d2072011f91f11eb1ea1e41db1ce1c81c21a018d1871801691671661430ed07406605e04a04403703102a, 0x29b27226c26025725024623e23722e22722121820a2041fe1f41ee1e71de1d31cb1b11a419d19618a18417816815a14c0e80ce0ab07e07806f06c06304f04703d03402c029001),
(0x0, 0x66e),
(0x1d11d01cf1ce1cb1c21b119d19618a1841781761651471170f50ef0e50d10be0b70ac0a409809008507f07806c06304f04703d03403002e02c02b029, 0x1c81a41a018d18718016914910e0f20eb0e90e40e00c10ba0af0a90a009508207406f06605e04a044037031001),
(0x0, 0x670)]

set_option maxRecDepth 100000 in
/-- The 32 label coordinates (31 multiplicities, then the height). -/
noncomputable def labCodes : List (ℕ × ℕ) := [
(0x66b66a66966866466265f65c65665565365265165064b64464364163f63e63d63963463363263163062d62c62b62a62962862562361f61e61d61c61b60c6096035fe5fd5fc5fb5f95f65f55f35f25f15ef5ee5e95e85e75de5d85d75d65d55d45d35d25ce5cc5cb5c65c45c35c25c15c05bf5be5bd5bc5b35b25b15a95a85a45a259e59259159058d58c58558458258057e57c57657557056d56c56b56856256055d55655555255054f54d54b54954754454053e53953653453052f52d52a52652452251f5185175135105045034d34d24b74ac4ab4aa4a84a74a64a54a44a34a14a049f49148f48a48948848748447f47e47d47c47b47a47947847747647547447147046e46d46c46345f45545445345245144f44e44d44c44a44944843f43e42f42441c41a41841641440f40c40b4084044034023ff3fe3fc3f73f53f43f23e93e53e43e23dc3db3d93d73d63ce3cc3ca3c83c63c13c03b739f39e37a3433263253213192b52b42b02ac2ab2a729728b28a28928728528428328228027727627126e26b26926526225f25d25c25925625525224f24e24d24c24b24824524424023f23d23a23923523223122d22c22922622322021f21c21b2152132122102092062052032001ff1fd1fb1f81f71f61f01ed1ea1e91e61e31e11e01dd1da1d81d71d61d51d21d11d01c71c61c51c41c11bf1be1bc1ba1b91b81b71b51b41b31b01af1ae1ad1ac1ab1aa1a91a81a71a219f19c19b19a19819519319219119018f18c18618518218117f17e17d17c17a17717617517417317217016d16c16816416316216116015f15e15d15c15a15915815515415215115014f14e14d14c14b14914814614514314213f13d13c13a13913713613413313112e12d12c12b12a12912812712612512412312112011f11e11d11c11b11a11911611411211110f10d10a1091081051041031021011000ff0fd0fc0fb0fa0f90f80f70f40ee0ed0eb0ea0e90e80e70e50e20de0dd0dc0db0d90d80d60d50d40d00cf0ce0cd0cc0cb0ca0c90c80c60c50c40c30c00bf0bd0bc0b90b60b50b30b20b10ae0ab0a80a70a60a30a209f09d09c09709609409208e08d08c08b08908808708608408107e07d07c07b07a07907707507307207107006e06d06b06a06806506406105f05c05a05805405205105004d04c04504304204103f03a03903603303002f02201c01a01701401101000e00c009005, 0x67066e66c66366166065e65d65b65965765464d64c64964764564263c63863762e62662261761561361160f60d60a6076056046015ff5fa5f75f45ed5ec5e55e45e15dc5d95d15cd5c75ba5b85b65b45af5ac5aa5a75a55a15a059c59a59959859759658f58b58a58958858758358157f57d57b57a57957457357257156f56a56756656556455f55e55c55955855454e54c54a54854654354253b53a53753553352c52b52952852752552352151e51d51951651551451251150f4ba4b84b54b34b14af4ad4a249d49b49949749549349249048c48b48548248047246f46846446245d45c45b45945745645044b44644444244043b43943743543343143042d42b42a42942842742642542342242142041f41e41d41b41941741541341241140d40a4064054013fd3fb3f83f33f13f03ef3ee3ea3e83e73e33e13df3de3da3d83d53d43d23cf3cd3cb3c93c73c53c43b838b37b34432231a2a32a029d29a29328d27c279273007),
(0x67167066d66a66966265f65c65665265164f64e64b64a63b63a63663562f62e6135b55a359f59b59a59859659358958657f57d53752452250d5095085074f04ef4dc4ba4b54a44a348348248148046746644b43c42142041e3d93cd3be3bd3bc3b73a23a039c38b38a3693423413352b42a329a29628d28728227026124f24a24323c21920e1f51ef1b219b19718b0f30b80aa048, 0x66f66866766466366166065e65d65b65a65965865765565465064d64962362262061f6146086065bb5b95b75a65a55a45a25a15a059e59159058f58e58d58c58b58858558458358057e53953852352150c50b50a4f44e64e44e04dd4cc4c74b84b74b64b346544a43d4294274254223f83f73d83ce3c23c03bf3bb3ba3b93b83b53b33b13af3ad3ab3a33a139d36a36033e1c509d070),
(0x64764664564464263f6396346336115ff5ea59457957457157056f53a52752551650f5025004fe4fc4fa4f94f74f64f54de4c44c34b24b14a749d46044544442442242141c41b41a4194184174164154144133ec3de3da3b03af3a839b39738e38c37b37a37437337036f36735c33b33a3393383253163152b226d25124722b2251f71f61f51df18818518116a1400ad07506e06202b02a, 0x64a64864364063e63a6356326276126005eb59558157f57d57c57b57757557353b5285265175105055045035014ff4fd4fb4df4d34af4ad4ab4aa4a949e4614233ed3df3db3c23a93a63a43a23a039e39c39a39939839639439239038f38d36835d3262581f218e),
(0x66e66c66a66763162e62d62b62962762561e61b61361161060f6076055fe5fd5ed5ec5ea5a45a25a158256f56d56856450d4fa4f84b84a94a64a34a049a49948847347242242142041f41e41d41b41941741541341240f40e40d40a4084073f83f73c13aa3a63a439938a38438337c35f35c2b42a32a029d29a29327c27925924a2452442432282112021a519919319118e16612f1221211181000ff0fd0e10b80aa0a104b007, 0x66566464763062c62a62862662462261f61d6186176166156086065eb5a058157056b56a5655034f94f74ba49f48748348248148042942742341c41a41841641441140b4063fa3be3bc3a73a539a39838e38c38b38838638538137d37a36035d19b13a139133),
(0x64864464260d60c60a6076056046026005f45f35de5dd5dc5a35a257b56e56856355f55a55955455355151a51950e5025004ff4fa4f64f44ba4b14a249e49948842f41040f4094084043d53d43c63c03a93a839837b37a37437336d31f31d31b2b52b226425424c2221e81dc0fe0ec0e90e40d20ab0aa09907e07503e032013, 0x64764364062362262160e60b6096036015ff5df5db5a457c56c56b56956656256156055e55c55855755655255054e54351c51b51850d5045035014f94f54f34f24f14c44b24aa4a64a54a14a049f49d49c49b4304014003ff3c73c139938938838238137837737537136f36e36c36b32031e31c2b42562482452261d91a91a116112110d02d009),
(0x6686126115fb5f85ae5ad5ac5a054a54850a4f04a149849749549348d48a48748447347240e40d40b3ae3ad3ac3ab3a73a538738637836936736035f2871c91bb0f00e70d40d30d209f09e06405f05d045035022019010, 0x6255fd5fa5f95f758257054d54c4fa4ef4ee4ed4b74a049f49649449148f48b48948648542441c41a41841641440c37a37936a3683653643633623610fe0fd0cc),
(0x63062c62b6296146135fe5fd5f55f25ef5ec5e95cf5635625614ec4b94b84a64a549f48e48a48747e47d47b47947647443d43c4244234214123fe3fc3f73f63ed3ec3bb3ba3b93b53b33a63a438b38637637536435d35c35835335134f3473453333323312ab2a42a129d29b29629427327026123f2282021ea1ad14c14313b13a1240f60f00c50aa027, 0x66e66d66766463162e62d62a6285f65f45f35f05ee5ed5ea5d05a059f59e59c59a5605555475465094fe4eb4ea4e94e74c649a48b48948248047c47a47847342041f41e41d41140e3fb3f83f53c03bd3bc3b63b43a73a538e38c38a38738536936335f35e3593483463342a029322915a12e1030ee0ed0ab04b),
(0x64663f62662561f6176095ed5eb5ea5e75d05cf5825795455435065054e64e44e147146e46d46941040f3f439539339138938838738537c37a35d35c35b35a35635534d34834734634531a31927d27a27525b21520b1fa1f31f21cc1bd1a81921180da0d80d20a501c, 0x64563e62762462061860c60b5ec5e95e858157a5445425204e54e347247046c46840d40b4094083f33f23e439639439239038638438037f37b35835735435335235135034f34e34c26e25d2592582521a51931110d90d30a1),
(0x61d61b6186086076066056015eb5ea5e55e45e35e25de5db5d35ce5c65c559357756754154053f53e53653452e5124ec4df4dc4c04bf49c49b49148f47f46a4664654013fe3fd3fc3fb3fa3e93e13b53b33b239b38f38e38d38c37836d36636536035f35935835635534b34233733632432332232132031f31e31d2a928428227326425e24e22b21e21d21921721420e20b2081ec1b81b51b219819718317915314112d1281050fa0f60e10bb0ad043042013, 0x66266165f65e65c65b63c63963763461e61a6196176166156025f45f35f25f05df5d95d85d65cf5c75c459859659159057857553c53b53953753553152f52d4f64f54eb4e04de4db4b54a349249048348147e47046b46746446245f45e45d4023f73f43f33f03ef3ee3ea3e83e73e23b73b63b43aa3a63a439a38337937736e35c35735435335235135034f34e34934734534334128b26b26926524f24d1d41b719a199125124123122),
(0x6596586565e65e45de5da5cd5cc59959859759659058f58e50e5084d94d745c45b42a4294284274253f13ee3e63e33d13d038538435934b33e33c33032f32e32d28e28d2431d81c71561541351040c70c204101f, 0x66b66a65a65765561c6165e55e15db5d95cb58d50d4e04dd4dc4d84d64674664654644594263f03ef3ec3e93e533f33d2441d61af1ae1621050ca0b6042),
(0x67167066e66866465165064f64e64864464363f63e63c63b63863763663363263163062f62d62b62a62961e61d61961861461360c6086066046005fe5fd5fc5fb5f65f15f05ef5db5d85d75d65d55d45d35d25d15cd5ca5c95c45c35c25c15c05bf5be5bc5bb5b95b75b059f59c59b59959859759659559459259158d58b58658558057f57e57d57c57b57657557457156a56256155f55e55755655355255155054654053e53b53a53453052f52d52c52b52852752652452352252152051d51851451350f50e50a5085045035025015004ff4fc4f44f34ed4e94e84e74e64e54e44e34e24e04df4de4d84d24d04cf4ce4cd4cc4ca4c74c54c34ba4b94b84b54af4ad4ab4aa4a94a84a74a249d49748b47c46e46346146045f45e45c45b45945245145044f44e44a44344142a42942842742642542141f41d4104094074054013f63f33f13f03ed3ec3e13df3de3db3d93d83cf3cb3ca3c93c83c33b73aa3a939939839539339138b37c37637537336c36736235535435235034133e33d32c32a3262b42ac2a32a12a029e29a29429328e28d28828528227f27426d26926726625d25925525124e24d24b24424023923623323022d22c22021f21c21a21721621320f2032001fd1fb1fa1f61f51f31f21f01ef1ea1e81e51e31e11e01d81d21d11cf1cd1ca1c41c31c01bb1ba1b61b31b01ae1a81a61a319c19b19a19919819719419319018917f17e17d17c17a17617517217117016e16b16015d15b15815715315014c14714514414314113f13e13c13913813213113012f12d12912812712612512312212011f11e11a11911511111010f10d10c10a1071061030fb0f40ed0e70e60db0da0d80d70d40c80c70c40c00bc0b60b40b10b00ae0ab0a309e09b09a09409308e08c08a08708408107d07b07607207106e06a06906005b05905805705605505205105004e04904304104003c03a02f02a02802702602402001d01600e008007, 0x66f66b66a66565a65865665565264d64a64964763d62e62c62862461c61b61760b6076056035ff5f55f35e85e75e55dc5ce5cc5cb5c65ba5b85b65b55b45b35b25b15af5a65a55a459d58e58958757356c56b55b55955854454253853753653553352952551951750d50c5054fd4fb4f74f54ef4ea4e14dd4dc4d44d34d14c94c84b64ac4a44a148e48d48a48948548446f46d46c46245d45745545444d44c44844744644544444244042041e41b41241140f4084064043ff3fa3f73f53e93e23dc3da3d73d63d53d43d03ce3cd3bf3b83b03af3a83a33a139f39e39c39639439239038a37d36b36836135e35a35935834b33a33833633533333133032f32e32d32b3293252b22ae2a62a429d29b29728b28928327727527126e26b26526225e25b25825625425224f24a24723a23122922522321b2152122112102092061f81ed1e91e61d71d61c71c51c11bd1b91b71b41ad1a719f19519219118518318117316d16c16416215f15e15a15515415215114f14d14914214013d13b13a13713612e12c12b12a1121081041000fe0fd0fa0f70e20d90d60d30d00ce0cd0cb0ca0c90c60c50c30bd0a80a70a609d09c09708908808607a06d05c03802b01400c),
(0x66965a65965865764a64963d6255e85cd5b05af59959759559458758658057f57e57d56c56b56a55e55655355154552652551751651050f5065054fe4fd4f44f04ef4dd4d94d749849748c48b46d46146045c45b45944344244144043042f42a4284254224213ff3f13e23dd3db3da3c93c73c63c33c23a33a23a13a039d39c3623271c913e13d1361300f30ee0d60d009a099086, 0x66b66865665463c63a63963863763563462461c61661560a5e75cc5b35b258e58d58858557455f55255054453653552c52b50b50a4fc4f34e24dc48a48446c45a45444d4263e13dc3d73d63cc3cb3ca3af39f3713671f71ca1a31511350f40d709c),
(0x6005ff5dc5c55c45b055f55e55953d53c52a5195114e54d54d349e49d49b48648547147046f46e46945844d44344143f4013dd3d43b23b137834a34933b33931b2ae2a62382351dd18818518117016103f02e014013, 0x6026015dd5af56755a53b53a52952852751e51d51a5124ff4d44d24af4ad46845e45d44c44444244043e4054043df3de3dc3d539e37934d33a33832f32d32c32b32531f31d31c1dc18918618318216e0de0dd0a303e03a02f),
(0x66f66d66c66865a65965865765465364e64b64663a63863763563463362e62c6286226196176126106076055fb5fa5f95f55ed5e95e85db5da5d45d25d15cb5c65c45bf5bd5ba5b85b65b55b45b05af5ae5ac5a75a65a45a359e59c59a59359159058e58d58c58a58858558258158057f57e57d57957557457056f56e56956255355154d54c54a54854454354153f53d53c53852f52c52851d51c51851550e50c50b50a5095075055025015004ff4fc4fa4f94f24ee4ec4eb4e94e74df4dd4dc4d04ce4cb4c84c54c24c14be4bd4bc4b94b84b64b54b34b24ac4a84a34a14a049d49848b47d47b47946946846746646546245f45d45345044944344244144043943742d42b42041e41a41941841741641541441340f40c40b40a4014003fa3f63f53e93e73e63e53d43d33d23ce3cd3c43bf3b83b73a33a23a13a039d39c39938838238137c37937737637537436e36d36435a35735635535435235034a34934434333c33532b3293283273152b52a129e29829729629429128828428327d27c27a27927727427026e26d26a26826626426226125e25225124e24d24c24424123923623222d22921f21d2172142061fc1f81f71f61e81e31e21e01df1dd1d61cf1ca1c91c61c41bf1be1bd1bc1b91b81b61b51b41b01af1ae1ad1a81a719f19b19a19519418918618217b17917517417016f16416116015e15c15a15714f14d14b14a14914814714314113f13a13813212d12512311e11c11511311010d10c10a1081071061030ff0fe0fd0f40f10ee0ec0e90e80e60e50e10df0dd0d30cf0c80c50c40bd0b90b60b20b00a60a209d09a09709309208f08c08a08808007606806505f05c05305104904804604104003f03b03602e02d02802702602301d01401100d00c, 0x67167066e66966266165f65e65c65b65264d64864764564264063c63b63663262f62362162061f61160f60c60b6096086066015f85f35f25f05ee5ec5e75e45e25de5d75d55d35ce5c75c25c05be5bb5b95b75ad5a259f59b59458958758657a57857757356d56b56a56856756656456355855455255054554254053e53b53953353253152b52952752552452352252152051f51b51651251150f50d5085064fb4f44f34f14f04ef4ea4e64e54e44e34e14e04de4da4d94d74d64d44d14cc4c74bf4ba4b44b14ab4a74a449f49b49748e48d47846a46446346045e45544a44844744643a43842e42c41f41d4094023ff3f73f23f03ef3ea3e43e33e13de3da3d93d83d53d13d03cf3cc3c93c53be3bb3ba3b93ae3ad3ac3ab3aa3a93a839838938338037f37837336736335e35b33e33d33733633032f32e32d32c32a3233213162b42b22ae2ac2a62a42a029b29328e28b28927f27527126b26926525f25d25c25925525424b24a24023d23323123022c22021c21b2162152132122102091fd1f01ef1ed1ea1e51da1d81d71d21d11cd1c51c11c01bb1b71ac1aa1a61a219c19919319219119018f18c17e17c17617116e16d16816315b15915615314e14614213e13c13b13413312e12c12a12812612212011d11b1161111091051000fb0fa0f70ed0e20de0da0d90ce0c70c00bc0b50b40b10ae0ab0a70a309f09c09b09408e08b08908708408107d07c07b07a07707507307207106e06b06906005d05b05a05905805705605505204e04d04c04304203c03a03803002402001a00e008),
(0x65161e61a6196175ea5e95dd5dc5ae5ad5a959d59a59357257155a55952652551a5194f84f64c149249048647747546945845745244941c3f43db3da38336a36934d33b33933422f21920e1d61d418f18e17216f16e16b16a15d14b1440e10d903501f, 0x65061d6185f95eb5e65ca5ac5ab5aa5a859c5914f54d94d84d74d64cb4ca49849148f47647446845144843c43b41b3f33d53d43cc3c93b53b339a36836636534c33f33a33833329827121b21a21721221121020f1d71d516d16c14a1481431421410e20ce03903602a016),
(0x66d64e64d64b63162d6286135ef5ee5e05df5d25d15d05cf5ad5ac5a752951b5095074ea4e84d84d44d14c94c64c44b447c46b46845545335e35c35b35a34e34834734634534132f32d31831729e26b26726626526422322220c20b2081ec1cf16313913813211a10b1070cf0b80b004b04904503a03902602201f, 0x65365264f64c63061a6195f65f55bd5bc5b05ae5ab58a58955e54c52a51e51d51c5185155145025004ee4ed4d54d04ce4cb4ca4c54c34b94b349549346a4694564474464434413f63bc3bb3ba3b938a37737636f35d35535335235135034f34233f33032e2a12942091ed1731500b904c048046038023),
(0x66366065d65365262661f60c6025da5cb5c75c45bd5bc5ba53d4d24b548e48d47d47c47b47947847146d45e4074063ef3ec3ea3e93e63dc3cf3b83b138738637937834a34434233c32a32231f31d31c31b2852832771b91b41b31b21a71a519e19515014f05805505200b, 0x66265f65c64664562362260b6015f45e45d95c65c559058f57a56753c5124eb4c24be49c49b47a47046c45d43e4034023f23ee3ed3e83e53dd3d03c43b73b238034b34934334132932832132031e31a28428227d27a1ba1b81b51a619f17015614512c12a0a7),
(0x66d66a66765965364f64d64a64964864664564262b62962762662362162061f61b61961661361261160a6096025ff5fe5fc5f65ee5e75e15de5d95d45d25ce5cd5ca5c65c35c15bd5b35ae5ac5aa5a95a75a159a59959759559459359158e58a58658558458157c57957757557256f56e56956655e55d55b55355255155054f54554454153f53c53a53953252f52c52752452251d51b51751651550b5095065045014fd4fc4fb4f94f84f74f64f24f04ef4ee4ea4e94e74e64e44e24e14df4dc4d94d74d34d24cb4c94c34c24be4bb4b84b74b24aa4a849c49b49a48748647f47747547347246f46e46c46946846546146045c45b45a45945845745444c43943742a42842141941741541341240e40d4054044003fd3f53f43f13f03ef3e53e43e33dd3dc3d93d73d63d43ce3cc3a93a33a139f39e39539439339239139038f38e38d38c38538037c37736235e35935335134f34d34c34b34933e33b33932832031f31e31d31c31b2ae2a629d29728a28728027627526b26a26826526426225d25824f24d24b24424123323223022d22922821f21d21a21621420f20c2092021fc1f31f01ed1ea1d21d11d01ca1c71c61c51c41c01bf1be1bd1bc1bb1ba1b01ab1a91a319e19c19b19a19819119018918817917717617517417317117016c16716416316115f15c15a15415315114d14914814713e13c13913513312f12512311511411010c10b1081051041021011000ff0fc0fa0f90f80ee0ec0eb0ea0e80e50e40e10df0de0dc0d90d80d70d50c60c30c00bf0b90b40b10a50a209e09d09108f08e08d08b08808707e07b07907607207107006906106005f05b05a05905805705505405204604203c03b03603202f02402302001c01400d00c00b009008004, 0x67066c66b66466165e65b65a65264e64c64b64764063c63963763462a62862261c61a61861561460d6046036016005fd5fb5f95f55f25f05ef5ec5e95e25db5da5d75d55d35d15c95c45c25c05bc5b85b65b45ad5ab5a85a55a35a25a059d59c59859658d58b58958357b57156d56a56856156055f55c55855755654e54c54b54a54954854354254053e53d53b53753353152e52d52b52a52952352151e51851450e50d50a5085075055035025004ff4fe4f54f14ed4e84e34dd4da4d84d64d54d44d14cf4cd4ca4c84c64c54c44c14bf4bd4b94b34a94a54a24a149948d48b48848546a46646245e45d45344d44643b43a43843543343142942742241140a4013ff3f63f33ee3e63e13d83cd3ca3c53bb3ba3b93a83a23a038438337f37637537036f36d36c36b36135835635235034e34a34234133d33c33a33832f32d32a3293233192b52b22ac2a42a32a129b29a29829629429128e28928828327c27927727427327026e26d26926726125e25b25625525225124c24824724023d23a23923622c22622522322021c2172152132111fd1e91e61e31e21e11e01dd1d81d61d51cd1b91b61b41ae1ad1a71a619519419218f18c18317e17c17b17a17216f16015d15b15815715615515215014f14a14614514414314113f13b13712c12b12a12812612011f11e11d11b11a11611311211110a1091061030fb0f70ed0e90e70da0d40cf0cd0cc0cb0c90c80c70c50c40b60ae0a80a70a309c09a09409309208a08908408307c07707507306e06d06806205305104e04d04303f03002e02b02801d01700e),
(0x67167066760d5bb5ba5b95b75b55b45b259f59e5845835575245224cc4c64c24be4b445d45244744643c43b43643543443343243142e42d42c42b3d93cd3cb3ca3b63b437237136c36a33b33a3393383343333313282981ff1d21d11c41c319f19e17617514a14711010f10d10c0bf09c08d07907607506506405404d01901601101000b004, 0x66464264060e5f75b15564c54bd4b149148f45e45145043d43943742f3de3d23cf3c83c63c53bd3b53b336b36936533232c32b32731f31d31b29726216416314d14c14911310808908804e01a01700c),
(0x61060f60e5e95e25e15e05d45b259c55d55c55554f54e52c5204d04cf4ce4cd4c44c34bf49d48348248148044f43042f3e23e13c73c63c539636e36d35a3573563233213182ab2a926a26926824123f1ff1fc1fa1d91ab1a117f17d16c0df0de0a60a508f08908006703b03303200d, 0x60d5ed5ec5e35de5b159d56e56955b55855454254153f52b51f5134f24e84c046b45645544e4003fe3fc39737737435b3243222ac2672401fd1da1a20e608c07e040),
(0x6015aa53651c51b4ee4ed4e349649549449348848546f46946836936736436333433323223122f1dc1cc1ca1c91c61c51c31c11bf1be1bc17417315c0f10f00ed0e80e503e, 0x64d6216206025dd5ab5a75a556155a55754754653551a5184e64e54e44cb4ca48746e45836c36a36834d3311dd1cd1c41bd1bb17517215d15b0e403f),
(0x6446216205554fe4fd4c54b14a649a49948d45043c3d538136d32c2482261e61e516716614511c11110f07a075032, 0x64864362362261f5635544c64b24a548e43d43b3de3d43c83a938236e33632b24722514714614411d11b11a11611010c10907c07707607303303002e02d02b),
(0x65763f60a5f35b358f58658552051f5084fc4fb4e24c24be4bd47a45444f43f4083e83e43d73d63c43a33a139f39e38938835632831926e25223d23c1e818c18b18918817116215112c12a1191181130dc0cc0ca0b20a70a50a1091067, 0x65863e6095f45e85e75da5cc5cb55355154553d50e5064f04ec4e14c146d46c45344e43e4103ef3ee3e73e63e33dd3ad3ab3a23a038437535b35734a33c33b33932731a31726d25123a1ea1e916f15515315213712b1120cf0cd0cb0c90a80a60a206d06b),
(0x6155f65f55f15ef5ee5ec5e65e55d459f59d59c59459359258c58b57857657457356354153f5335315304fe4e14db4a64a54a44a348e48c4834824814804634604304113f53c73c53c23bd3bc39c39a39738e38c38b38a35b3342ac2ab2a929024023f2292282032022001fd1fb1f51df1cd1cc15b15a1311291270db08b06a06806705305004c04b, 0x65164463f63363162d62b62961e5fe5fc5f25f05ed5d85d65d35c35c15bf59e59559157757556a56256156055554754053e53652f52e52d52051f5134fd4e24da4ac4a849a48d48b46f46e46246145f45244f44942f3fe3fc3c83c63c33b63b439d39b39638f38d35a33733633333233131731522d21f21e1ff1fa1f81f61e21b015e14b1301280dc0da04d043),
(0x6236226005ff5c656e56d56c56b56556454252a51050f4df4de4d54c44ac45a4444264253e93af38938837435833e32f32d3263252ae2a625d25b2382351f81ba1ae1a916a16615f15e0f40f30c60c30b6009, 0x6105ca5c95c458757c55d54f54352951e51d5044d44c34aa4594453f33ec3d13d03b039938738137334b33d33032e25f25e25c1ad1ac1ab1aa17116b16816715915814e1401340c50c20b5),
(0x6426406175fa5f95f45ed5ea5e65e55e45de5ca5c65ab5a85a152a52951e5074d147347244d40e40d40b3fd3e438538436536035c35532528b28828727423823620b1d51d41b71b61b21941581571060a30a20a109309108a02801d01c01a019, 0x64c64161a6185f35ec5eb5e95e15db5d05c95c45aa5a057254d54c51d4f64d54b749249047f47647444c40c3f43e33b136635f35d3543483463423263192b02a728928527320c1d81b31a810b0f70f609f09208b027),
(0x65664b6426416375fc5f95ca5c65c35c15785775715435425325315274d44a049148f48a46646546446346245943a43842e42c4253ad3ab3a63a437937834333733633032e3263163152b02a729028d23c23922b1e51e31e21e018b16013f12e11e11510a0c80c40c20bb0ad06405a051013010, 0x65564c6406386345fb5f85f75c95c45a957554d52f5284d54bc49f49249048947f47747546745f45a45043943742d42b42640c3d33d23d13ae3ac3a73a534432f32d32c3252ae2a629128e24e23d2381e61e118c17b17a15f13e12d11f0c70c60c306505d014011),
(0x64a64964662760e5bf5bb5b95b75b45a35a257a53152e52d4d34cc4b44b24a745544b43a43842d42b4054023c43bd3bc3b83b739a39638037134434333532a32932232131b31a31931529129027f24b24a2051f21f019c19719018e17b13c0c00bb0b90b80b30b109b09909609209108e08c08708308007b072071070056005004, 0x67167066766566466366065d64562660d6045be5ba5b85b658a58957954b54953252f5245235225215155144f84d24c74bb4b34b14a245644744643943743643543443343243142e42c4044034013d93d83cb3ca3be39b39739539339137f37d37c37231c3161f319819118f1000bf0bc0b209a08d08107d07a07906e055054053),
(0x64f60c60a5df5de5dc5ab55954a54851c5194cf4cd4c949849749649446a46945744f44b41c41b3f23e53dd33f33331b3172332302161c01480e60bd0b406b06906706005b05905704604504003c03603502f024023022020017016008007004, 0x65364e64d6095e05dd5db5bd5ae5ac5aa5a758a55b55a55854b54951b51a5185154ee4d04ce4cb4c847d47b47947146b46845845644e44a43f4073dc36433431c31823122f1c10d80b306805f05c05a05805204101f005),
(0x63c6396046035be59559458257054b54953d53b53a5345315175165134fa4a84a249e49d46b46346146045f45e45d42e42d42c42b41a4184164143f03e23d23d13d03b53b33a73a537336f36e35734a34332125625422d22221f21e21a21920f20e2062051e11b01af17a11f0bc0bb09709608308108007d04e, 0x6386376125fc5fb5f25e35e25d85d75d65d55c35c25c15c05bf5a359358b58157556f54a54853c53352e5285274f94df4de4db4da4c04bf4bc4bb4a74a146a46746646243a4384194174154133e13d33b63b43a63a439b39738f38d38337437036d35634934433732a32432332231625522c22b22322021d21c21421317f17e17d17c17912f1261200fb0bd0ae0ad09408406200e),
(0x67066866266165f65e65c65b6256245d25cf5b556b56a56956856453750b4f44f24f14c748446546445244b44a44643d43c43b43543343143042d42b4003ff3f73ce3cc3ca3c738838638037c36a36936135f34734528a2892802762092082051ed1ec1da1d91d01a61a51a31a21a11771181141031021010fc0f90f80f70f60f00eb0ea0d70d509d09606105c, 0x67166366065d60e5d15d05ce5b458456c5654f34b745144743643443242f42e42c3cb3c638938737f37237136034834633527f2752061d21d117611c1191150ff0fa0f10ec09e09b097056),
(0x65665365164f64a64864463f63363162d62b62962561e61060c60a6045fe5fc5e65d45d25ca5c35c15bf5bd5b25b05ae5a95a359058a58458257c57457257056e56956155d55755555355154f54153f53d53652c52a52452252051c51550e50b5045025004fe4fc4fa4f84f64f44f24f04ee4ec4e64e44df4d54d34cb4c94c44c24be4ac4aa4a84a249a49848a47f47d47b47947747547145244f44d44944344143f42441c41a4184164144124104094074054003fe3fc3f43e43dd3d93ce3a939939539339138b38738538037436c36436236035b35534d34a34233e33b33932c32a32831431331231131030f30e30d30c30b30a3093083073063053043033023013002ff2fe2fd2fc2fb2fa2f92f82f72f62f52f42f32f22f12f02ef2ee2ed2ec2eb2ea2e92e82e72e62e52e42e32e22e12e02df2de2dd2dc2db2da2d92d82d72d62d52d42d32d22d12d02cf2ce2cd2cc2cb2ca2c92c82c72c62c52c42c32c22c12c02bf2be2bd2bc2bb2b6, 0x67166f66d66a66866666366065d65965765565465265064e64b64964764564364163e63d63b63863663263062f62c62a62862662462161d61b61961561461260f60e60b6096076056036026005fd5fb5fa5f85f55f15ee5eb5e75e55e35e05dd5da5d85d65d35d15d05cd5cb5c95c85c55c25c05be5bc5ba5b95b75b55b35b15af5ad5ab5a85a65a45a25a15a059e59b59859659559258f58d58c58958858558358158057e57b57957757657357156f56d56c56856756656556256055f55c55a55655455255054e54c54a54854754654454053e53c53853553453153052d52b52952852752652352151f51e51d51b51a51751451351251151050d50a5095085075065035014ff4fd4fb4f94f74f54f34f14ef4ed4eb4ea4e94e74e54e34e14e04de4dc4db4d94d84d74d64d44d24d14d04ce4cc4ca4c84c74c54c34c14c04bd4ba4b94b64b44b24b04ae4ab4a94a74a64a34a149f49c49949749649449249048c48948748648448348147e47c47a47847647447347046e46c46b46746346145c45b45945845545345144e44c44a44844744544244043e43d43a43843643443243042e42c42942742642342041f41e41d41b41941741541341140f40e40c4084064044033ff3fd3fb3f93f53f33f23f13ef3ee3ed3eb3e83e73e53e33e23e03dc3db3d83d73d63d53d43d33d13cd3cb3c83c73c43c33c13bf3bd3bb3ba3b93b83b63b43b23b03ae3ac3aa3a83a73a53a33a139f39d39b39839739439239038f38d38a38938638438237f37e37b37937637337237036e36b36a36836636336135f35e35d35a35735435335235135034f34e34c34934834634434134033d33c33a33833733533433233032e32b32932732632432232031e31c31a318316)]

/-- The 31 spatial types. -/
def typeList : List (ℕ × ℕ × ℕ × ℕ) := [
(0, 0, 0, 2), (0, 0, 1, 1), (0, 0, 2, 1), (0, 1, 0, 0), (0, 1, 0, 2), (0, 1, 1, 0),
(0, 1, 2, 0), (0, 1, 2, 1), (0, 1, 2, 2), (0, 2, 2, 2), (1, 0, 0, 0), (1, 0, 0, 1),
(1, 0, 1, 0), (1, 0, 1, 1), (1, 0, 2, 1), (1, 0, 2, 2), (1, 1, 0, 2), (1, 1, 1, 2),
(1, 1, 2, 2), (1, 2, 1, 0), (1, 2, 1, 1), (1, 2, 1, 2), (1, 2, 2, 0), (2, 0, 0, 1),
(2, 0, 2, 1), (2, 1, 0, 1), (2, 1, 0, 2), (2, 2, 0, 0), (2, 2, 0, 2), (2, 2, 1, 2),
(2, 2, 2, 2)]
end Data

namespace Cert

/-! ### The checker

A vector over the field with three elements, indexed by the solutions `s`, is stored as a pair of
bit masks: the positions of the value `1` and the positions of the value `-1`. -/

/-- Decoding of interval triples. -/
def decR : ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | 0, _ => []
  | k + 1, c => bif Nat.beq c 0 then [] else
      (Nat.mod c 4096, Nat.mod (Nat.div c 4096) 4096, Nat.mod (Nat.div c 16777216) 4096) ::
        decR k (Nat.div c 68719476736)

/-- Lookup in a tree, least significant bit first. -/
def get : Tr → ℕ → ℕ
  | .l c, _ => c
  | .n a b, i => bif Nat.beq (Nat.mod i 2) 0 then get a (Nat.div i 2) else get b (Nat.div i 2)

/-- The mask of the interval `[l, r)`. -/
def ran (l r : ℕ) : ℕ := Nat.shiftLeft (Nat.sub (Nat.pow 2 (Nat.sub r l)) 1) l

/-- Union of the intervals `[l, b)`. -/
def maskP : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | t :: ts => Nat.lor (ran t.1 t.2.1) (maskP ts)

/-- Union of the intervals `[b, r)`. -/
def maskN : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | t :: ts => Nat.lor (ran t.2.1 t.2.2) (maskN ts)

/-- The interval triples of the `i`-th vector. -/
noncomputable def ranges (i : ℕ) : List (ℕ × ℕ × ℕ) := decR 8 (get Data.rangeTree i)

/-- The `i`-th vector: the three free variables, then the differences `y - z`. -/
noncomputable def env (i : ℕ) : ℕ × ℕ := (maskP (ranges i), maskN (ranges i))

/-- Bit-sliced addition modulo three. -/
def add (a b : ℕ × ℕ) : ℕ × ℕ :=
  (fun t : ℕ => (Nat.xor (Nat.lor a.2 b.2) t, Nat.xor (Nat.lor a.1 b.1) t))
    (Nat.xor (Nat.lor a.1 b.2) (Nat.lor a.2 b.1))

/-- Sum of the vectors indexed by the 12-bit digits of `c`. -/
noncomputable def ev (E : ℕ → ℕ × ℕ) (k : ℕ) : ℕ → ℕ × ℕ :=
  Nat.rec (fun _ => (0, 0)) (fun _ ih c =>
    Nat.rec (0, 0) (fun i _ => add (ih (Nat.div c 4096)) (E i)) (Nat.mod c 4096)) k

/-- Value of a linear form with positive part `c.1` and negative part `c.2`. -/
noncomputable def ev2 (E : ℕ → ℕ × ℕ) (c : ℕ × ℕ) : ℕ × ℕ :=
  add (ev E 2000 c.1) (Prod.swap (ev E 2000 c.2))

/-- All indices of a linear form are below `n`. -/
noncomputable def bounded (n k : ℕ) : ℕ → Bool :=
  Nat.rec (fun _ => true) (fun _ ih c =>
    Nat.rec true (fun i _ => Bool.rec false (ih (Nat.div c 4096)) (Nat.blt i n)) (Nat.mod c 4096)) k

/-- Positions `t` at which the bits `t` and `t + 1` differ. -/
def edge (p : ℕ) : ℕ := Nat.xor p (Nat.shiftRight p 1)

/-- Positions at which a vector changes its value. -/
def edges (v : ℕ × ℕ) : ℕ := Nat.lor (edge v.1) (edge v.2)

/-- The intervals are proper, and no earlier vector changes inside one of them. -/
def rangesOK (C : ℕ) (R : List (ℕ × ℕ × ℕ)) : Bool :=
  R.all fun t => Nat.ble 1 t.1 && Nat.ble (t.1 + 1) t.2.1 && Nat.ble (t.2.1 + 1) t.2.2 &&
    Nat.ble t.2.2 3739 && Nat.beq (Nat.land C (ran t.1 (Nat.sub t.2.2 1))) 0

/-- The test for one equation. -/
noncomputable def stepOK (i C : ℕ) (f : ℕ × ℕ) : Bool :=
  bounded i 2000 f.1 && bounded i 2000 f.2 && rangesOK C (ranges i) &&
  Nat.beq (ev2 env f).1 (Nat.lor (env i).1 (env i).2) &&
  Nat.beq (Nat.land (env i).1 (env i).2) 0

/-- The test for all equations. -/
noncomputable def loop (cs : List (ℕ × ℕ)) : ℕ → ℕ → Bool :=
  List.rec (fun _ _ => true) (fun c _ ih i C =>
    Bool.rec false (Nat.rec false (fun i _ => ih (Nat.add i 2)
      (Nat.lor C (edges (env (Nat.add i 1))))) i) (stepOK i C c)) cs

/-- Changes of the three free variables. -/
noncomputable def cut0 : ℕ := Nat.lor (edges (env 0)) (Nat.lor (edges (env 1)) (edges (env 2)))

/-- Four symplectic coordinates in natural numbers. -/
abbrev Ty := ℕ × ℕ × ℕ × ℕ

/-- The combination of the label forms with coefficients `e` of the types. -/
noncomputable def comb (e : Ty → ℕ) (L : List ((ℕ × ℕ) × Ty)) : ℕ × ℕ :=
  List.rec (0, 0) (fun c _ ih =>
    Nat.rec ih (fun k _ => add ih
      (Nat.rec (ev2 (fun i => (Nat.shiftLeft 1 i, 0)) c.1)
        (fun _ _ => Prod.swap (ev2 (fun i => (Nat.shiftLeft 1 i, 0)) c.1)) k)) (e c.2)) L

/-- The multiplicity coordinates of the label together with their types. -/
noncomputable def typed : List ((ℕ × ℕ) × Ty) := Data.labCodes.zip Data.typeList

/-- Test for the zero vector. -/
def isZ (v : ℕ × ℕ) : Bool := Nat.beq v.1 0 && Nat.beq v.2 0

/-- All ways to remove one entry of a list. -/
def splits {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: l => (a, l) :: (splits l).map fun p => (p.1, a :: p.2)

/-- A representative of the alternating form in natural numbers. -/
def om (v w : Ty) : ℕ :=
  v.1 * w.2.1 + 2 * (v.2.1 * w.1) + (v.2.2.1 * w.2.2.2 + 2 * (v.2.2.2 * w.2.2.1))

/-- Coordinatewise sum. -/
def plus (v w : Ty) : Ty := (v.1 + w.1, v.2.1 + w.2.1, v.2.2.1 + w.2.2.1, v.2.2.2 + w.2.2.2)

/-- Test of all orders of a short list, given the sum and the height of a prefix. -/
def chk : ℕ → List Ty → Ty → ℕ → Bool
  | 0, ws, _, h => ws.isEmpty && Nat.blt 0 (Nat.mod h 3)
  | k + 1, ws, v, h => (ws.isEmpty && Nat.blt 0 (Nat.mod h 3)) || (!ws.isEmpty &&
      (splits ws).all fun p => chk k p.2 (plus v p.1) (h + 2 * om v p.1))

/-- The entries which do not commute with the whole list. -/
def core (ws : List Ty) : List Ty :=
  ws.filter fun w => ws.any fun x => Nat.blt 0 (Nat.mod (om w x) 3)

/-- The order test for one label. -/
def leaf (ws : List Ty) (h : ℕ) : Bool := chk 3 (core ws) (0, 0, 0, 0) h

/-- Skip a test on an empty set of solutions. -/
noncomputable def br (m : ℕ) (b : Bool) : Bool := Nat.rec true (fun _ _ => b) m

/-- The members of `m` at which `v` vanishes. -/
def without (m : ℕ) (v : ℕ × ℕ) : ℕ := Nat.xor m (Nat.land m (Nat.lor v.1 v.2))

/-- Partition a set `m` of solutions by their labels and test each label. -/
noncomputable def dfs (H : ℕ × ℕ) (L : List ((ℕ × ℕ) × Ty)) : ℕ → List Ty → Bool :=
  List.rec
    (fun m ws => br (Nat.land m H.1) (leaf ws 1) &&
      br (Nat.land m H.2) (leaf ws 2) && br (without m H) (leaf ws 0))
    (fun c _ ih m ws => br (Nat.land m (ev2 env c.1).1) (ih (Nat.land m (ev2 env c.1).1) (c.2 :: ws)) &&
      br (Nat.land m (ev2 env c.1).2) (ih (Nat.land m (ev2 env c.1).2) (c.2 :: c.2 :: ws)) &&
      br (without m (ev2 env c.1)) (ih (without m (ev2 env c.1)) ws)) L

/-- The linear form of the height coordinate. -/
noncomputable def hCode : ℕ × ℕ := Data.labCodes.getD 31 (0, 0)

/-- One solution in each of the eight initial classes. -/
def start (a b c : Bool) : ℕ :=
  bif c then (bif b then (bif a then 3735 else 3439) else (bif a then 3435 else 3366))
  else (bif b then (bif a then 3358 else 630) else (bif a then 1 else 0))

/-! ### Kernel evaluation -/

set_option maxRecDepth 100000 in
theorem loop_ok : loop Data.eqCodes 3 cut0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem comb_ok : (isZ (comb (·.1) typed) && isZ (comb (·.2.1) typed) &&
    isZ (comb (·.2.2.1) typed) && isZ (comb (·.2.2.2) typed)) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem dfs_ok : dfs (ev2 env hCode) typed (Nat.sub (Nat.pow 2 3739) 2) [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem lab_bounded : (Data.labCodes.all fun c => bounded 1649 2000 c.1 && bounded 1649 2000 c.2) =
    true := by decide +kernel

set_option maxRecDepth 100000 in
theorem len_ok : Data.eqCodes.length = 1646 := by decide +kernel

theorem type_le : (Data.typeList.all fun t => Nat.ble t.1 2 && Nat.ble t.2.1 2 &&
    Nat.ble t.2.2.1 2 && Nat.ble t.2.2.2 2) = true := by decide +kernel

theorem env2_zero : (env 0).2 = 0 ∧ (env 1).2 = 0 ∧ (env 2).2 = 0 := by decide +kernel

theorem start_ok : ∀ a b c : Bool, start a b c < 3739 ∧
    ((env 0).1.testBit (start a b c) = a ∧ (env 0).2.testBit (start a b c) = false) ∧
    ((env 1).1.testBit (start a b c) = b ∧ (env 1).2.testBit (start a b c) = false) ∧
    ((env 2).1.testBit (start a b c) = c ∧ (env 2).2.testBit (start a b c) = false) ∧
    (start a b c = 0 → a = false ∧ b = false ∧ c = false) := by decide +kernel

/-! ### Soundness of bit-sliced arithmetic -/

/-- The value of a masked vector at position `s`. -/
def val (v : ℕ × ℕ) (s : ℕ) : ZMod 3 :=
  (if v.1.testBit s then 1 else 0) - (if v.2.testBit s then 1 else 0)

/-- The two masks are disjoint at every position. -/
def Dj (v : ℕ × ℕ) : Prop := ∀ s, ¬ (v.1.testBit s = true ∧ v.2.testBit s = true)

lemma tb_lor (a b s : ℕ) : (Nat.lor a b).testBit s = (a.testBit s || b.testBit s) :=
  Nat.testBit_or a b s
lemma tb_land (a b s : ℕ) : (Nat.land a b).testBit s = (a.testBit s && b.testBit s) :=
  Nat.testBit_and a b s
lemma tb_xor (a b s : ℕ) : (Nat.xor a b).testBit s = (a.testBit s ^^ b.testBit s) :=
  Nat.testBit_xor a b s

lemma add_spec {a b : ℕ × ℕ} (ha : Dj a) (hb : Dj b) :
    Dj (add a b) ∧ ∀ s, val (add a b) s = val a s + val b s := by
  have key : ∀ p q r t : Bool, ¬ (p = true ∧ q = true) → ¬ (r = true ∧ t = true) →
      ¬ (((q || t) ^^ ((p || t) ^^ (q || r))) = true ∧
        ((p || r) ^^ ((p || t) ^^ (q || r))) = true) ∧
      ((if ((q || t) ^^ ((p || t) ^^ (q || r))) then (1 : ZMod 3) else 0) -
        (if ((p || r) ^^ ((p || t) ^^ (q || r))) then 1 else 0)) =
      ((if p then 1 else 0) - (if q then 1 else 0)) +
        ((if r then 1 else 0) - (if t then 1 else 0)) := by decide
  constructor
  · intro s
    simp only [add, tb_lor, tb_xor]
    exact (key _ _ _ _ (ha s) (hb s)).1
  · intro s
    simp only [val, add, tb_lor, tb_xor]
    exact (key _ _ _ _ (ha s) (hb s)).2

lemma dj_zero : Dj (0, 0) := fun s h => by simp at h
lemma val_zero (s : ℕ) : val (0, 0) s = 0 := by simp [val]
lemma dj_swap {a : ℕ × ℕ} (ha : Dj a) : Dj a.swap := fun s h => ha s ⟨h.2, h.1⟩
lemma val_swap (a : ℕ × ℕ) (s : ℕ) : val a.swap s = -val a s := by simp [val]

/-- The list of indices coded by the 12-bit digits of `c`. -/
def ix : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, c => match c % 4096 with
    | 0 => []
    | i + 1 => i :: ix k (c / 4096)

lemma ev_spec (E : ℕ → ℕ × ℕ) (k c : ℕ) (hE : ∀ i ∈ ix k c, Dj (E i)) :
    Dj (ev E k c) ∧ ∀ s, val (ev E k c) s = ((ix k c).map fun i => val (E i) s).sum := by
  induction k generalizing c with
  | zero => exact ⟨dj_zero, fun s => val_zero s⟩
  | succ k ih =>
    have h1 : ev E (k + 1) c = Nat.rec (0, 0)
      (fun i _ => add (ev E k (c / 4096)) (E i)) (c % 4096) := rfl
    rw [h1]
    unfold ix at hE ⊢
    cases hc : c % 4096 with
    | zero => exact ⟨dj_zero, fun s => val_zero s⟩
    | succ i =>
      rw [hc] at hE
      have h2 := ih (c / 4096) fun j hj => hE j (List.mem_cons_of_mem _ hj)
      have h3 := add_spec h2.1 (hE i List.mem_cons_self)
      refine ⟨h3.1, fun s => ?_⟩
      change val (add _ _) s = _
      rw [h3.2, h2.2]
      simp only [List.map_cons, List.sum_cons]
      rw [add_comm]

lemma bounded_spec (n k c : ℕ) (h : bounded n k c = true) : ∀ i ∈ ix k c, i < n := by
  induction k generalizing c with
  | zero => intro i hi; simp [ix] at hi
  | succ k ih =>
    have h1 : bounded n (k + 1) c = Nat.rec true
      (fun i _ => Bool.rec false (bounded n k (c / 4096)) (Nat.blt i n)) (c % 4096) := rfl
    rw [h1] at h
    unfold ix
    cases hc : c % 4096 with
    | zero => intro i hi; simp at hi
    | succ i =>
      rw [hc] at h
      change Bool.rec false (bounded n k (c / 4096)) (Nat.blt i n) = true at h
      cases hb : Nat.blt i n with
      | false => rw [hb] at h; exact absurd h Bool.false_ne_true
      | true =>
        rw [hb] at h
        intro j hj
        rcases List.mem_cons.1 hj with rfl | hj
        · exact Nat.ble_eq.mp hb
        · exact ih _ h j hj

/-- The linear form with positive part `c.1` and negative part `c.2`. -/
def lf (c : ℕ × ℕ) : (ℕ → ZMod 3) →+ ZMod 3 where
  toFun v := ((ix 2000 c.1).map fun i => v i).sum - ((ix 2000 c.2).map fun i => v i).sum
  map_zero' := by simp
  map_add' v w := by simp only [Pi.add_apply, List.sum_map_add]; ring

/-- The indices used by a linear form. -/
def Uses (c : ℕ × ℕ) (i : ℕ) : Prop := i ∈ ix 2000 c.1 ∨ i ∈ ix 2000 c.2

lemma lf_congr (c : ℕ × ℕ) {v w : ℕ → ZMod 3} (h : ∀ i, Uses c i → v i = w i) :
    lf c v = lf c w := by
  have h1 : ∀ v, lf c v = ((ix 2000 c.1).map fun i => v i).sum -
      ((ix 2000 c.2).map fun i => v i).sum := fun _ => rfl
  rw [h1, h1, List.map_congr_left fun i hi => h i (.inl hi), List.map_congr_left fun i hi => h i (.inr hi)]

lemma ev2_spec (E : ℕ → ℕ × ℕ) (c : ℕ × ℕ) (hE : ∀ i, Uses c i → Dj (E i)) :
    Dj (ev2 E c) ∧ ∀ s, val (ev2 E c) s = lf c fun i => val (E i) s := by
  have h1 := ev_spec E 2000 c.1 fun i hi => hE i (.inl hi)
  have h2 := ev_spec E 2000 c.2 fun i hi => hE i (.inr hi)
  have h3 := add_spec h1.1 (dj_swap h2.1)
  refine ⟨h3.1, fun s => ?_⟩
  change val (add _ _) s = _ - _
  rw [h3.2, val_swap, h1.2, h2.2, sub_eq_add_neg]

/-! ### Soundness of the equation test -/

lemma tb_ran (l r s : ℕ) : (ran l r).testBit s = true ↔ l ≤ s ∧ s < r := by
  change ((2 ^ (r - l) - 1) <<< l).testBit s = true ↔ _
  rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

lemma tb_maskP (R : List (ℕ × ℕ × ℕ)) (s : ℕ) :
    (maskP R).testBit s = true ↔ ∃ t ∈ R, t.1 ≤ s ∧ s < t.2.1 := by
  induction R with
  | nil => simp [maskP]
  | cons t R ih => simp only [maskP, tb_lor, Bool.or_eq_true, tb_ran, ih, List.exists_mem_cons_iff]

lemma tb_maskN (R : List (ℕ × ℕ × ℕ)) (s : ℕ) :
    (maskN R).testBit s = true ↔ ∃ t ∈ R, t.2.1 ≤ s ∧ s < t.2.2 := by
  induction R with
  | nil => simp [maskN]
  | cons t R ih => simp only [maskN, tb_lor, Bool.or_eq_true, tb_ran, ih, List.exists_mem_cons_iff]

lemma tb_edge {p t : ℕ} (h : ¬ (edge p).testBit t = true) : p.testBit t = p.testBit (t + 1) := by
  rw [edge, tb_xor] at h
  have h1 : (Nat.shiftRight p 1).testBit t = p.testBit (t + 1) := by
    change (p >>> 1).testBit t = _
    rw [Nat.testBit_shiftRight, add_comm]
  rw [h1] at h
  revert h
  generalize p.testBit t = a
  generalize p.testBit (t + 1) = b
  revert a b
  decide

lemma val_edges {v : ℕ × ℕ} {t : ℕ} (h : ¬ (edges v).testBit t = true) :
    val v t = val v (t + 1) := by
  rw [edges, tb_lor, Bool.or_eq_true, not_or] at h
  rw [val, val, tb_edge h.1, tb_edge h.2]

/-- A vector without changes inside `[l, r)` is constant there. -/
lemma val_const {v : ℕ × ℕ} {l r : ℕ}
    (h : ∀ t, l ≤ t → t < r - 1 → ¬ (edges v).testBit t = true) :
    ∀ s, l ≤ s → s < r → val v s = val v l := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => intro _; rfl
  | succ s hs ih =>
    intro hr
    rw [← val_edges (h s hs (by omega)), ih (by omega)]

/-- The content of the test for one equation. -/
structure Good (i : ℕ) (f : ℕ × ℕ) : Prop where
  bnd : ∀ j, Uses f j → j < i
  rng : ∀ t ∈ ranges i, 1 ≤ t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 ≤ 3739 ∧
    ∀ j < i, ∀ s, t.1 ≤ s → s < t.2.2 → val (env j) s = val (env j) t.1
  eqn : ∀ s, (ev2 env f).1.testBit s = ((env i).1.testBit s || (env i).2.testBit s)
  dj : Dj (env i)

lemma stepOK_spec {i C : ℕ} {f : ℕ × ℕ} (h : stepOK i C f = true)
    (hC : ∀ j < i, ∀ t, (edges (env j)).testBit t = true → C.testBit t = true) : Good i f := by
  simp only [stepOK, Bool.and_eq_true, rangesOK, List.all_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro j (hj | hj)
    · exact bounded_spec _ _ _ h1 j hj
    · exact bounded_spec _ _ _ h2 j hj
  · intro t ht
    obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := h3 t ht
    refine ⟨a1, a2, a3, a4, fun j hj => val_const fun s h6 h7 h8 => ?_⟩
    have h9 := congrArg (fun n => n.testBit s) a5
    simp only [tb_land, Nat.zero_testBit, Bool.and_eq_false_iff] at h9
    rcases h9 with h9 | h9
    · rw [hC j hj s h8] at h9; exact absurd h9 (by decide)
    · have := (tb_ran t.1 (Nat.sub t.2.2 1) s).2 ⟨h6, h7⟩
      rw [this] at h9; exact absurd h9 (by decide)
  · intro s; rw [h4, tb_lor]
  · intro s hs
    have := congrArg (fun n => n.testBit s) h5
    simp only [tb_land, hs.1, hs.2, Nat.zero_testBit] at this
    exact absurd this (by decide)

lemma loop_spec (cs : List (ℕ × ℕ)) : ∀ i C, 1 ≤ i → loop cs i C = true →
    (∀ j < i, ∀ t, (edges (env j)).testBit t = true → C.testBit t = true) →
    ∀ j (hj : j < cs.length), Good (i + j) cs[j] := by
  induction cs with
  | nil => intro i C _ _ _ j hj; exact absurd hj (Nat.not_lt_zero _)
  | cons c cs ih =>
    intro i C hi h hC j hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
    have h1 : loop (c :: cs) (i + 1) C = Bool.rec false
        (loop cs (i + 2) (Nat.lor C (edges (env (i + 1))))) (stepOK (i + 1) C c) := rfl
    rw [h1] at h
    cases hs : stepOK (i + 1) C c with
    | false => rw [hs] at h; exact absurd h Bool.false_ne_true
    | true =>
      rw [hs] at h
      cases j with
      | zero => exact stepOK_spec hs hC
      | succ j =>
        have h2 := ih (i + 2) _ (by omega) h (by
          intro j' hj' t ht
          rw [tb_lor, Bool.or_eq_true]
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h3 | rfl
          · exact .inl (hC j' h3 t ht)
          · exact .inr ht) j (Nat.lt_of_succ_lt_succ hj)
        rw [show i + 1 + (j + 1) = i + 2 + j by omega]
        exact h2

/-- The code of equation `j`. -/
noncomputable def eqn (j : ℕ) : ℕ × ℕ := Data.eqCodes.getD j (0, 0)

lemma cut0_spec : ∀ j < 3, ∀ t, (edges (env j)).testBit t = true → cut0.testBit t = true := by
  have h1 : ∀ E : ℕ → ℕ × ℕ, ∀ j < 3, ∀ t, (edges (E j)).testBit t = true →
      (Nat.lor (edges (E 0)) (Nat.lor (edges (E 1)) (edges (E 2)))).testBit t = true := by
    intro E j hj t ht
    rw [tb_lor, tb_lor, Bool.or_eq_true, Bool.or_eq_true]
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · exact .inl ht
    · exact .inr (.inl ht)
    · exact .inr (.inr ht)
  intro j hj t ht
  unfold cut0
  exact h1 env j hj t ht

lemma getD_lt {α : Type} (l : List α) (j : ℕ) (d : α) (h : j < l.length) : l.getD j d = l[j] := by
  simp [h]

lemma good (j : ℕ) (hj : j < 1646) : Good (3 + j) (eqn j) := by
  have hj' : j < Data.eqCodes.length := by rw [len_ok]; exact hj
  have h := loop_spec Data.eqCodes 3 cut0 (Nat.le_add_left 1 2) loop_ok cut0_spec j hj'
  rwa [eqn, getD_lt _ _ _ hj']

lemma start_spec (a b c : Bool) : start a b c < 3739 ∧
    val (env 0) (start a b c) = (if a then 1 else 0) ∧
    val (env 1) (start a b c) = (if b then 1 else 0) ∧
    val (env 2) (start a b c) = (if c then 1 else 0) ∧
    (start a b c = 0 → a = false ∧ b = false ∧ c = false) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := start_ok a b c
  refine ⟨h0, ?_, ?_, ?_, h4⟩
  · rw [val, h1.1, h1.2]; simp
  · rw [val, h2.1, h2.2]; simp
  · rw [val, h3.1, h3.2]; simp

/-- Every Boolean solution of the equations is one of the 3,739 listed solutions. -/
lemma complete (β y z : ℕ → Bool) (V : ℕ → ZMod 3)
    (hV0 : ∀ a < 3, V a = if β a then 1 else 0)
    (hV : ∀ j < 1646, V (3 + j) = (if y j then 1 else 0) - (if z j then 1 else 0))
    (heq : ∀ j < 1646, (if y j then 1 else 0) + (if z j then 1 else 0) = lf (eqn j) V) :
    ∀ n ≤ 1646, ∃ s < 3739, (∀ i < 3 + n, V i = val (env i) s) ∧
      (s = 0 → (∀ a < 3, β a = false) ∧ ∀ j < n, y j = false ∧ z j = false) := by
  intro n
  induction n with
  | zero =>
    intro _
    obtain ⟨h0, h1, h2, h3, h4⟩ := start_spec (β 0) (β 1) (β 2)
    refine ⟨_, h0, ?_, fun h => ⟨?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩⟩
    · intro i hi
      rw [hV0 i hi]
      interval_cases i
      · exact h1.symm
      · exact h2.symm
      · exact h3.symm
    · intro a ha
      obtain ⟨h5, h6, h7⟩ := h4 h
      interval_cases a
      · exact h5
      · exact h6
      · exact h7
  | succ n ih =>
    intro hn
    obtain ⟨s, hs, hval, hzero⟩ := ih (by omega)
    have hn' : n < 1646 := by omega
    have hg := good n hn'
    have hE := ev2_spec env (eqn n) (by
      intro i hi
      have h1 := hg.bnd i hi
      by_cases h3 : i < 3
      · intro t ht
        have h2 : (env i).2 = 0 := by
          interval_cases i
          · exact env2_zero.1
          · exact env2_zero.2.1
          · exact env2_zero.2.2
        rw [h2] at ht
        simp at ht
      · have := (good (i - 3) (by omega)).dj
        rwa [show 3 + (i - 3) = i by omega] at this)
    have hf : val (ev2 env (eqn n)) s = (if y n then 1 else 0) + (if z n then 1 else 0) := by
      rw [hE.2, heq n hn']
      exact lf_congr _ fun i hi => (hval i (hg.bnd i hi)).symm
    have hbit : (ev2 env (eqn n)).1.testBit s = true ↔ val (ev2 env (eqn n)) s = 1 := by
      have h1 := hE.1 s
      rw [val]
      revert h1
      generalize (ev2 env (eqn n)).1.testBit s = p
      generalize (ev2 env (eqn n)).2.testBit s = q
      revert p q
      decide
    have hin : ∀ i, i < 3 + (n + 1) → i < 3 + n ∨ i = 3 + n := by intro i hi; omega
    by_cases hyz : y n = z n
    · -- the solution extends uniquely
      refine ⟨s, hs, ?_, ?_⟩
      · intro i hi
        rcases hin i hi with h | rfl
        · exact hval i h
        · have h1 : ¬ (ev2 env (eqn n)).1.testBit s = true := by
            rw [hbit, hf, hyz]
            cases z n <;> decide
          rw [hg.eqn, Bool.or_eq_true, not_or] at h1
          rw [hV n hn', hyz, sub_self, val]
          simp [h1.1, h1.2]
      · intro h0
        obtain ⟨h1, h2⟩ := hzero h0
        refine ⟨h1, fun j hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact h2 j hj
        · have h3 : lf (eqn j) V = 0 := by
            rw [← map_zero (lf (eqn j))]
            refine lf_congr _ fun i hi => ?_
            have h4 := hg.bnd i hi
            by_cases h5 : i < 3
            · rw [hV0 i h5, h1 i h5]; rfl
            · have h6 := hV (i - 3) (by omega)
              rw [show 3 + (i - 3) = i by omega, (h2 (i - 3) (by omega)).1,
                (h2 (i - 3) (by omega)).2] at h6
              rw [h6]; rfl
          rw [← heq j hn', ← hyz] at h3
          rw [← hyz]
          revert h3
          cases y j <;> decide
    · -- the solution splits
      have h1 : (ev2 env (eqn n)).1.testBit s = true := by
        rw [hbit, hf]
        revert hyz
        cases y n <;> cases z n <;> decide
      have h2 : ∃ t ∈ ranges (3 + n), t.1 ≤ s ∧ s < t.2.2 := by
        rw [hg.eqn, Bool.or_eq_true] at h1
        rcases h1 with h1 | h1
        · obtain ⟨t, ht, h3, h4⟩ := (tb_maskP _ _).1 h1
          obtain ⟨_, _, h5, _⟩ := hg.rng t ht
          exact ⟨t, ht, h3, by omega⟩
        · obtain ⟨t, ht, h3, h4⟩ := (tb_maskN _ _).1 h1
          obtain ⟨_, h5, _, _⟩ := hg.rng t ht
          exact ⟨t, ht, by omega, h4⟩
      obtain ⟨t, ht, h3, h4⟩ := h2
      obtain ⟨h5, h6, h7, h8, h9⟩ := hg.rng t ht
      have hmove : ∀ s', t.1 ≤ s' → s' < t.2.2 → val (env (3 + n)) s' = V (3 + n) →
          ∃ s < 3739, (∀ i < 3 + (n + 1), V i = val (env i) s) ∧
          (s = 0 → (∀ a < 3, β a = false) ∧ ∀ j < n + 1, y j = false ∧ z j = false) := by
        intro s' h10 h11 h12
        refine ⟨s', by omega, ?_, fun h => absurd h (by omega)⟩
        intro i hi
        rcases hin i hi with h | rfl
        · rw [hval i h, h9 i h s h3 h4, h9 i h s' h10 h11]
        · exact h12.symm
      cases hy : y n with
      | true =>
        have hz : z n = false := by rw [hy] at hyz; simpa using hyz
        refine hmove t.1 le_rfl (by omega) ?_
        have h10 : (env (3 + n)).1.testBit t.1 = true := (tb_maskP _ _).2 ⟨t, ht, le_rfl, h6⟩
        have h11 : (env (3 + n)).2.testBit t.1 = false := by
          have := hg.dj t.1
          rw [h10] at this
          simpa using this
        rw [hV n hn', hy, hz, val, h10, h11]
      | false =>
        have hz : z n = true := by rw [hy] at hyz; simpa using hyz
        refine hmove t.2.1 (by omega) (by omega) ?_
        have h10 : (env (3 + n)).2.testBit t.2.1 = true := (tb_maskN _ _).2 ⟨t, ht, le_rfl, h7⟩
        have h11 : (env (3 + n)).1.testBit t.2.1 = false := by
          have := hg.dj t.2.1
          rw [h10] at this
          simpa using this
        rw [hV n hn', hy, hz, val, h10, h11]

/-! ### Soundness of the order test -/

/-- The symplectic vector of a type. -/
def toP (t : Ty) : Sp 2 := ![((t.1 : ZMod 3), (t.2.1 : ZMod 3)), ((t.2.2.1 : ZMod 3), (t.2.2.2 : ZMod 3))]

lemma om_cast (v w : Ty) : ((om v w : ℕ) : ZMod 3) = omega (toP v) (toP w) := by
  have h2 : (2 : ZMod 3) = -1 := by decide
  simp only [om, omega, toP, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  rw [h2]; ring

lemma toP_plus (v w : Ty) : toP (plus v w) = toP v + toP w := by
  funext i
  fin_cases i <;> simp [toP, plus]

lemma cast_ne_zero {h : ℕ} (hh : Nat.blt 0 (Nat.mod h 3) = true) : (h : ZMod 3) ≠ 0 := by
  have h1 : 0 < h % 3 := Nat.ble_eq.mp hh
  rw [Ne, ZMod.natCast_eq_zero_iff]
  omega

lemma mem_splits {α : Type} (a : α) (l ws : List α) (h : (a :: l).Perm ws) :
    ∃ p ∈ splits ws, p.1 = a ∧ l.Perm p.2 := by
  classical
  induction ws generalizing l with
  | nil => exact absurd h (by simp)
  | cons b ws ih =>
    by_cases hab : a = b
    · subst hab
      exact ⟨(a, ws), by simp [splits], rfl, (List.perm_cons a).1 h⟩
    · have hb : b ∈ l := by
        have : b ∈ a :: l := h.mem_iff.2 List.mem_cons_self
        rcases List.mem_cons.1 this with h1 | h1
        · exact absurd h1.symm hab
        · exact h1
      have h1 := List.perm_cons_erase hb
      have h2 : (a :: l.erase b).Perm ws := by
        refine (List.perm_cons b).1 (List.Perm.trans ?_ h)
        exact (List.Perm.swap a b _).trans ((List.perm_cons a).2 h1.symm)
      obtain ⟨p, hp, hp1, hp2⟩ := ih _ h2
      refine ⟨(p.1, b :: p.2), ?_, hp1, h1.trans ((List.perm_cons b).2 hp2)⟩
      simp only [splits, List.mem_cons, List.mem_map]
      exact .inr ⟨p, hp, rfl⟩

lemma chk_spec (k : ℕ) : ∀ (ws : List Ty) (v : Ty) (h : ℕ), chk k ws v h = true →
    ∀ w : List Ty, w.Perm ws →
      (h : ZMod 3) + 2 * omega (toP v) (w.map toP).sum + cor (w.map toP) ≠ 0 := by
  have hnil : ∀ (ws : List Ty) (v : Ty) (h : ℕ), (ws.isEmpty && Nat.blt 0 (Nat.mod h 3)) = true →
    ∀ w : List Ty, w.Perm ws →
      (h : ZMod 3) + 2 * omega (toP v) (w.map toP).sum + cor (w.map toP) ≠ 0 := by
    intro ws v h hc w hw
    rw [Bool.and_eq_true, List.isEmpty_iff] at hc
    rw [hc.1] at hw
    rw [hw.eq_nil]
    simpa [cor] using cast_ne_zero hc.2
  induction k with
  | zero => intro ws v h hc; exact hnil ws v h hc
  | succ k ih =>
    intro ws v h hc w hw
    rw [chk, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · exact hnil ws v h hc w hw
    · rw [Bool.and_eq_true, List.all_eq_true] at hc
      cases w with
      | nil =>
        rw [hw.symm.eq_nil] at hc
        exact absurd hc.1 (by decide)
      | cons a w =>
        obtain ⟨p, hp, rfl, hp2⟩ := mem_splits a w ws hw
        have h1 := ih _ _ _ (hc.2 p hp) w hp2
        rw [toP_plus] at h1
        push_cast at h1
        rw [om_cast, omega_add_left] at h1
        simp only [List.map_cons, List.sum_cons, cor, omega_add_right]
        intro h2
        exact h1 (by linear_combination h2)

lemma omega_sum {s : ℕ} (a : Sp s) (l : List (Sp s)) : omega a l.sum = (l.map (omega a)).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp [omega_add_right, ih]

/-- Entries which commute with the whole list do not change the correction. -/
lemma cor_filter (p : Ty → Bool) (l : List Ty)
    (h : ∀ a ∈ l, p a = false → ∀ b ∈ l, omega (toP a) (toP b) = 0) :
    cor (l.map toP) = cor ((l.filter p).map toP) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih fun x hx hpx b hb =>
      h x (List.mem_cons_of_mem _ hx) hpx b (List.mem_cons_of_mem _ hb)
    cases hp : p a with
    | false =>
      rw [List.filter_cons_of_neg (by simp [hp])]
      simp only [List.map_cons, cor]
      rw [omega_sum, List.map_map, List.sum_eq_zero, mul_zero, zero_add, ih']
      intro x hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
      exact h a List.mem_cons_self hp b (List.mem_cons_of_mem _ hb)
    | true =>
      rw [List.filter_cons_of_pos hp]
      simp only [List.map_cons, cor, ih', omega_sum, List.map_map]
      congr 2
      have h1 : ∀ l' : List Ty, (∀ b ∈ l', b ∈ l) →
          (l'.map (omega (toP a) ∘ toP)).sum =
            ((l'.filter p).map (omega (toP a) ∘ toP)).sum := by
        intro l'
        induction l' with
        | nil => intro _; rfl
        | cons b l' ih2 =>
          intro hl
          have h2 := ih2 fun b hb => hl b (List.mem_cons_of_mem _ hb)
          cases hb : p b with
          | true => rw [List.filter_cons_of_pos hb]; simp [h2]
          | false =>
            rw [List.filter_cons_of_neg (by simp [hb])]
            have h3 := h b (List.mem_cons_of_mem _ (hl b List.mem_cons_self)) hb a
              List.mem_cons_self
            rw [List.map_cons, List.sum_cons, h2, Function.comp_apply, omega_swap, h3, neg_zero,
              zero_add]
      exact h1 l fun _ hb => hb

lemma leaf_spec (ws : List Ty) (h : ℕ) (hc : leaf ws h = true) (w : List Ty) (hw : w.Perm ws) :
    (h : ZMod 3) + cor (w.map toP) ≠ 0 := by
  set p : Ty → Bool := fun w => ws.any fun x => Nat.blt 0 (Nat.mod (om w x) 3) with hp
  rw [cor_filter p w]
  · have h1 := chk_spec 3 _ _ _ hc (w.filter p) (hw.filter p)
    have h2 : toP (0, 0, 0, 0) = 0 := by
      funext i; fin_cases i <;> simp [toP]
    rwa [h2, omega_zero_left, mul_zero, add_zero] at h1
  · intro a _ hpa b hb
    rw [hp] at hpa
    simp only [List.any_eq_false] at hpa
    have h1 := hpa b (hw.mem_iff.1 hb)
    rw [← om_cast, ZMod.natCast_eq_zero_iff]
    have h2 : ¬ 0 < om a b % 3 := fun h => h1 (Nat.ble_eq.mpr h)
    omega

/-! ### Soundness of the partition by labels -/

lemma br_spec {m : ℕ} {b : Bool} {s : ℕ} (h : br m b = true) (hs : m.testBit s = true) :
    b = true := by
  cases m with
  | zero => simp at hs
  | succ m => exact h

lemma tb_without {m : ℕ} {v : ℕ × ℕ} {s : ℕ} (hm : m.testBit s = true)
    (h1 : v.1.testBit s = false) (h2 : v.2.testBit s = false) :
    (without m v).testBit s = true := by
  simp [without, hm, h1, h2]

lemma dfs_spec (H : ℕ × ℕ) (hH : Dj H) (L : List ((ℕ × ℕ) × Ty)) (s : ℕ)
    (hL : ∀ c ∈ L, Dj (ev2 env c.1)) : ∀ (m : ℕ) (ws : List Ty), dfs H L m ws = true →
    m.testBit s = true → ∃ (ws' : List Ty) (h : ℕ), leaf ws' h = true ∧ (h : ZMod 3) = val H s ∧
      ws'.Perm ((L.flatMap fun c => List.replicate (val (ev2 env c.1) s).val c.2) ++ ws) := by
  induction L with
  | nil =>
    intro m ws h hm
    have h1 : (br (Nat.land m H.1) (leaf ws 1) &&
      br (Nat.land m H.2) (leaf ws 2) && br (without m H) (leaf ws 0)) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h1
    obtain ⟨⟨h1, h2⟩, h3⟩ := h1
    have hd := hH s
    cases ha : H.1.testBit s with
    | true =>
      have hb : H.2.testBit s = false := by simpa [ha] using hd
      refine ⟨ws, 1, br_spec h1 (s := s) (by rw [tb_land, hm, ha]; rfl), ?_, List.Perm.refl _⟩
      simp [val, ha, hb]
    | false =>
      cases hb : H.2.testBit s with
      | true =>
        refine ⟨ws, 2, br_spec h2 (s := s) (by rw [tb_land, hm, hb]; rfl), ?_, List.Perm.refl _⟩
        rw [val, ha, hb]; decide
      | false =>
        refine ⟨ws, 0, br_spec h3 (tb_without hm ha hb), ?_, List.Perm.refl _⟩
        simp [val, ha, hb]
  | cons c L ih =>
    intro m ws h hm
    have ih' := ih fun c hc => hL c (List.mem_cons_of_mem _ hc)
    have h1 : (br (Nat.land m (ev2 env c.1).1) (dfs H L (Nat.land m (ev2 env c.1).1) (c.2 :: ws)) &&
      br (Nat.land m (ev2 env c.1).2) (dfs H L (Nat.land m (ev2 env c.1).2) (c.2 :: c.2 :: ws)) &&
      br (without m (ev2 env c.1)) (dfs H L (without m (ev2 env c.1)) ws)) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h1
    obtain ⟨⟨h1, h2⟩, h3⟩ := h1
    have hd := hL c List.mem_cons_self s
    rw [List.flatMap_cons]
    cases ha : (ev2 env c.1).1.testBit s with
    | true =>
      have hb : (ev2 env c.1).2.testBit s = false := by simpa [ha] using hd
      have hm' : (Nat.land m (ev2 env c.1).1).testBit s = true := by rw [tb_land, hm, ha]; rfl
      obtain ⟨ws', k, h4, h5, h6⟩ := ih' _ _ (br_spec h1 hm') hm'
      refine ⟨ws', k, h4, h5, h6.trans ?_⟩
      rw [val, ha, hb]
      exact List.perm_middle
    | false =>
      cases hb : (ev2 env c.1).2.testBit s with
      | true =>
        have hm' : (Nat.land m (ev2 env c.1).2).testBit s = true := by rw [tb_land, hm, hb]; rfl
        obtain ⟨ws', k, h4, h5, h6⟩ := ih' _ _ (br_spec h2 hm') hm'
        refine ⟨ws', k, h4, h5, h6.trans ?_⟩
        rw [val, ha, hb]
        exact List.perm_middle.trans ((List.perm_cons _).2 List.perm_middle)
      | false =>
        have hm' := tb_without hm ha hb
        obtain ⟨ws', k, h4, h5, h6⟩ := ih' _ _ (br_spec h3 hm') hm'
        refine ⟨ws', k, h4, h5, h6.trans ?_⟩
        rw [val, ha, hb]
        exact List.Perm.refl _

/-! ### Soundness of the kernel condition -/

lemma isZ_val {v : ℕ × ℕ} (h : isZ v = true) (s : ℕ) : val v s = 0 := by
  rw [isZ, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h
  simp [val, h.1, h.2]

lemma unit_spec (c : ℕ × ℕ) : Dj (ev2 (fun i => (Nat.shiftLeft 1 i, 0)) c) ∧
    ∀ s, val (ev2 (fun i => (Nat.shiftLeft 1 i, 0)) c) s = lf c fun i => if i = s then 1 else 0 := by
  have h := ev2_spec (fun i => (Nat.shiftLeft 1 i, 0)) c (fun i _ s hs => by simp at hs)
  refine ⟨h.1, fun s => (h.2 s).trans (lf_congr c fun i _ => ?_)⟩
  have h1 : (Nat.shiftLeft 1 i).testBit s = decide (i = s) := by
    change (1 <<< i).testBit s = _
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
  simp only [val, h1, Nat.zero_testBit, decide_eq_true_eq, Bool.false_eq_true, ite_false, sub_zero]

lemma comb_spec (e : Ty → ℕ) (L : List ((ℕ × ℕ) × Ty)) (he : ∀ c ∈ L, e c.2 ≤ 2) :
    Dj (comb e L) ∧ ∀ s, val (comb e L) s =
      (L.map fun c => (e c.2 : ZMod 3) * lf c.1 fun i => if i = s then 1 else 0).sum := by
  induction L with
  | nil => exact ⟨dj_zero, fun s => val_zero s⟩
  | cons c L ih =>
    have ih' := ih fun c hc => he c (List.mem_cons_of_mem _ hc)
    have h1 : comb e (c :: L) = Nat.rec (comb e L) (fun k _ => add (comb e L)
      (Nat.rec (ev2 (fun i => (Nat.shiftLeft 1 i, 0)) c.1)
        (fun _ _ => Prod.swap (ev2 (fun i => (Nat.shiftLeft 1 i, 0)) c.1)) k)) (e c.2) := rfl
    have hu := unit_spec c.1
    have h2 := he c List.mem_cons_self
    rw [h1]
    simp only [List.map_cons, List.sum_cons]
    obtain h3 | h3 | h3 : e c.2 = 0 ∨ e c.2 = 1 ∨ e c.2 = 2 := by omega
    · rw [h3]
      refine ⟨ih'.1, fun s => ?_⟩
      rw [← ih'.2]; simp
    · rw [h3]
      have h4 := add_spec ih'.1 hu.1
      refine ⟨h4.1, fun s => ?_⟩
      change val (add _ _) s = _
      rw [h4.2, ih'.2, hu.2]
      push_cast; ring
    · rw [h3]
      have h4 := add_spec ih'.1 (dj_swap hu.1)
      refine ⟨h4.1, fun s => ?_⟩
      change val (add _ (Prod.swap _)) s = _
      rw [h4.2, ih'.2, val_swap, hu.2]
      have h5 : ((2 : ℕ) : ZMod 3) = -1 := by decide
      rw [h5]; ring

/-! ### The columns of the counterexample -/

/-- The index set of the 3,295 central terms: three free variables, then two for each equation. -/
abbrev J := Fin 3 ⊕ (Fin 1646 × Bool)

/-- The contribution of a variable to the vector `(x₀, x₁, x₂, y₀ - z₀, y₁ - z₁, …)`. -/
def vb : J → ℕ → ZMod 3
  | .inl a, i => if (a : ℕ) = i then 1 else 0
  | .inr (j, false), i => if 3 + (j : ℕ) = i then 1 else 0
  | .inr (j, true), i => -(if 3 + (j : ℕ) = i then 1 else 0)

/-- The coefficient of a variable in `y_j + z_j`. -/
def newVar : J → ℕ → ZMod 3
  | .inl _, _ => 0
  | .inr (j', _), j => if (j' : ℕ) = j then 1 else 0

/-- The coefficient of a variable in equation `j`, that is in `y_j + z_j - f_j`. -/
noncomputable def q (x : J) (j : ℕ) : ZMod 3 := newVar x j - lf (eqn j) (vb x)

/-- The form of the label coordinate `c`. -/
noncomputable def lab (c : ℕ) : ℕ × ℕ := Data.labCodes.getD c (0, 0)

/-- The label of a variable: the multiplicity part. -/
noncomputable def labB (x : J) (c : Fin 31) : ZMod 3 := lf (lab c) (vb x)

/-- The label of a variable: the height. -/
noncomputable def labH (x : J) : ZMod 3 := lf (lab 31) (vb x)

/-- The type with index `i`. -/
def ty (i : ℕ) : Ty := Data.typeList.getD i (0, 0, 0, 0)

/-- The four pivot types. -/
def piv : Fin 4 → Fin 31 := ![0, 1, 3, 10]

theorem piv_ok : ∀ c : Fin 4 → ZMod 3, ∑ p, c p • toP (ty (piv p)) = 0 → c = 0 := by
  decide +kernel

theorem typed_eq : typed = (List.finRange 31).map fun c : Fin 31 => (lab c, ty c) := by
  rfl

lemma len_lab : Data.labCodes.length = 32 := by rfl

lemma lab_uses {c : ℕ} (hc : c < 32) {i : ℕ} (hi : Uses (lab c) i) : i < 1649 := by
  have h1 := List.all_eq_true.1 lab_bounded (lab c) (by
    have h2 : c < Data.labCodes.length := by rw [len_lab]; exact hc
    rw [lab, getD_lt _ _ _ h2]
    exact List.getElem_mem h2)
  rw [Bool.and_eq_true] at h1
  rcases hi with hi | hi
  · exact bounded_spec _ _ _ h1.1 i hi
  · exact bounded_spec _ _ _ h1.2 i hi

lemma env_dj {i : ℕ} (hi : i < 1649) : Dj (env i) := by
  by_cases h3 : i < 3
  · intro t ht
    have h2 : (env i).2 = 0 := by
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      · exact env2_zero.1
      · exact env2_zero.2.1
      · exact env2_zero.2.2
    rw [h2] at ht
    simp at ht
  · have := (good (i - 3) (by omega)).dj
    rwa [show 3 + (i - 3) = i by omega] at this

lemma sum_map_finRange' {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin n → M) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]

/-- A combination of types vanishes when its four coordinates do. -/
lemma sum_toP_eq_zero {n : ℕ} (g : Fin n → ZMod 3) (t : Fin n → Ty)
    (h1 : ∑ c, ((t c).1 : ZMod 3) * g c = 0) (h2 : ∑ c, ((t c).2.1 : ZMod 3) * g c = 0)
    (h3 : ∑ c, ((t c).2.2.1 : ZMod 3) * g c = 0) (h4 : ∑ c, ((t c).2.2.2 : ZMod 3) * g c = 0) :
    ∑ c, g c • toP (t c) = 0 := by
  funext i
  rw [Finset.sum_apply]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
    fin_cases i
    · exact (Finset.sum_congr rfl fun c _ => mul_comm _ _).trans h1
    · exact (Finset.sum_congr rfl fun c _ => mul_comm _ _).trans h3
  · rw [Prod.snd_sum]
    fin_cases i
    · exact (Finset.sum_congr rfl fun c _ => mul_comm _ _).trans h2
    · exact (Finset.sum_congr rfl fun c _ => mul_comm _ _).trans h4

lemma ker_coord (e : Ty → ℕ) (he : ∀ c ∈ typed, e c.2 ≤ 2) (hz : isZ (comb e typed) = true)
    (s : ℕ) : ∑ c : Fin 31, (e (ty c) : ZMod 3) * lf (lab c) (fun i => if i = s then 1 else 0) =
      0 := by
  have h1 := (comb_spec e typed he).2 s
  rw [isZ_val hz s, typed_eq, List.map_map, sum_map_finRange'] at h1
  exact h1.symm

lemma ker_unit (s : ℕ) :
    ∑ c : Fin 31, lf (lab c) (fun i => if i = s then 1 else 0) • toP (ty c) = 0 := by
  have hle : ∀ c ∈ typed, c.2.1 ≤ 2 ∧ c.2.2.1 ≤ 2 ∧ c.2.2.2.1 ≤ 2 ∧ c.2.2.2.2 ≤ 2 := by
    intro c hc
    have h1 := List.all_eq_true.1 type_le c.2 (List.of_mem_zip hc).2
    simp only [Bool.and_eq_true, Nat.ble_eq] at h1
    exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩
  have h := comb_ok
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact sum_toP_eq_zero _ _ (ker_coord (·.1) (fun c hc => (hle c hc).1) h1 s)
    (ker_coord (·.2.1) (fun c hc => (hle c hc).2.1) h2 s)
    (ker_coord (·.2.2.1) (fun c hc => (hle c hc).2.2.1) h3 s)
    (ker_coord (·.2.2.2) (fun c hc => (hle c hc).2.2.2) h4 s)

/-- Every label lies in the kernel of the type map. -/
lemma ker_label (x : J) : ∑ c : Fin 31, labB x c • toP (ty c) = 0 := by
  have hv : ∀ s : ℕ, (fun i => if s = i then (1 : ZMod 3) else 0) = fun i => if i = s then 1 else 0 :=
    fun s => funext fun i => by simp only [eq_comm]
  rcases x with a | ⟨j, _ | _⟩
  · have := ker_unit a
    rw [← hv] at this
    exact this
  · have := ker_unit (3 + j)
    rw [← hv] at this
    exact this
  · have := ker_unit (3 + j)
    rw [← hv] at this
    have h1 : ∀ c : Fin 31, labB (.inr (j, true)) c =
        -lf (lab c) (fun i => if 3 + (j : ℕ) = i then 1 else 0) := fun c =>
      map_neg (lf (lab c)) (fun i => if 3 + (j : ℕ) = i then 1 else 0)
    simp only [h1, neg_smul, Finset.sum_neg_distrib, this, neg_zero]

lemma sum_J {M : Type*} [AddCommMonoid M] (X : Finset J) (φ : J → M) :
    ∑ x ∈ X, φ x = ∑ a : Fin 3, (if .inl a ∈ X then φ (.inl a) else 0) +
      ∑ j : Fin 1646, ((if .inr (j, true) ∈ X then φ (.inr (j, true)) else 0) +
        (if .inr (j, false) ∈ X then φ (.inr (j, false)) else 0)) := by
  have h1 : ∑ x ∈ X, φ x = ∑ x : J, if x ∈ X then φ x else 0 := by simp
  rw [h1, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]

/-- Every nonempty selection of columns with vanishing quotient sum has an allowed label. -/
theorem allowed (X : Finset J) (hX : X.Nonempty) (hq : ∀ j < 1646, ∑ x ∈ X, q x j = 0) :
    Allowed (fun c : Fin 31 => toP (ty c)) (∑ x ∈ X, labB x) (∑ x ∈ X, labH x) := by
  set V : ℕ → ZMod 3 := ∑ x ∈ X, vb x with hVdef
  have hlf : ∀ c, ∑ x ∈ X, lf c (vb x) = lf c V := fun c => (map_sum (lf c) vb X).symm
  set β : ℕ → Bool := fun a => decide (∃ h : a < 3, (Sum.inl ⟨a, h⟩ : J) ∈ X) with hβ
  set y : ℕ → Bool := fun a => decide (∃ h : a < 1646, (Sum.inr (⟨a, h⟩, false) : J) ∈ X) with hy
  set z : ℕ → Bool := fun a => decide (∃ h : a < 1646, (Sum.inr (⟨a, h⟩, true) : J) ∈ X) with hz
  have hV0 : ∀ a < 3, V a = if β a then 1 else 0 := by
    intro a ha
    rw [hVdef, Finset.sum_apply, sum_J, Finset.sum_eq_single (⟨a, ha⟩ : Fin 3),
      Finset.sum_eq_zero, add_zero]
    · simp [vb, hβ, ha]
    · intro j _
      have : ¬ 3 + (j : ℕ) = a := by omega
      simp [vb, this]
    · intro b _ hb
      have : ¬ (b : ℕ) = a := fun h => hb (Fin.ext h)
      simp [vb, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hV : ∀ j < 1646, V (3 + j) = (if y j then 1 else 0) - (if z j then 1 else 0) := by
    intro j hj
    rw [hVdef, Finset.sum_apply, sum_J, Finset.sum_eq_zero, zero_add,
      Finset.sum_eq_single (⟨j, hj⟩ : Fin 1646)]
    · simp only [vb, hy, hz, hj, exists_true_left, decide_eq_true_eq, ite_true]
      split_ifs <;> decide
    · intro b _ hb
      have : ¬ (b : ℕ) = j := fun h => hb (Fin.ext h)
      simp [vb, this]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _
      have : ¬ (a : ℕ) = 3 + j := by omega
      simp [vb, this]
  have heq : ∀ j < 1646, (if y j then 1 else 0) + (if z j then 1 else 0) = lf (eqn j) V := by
    intro j hj
    have h1 := hq j hj
    simp only [q, Finset.sum_sub_distrib, hlf] at h1
    rw [← sub_eq_zero.1 h1, sum_J, Finset.sum_eq_zero, zero_add,
      Finset.sum_eq_single (⟨j, hj⟩ : Fin 1646)]
    · simp only [newVar, hy, hz, hj, exists_true_left, decide_eq_true_eq, ite_true]
      rw [add_comm]
    · intro b _ hb
      have : ¬ (b : ℕ) = j := fun h => hb (Fin.ext h)
      simp [newVar, this]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _
      simp [newVar]
  obtain ⟨s, hs, hval, hzero⟩ := complete β y z V hV0 hV heq 1646 le_rfl
  have hs0 : s ≠ 0 := by
    intro h0
    obtain ⟨h1, h2⟩ := hzero h0
    obtain ⟨x, hx⟩ := hX
    rcases x with a | ⟨j, _ | _⟩
    · have := h1 a a.2
      rw [hβ, decide_eq_false_iff_not] at this
      exact this ⟨a.2, hx⟩
    · have := (h2 j j.2).1
      rw [hy, decide_eq_false_iff_not] at this
      exact this ⟨j.2, hx⟩
    · have := (h2 j j.2).2
      rw [hz, decide_eq_false_iff_not] at this
      exact this ⟨j.2, hx⟩
  have hlabel : ∀ c < 32, Dj (ev2 env (lab c)) ∧ val (ev2 env (lab c)) s = lf (lab c) V := by
    intro c hc
    have h1 := ev2_spec env (lab c) fun i hi => env_dj (lab_uses hc hi)
    exact ⟨h1.1, (h1.2 s).trans (lf_congr _ fun i hi => (hval i (lab_uses hc hi)).symm)⟩
  have hbit : (Nat.sub (Nat.pow 2 3739) 2).testBit s = true := by
    have h1 : ∀ n, 1 ≤ n → Nat.sub (Nat.pow 2 n) 2 = ran 1 n := by
      intro n hn
      change 2 ^ n - 2 = (2 ^ (n - 1) - 1) <<< 1
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [Nat.shiftLeft_eq, Nat.add_sub_cancel, pow_succ, Nat.sub_mul]
    rw [h1 3739 (Nat.le_add_left 1 3738), tb_ran]
    exact ⟨Nat.one_le_iff_ne_zero.2 hs0, hs⟩
  obtain ⟨ws, h, h1, h2, h3⟩ := dfs_spec (ev2 env hCode) (hlabel 31 (by norm_num)).1 typed s (by
    intro c hc
    rw [typed_eq, List.mem_map] at hc
    obtain ⟨i, _, rfl⟩ := hc
    exact (hlabel i (by omega)).1) _ _ dfs_ok hbit
  have hh : (h : ZMod 3) = ∑ x ∈ X, labH x := by
    rw [h2]
    exact (hlabel 31 (by norm_num)).2.trans (hlf _).symm
  intro w hw
  have h4 := leaf_spec ws h h1 (w.map fun c : Fin 31 => ty c) (by
    refine List.Perm.trans ?_ h3.symm
    rw [List.append_nil, typed_eq, List.flatMap_map]
    have h5 : w.Perm ((List.finRange 31).flatMap fun c =>
        List.replicate ((∑ x ∈ X, labB x) c).val c) := by
      rw [List.perm_iff_count]
      intro c
      rw [hw c, List.count_flatMap, sum_map_finRange', Finset.sum_eq_single c]
      · simp
      · intro b _ hb
        simp [List.count_replicate, hb]
      · simp
    refine (h5.map _).trans ?_
    rw [List.map_flatMap]
    refine List.Perm.of_eq (List.flatMap_congr fun c _ => ?_)
    rw [List.map_replicate, (hlabel c (by omega)).2, ← hlf, Finset.sum_apply]
    rfl)
  rw [hh, List.map_map] at h4
  exact h4

end Cert

/-! ## The counterexample -/

/-- The 3,357 listed elements, with radical coordinates indexed by the 31 types and the last 1,642
equations. -/
noncomputable def witness : Multiset (Extraspecial 2 × Multiplicative (Fin 31 ⊕ Fin 1642 → ZMod 3)) :=
  (Finset.univ : Finset ((Fin 31 × Fin 2) ⊕ Cert.J)).val.map
    (term (fun c => Cert.toP (Cert.ty c)) Cert.piv Cert.labB Cert.labH
      (fun x (p : Fin 4) => Cert.q x p) (fun x (j : Fin 1642) => Cert.q x (4 + j)))

theorem witness_productOneFree : ProductOneFree witness := by
  refine transfer _ _ _ _ _ _ Cert.piv_ok Cert.ker_label ?_
  intro X hX hu hz
  refine Cert.allowed X hX fun j hj => ?_
  by_cases h4 : j < 4
  · have := congrFun hu ⟨j, h4⟩
    rwa [Finset.sum_apply] at this
  · have := congrFun hz ⟨j - 4, by omega⟩
    rw [Finset.sum_apply] at this
    simp only [show 4 + (j - 4) = j by omega] at this
    exact this

theorem witness_card : witness.card = 3357 := by
  rw [witness, Multiset.card_map, Finset.card_val, Finset.card_univ]
  simp

/-- Relabelling of the radical coordinates. -/
def reindex : Extraspecial 2 × Multiplicative (Fin 31 ⊕ Fin 1642 → ZMod 3) →* Grp 2 1673 where
  toFun g := (g.1, Multiplicative.ofAdd fun i : Fin (31 + 1642) =>
    Multiplicative.toAdd g.2 (finSumFinEquiv.symm i))
  map_one' := rfl
  map_mul' _ _ := rfl

lemma reindex_injective : Function.Injective reindex := by
  intro g k h
  refine Prod.ext (congrArg (fun x : Grp 2 1673 => x.1) h) ?_
  refine Multiplicative.toAdd.injective (funext fun i => ?_)
  have h1 := congrFun (congrArg (fun x : Grp 2 1673 => Multiplicative.toAdd x.2) h)
    (finSumFinEquiv i)
  change Multiplicative.toAdd g.2 (finSumFinEquiv.symm (finSumFinEquiv i)) =
    Multiplicative.toAdd k.2 (finSumFinEquiv.symm (finSumFinEquiv i)) at h1
  rwa [Equiv.symm_apply_apply] at h1

/-- An explicit list of 3,357 elements of `E_2 × C_3^1673` in which no nonempty subcollection has
an ordering with product the identity. -/
theorem exists_productOneFree_3357 :
    ∃ S : Multiset (Grp 2 1673), S.card = 3357 ∧ ProductOneFree S :=
  ⟨witness.map reindex, by rw [Multiset.card_map, witness_card],
    witness_productOneFree.map reindex reindex_injective⟩

/-- `d(E_2 × C_3^1673) ≥ 3357`, one more than the value `2 · 1673 + 10` proposed by Volkmann. -/
theorem smallDavenport_ge_3357 : 3357 ≤ smallDavenport (Grp 2 1673) := by
  obtain ⟨S, h1, h2⟩ := exists_productOneFree_3357
  rw [← h1]
  exact h2.card_le

/-- The lower bound `d(E_s × C_3^r) ≥ 4s + 2r + 3` for `s ≥ 2` and `s + r ≥ 1675`. -/
theorem smallDavenport_lower_bound (s r : ℕ) (hs : 2 ≤ s) (hsr : 1675 ≤ s + r) :
    4 * s + 2 * r + 3 ≤ smallDavenport (Grp s r) := by
  have := lower_bound_propagation smallDavenport_ge_3357 s r hs hsr
  omega

/-- Volkmann's formula fails at every rank from 1,673 on. -/
theorem volkmann_formula_fails_of_ge (r : ℕ) (hr : 1673 ≤ r) :
    2 * r + 10 < smallDavenport (Grp 2 r) := by
  have := smallDavenport_lower_bound 2 r le_rfl (by omega)
  omega

/-- **Disproof of Volkmann's all-rank formula** `d(E_2 × C_3^r) = 2r + 10`. -/
theorem volkmann_formula_false : ¬ ∀ r : ℕ, smallDavenport (Grp 2 r) = 2 * r + 10 := by
  intro h
  have h1 := volkmann_formula_fails_of_ge 1673 le_rfl
  rw [h 1673] at h1
  exact lt_irrefl _ h1

/-- The lower bound `d(E_s) ≥ 4s + 3` for the extraspecial groups themselves, `s ≥ 1675`. -/
theorem smallDavenport_extraspecial_lower_bound (s : ℕ) (hs : 1675 ≤ s) :
    4 * s + 3 ≤ smallDavenport (Extraspecial s) :=
  (smallDavenport_lower_bound s 0 (by omega) (by omega)).trans
    (smallDavenport_mono (MonoidHom.fst (Extraspecial s) (Multiplicative (Fin 0 → ZMod 3)))
      fun _ _ h => Prod.ext h (Subsingleton.elim _ _))

/-- The exact value, **conditional** on Volkmann's upper bound (arXiv 2611.31324, Theorem 1) for
the pair `(s, r)`. The upper bound is a hypothesis and is not proved here. -/
theorem smallDavenport_eq_of_volkmann_upper_bound (s r : ℕ) (hs : 2 ≤ s) (hsr : 1675 ≤ s + r)
    (volkmann_upper : smallDavenport (Grp s r) ≤ 4 * s + 2 * r + 3) :
    smallDavenport (Grp s r) = 4 * s + 2 * r + 3 :=
  le_antisymm volkmann_upper (smallDavenport_lower_bound s r hs hsr)

end ExtraspecialDavenport
