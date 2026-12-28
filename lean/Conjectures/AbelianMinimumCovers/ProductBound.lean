import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.FieldTheory.Finiteness
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic.Group

/-!
# Groups with a large cyclic and a large elementary abelian subgroup

Let `G` be a finite `p`-group with an element `x` of order `p ^ m` and an elementary abelian subgroup
`E` of order `p ^ m`. Then `|G| ≥ p ^ (2 * m - 1)`. If equality holds then every element of `G` has
the form `x ^ i * e` with `e ∈ E`, and `ProductExclusion` uses this to exclude certain abelian
subgroups of `G` for odd `p` and `m ≥ 4`, and for `p = 2` and `m = 5`.
-/

namespace AbelianMinimumCovers

open Subgroup

universe u

variable {G : Type u} [Group G] {p : ℕ}

/-- The subgroup `E` is commutative and all its elements have `p`-th power `1`. -/
structure IsElementary (p : ℕ) (E : Subgroup G) : Prop where
  pow_eq : ∀ e ∈ E, e ^ p = 1
  comm : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a

section Counting

variable [Finite G]

omit [Finite G] in
lemma card_zpowers_inf_le [Fact p.Prime] (x : G) {E : Subgroup G} (hE : IsElementary p E) :
    Nat.card (zpowers x ⊓ E : Subgroup G) ≤ p := by
  have hc : IsCyclic (zpowers x ⊓ E : Subgroup G) :=
    isCyclic_of_injective (inclusion (inf_le_left : zpowers x ⊓ E ≤ zpowers x))
      (inclusion_injective _)
  obtain ⟨g, hg⟩ := hc.exists_generator
  rw [← orderOf_eq_card_of_forall_mem_zpowers hg]
  refine Nat.le_of_dvd (Fact.out (p := p.Prime)).pos (orderOf_dvd_of_pow_eq_one ?_)
  exact Subtype.ext (by simpa using hE.pow_eq _ g.2.2)

omit [Finite G] in
/-- The number of cosets of `E` that meet a cyclic subgroup. -/
lemma pow_le_relIndex [Fact p.Prime] {m : ℕ} (hm : 1 ≤ m) {x : G} (hx : orderOf x = p ^ m)
    {E : Subgroup G} (hE : IsElementary p E) : p ^ (m - 1) ≤ E.relIndex (zpowers x) := by
  have hp := (Fact.out (p := p.Prime)).pos
  have h1 := E.relIndex_mul_card (zpowers x)
  rw [Nat.card_zpowers, hx, inf_comm] at h1
  have h2 := Nat.mul_le_mul_left (E.relIndex (zpowers x)) (card_zpowers_inf_le x hE)
  rw [h1] at h2
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [pow_succ] at h2
  exact Nat.le_of_mul_le_mul_right h2 hp

theorem card_ge_of_cyclic_elementary [Fact p.Prime] {m n : ℕ} (hm : 1 ≤ m) {x : G}
    (hx : orderOf x = p ^ m) {E : Subgroup G} (hE : IsElementary p E) (hEc : Nat.card E = p ^ n) :
    p ^ (m - 1 + n) ≤ Nat.card G := by
  have h1 := pow_le_relIndex hm hx hE
  have h2 : E.relIndex (zpowers x) ≤ E.index := by
    rw [← relIndex_top_right]
    exact relIndex_le_of_le_right le_top (by rw [relIndex_top_right]; exact FiniteIndex.index_ne_zero)
  rw [← E.card_mul_index, hEc, add_comm, pow_add]
  exact Nat.mul_le_mul_left _ (h1.trans h2)

lemma exists_pow_mul [Fact p.Prime] {m : ℕ} (hm : 1 ≤ m) {x : G}
    (hx : orderOf x = p ^ m) {E : Subgroup G} (hE : IsElementary p E) (hEc : Nat.card E = p ^ m)
    (hG : Nat.card G ≤ p ^ (2 * m - 1)) (g : G) : ∃ i : ℕ, ∃ e ∈ E, g = x ^ i * e := by
  have hp := (Fact.out (p := p.Prime)).pos
  have h1 := pow_le_relIndex hm hx hE
  have h3 : E.index ≤ p ^ (m - 1) := by
    rw [← E.card_mul_index, hEc, show 2 * m - 1 = m + (m - 1) by omega, pow_add] at hG
    exact Nat.le_of_mul_le_mul_left hG (pow_pos hp m)
  let f : zpowers x ⧸ E.subgroupOf (zpowers x) → G ⧸ E :=
    Quotient.map' (fun a => (a : G)) (fun a b h => by
      rw [QuotientGroup.leftRel_apply] at h ⊢
      exact h)
  have hf : Function.Injective f := by
    rintro ⟨a⟩ ⟨b⟩ h
    refine QuotientGroup.eq.2 ?_
    exact (QuotientGroup.eq (s := E) (a := (a : G)) (b := (b : G))).1 h
  have hs : Function.Surjective f :=
    ((Nat.bijective_iff_injective_and_card f).2 ⟨hf, le_antisymm
      (Nat.card_le_card_of_injective f hf) (h3.trans h1)⟩).2
  obtain ⟨⟨a⟩, ha⟩ := hs (g : G ⧸ E)
  have ha' : ((a : G) : G ⧸ E) = (g : G) := ha
  rw [QuotientGroup.eq] at ha'
  obtain ⟨i, hi⟩ := (mem_powers_iff_mem_zpowers).2 a.2
  exact ⟨i, (a : G)⁻¹ * g, ha', by simp only at hi; rw [hi]; group⟩

end Counting

section Unipotent

open Polynomial

/-- An endomorphism of `p`-power order of a small `ZMod p`-space has vanishing norm. -/
lemma sum_pow_eq_zero [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    {d j a : ℕ} (hd : Nat.card V ≤ p ^ d) (hj : d < p ^ j) (σ : Module.End (ZMod p) V)
    (hσ : σ ^ p ^ a = 1) : ∑ i ∈ Finset.range (p ^ j), σ ^ i = 0 := by
  have hp := Fact.out (p := p.Prime)
  have hX : ∀ n, ((X : (ZMod p)[X]) - 1) ^ p ^ n = X ^ p ^ n - 1 := fun n => by
    rw [sub_pow_char_pow, one_pow]
  have hnil : (σ - 1) ^ p ^ a = 0 := by
    have h := congrArg (aeval σ) (hX a)
    simp only [map_sub, map_pow, aeval_X, map_one] at h
    rw [h, hσ, sub_self]
  have hrank : Module.finrank (ZMod p) V ≤ d := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod p) (V := V)
    rw [Nat.card_zmod] at h
    rw [h] at hd
    exact (Nat.pow_le_pow_iff_right hp.one_lt).1 hd
  have hzero : (σ - 1) ^ (p ^ j - 1) = 0 := by
    have h := LinearMap.aeval_self_charpoly (σ - 1)
    rw [IsNilpotent.charpoly_eq_X_pow_finrank ⟨_, hnil⟩, map_pow, aeval_X] at h
    exact pow_eq_zero_of_le (by omega) h
  have hgeom : ∑ i ∈ Finset.range (p ^ j), (X : (ZMod p)[X]) ^ i = (X - 1) ^ (p ^ j - 1) := by
    have hne : (X : (ZMod p)[X]) - 1 ≠ 0 := X_sub_C_ne_zero (1 : ZMod p)
    apply mul_right_cancel₀ hne
    rw [geom_sum_mul, ← hX j, ← pow_succ, Nat.sub_add_cancel (pow_pos hp.pos j)]
  have h := congrArg (aeval σ) hgeom
  simp only [map_sub, map_pow, aeval_X, map_one, map_sum] at h
  rw [h, hzero]

lemma sum_iterate_eq_zero [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V]
    [Finite V] {d j a : ℕ} (hd : Nat.card V ≤ p ^ d) (hj : d < p ^ j)
    (φ : V →+ V) (hφ : ∀ v, φ^[p ^ a] v = v) (v : V) :
    ∑ i ∈ Finset.range (p ^ j), φ^[i] v = 0 := by
  let σ : Module.End (ZMod p) V := φ.toZModLinearMap p
  have hpow : ∀ (n : ℕ) (v : V), (σ ^ n) v = φ^[n] v := by
    intro n
    induction n with
    | zero => intro v; rfl
    | succ n ih =>
      intro v
      rw [pow_succ, Module.End.mul_apply, Function.iterate_succ_apply, ← ih]
      rfl
  have h := sum_pow_eq_zero hd hj σ (a := a) (by
    ext v
    exact (hpow _ v).trans (hφ v))
  have h' := congrArg (fun f : Module.End (ZMod p) V => f v) h
  simpa only [LinearMap.sum_apply, hpow, LinearMap.zero_apply] using h'

lemma prod_iterate_eq_one [Fact p.Prime] {K : Type u} [CommGroup K] [Finite K]
    (hK : ∀ k : K, k ^ p = 1) {d j a : ℕ} (hd : Nat.card K ≤ p ^ d) (hj : d < p ^ j)
    (φ : K →* K) (hφ : ∀ k, φ^[p ^ a] k = k) (k : K) :
    ∏ i ∈ Finset.range (p ^ j), φ^[i] k = 1 :=
  let _ : Module (ZMod p) (Additive K) := AddCommGroup.zmodModule hK
  sum_iterate_eq_zero (V := Additive K) hd hj (MonoidHom.toAdditive φ) hφ k

/-- If `K` is a normal elementary abelian subgroup of small order, then the `p ^ j`-th power is
constant on the cosets of `K`. -/
lemma mul_pow_eq_pow [Fact p.Prime] [Finite G] (hG : IsPGroup p G) {K : Subgroup G} (hKn : K.Normal)
    (hK : IsElementary p K) {d j : ℕ} (hd : Nat.card K ≤ p ^ d) (hj : d < p ^ j) (g : G) {k : G}
    (hk : k ∈ K) : (g * k) ^ p ^ j = g ^ p ^ j := by
  let _ : CommGroup K := { (inferInstance : Group K) with
    mul_comm := fun a b => Subtype.ext (hK.comm a a.2 b b.2) }
  let φ : K →* K := (MulAut.conjNormal g⁻¹).toMonoidHom
  have hφ : ∀ a : K, ((φ a : K) : G) = g⁻¹ * a * g := fun a => by
    show ((MulAut.conjNormal g⁻¹ a : K) : G) = _
    simp
  have hpow : ∀ (n : ℕ) (a : K), ((φ^[n] a : K) : G) = (g ^ n)⁻¹ * a * g ^ n := by
    intro n
    induction n with
    | zero => intro a; simp
    | succ n ih =>
      intro a
      rw [Function.iterate_succ_apply', hφ, ih, pow_succ]; group
  have hsum : ∀ n : ℕ, (g * k) ^ n =
      g ^ n * ((∏ i ∈ Finset.range n, φ^[i] ⟨k, hk⟩ : K) : G) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : ∏ i ∈ Finset.range (n + 1), φ^[i] ⟨k, hk⟩ =
          φ (∏ i ∈ Finset.range n, φ^[i] ⟨k, hk⟩) * ⟨k, hk⟩ := by
        rw [Finset.prod_range_succ', map_prod]
        simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
      rw [pow_succ, ih, e, Subgroup.coe_mul, hφ, pow_succ]
      group
  obtain ⟨a, ha⟩ := hG g
  have h := prod_iterate_eq_one (K := K) (fun k => Subtype.ext (by simpa using hK.pow_eq _ k.2))
    hd hj φ (a := a) (fun k => Subtype.ext (by rw [hpow, ha]; simp)) ⟨k, hk⟩
  rw [hsum, h]
  simp

end Unipotent

end AbelianMinimumCovers
