import Conjectures.AbelianPlanarDifferenceSets.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod

/-!
# The multiplier theorem for planar difference sets

Every prime divisor of the order of a planar difference set in a finite abelian group is a
numerical multiplier. This is the first multiplier theorem in the planar case, proved here with
the group algebra over the field of `p` elements and a second-moment count.
-/

namespace AbelianPlanarDifferenceSets

open Finset
open scoped Classical AddMonoidAlgebra

universe u
variable {G : Type u} [AddCommGroup G]

/-- The number of ordered pairs from `D` with `p x - y = g`. -/
noncomputable def pairCount (D : Finset G) (p : ℕ) (g : G) : ℕ :=
  #((D ×ˢ D).filter (fun z => p • z.1 - z.2 = g))

section Algebra
variable (p : ℕ) [Fact p.Prime]

/-- The sum of the elements of `D` in the group algebra modulo `p`. -/
noncomputable def el (D : Finset G) : (ZMod p)[G] := ∑ x ∈ D, AddMonoidAlgebra.single x 1

theorem el_mul (D : Finset G) (f : G → G) (g : G) :
    ((∑ x ∈ D, AddMonoidAlgebra.single (f x) (1 : ZMod p)) *
      ∑ y ∈ D, AddMonoidAlgebra.single (-y) (1 : ZMod p)).coeff g =
      (#((D ×ˢ D).filter (fun z => f z.1 - z.2 = g)) : ZMod p) := by
  rw [sum_mul_sum, ← sum_product', AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro z _
  rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    mul_one, sub_eq_add_neg]
  split_ifs <;> simp

theorem frob_el (D : Finset G) :
    (el p D) ^ p = ∑ x ∈ D, AddMonoidAlgebra.single (p • x) (1 : ZMod p) := by
  have : CharP (ZMod p)[G] p := charP_of_injective_ringHom
    (f := (AddMonoidAlgebra.singleZeroRingHom : ZMod p →+* (ZMod p)[G]))
    (AddMonoidAlgebra.single_right_injective (R := ZMod p) (m := (0 : G))) p
  have h := map_sum (frobenius (ZMod p)[G] p)
    (fun x => AddMonoidAlgebra.single x (1 : ZMod p)) D
  simp only [frobenius_def, AddMonoidAlgebra.single_pow, one_pow] at h
  exact h

variable {p}

theorem card_pairs_ne {D : Finset G} (h : UniqueDifferences D) {g : G} (hg : g ≠ 0) :
    #((D ×ˢ D).filter (fun z => z.1 - z.2 = g)) = 1 := by
  obtain ⟨z, ⟨h1, h2, h3⟩, hu⟩ := h g hg
  rw [card_eq_one]
  refine ⟨z, ?_⟩
  ext w
  rw [mem_filter, mem_product, mem_singleton]
  constructor
  · rintro ⟨⟨a, b⟩, c⟩; exact hu w ⟨a, b, c⟩
  · rintro rfl; exact ⟨⟨h1, h2⟩, h3⟩

theorem card_pairs_zero (D : Finset G) :
    #((D ×ˢ D).filter (fun z => z.1 - z.2 = 0)) = #D := by
  have : (D ×ˢ D).filter (fun z => z.1 - z.2 = 0) = D.diag := by
    ext z
    rw [mem_filter, mem_product, mem_diag, sub_eq_zero]
    constructor
    · rintro ⟨⟨a, _⟩, c⟩; exact ⟨a, c⟩
    · rintro ⟨a, c⟩; exact ⟨⟨a, c ▸ a⟩, c⟩
  rw [this, diag_card]

/-- All the numbers `pairCount D p g` are one modulo `p`. -/
theorem pairCount_mod [Finite G] {D : Finset G} {n : ℕ} (h : IsPlanarDifferenceSet D n)
    (hp : p ∣ n) (g : G) : (pairCount D p g : ZMod p) = 1 := by
  have := Fintype.ofFinite G
  have hpp : p.Prime := Fact.out
  have hT : ∀ x : G, AddMonoidAlgebra.single x (1 : ZMod p) * el p (univ : Finset G) =
      el p univ := by
    intro x
    rw [el, mul_sum]
    simp only [AddMonoidAlgebra.single_mul_single, mul_one]
    exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun y => rfl)
  have hn : (#D : ZMod p) = 1 := by
    rw [h.card_eq, Nat.cast_add, (ZMod.natCast_eq_zero_iff n p).2 hp, zero_add, Nat.cast_one]
  have hDT : el p D * el p univ = el p univ := by
    have : el p D * el p univ = ∑ x ∈ D, el p univ := by
      rw [el, sum_mul]
      exact sum_congr rfl fun x _ => hT x
    rw [this, sum_const, ← Nat.cast_smul_eq_nsmul (ZMod p), hn, one_smul]
  have hDD : el p D * ∑ y ∈ D, AddMonoidAlgebra.single (-y) (1 : ZMod p) = el p univ := by
    ext x
    rw [el, el_mul p D (fun x => x) x, el, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [sum_ite_eq' univ x, ite_eq_left (mem_univ _)]
    by_cases hx : x = 0
    · subst hx; rw [card_pairs_zero, hn]
    · rw [card_pairs_ne h.diff hx, Nat.cast_one]
  have key : ∀ i : ℕ, el p D ^ (i + 1) * ∑ y ∈ D, AddMonoidAlgebra.single (-y) (1 : ZMod p) =
      el p univ := by
    intro i
    induction i with
    | zero => rw [zero_add, pow_one, hDD]
    | succ i ih => rw [pow_succ', mul_assoc, ih, hDT]
  have h1 := key (p - 1)
  rw [Nat.sub_add_cancel hpp.one_le, frob_el] at h1
  have h2 := congrArg (fun z => z.coeff g) h1
  rw [el_mul p D (fun x => p • x) g, el, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at h2
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at h2
  rw [sum_ite_eq' univ g, ite_eq_left (mem_univ _)] at h2
  exact h2

end Algebra

theorem sum_pairCount [Fintype G] (D : Finset G) (p : ℕ) : ∑ g, pairCount D p g = #D ^ 2 := by
  unfold pairCount
  rw [← card_eq_sum_card_fiberwise (f := fun z : G × G => p • z.1 - z.2)
    (fun _ _ => mem_coe.2 (mem_univ _)), card_product, sq]

/-- A lower bound for the second moment of `pairCount`. -/
theorem sum_sq_pairCount [Fintype G] {D : Finset G} (h : UniqueDifferences D) {p : ℕ}
    (hinj : Function.Injective (fun x : G => p • x)) :
    #D ^ 2 + (#D ^ 2 - #D) ≤ ∑ g, pairCount D p g ^ 2 := by
  have h1 : ∑ g, pairCount D p g ^ 2 =
      #(((D ×ˢ D) ×ˢ (D ×ˢ D)).filter (fun q => p • q.1.1 - q.1.2 = p • q.2.1 - q.2.2)) := by
    rw [card_eq_sum_card_fiberwise (f := fun q : (G × G) × (G × G) => p • q.1.1 - q.1.2)
      (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
    apply sum_congr rfl
    intro g _
    unfold pairCount
    rw [sq, ← card_product]
    congr 1
    ext q
    simp only [mem_product, mem_filter]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩; exact ⟨⟨⟨a, c⟩, by rw [b, d]⟩, b⟩
    · rintro ⟨⟨⟨a, c⟩, e⟩, b⟩; exact ⟨⟨a, b⟩, ⟨c, by rw [← e, b]⟩⟩
  rw [h1, ← card_filter_add_card_filter_not (fun q : (G × G) × (G × G) => q.1.1 = q.2.1)]
  apply Nat.add_le_add
  · rw [show #D ^ 2 = #(D ×ˢ D) by rw [card_product, sq]]
    apply card_le_card_of_injOn (fun q : G × G => (q, q))
    · intro q hq
      exact mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨hq, hq⟩, rfl⟩, rfl⟩)
    · intro q _ q' _ he
      exact congrArg Prod.fst he
  · rw [show #D ^ 2 - #D = #D.offDiag by rw [offDiag_card, sq]]
    apply card_le_card_of_surjOn (fun q : (G × G) × (G × G) => (q.1.1, q.2.1))
    rintro ⟨a, c⟩ hq
    obtain ⟨ha, hc, hne⟩ := mem_offDiag.1 (mem_coe.1 hq)
    obtain ⟨⟨b, d⟩, ⟨hb, hd, hbd⟩, -⟩ := h (p • a - p • c)
      (fun e => hne (hinj (sub_eq_zero.1 e)))
    refine ⟨((a, b), (c, d)), mem_coe.2 (mem_filter.2 ⟨mem_filter.2
      ⟨mem_product.2 ⟨mem_product.2 ⟨ha, hb⟩, mem_product.2 ⟨hc, hd⟩⟩, ?_⟩, hne⟩), rfl⟩
    simp only at hbd ⊢
    rw [sub_eq_sub_iff_add_eq_add] at hbd ⊢
    rw [add_comm (p • c), hbd]

theorem coprime_order (n : ℕ) : Nat.Coprime n (v n) := by
  unfold v
  rw [show n ^ 2 + n + 1 = 1 + n * (n + 1) by ring]
  exact (Nat.coprime_add_mul_left_right n 1 (n + 1)).2 (Nat.coprime_one_right n)

/-- The multiplier theorem for planar difference sets, in the form `p D = D + g`. -/
theorem prime_image_eq_translate [Finite G] {D : Finset G} {n p : ℕ}
    (h : IsPlanarDifferenceSet D n) (hp : p.Prime) (hpn : p ∣ n) :
    ∃ g : G, D.image (fun x => p • x) = D.image (fun x => x + g) := by
  have := Fintype.ofFinite G
  have : Fact p.Prime := ⟨hp⟩
  have hco : Nat.Coprime (Nat.card G) p := by
    rw [h.card_group]
    exact ((coprime_order n).coprime_dvd_left hpn).symm
  have hinj : Function.Injective (fun x : G => p • x) := (nsmulCoprime hco).injective
  have hpos : ∀ g, 1 ≤ pairCount D p g := by
    intro g
    rw [Nat.one_le_iff_ne_zero]
    intro h0
    have := pairCount_mod (p := p) h hpn g
    rw [h0, Nat.cast_zero] at this
    exact zero_ne_one this
  choose a ha using fun g => Nat.exists_eq_add_of_le (hpos g)
  have h1 := sum_pairCount D p
  have h2 := sum_sq_pairCount h.diff hinj
  have hG : Fintype.card G = n ^ 2 + n + 1 := by
    rw [← Nat.card_eq_fintype_card, h.card_group]; rfl
  simp only [ha, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one, hG, h.card_eq] at h1
  have hs : ∑ g, a g = n := by nlinarith
  have h3 : n ^ 2 ≤ ∑ g, a g ^ 2 := by
    have : ∑ g, pairCount D p g ^ 2 = ∑ g, a g ^ 2 + 2 * ∑ g, a g + Fintype.card G := by
      rw [mul_sum, ← sum_add_distrib, ← card_univ, card_eq_sum_ones, ← sum_add_distrib]
      exact sum_congr rfl fun g _ => by rw [ha]; ring
    rw [this, hs, hG, h.card_eq] at h2
    have h5 : (n + 1) ^ 2 - (n + 1) = n ^ 2 + n := by
      rw [show (n + 1) ^ 2 = n ^ 2 + n + (n + 1) by ring, Nat.add_sub_cancel]
    rw [h5] at h2
    nlinarith
  obtain ⟨g, hg⟩ : ∃ g, n ≤ a g := by
    by_contra hcon
    push Not at hcon
    have h0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (hcon 0)
    have : ∑ g, a g ^ 2 ≤ ∑ g, (n - 1) * a g := by
      apply sum_le_sum
      intro g _
      rw [sq]
      exact Nat.mul_le_mul_right _ (by have := hcon g; omega)
    rw [← mul_sum, hs] at this
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel] at this
    nlinarith
  refine ⟨g, ?_⟩
  have h5 : #D ≤ #(((D ×ˢ D).filter (fun z => p • z.1 - z.2 = g)).image Prod.fst) := by
    rw [card_image_of_injOn, h.card_eq]
    · have := ha g
      unfold pairCount at this
      omega
    · rintro ⟨a, b⟩ hq ⟨a', b'⟩ hq' he
      have h3 := (mem_filter.1 (mem_coe.1 hq)).2
      have h3' := (mem_filter.1 (mem_coe.1 hq')).2
      simp only at h3 h3' he
      subst he
      rw [← h3', sub_right_inj] at h3
      rw [h3]
  have h6 : ((D ×ˢ D).filter (fun z => p • z.1 - z.2 = g)).image Prod.fst ⊆ D := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
    exact (mem_product.1 (mem_filter.1 hz).1).1
  have h7 := eq_of_subset_of_card_le h6 h5
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    rw [← h7] at hx
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
    have h8 := mem_filter.1 hz
    refine mem_image.2 ⟨z.2, (mem_product.1 h8.1).2, ?_⟩
    rw [← h8.2]; abel
  · rw [card_image_of_injective _ hinj, card_image_of_injective _ (add_left_injective g)]

/-- The exponent divides the order of the group. -/
theorem exponent_dvd_v [Finite G] {D : Finset G} {n : ℕ} (h : IsPlanarDifferenceSet D n) :
    AddMonoid.exponent G ∣ v n := by
  rw [← h.card_group]
  exact AddGroup.exponent_dvd_nat_card

/-- Every prime dividing the order of a planar difference set is a numerical multiplier. -/
theorem prime_mem_multiplierGroup [Finite G] {D : Finset G} {n p : ℕ}
    (h : IsPlanarDifferenceSet D n) (hp : p.Prime) (hpn : p ∣ n) :
    ∃ hc : p.Coprime (AddMonoid.exponent G), ZMod.unitOfCoprime p hc ∈ multiplierGroup D := by
  have hc : p.Coprime (AddMonoid.exponent G) :=
    ((coprime_order n).coprime_dvd_left hpn).coprime_dvd_right (exponent_dvd_v h)
  refine ⟨hc, ?_⟩
  obtain ⟨g, hg⟩ := prime_image_eq_translate h hp hpn
  refine ⟨g, ?_⟩
  rw [← hg]
  apply image_congr
  intro x _
  simp only [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
  exact (AddMonoid.nsmul_eq_mod_exponent (n := p) x).symm

/-- The order of a planar difference set is a numerical multiplier. -/
theorem order_mem_multiplierGroup [Finite G] {D : Finset G} {n : ℕ} (hn : n ≠ 0)
    (h : IsPlanarDifferenceSet D n) :
    ∃ hc : n.Coprime (AddMonoid.exponent G), ZMod.unitOfCoprime n hc ∈ multiplierGroup D := by
  have hc : n.Coprime (AddMonoid.exponent G) :=
    (coprime_order n).coprime_dvd_right (exponent_dvd_v h)
  refine ⟨hc, ?_⟩
  suffices ∀ m : ℕ, m ∣ n → ∀ hm : m.Coprime (AddMonoid.exponent G),
      ZMod.unitOfCoprime m hm ∈ multiplierGroup D from this n dvd_rfl hc
  intro m
  induction m using Nat.recOnMul with
  | zero => intro h0; exact absurd (zero_dvd_iff.1 h0) hn
  | one =>
    intro _ hm
    have : ZMod.unitOfCoprime 1 hm = 1 := Units.ext (by simp)
    rw [this]; exact one_mem _
  | prime p hp => intro hpn hm; exact (prime_mem_multiplierGroup h hp hpn).2
  | mul a b iha ihb =>
    intro hab hm
    have h1 := iha ((Nat.dvd_mul_right a b).trans hab) (Nat.Coprime.coprime_mul_right hm)
    have h2 := ihb ((Nat.dvd_mul_left b a).trans hab) (Nat.Coprime.coprime_mul_left hm)
    have : ZMod.unitOfCoprime (a * b) hm = ZMod.unitOfCoprime a (Nat.Coprime.coprime_mul_right hm) *
        ZMod.unitOfCoprime b (Nat.Coprime.coprime_mul_left hm) := Units.ext (by simp)
    rw [this]; exact mul_mem h1 h2

end AbelianPlanarDifferenceSets
