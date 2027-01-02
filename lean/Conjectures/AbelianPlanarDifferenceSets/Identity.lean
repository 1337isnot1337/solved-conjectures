import Conjectures.AbelianPlanarDifferenceSets.OffAxis
import Mathlib.GroupTheory.Index

/-!
# Counting differences with exactly two nonzero coordinates

An exact identity restricting how the free orbits meet the projections of the axis points. The
third coordinate is the image in the quotient by the sum of two axes.
-/

namespace AbelianPlanarDifferenceSets

open Finset
open scoped Classical

attribute [-instance] QuotientAddGroup.instDecidableEqQuotientAddSubgroupOfDecidablePredMem

universe u
variable {G : Type u} [AddCommGroup G]

/-- The orbit of `z` under a scalar `n` of order three. -/
noncomputable def orb {Q : Type*} [AddCommGroup Q] (n : ℕ) (z : Q) : Finset Q :=
  (range 3).image (fun a => n ^ a • z)

/-- The orbits of nonzero elements. -/
noncomputable def orbits (Q : Type*) [AddCommGroup Q] [Fintype Q] (n : ℕ) : Finset (Finset Q) :=
  (univ.filter (fun z : Q => z ≠ 0)).image (orb n)

section Orbit
variable {Q : Type*} [AddCommGroup Q] {n : ℕ}

theorem mem_orb (h3 : ∀ z : Q, n ^ 3 • z = z) {z w : Q} : w ∈ orb n z ↔ ∃ a, w = n ^ a • z := by
  constructor
  · intro h
    obtain ⟨a, -, rfl⟩ := mem_image.1 h
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact mem_image.2 ⟨a % 3, mem_range.2 (Nat.mod_lt _ (by norm_num)),
      (pow_mod_three (h3 z) a).symm⟩

theorem orb_eq (h3 : ∀ z : Q, n ^ 3 • z = z) {z w : Q} (h : w ∈ orb n z) : orb n w = orb n z := by
  obtain ⟨a, rfl⟩ := (mem_orb h3).1 h
  ext y
  rw [mem_orb h3, mem_orb h3]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b + a, by rw [← mul_smul, pow_add]⟩
  · rintro ⟨b, rfl⟩
    refine ⟨b + 2 * a, ?_⟩
    rw [← mul_smul, ← pow_add, show b + 2 * a + a = b + 3 * a by ring, pow_add, pow_mul, mul_smul,
      smul_pow_of_fix (h3 z)]

theorem card_orb (h3 : ∀ z : Q, n ^ 3 • z = z) {z : Q} (hz : n • z ≠ z) : #(orb n z) = 3 := by
  rw [orb, card_image_of_injOn, card_range]
  have key : ∀ a b : ℕ, a < b → b < 3 → n ^ a • z ≠ n ^ b • z := by
    intro a b hab hb e
    have h1 : n ^ (b - a) • z = z := by
      apply injective_of_pow (ℓ := 3) (k := n ^ a) (by norm_num)
        (fun y => by rw [← pow_mul, mul_comm, pow_mul]; exact smul_pow_of_fix (h3 y) _)
      rw [← mul_smul, ← pow_add, Nat.add_sub_cancel' hab.le]; exact e.symm
    exact hz (smul_of_coprime (a := b - a) (b := 3)
      (by have : b - a = 1 ∨ b - a = 2 := by omega
          rcases this with h | h <;> rw [h] <;> decide) h1 (h3 z))
  intro a ha b hb e
  have ha' := mem_range.1 (mem_coe.1 ha)
  have hb' := mem_range.1 (mem_coe.1 hb)
  rcases lt_trichotomy a b with h | h | h
  · exact absurd e (key a b h hb')
  · exact h
  · exact absurd e.symm (key b a h ha')

/-- Summation over nonzero elements by orbits of length three. -/
theorem sum_orbits [Fintype Q] (h3 : ∀ z : Q, n ^ 3 • z = z) (hfree : ∀ z : Q, z ≠ 0 → n • z ≠ z)
    (F : Q → ℤ) (F' : Finset Q → ℤ) (hF : ∀ z, z ≠ 0 → F z = F' (orb n z)) :
    ∑ z ∈ univ.filter (fun z : Q => z ≠ 0), F z = ∑ O ∈ orbits Q n, 3 * F' O := by
  have hm : ∀ z ∈ univ.filter (fun z : Q => z ≠ 0), orb n z ∈ orbits Q n := fun z hz =>
    mem_image_of_mem _ hz
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro O hO
  obtain ⟨z, hz, rfl⟩ := mem_image.1 hO
  have hz0 := (mem_filter.1 hz).2
  have h1 : (univ.filter (fun z : Q => z ≠ 0)).filter (fun w => orb n w = orb n z) = orb n z := by
    ext w
    rw [mem_filter, mem_filter]
    constructor
    · rintro ⟨-, e⟩
      rw [← e]; exact (mem_orb h3).2 ⟨0, by simp⟩
    · intro hw
      refine ⟨⟨mem_univ _, ?_⟩, orb_eq h3 hw⟩
      rintro rfl
      obtain ⟨a, ha⟩ := (mem_orb h3).1 hw
      apply hz0
      apply injective_of_pow (ℓ := 3) (k := n ^ a) (by norm_num)
        (fun y => by rw [← pow_mul, mul_comm, pow_mul]; exact smul_pow_of_fix (h3 y) _)
      rw [← ha, smul_zero]
  rw [h1, sum_congr rfl (fun w hw => by
    rw [hF w (fun e => by
      have := (mem_filter.1 (h1.symm ▸ hw)).1
      exact (mem_filter.1 this).2 e), orb_eq h3 hw] : ∀ w ∈ orb n z, F w = F' (orb n z)),
    sum_const, card_orb h3 (hfree z hz0)]
  simp

end Orbit

section Sum
variable {D : Finset G} {n t : ℕ}

/-- The order of the sum of two subgroups. -/
theorem card_sup_mul_card_inf (A B : AddSubgroup G) [Finite G] :
    Nat.card (A ⊔ B : AddSubgroup G) * Nat.card (B ⊓ A : AddSubgroup G) =
      Nat.card A * Nat.card B := by
  have h1 := B.relIndex_mul_card (A ⊔ B)
  have h2 := B.relIndex_mul_card A
  rw [AddSubgroup.relIndex_sup_right, inf_eq_left.2 (le_sup_right : B ≤ A ⊔ B)] at h1
  rw [← h1, ← h2]; ring

/-- Points killed by three are fixed by the order. -/
theorem fix_of_three_smul [Finite G] (hD : IsPlanarDifferenceSet D n) {x : G} (hx : 3 • x = 0) :
    n • x = x := by
  have h4 : addOrderOf x ∣ 3 := addOrderOf_dvd_of_nsmul_eq_zero hx
  by_cases h3 : n % 3 = 1
  · have h5 : n • x = 1 • x := nsmul_eq_nsmul_iff_modEq.2 (Nat.ModEq.of_dvd h4 h3)
    rw [h5, one_smul]
  · have h5 : addOrderOf x ∣ v n := by rw [← hD.card_group]; exact addOrderOf_dvd_natCard x
    have h6 := Nat.dvd_gcd h4 h5
    rw [(Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (fun h => h3 (three_dvd_v.1 h)),
      Nat.dvd_one] at h6
    rw [AddMonoid.addOrderOf_eq_one_iff.1 h6, smul_zero]

/-- An axis meets the sum of the other two in the common subgroup. -/
theorem axis_inf_sup [Finite G] (hD : IsPlanarDifferenceSet D n) (h : Pair 3 D n t)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    axis G n t k ⊓ (axis G n t i ⊔ axis G n t j) ≤ Fix G n := by
  rintro x ⟨hk, hs⟩
  obtain ⟨a, ha, b, hb, hab⟩ := AddSubgroup.mem_sup.1 hs
  have ha' : (n ^ (i : ℕ) * t) • a = a := ha
  have hb' : (n ^ (j : ℕ) * t) • b = b := hb
  have hk' : (n ^ (k : ℕ) * t) • x = x := hk
  have h1 : (n ^ (i : ℕ) * t) • (n ^ (j : ℕ) * t) • x + x =
      (n ^ (i : ℕ) * t) • x + (n ^ (j : ℕ) * t) • x := by
    rw [← hab, smul_add, smul_add, smul_add, hb', ha', smul_comm, ha']; abel
  have ht : t • x = n ^ (2 * (k : ℕ)) • x := by
    have h2 := congrArg (fun y => n ^ (2 * (k : ℕ)) • y) hk'
    simp only [← mul_smul] at h2
    rw [← h2, ← mul_assoc, ← pow_add, show 2 * (k : ℕ) + k = 3 * k by ring, pow_mul, mul_smul,
      smul_pow_of_fix (h.pow_s _)]
  have key : ∀ l : ℕ, (n ^ l * t) • x = n ^ ((l + 2 * k) % 3) • x := fun l => by
    rw [mul_smul, ht, ← mul_smul, ← pow_add, pow_mod_three (h.pow_s x)]
  have key2 : ∀ l l' : ℕ, (n ^ l * t) • (n ^ l' * t) • x =
      n ^ ((l + 2 * k + (l' + 2 * k)) % 3) • x := fun l l' => by
    rw [key l', smul_comm, key l, ← mul_smul, ← pow_add, pow_mod_three (h.pow_s x)]
    congr 2; omega
  rw [key2, key, key] at h1
  have h3 : 3 • x = 0 := by
    have h4 : n ^ 2 • x + n • x + x = 0 := by
      have := v_smul hD x
      unfold v at this
      rwa [add_smul, add_smul, one_smul] at this
    have h5 : ((i : ℕ) + 2 * k) % 3 = 1 ∧ ((j : ℕ) + 2 * k) % 3 = 2 ∨
        ((i : ℕ) + 2 * k) % 3 = 2 ∧ ((j : ℕ) + 2 * k) % 3 = 1 := by omega
    have h6 : ((i : ℕ) + 2 * k + (j + 2 * k)) % 3 = 0 := by omega
    rw [h6, pow_zero, one_smul] at h1
    have h7 : x + x = n ^ 2 • x + n • x := by
      rcases h5 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2, pow_one] at h1
      · rw [h1, add_comm]
      · exact h1
    rw [← h4, ← h7]
    abel
  exact fix_of_three_smul hD h3

/-- The third scalar acts trivially modulo the sum of two axes. -/
theorem sub_mem_sup [Finite G] (hD : IsPlanarDifferenceSet D n) (h : Pair 3 D n t)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (x : G) :
    (n ^ (k : ℕ) * t) • x - x ∈ axis G n t i ⊔ axis G n t j := by
  set S := axis G n t i ⊔ axis G n t j with hS
  have hodd : ¬ 2 ∣ Nat.card G := by rw [hD.card_group]; exact v_odd n
  let K : AddSubgroup G :=
    { carrier := {x | (n ^ (k : ℕ) * t) • x - x ∈ S}
      zero_mem' := by simp
      add_mem' := by
        intro x y (hx : _ ∈ S) (hy : _ ∈ S)
        change (n ^ (k : ℕ) * t) • (x + y) - (x + y) ∈ S
        have := S.add_mem hx hy
        rwa [show (n ^ (k : ℕ) * t) • x - x + ((n ^ (k : ℕ) * t) • y - y) =
          (n ^ (k : ℕ) * t) • (x + y) - (x + y) by rw [smul_add]; abel] at this
      neg_mem' := by
        intro x (hx : _ ∈ S)
        change (n ^ (k : ℕ) * t) • (-x) - -x ∈ S
        have := S.neg_mem hx
        rwa [show -((n ^ (k : ℕ) * t) • x - x) = (n ^ (k : ℕ) * t) • (-x) - -x by
          rw [smul_neg]; abel] at this }
  have hsub : ∀ x ∈ S, x ∈ K := fun x hx => S.sub_mem (S.nsmul_mem hx _) hx
  have hK : K = ⊤ := eq_top_of_primary fun p hp x hx => by
    obtain ⟨l, hl⟩ := h.primary hodd Nat.prime_three hp
    have hl := hl x hx
    cases l with
    | none => exact hsub x (le_sup_left (a := axis G n t i) (fix_le_axis hD h i hl))
    | some l =>
      have : ∀ i j k l : Fin 3, i ≠ j → i ≠ k → j ≠ k → l = i ∨ l = j ∨ l = k := by decide
      rcases this i j k l hij hik hjk with rfl | rfl | rfl
      · exact hsub x (le_sup_left (a := axis G n t l) hl)
      · exact hsub x (le_sup_right (b := axis G n t l) hl)
      · change (n ^ (l : ℕ) * t) • x - x ∈ S
        have : (n ^ (l : ℕ) * t) • x = x := hl
        rw [this, sub_self]; exact S.zero_mem
  exact show x ∈ K from hK ▸ AddSubgroup.mem_top x

/-- The points of a finite set projecting to one class. -/
noncomputable def over {S : AddSubgroup G} (E : Finset G) (z : G ⧸ S) : Finset G :=
  E.filter (fun x => (QuotientAddGroup.mk x : G ⧸ S) = z)

/-- The points of a finite set projecting into a set of classes. -/
noncomputable def overSet {S : AddSubgroup G} (E : Finset G) (O : Finset (G ⧸ S)) : Finset G :=
  E.filter (fun x => (QuotientAddGroup.mk x : G ⧸ S) ∈ O)

/-- Nonzero classes modulo the sum of two axes are moved by the order. -/
theorem quotient_free [Finite G] (hD : IsPlanarDifferenceSet D n) {S : AddSubgroup G}
    (hCS : Fix G n ≤ S) {z : G ⧸ S} (hz : z ≠ 0) : n • z ≠ z := by
  intro e
  apply hz
  have hc : Nat.card (G ⧸ S) * Nat.card S = v n := by
    rw [← hD.card_group]; exact (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup S).symm
  have h1 : v n • z = 0 := by rw [← hc, mul_comm, mul_smul, card_nsmul_eq_zero', smul_zero]
  have h3 : 3 • z = 0 := by
    unfold v at h1
    rw [add_smul, add_smul, sq, mul_smul, e, e, one_smul] at h1
    rw [← h1]; abel
  have h4 : addOrderOf z ∣ 3 := addOrderOf_dvd_of_nsmul_eq_zero h3
  have h5 : ¬ 3 ∣ Nat.card (G ⧸ S) := by
    intro h5
    have h6 : 3 ∣ v n := by rw [← hc]; exact h5.mul_right _
    have h7 : 3 ∣ Nat.card S := by
      have := AddSubgroup.card_dvd_of_le hCS
      rwa [card_fix_order hD, Nat.gcd_eq_left h6] at this
    apply v_not_nine n
    rw [← hc]
    exact mul_dvd_mul h5 h7
  have h6 := Nat.dvd_gcd h4 (addOrderOf_dvd_natCard z)
  rw [(Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h5, Nat.dvd_one] at h6
  exact AddMonoid.addOrderOf_eq_one_iff.1 h6

/-- Multiplication by `n` identifies the fibers over `z` and `n z`. -/
theorem card_over_smul [Finite G] (hD : IsPlanarDifferenceSet D n) {S : AddSubgroup G}
    {E : Finset G} (hE : ∀ x ∈ E, n • x ∈ E) (z : G ⧸ S) : #(over E (n • z)) = #(over E z) := by
  have hpow : ∀ a : ℕ, ∀ x ∈ E, n ^ a • x ∈ E := by
    intro a
    induction a with
    | zero => intro x hx; simpa using hx
    | succ a ih => intro x hx; rw [pow_succ, mul_smul]; exact ih _ (hE x hx)
  have h3 := cube_smul hD
  symm
  refine card_bij (fun x _ => n • x) ?_ ?_ ?_
  · intro x hx
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨hE x h1, by rw [← h2]; rfl⟩
  · intro x _ y _ e
    exact injective_of_pow (by norm_num) h3 x y e
  · intro y hy
    obtain ⟨h1, h2⟩ := mem_filter.1 hy
    refine ⟨n ^ 2 • y, mem_filter.2 ⟨hpow 2 y h1, ?_⟩, ?_⟩
    · have h4 : (QuotientAddGroup.mk (n ^ 2 • y) : G ⧸ S) = n ^ 2 • QuotientAddGroup.mk y := rfl
      rw [h4, h2, ← mul_smul, ← pow_succ]
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
      change (QuotientAddGroup.mk (n ^ 3 • x) : G ⧸ S) = _
      rw [h3]
    · rw [← mul_smul, mul_comm, ← pow_succ, h3]

theorem card_overSet_orb [Finite G] (hD : IsPlanarDifferenceSet D n) {S : AddSubgroup G}
    (hCS : Fix G n ≤ S) {E : Finset G} (hE : ∀ x ∈ E, n • x ∈ E) {z : G ⧸ S} (hz : z ≠ 0) :
    #(overSet E (orb n z)) = 3 * #(over E z) := by
  have h3 : ∀ z : G ⧸ S, n ^ 3 • z = z := by
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    change (QuotientAddGroup.mk (n ^ 3 • x) : G ⧸ S) = _
    rw [cube_smul hD]
  have hm : ∀ x ∈ overSet E (orb n z), (QuotientAddGroup.mk x : G ⧸ S) ∈ orb n z := fun x hx =>
    (mem_filter.1 hx).2
  rw [card_eq_sum_card_fiberwise hm]
  have h1 : ∀ a : ℕ, #(over E (n ^ a • z)) = #(over E z) := by
    intro a
    induction a with
    | zero => simp
    | succ a ih => rw [pow_succ', mul_smul, card_over_smul hD hE, ih]
  rw [sum_congr rfl (g := fun _ => #(over E z)) (fun w hw => ?_), sum_const,
    card_orb h3 (quotient_free hD hCS hz), smul_eq_mul]
  obtain ⟨a, rfl⟩ := (mem_orb h3).1 hw
  rw [← h1 a]
  congr 1
  ext x
  simp only [overSet, over, mem_filter]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hw⟩, h.2⟩⟩

/-- The number of elements of the sum of two axes lying on neither. -/
theorem card_two_coordinates [Fintype G] (hD : IsPlanarDifferenceSet D n) (h : Pair 3 D n t)
    {i j : Fin 3} (hij : i ≠ j) {p q : ℕ} (hp : Nat.card (axis G n t i) = Nat.gcd 3 (v n) * p)
    (hq : Nat.card (axis G n t j) = Nat.gcd 3 (v n) * q) :
    (#(univ.filter (fun x : G => x ∈ axis G n t i ⊔ axis G n t j ∧ x ∉ axis G n t i ∧
      x ∉ axis G n t j)) : ℤ) = Nat.gcd 3 (v n) * (p - 1) * (q - 1) := by
  set A := axis G n t i
  set B := axis G n t j
  have hc : ∀ F : AddSubgroup G, Nat.card F = #(univ.filter (fun x : G => x ∈ F)) := fun F => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hC : B ⊓ A = Fix G n := le_antisymm (axis_inf h hij.symm)
    (le_inf (fix_le_axis hD h j) (fix_le_axis hD h i))
  have h1 := card_sup_mul_card_inf A B
  rw [hC, card_fix_order hD, hp, hq] at h1
  have hg : 0 < Nat.gcd 3 (v n) := Nat.gcd_pos_of_pos_left _ (by norm_num)
  have h2 : Nat.card (A ⊔ B : AddSubgroup G) = Nat.gcd 3 (v n) * p * q := by
    apply Nat.eq_of_mul_eq_mul_right hg
    rw [h1]; ring
  have h3 := card_union_add_card_inter (univ.filter (fun x : G => x ∈ A))
    (univ.filter (fun x : G => x ∈ B))
  have h4 : univ.filter (fun x : G => x ∈ A) ∩ univ.filter (fun x : G => x ∈ B) =
      univ.filter (fun x : G => x ∈ B ⊓ A) := by
    ext x; simp only [mem_inter, mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  rw [h4, ← hc, ← hc, ← hc, hC, card_fix_order hD, hp, hq] at h3
  have h5 := card_sdiff_add_card_eq_card (s := univ.filter (fun x : G => x ∈ A) ∪
    univ.filter (fun x : G => x ∈ B)) (t := univ.filter (fun x : G => x ∈ A ⊔ B)) (by
      intro x hx
      rcases mem_union.1 hx with hx | hx
      · exact mem_filter.2 ⟨mem_univ _, le_sup_left (a := A) (mem_filter.1 hx).2⟩
      · exact mem_filter.2 ⟨mem_univ _, le_sup_right (b := B) (mem_filter.1 hx).2⟩)
  rw [← hc, h2] at h5
  have h6 : univ.filter (fun x : G => x ∈ A ⊔ B) \ (univ.filter (fun x : G => x ∈ A) ∪
      univ.filter (fun x : G => x ∈ B)) =
      univ.filter (fun x : G => x ∈ A ⊔ B ∧ x ∉ A ∧ x ∉ B) := by
    ext x; simp only [mem_sdiff, mem_union, mem_filter, mem_univ, true_and, not_or]
  rw [h6] at h5
  have h3' := congrArg (Nat.cast : ℕ → ℤ) h3
  have h5' := congrArg (Nat.cast : ℕ → ℤ) h5
  push_cast at h3' h5' ⊢
  linarith

end Sum

section Main
variable {D : Finset G} {n t : ℕ}

theorem inv_onAxis [Finite G] (hD : IsPlanarDifferenceSet D n) (h : Pair 3 D n t) (k : Fin 3) :
    ∀ x ∈ onAxis D n t k, n • x ∈ onAxis D n t k := by
  intro x hx
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 hx
  refine mem_filter.2 ⟨h.inv_s x h1, AddSubgroup.nsmul_mem _ h2 _, fun h4 => h3 ?_⟩
  exact injective_of_pow (by norm_num) (cube_smul hD) _ _ h4

/-- Over a nonzero class the planar set has the points off the axes and points of the third axis.
There is at most one of the latter. -/
theorem card_over [Finite G] (hD : IsPlanarDifferenceSet D n) (h : Pair 3 D n t) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {z : G ⧸ (axis G n t i ⊔ axis G n t j : AddSubgroup G)} (hz : z ≠ 0) :
    #(over D z) = #(over (offAxes D n t) z) + #(over (onAxis D n t k) z) ∧
      #(over (onAxis D n t k) z) ≤ 1 := by
  have hS : ∀ x : G, (QuotientAddGroup.mk x : G ⧸ (axis G n t i ⊔ axis G n t j : AddSubgroup G)) = z
      → x ∉ axis G n t i ⊔ axis G n t j := by
    rintro x rfl hx
    exact hz ((QuotientAddGroup.eq_zero_iff x).2 hx)
  constructor
  · rw [← card_union_of_disjoint]
    · congr 1
      ext x
      simp only [over, mem_union, mem_filter, offAxes, onAxis]
      constructor
      · rintro ⟨h1, h2⟩
        have h3 := hS x h2
        by_cases hk : x ∈ axis G n t k
        · exact Or.inr ⟨⟨h1, hk, fun h4 => h3
            (le_sup_left (a := axis G n t i) (fix_le_axis hD h i h4))⟩, h2⟩
        · refine Or.inl ⟨⟨h1, fun l hl => ?_⟩, h2⟩
          have : ∀ i j k l : Fin 3, i ≠ j → i ≠ k → j ≠ k → l = i ∨ l = j ∨ l = k := by decide
          rcases this i j k l hij hik hjk with rfl | rfl | rfl
          · exact h3 (le_sup_left (a := axis G n t l) hl)
          · exact h3 (le_sup_right (b := axis G n t l) hl)
          · exact hk hl
      · rintro (h1 | h1) <;> exact ⟨h1.1.1, h1.2⟩
    · rw [disjoint_left]
      intro x hx hy
      exact (mem_filter.1 (mem_filter.1 hx).1).2 k (mem_filter.1 (mem_filter.1 hy).1).2.1
  · rw [card_le_one]
    intro x hx y hy
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    obtain ⟨h3, h4⟩ := mem_filter.1 hy
    obtain ⟨a1, a2, a3⟩ := mem_filter.1 h1
    obtain ⟨b1, b2, b3⟩ := mem_filter.1 h3
    by_contra hne
    apply a3
    refine closed_Fix hD.diff h.inv_s x a1 y b1 hne (axis_inf_sup hD h hij hik hjk
      ⟨AddSubgroup.sub_mem _ a2 b2, ?_⟩)
    apply (QuotientAddGroup.eq_zero_iff _).1
    change (QuotientAddGroup.mk x : G ⧸ (axis G n t i ⊔ axis G n t j : AddSubgroup G)) -
      QuotientAddGroup.mk y = 0
    rw [h2, h4, sub_self]

/-- The pairs of points whose difference has exactly two nonzero coordinates. -/
noncomputable def twoPairs (D : Finset G) (A B : AddSubgroup G) : Finset (G × G) :=
  (D ×ˢ D).filter (fun p => p.1 - p.2 ∈ A ⊔ B ∧ p.1 - p.2 ∉ A ∧ p.1 - p.2 ∉ B)

theorem card_twoPairs [Fintype G] (hD : UniqueDifferences D) (A B : AddSubgroup G) :
    #(twoPairs D A B) = #(univ.filter (fun x : G => x ∈ A ⊔ B ∧ x ∉ A ∧ x ∉ B)) := by
  refine card_bij (fun p _ => p.1 - p.2) ?_ ?_ ?_
  · intro p hp
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2⟩
  · rintro ⟨a, b⟩ hp ⟨c, d⟩ hq e
    obtain ⟨h1, h2, h3, -⟩ := mem_filter.1 hp
    obtain ⟨h4, -⟩ := mem_filter.1 hq
    obtain ⟨h5, h6⟩ := mem_product.1 h1
    obtain ⟨h7, h8⟩ := mem_product.1 h4
    have hne : a ≠ b := fun e => h3 (by
      change a - b ∈ A
      rw [e, sub_self]; exact A.zero_mem)
    obtain ⟨e1, e2⟩ := hD.eq h5 h6 h7 h8 hne e
    exact Prod.ext e1 e2
  · intro x hx
    obtain ⟨-, h1⟩ := mem_filter.1 hx
    have hx0 : x ≠ 0 := fun e => h1.2.1 (e ▸ A.zero_mem)
    obtain ⟨⟨a, b⟩, ⟨h2, h3, rfl⟩, -⟩ := hD x hx0
    exact ⟨(a, b), mem_filter.2 ⟨mem_product.2 ⟨h2, h3⟩, h1⟩, rfl⟩

/-- The pairs over the zero class come from two different axes. -/
theorem card_pairs_zero_class [Finite G] (hD : IsPlanarDifferenceSet D n) (h : Pair 3 D n t)
    {i j : Fin 3} (hij : i ≠ j) :
    #((twoPairs D (axis G n t i) (axis G n t j)).filter (fun p =>
      (QuotientAddGroup.mk p.1 : G ⧸ (axis G n t i ⊔ axis G n t j : AddSubgroup G)) = 0)) =
      2 * (#(onAxis D n t i) * #(onAxis D n t j)) := by
  have e : (twoPairs D (axis G n t i) (axis G n t j)).filter (fun p =>
      (QuotientAddGroup.mk p.1 : G ⧸ (axis G n t i ⊔ axis G n t j : AddSubgroup G)) = 0) =
      onAxis D n t i ×ˢ onAxis D n t j ∪ onAxis D n t j ×ˢ onAxis D n t i := by
    ext ⟨x, y⟩
    simp only [twoPairs, mem_filter, mem_product, mem_union, onAxis]
    rw [QuotientAddGroup.eq_zero_iff]
    constructor
    · rintro ⟨⟨⟨hx, hy⟩, h1, h2, h3⟩, h4⟩
      have h5 : y ∈ axis G n t i ⊔ axis G n t j := by
        have := AddSubgroup.sub_mem _ h4 h1
        rwa [sub_sub_cancel] at this
      have ci := fix_le_axis hD h i
      have cj := fix_le_axis hD h j
      rcases mem_axis_of_mem_sup hD.diff h hx h4 with h6 | h6 <;>
        rcases mem_axis_of_mem_sup hD.diff h hy h5 with h7 | h7
      · exact absurd (AddSubgroup.sub_mem _ h6 h7) h2
      · exact Or.inl ⟨⟨hx, h6, fun h8 => h3 (AddSubgroup.sub_mem _ (cj h8) h7)⟩, hy, h7,
          fun h8 => h2 (AddSubgroup.sub_mem _ h6 (ci h8))⟩
      · exact Or.inr ⟨⟨hx, h6, fun h8 => h2 (AddSubgroup.sub_mem _ (ci h8) h7)⟩, hy, h7,
          fun h8 => h3 (AddSubgroup.sub_mem _ h6 (cj h8))⟩
      · exact absurd (AddSubgroup.sub_mem _ h6 h7) h3
    · have key : ∀ i j : Fin 3, i ≠ j → ∀ x y, x ∈ axis G n t i → x ∉ Fix G n →
          y ∈ axis G n t j → y ∉ Fix G n → x - y ∉ axis G n t i ∧ x - y ∉ axis G n t j := by
        intro i j hij x y h1 h2 h3 h4
        constructor
        · intro h5
          have := AddSubgroup.sub_mem _ h1 h5
          rw [sub_sub_cancel] at this
          exact h4 (axis_inf h hij ⟨this, h3⟩)
        · intro h5
          have := AddSubgroup.add_mem _ h5 h3
          rw [sub_add_cancel] at this
          exact h2 (axis_inf h hij ⟨h1, this⟩)
      have li : axis G n t i ≤ axis G n t i ⊔ axis G n t j := le_sup_left
      have lj : axis G n t j ≤ axis G n t i ⊔ axis G n t j := le_sup_right
      rintro (⟨⟨hx, h1, h2⟩, hy, h3, h4⟩ | ⟨⟨hx, h1, h2⟩, hy, h3, h4⟩)
      · exact ⟨⟨⟨hx, hy⟩, AddSubgroup.sub_mem _ (li h1) (lj h3), key i j hij x y h1 h2 h3 h4⟩,
          li h1⟩
      · exact ⟨⟨⟨hx, hy⟩, AddSubgroup.sub_mem _ (lj h1) (li h3),
          (key j i hij.symm x y h1 h2 h3 h4).symm⟩, lj h1⟩
  rw [e, card_union_of_disjoint, card_product, card_product]
  · ring
  · rw [disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    have h3 := (mem_filter.1 (mem_product.1 h1).1).2
    have h4 := (mem_filter.1 (mem_product.1 h2).1).2
    exact h3.2 (axis_inf h hij ⟨h3.1, h4.1⟩)

/-- Over a nonzero class all pairs of distinct points occur. -/
theorem card_pairs_class [Finite G] (hD : IsPlanarDifferenceSet D n) (h : Pair 3 D n t)
    {i j : Fin 3} {z : G ⧸ (axis G n t i ⊔ axis G n t j : AddSubgroup G)} (hz : z ≠ 0) :
    (#((twoPairs D (axis G n t i) (axis G n t j)).filter
      (fun p => QuotientAddGroup.mk p.1 = z)) : ℤ) = #(over D z) * (#(over D z) - 1) := by
  have e : (twoPairs D (axis G n t i) (axis G n t j)).filter
      (fun p => QuotientAddGroup.mk p.1 = z) = (over D z).offDiag := by
    ext ⟨x, y⟩
    simp only [twoPairs, mem_filter, mem_product, mem_offDiag, over]
    have hxy : ∀ x y : G, x - y ∈ axis G n t i ⊔ axis G n t j ↔
        (QuotientAddGroup.mk x : G ⧸ (axis G n t i ⊔ axis G n t j : AddSubgroup G)) =
          QuotientAddGroup.mk y := by
      intro x y
      rw [← QuotientAddGroup.eq_zero_iff, ← sub_eq_zero (b := (QuotientAddGroup.mk y : G ⧸ _))]
      rfl
    have hout : ∀ x : G, (QuotientAddGroup.mk x : G ⧸ (axis G n t i ⊔ axis G n t j : AddSubgroup G))
        = z → x ∉ axis G n t i ⊔ axis G n t j := by
      rintro x rfl hx
      exact hz ((QuotientAddGroup.eq_zero_iff x).2 hx)
    constructor
    · rintro ⟨⟨⟨hx, hy⟩, h1, h2, -⟩, h4⟩
      refine ⟨⟨hx, h4⟩, ⟨hy, ((hxy x y).1 h1).symm.trans h4⟩, ?_⟩
      rintro rfl
      exact h2 (by rw [sub_self]; exact AddSubgroup.zero_mem _)
    · rintro ⟨⟨hx, h1⟩, ⟨hy, h2⟩, hne⟩
      refine ⟨⟨⟨hx, hy⟩, (hxy x y).2 (h1.trans h2.symm), fun h3 => ?_, fun h3 => ?_⟩, h1⟩
      · exact hout x h1 (le_sup_left (a := axis G n t i)
          (closed_axis hD.diff h i x hx y hy hne h3))
      · exact hout x h1 (le_sup_right (b := axis G n t j)
          (closed_axis hD.diff h j x hx y hy hne h3))
  rw [e, offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
  push_cast; ring

/-- The exact identity for differences with precisely two nonzero coordinates. Here `O` runs through
the orbits of length three of nonzero third coordinates, `τ O` is the number of free orbits of the
planar set projecting to `O`, and `e O` the number of orbits on the third axis projecting to it. -/
theorem two_coordinate_identity [Fintype G] (hD : IsPlanarDifferenceSet D n) (h : Pair 3 D n t)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {p q : ℕ}
    (hp : Nat.card (axis G n t i) = Nat.gcd 3 (v n) * p)
    (hq : Nat.card (axis G n t j) = Nat.gcd 3 (v n) * q) :
    ∃ τ e : Finset (G ⧸ (axis G n t i ⊔ axis G n t j : AddSubgroup G)) → ℕ,
      (∀ O ∈ orbits (G ⧸ (axis G n t i ⊔ axis G n t j : AddSubgroup G)) n,
        #O = 3 ∧ #(overSet (offAxes D n t) O) = 9 * τ O ∧
        #(overSet (onAxis D n t k) O) = 3 * e O ∧ e O ≤ 1) ∧
      (Nat.gcd 3 (v n) : ℤ) * (p - 1) * (q - 1) =
        2 * (#(onAxis D n t i) * #(onAxis D n t j)) + 2 * #(offAxes D n t) +
        27 * ∑ O ∈ orbits (G ⧸ (axis G n t i ⊔ axis G n t j : AddSubgroup G)) n,
          (τ O : ℤ) * (τ O - 1) +
        18 * ∑ O ∈ orbits (G ⧸ (axis G n t i ⊔ axis G n t j : AddSubgroup G)) n,
          (e O : ℤ) * τ O := by
  set S := axis G n t i ⊔ axis G n t j with hS
  have hCS : Fix G n ≤ S := (fix_le_axis hD h i).trans le_sup_left
  have h3 : ∀ z : G ⧸ S, n ^ 3 • z = z := by
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    change (QuotientAddGroup.mk (n ^ 3 • x) : G ⧸ S) = _
    rw [cube_smul hD]
  have hoffn := offAxes_inv (n := n) (t := t) h.inv_s (injective_of_pow (by norm_num) h.pow_s)
  have hofft := offAxes_inv (n := n) (t := t) h.inv_t (injective_of_pow (by norm_num) h.pow_t)
  have htS : ∀ x : G, (QuotientAddGroup.mk (t • x) : G ⧸ S) =
      n ^ (2 * (k : ℕ)) • QuotientAddGroup.mk x := by
    intro x
    have h4 := (QuotientAddGroup.eq_zero_iff _).2 (sub_mem_sup hD h hij hik hjk x)
    have h5 : n ^ (k : ℕ) • (QuotientAddGroup.mk (t • x) : G ⧸ S) = QuotientAddGroup.mk x := by
      rw [← sub_eq_zero, ← h4, mul_smul]; rfl
    rw [← h5, ← mul_smul, ← pow_add, show 2 * (k : ℕ) + k = 3 * k by ring, pow_mul,
      smul_pow_of_fix (h3 _)]
  have hoff : ∀ z : G ⧸ S, z ≠ 0 → ∃ c, #(over (offAxes D n t) z) = 3 * c := by
    intro z hz
    have h4 : 9 ∣ #(overSet (offAxes D n t) (orb n z)) := by
      refine nine_dvd hD h _ (filter_subset _ _) ?_ ?_
      · intro x hx
        obtain ⟨h5, h6⟩ := mem_filter.1 hx
        refine mem_filter.2 ⟨hoffn x h5, ?_⟩
        obtain ⟨a, ha⟩ := (mem_orb h3).1 h6
        refine (mem_orb h3).2 ⟨a + 1, ?_⟩
        rw [pow_succ', mul_smul, ← ha]; rfl
      · intro x hx
        obtain ⟨h5, h6⟩ := mem_filter.1 hx
        refine mem_filter.2 ⟨hofft x h5, ?_⟩
        obtain ⟨a, ha⟩ := (mem_orb h3).1 h6
        refine (mem_orb h3).2 ⟨2 * (k : ℕ) + a, ?_⟩
        rw [pow_add, mul_smul, ← ha, htS]
    rw [card_overSet_orb hD hCS hoffn hz] at h4
    obtain ⟨c, hc⟩ := h4
    exact ⟨c, by omega⟩
  let τ : Finset (G ⧸ S) → ℕ := fun O => #(overSet (offAxes D n t) O) / 9
  let e : Finset (G ⧸ S) → ℕ := fun O => #(overSet (onAxis D n t k) O) / 3
  have hτ : ∀ z : G ⧸ S, z ≠ 0 → #(over (offAxes D n t) z) = 3 * τ (orb n z) := by
    intro z hz
    obtain ⟨c, hc⟩ := hoff z hz
    have h4 := card_overSet_orb hD hCS hoffn hz
    change _ = 3 * (#(overSet (offAxes D n t) (orb n z)) / 9)
    omega
  have he : ∀ z : G ⧸ S, z ≠ 0 → #(over (onAxis D n t k) z) = e (orb n z) := by
    intro z hz
    have h4 := card_overSet_orb hD hCS (inv_onAxis hD h k) hz
    change _ = #(overSet (onAxis D n t k) (orb n z)) / 3
    omega
  refine ⟨τ, e, fun O hO => ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := mem_image.1 hO
    have hz0 := (mem_filter.1 hz).2
    refine ⟨card_orb h3 (quotient_free hD hCS hz0), ?_, ?_, ?_⟩
    · rw [card_overSet_orb hD hCS hoffn hz0, hτ z hz0]; ring
    · rw [card_overSet_orb hD hCS (inv_onAxis hD h k) hz0, he z hz0]
    · rw [← he z hz0]; exact (card_over hD h hij hik hjk hz0).2
  have hzero : univ.filter (fun z : G ⧸ S => ¬ z ≠ 0) = {0} := by ext z; simp
  -- the points off the axes, summed over classes
  have hw : (#(offAxes D n t) : ℤ) = ∑ O ∈ orbits (G ⧸ S) n, 3 * (3 * (τ O : ℤ)) := by
    rw [← sum_orbits h3 (fun z hz => quotient_free hD hCS hz)
      (fun z => (#(over (offAxes D n t) z) : ℤ)) (fun O => 3 * (τ O : ℤ))
      (fun z hz => by rw [hτ z hz]; push_cast; ring)]
    have h4 := card_eq_sum_card_fiberwise (f := fun x => (QuotientAddGroup.mk x : G ⧸ S))
      (s := offAxes D n t) (t := univ) (fun x _ => mem_coe.2 (mem_univ _))
    rw [← sum_filter_add_sum_filter_not univ (fun z : G ⧸ S => z ≠ 0), hzero, sum_singleton] at h4
    have h5 : #((offAxes D n t).filter (fun x => (QuotientAddGroup.mk x : G ⧸ S) = 0)) = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro x hx h6
      obtain ⟨h7, h8⟩ := mem_filter.1 hx
      rcases mem_axis_of_mem_sup hD.diff h h7 ((QuotientAddGroup.eq_zero_iff x).1 h6) with h9 | h9
      · exact h8 i h9
      · exact h8 j h9
    rw [h5, add_zero] at h4
    exact_mod_cast h4
  have hmain : ((#(twoPairs D (axis G n t i) (axis G n t j)) : ℕ) : ℤ) =
      ∑ O ∈ orbits (G ⧸ S) n, 3 * ((3 * (τ O : ℤ) + e O) * (3 * (τ O : ℤ) + e O - 1)) +
        2 * (#(onAxis D n t i) * #(onAxis D n t j)) := by
    rw [← sum_orbits h3 (fun z hz => quotient_free hD hCS hz)
      (fun z => (#(over D z) : ℤ) * (#(over D z) - 1))
      (fun O => (3 * (τ O : ℤ) + e O) * (3 * (τ O : ℤ) + e O - 1))
      (fun z hz => by
        rw [(card_over hD h hij hik hjk hz).1, hτ z hz, he z hz]; push_cast; ring)]
    have h4 := card_eq_sum_card_fiberwise (f := fun p : G × G => (QuotientAddGroup.mk p.1 : G ⧸ S))
      (s := twoPairs D (axis G n t i) (axis G n t j)) (t := univ)
      (fun x _ => mem_coe.2 (mem_univ _))
    rw [← sum_filter_add_sum_filter_not univ (fun z : G ⧸ S => z ≠ 0), hzero, sum_singleton,
      card_pairs_zero_class hD h hij] at h4
    rw [h4]
    push_cast
    congr 1
    apply sum_congr rfl
    intro z hz
    exact card_pairs_class hD h (mem_filter.1 hz).2
  rw [← card_two_coordinates hD h hij hp hq, ← card_twoPairs hD.diff, hmain, hw, mul_sum, mul_sum,
    mul_sum]
  have hsum : ∑ O ∈ orbits (G ⧸ S) n, 3 * ((3 * (τ O : ℤ) + e O) * (3 * (τ O : ℤ) + e O - 1)) =
      ∑ O ∈ orbits (G ⧸ S) n, 2 * (3 * (3 * (τ O : ℤ))) +
      ∑ O ∈ orbits (G ⧸ S) n, 27 * ((τ O : ℤ) * (τ O - 1)) +
      ∑ O ∈ orbits (G ⧸ S) n, 18 * ((e O : ℤ) * τ O) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro O hO
    have h5 : e O ≤ 1 := by
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hO
      rw [← he z (mem_filter.1 hz).2]
      exact (card_over hD h hij hik hjk (mem_filter.1 hz).2).2
    have h6 : (e O : ℤ) * (e O - 1) = 0 := by
      have : e O = 0 ∨ e O = 1 := by omega
      rcases this with h | h <;> rw [h] <;> norm_num
    linear_combination 3 * h6
  rw [hsum]
  ring

end Main

end AbelianPlanarDifferenceSets
