import Conjectures.AbelianPlanarDifferenceSets.Three

/-!
# Multipliers with cube one

Three independent multipliers with cube one generate more than nine. Conversely, if there are more
than nine numerical multipliers with cube one and the order is at least two, then some translate is
preserved by three independent scalars with cube one, the first of which is the order.
-/

namespace AbelianPlanarDifferenceSets

open Finset
open scoped Classical

universe u
variable {G : Type u} [AddCommGroup G]

/-- The numerical multipliers with cube one. -/
noncomputable def cubeGroup (D : Finset G) : Subgroup (ZMod (AddMonoid.exponent G))ˣ :=
  multiplierGroup D ⊓ (powMonoidHom 3).ker

theorem mem_cubeGroup {D : Finset G} {t : (ZMod (AddMonoid.exponent G))ˣ} :
    t ∈ cubeGroup D ↔ t ∈ multiplierGroup D ∧ t ^ 3 = 1 := by
  simp [cubeGroup, Subgroup.mem_inf, MonoidHom.mem_ker]

/-- Three independent scalars of order three preserving `D`. -/
structure Triple (D : Finset G) (a b c : ℕ) : Prop where
  pair : Pair 3 D a b
  inv_c : Inv D c
  pow_c : ∀ x : G, c ^ 3 • x = x
  indep : ∀ i j : ℕ, ∃ x : G, c • x ≠ (a ^ i * b ^ j) • x

theorem three_mul_card_le {A : Type*} [CommGroup A] [Finite A] {H K : Subgroup A} (hlt : H < K)
    (hK : ∀ x ∈ K, x ^ 3 = 1) : 3 * Nat.card H ≤ Nat.card K := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h1 : IsPGroup 3 K := fun x => ⟨1, Subtype.ext (by simpa using hK x x.2)⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 h1
  obtain ⟨c, hc⟩ := Subgroup.card_dvd_of_le hlt.le
  have h2 : c ∣ 3 ^ k := ⟨Nat.card H, by rw [← hk, hc, mul_comm]⟩
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 h2
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · exfalso
    rw [hj, h0, pow_zero, mul_one] at hc
    exact hlt.ne (Subgroup.eq_of_le_of_card_ge hlt.le hc.le)
  · rw [hc, mul_comm]
    apply Nat.mul_le_mul_left
    rw [hj]
    exact Nat.le_self_pow (by omega) 3

theorem exists_pow_of_mem_zpowers {A : Type*} [Group A] [Finite A] {x y : A}
    (h : y ∈ Subgroup.zpowers x) : ∃ i : ℕ, y = x ^ i := by
  obtain ⟨i, hi⟩ := mem_powers_iff_mem_zpowers.2 h
  exact ⟨i, hi.symm⟩

theorem unit_pow_three [Finite G] {k : ℕ} (hk : k.Coprime (AddMonoid.exponent G))
    (h : ∀ x : G, k ^ 3 • x = x) : ZMod.unitOfCoprime k hk ^ 3 = 1 := by
  have h2 : ((k ^ 3 : ℕ) : ZMod (AddMonoid.exponent G)) = (1 : ℕ) :=
    smul_eq_iff.1 fun x => by rw [h, one_smul]
  exact Units.ext (by simpa using h2)

/-- Three independent scalars give more than nine multipliers with cube one. -/
theorem Triple.card [Finite G] {D : Finset G} {a b c : ℕ} (h : Triple D a b c) :
    9 < Nat.card (cubeGroup D) := by
  have := units_finite (G := G)
  have ha := coprime_of_pow_smul (by norm_num) h.pair.pow_s
  have hb := coprime_of_pow_smul (by norm_num) h.pair.pow_t
  have hc := coprime_of_pow_smul (by norm_num) h.pow_c
  set A := ZMod.unitOfCoprime a ha
  set B := ZMod.unitOfCoprime b hb
  set C := ZMod.unitOfCoprime c hc
  have hA : A ∈ cubeGroup D := mem_cubeGroup.2 ⟨mem_of_inv ha h.pair.inv_s,
    unit_pow_three ha h.pair.pow_s⟩
  have hB : B ∈ cubeGroup D := mem_cubeGroup.2 ⟨mem_of_inv hb h.pair.inv_t,
    unit_pow_three hb h.pair.pow_t⟩
  have hC : C ∈ cubeGroup D := mem_cubeGroup.2 ⟨mem_of_inv hc h.inv_c, unit_pow_three hc h.pow_c⟩
  have hcube : ∀ K ≤ cubeGroup D, ∀ x ∈ K, x ^ 3 = 1 := fun K hK x hx =>
    (mem_cubeGroup.1 (hK hx)).2
  have k1 : Subgroup.zpowers A ≤ cubeGroup D := (Subgroup.zpowers_le).2 hA
  have k2 : Subgroup.zpowers A ⊔ Subgroup.zpowers B ≤ cubeGroup D :=
    sup_le k1 ((Subgroup.zpowers_le).2 hB)
  have l1 : ⊥ < Subgroup.zpowers A := by
    rw [bot_lt_iff_ne_bot, Ne, Subgroup.zpowers_eq_bot]
    intro h1
    obtain ⟨x, hx⟩ := h.pair.ne_one
    have h2 : (a : ZMod (AddMonoid.exponent G)) = (1 : ℕ) := by
      simpa [A] using congrArg Units.val h1
    exact hx (by simpa using smul_eq_iff.2 h2 x)
  have l2 : Subgroup.zpowers A < Subgroup.zpowers A ⊔ Subgroup.zpowers B := by
    refine lt_of_le_of_ne le_sup_left fun he => ?_
    have h1 : B ∈ Subgroup.zpowers A := by
      rw [he]; exact Subgroup.mem_sup_right (Subgroup.mem_zpowers B)
    obtain ⟨i, hi⟩ := exists_pow_of_mem_zpowers h1
    obtain ⟨x, hx⟩ := h.pair.indep i
    have h2 : (b : ZMod (AddMonoid.exponent G)) = (a ^ i : ℕ) := by
      simpa [A, B] using congrArg Units.val hi
    exact hx (smul_eq_iff.2 h2 x)
  have l3 : Subgroup.zpowers A ⊔ Subgroup.zpowers B < cubeGroup D := by
    refine lt_of_le_of_ne k2 fun he => ?_
    rw [← he] at hC
    obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup.1 hC
    obtain ⟨i, rfl⟩ := exists_pow_of_mem_zpowers hy
    obtain ⟨j, rfl⟩ := exists_pow_of_mem_zpowers hz
    obtain ⟨x, hx⟩ := h.indep i j
    have h2 : (c : ZMod (AddMonoid.exponent G)) = (a ^ i * b ^ j : ℕ) := by
      simpa [A, B, C] using (congrArg Units.val hyz).symm
    exact hx (smul_eq_iff.2 h2 x)
  have c1 := three_mul_card_le l1 (hcube _ k1)
  have c2 := three_mul_card_le l2 (hcube _ k2)
  have c3 := three_mul_card_le l3 (hcube _ le_rfl)
  rw [Subgroup.card_bot] at c1
  omega

theorem card_zpowers_le {A : Type*} [Group A] [Finite A] {x : A} (h : x ^ 3 = 1) :
    Nat.card (Subgroup.zpowers x) ≤ 3 := by
  rw [Nat.card_zpowers]; exact orderOf_le_of_pow_eq_one (by norm_num) h

/-- More than nine multipliers with cube one: a normalized translate with three independent
scalars, the first of which is the order. -/
theorem exists_triple [Finite G] {D : Finset G} {n : ℕ} (hD : IsPlanarDifferenceSet D n)
    (hn2 : 2 ≤ n) (h : 9 < Nat.card (cubeGroup D)) :
    ∃ D' : Finset G, IsPlanarDifferenceSet D' n ∧ ∃ t r, Triple D' n t r := by
  have := units_finite (G := G)
  have := exponent_neZero (G := G)
  obtain ⟨g, hD', hinv, hall⟩ := exists_normal hD (by omega)
  have h3 := cube_smul hD
  have hne : ∃ x : G, n • x ≠ x := by
    obtain ⟨x, hx⟩ := exists_moved hD (F := ⊤) hn2 (by rw [AddSubgroup.card_top, hD.card_group])
    exact ⟨x, fun e => hx (Subtype.ext (by simpa using e))⟩
  have hcn := coprime_of_pow_smul (by norm_num) h3
  set A := ZMod.unitOfCoprime n hcn
  have hA3 : A ^ 3 = 1 := unit_pow_three hcn h3
  obtain ⟨B, hB, hBA⟩ : ∃ B ∈ cubeGroup D, B ∉ Subgroup.zpowers A := by
    by_contra hcon
    push Not at hcon
    have h1 := Subgroup.card_le_of_le (show cubeGroup D ≤ Subgroup.zpowers A from hcon)
    have h2 := card_zpowers_le hA3
    omega
  obtain ⟨hB1, hB3⟩ := mem_cubeGroup.1 hB
  obtain ⟨C, hC, hCA⟩ : ∃ C ∈ cubeGroup D, C ∉ Subgroup.zpowers A ⊔ Subgroup.zpowers B := by
    by_contra hcon
    push Not at hcon
    have h1 := Subgroup.card_le_of_le
      (show cubeGroup D ≤ Subgroup.zpowers A ⊔ Subgroup.zpowers B from hcon)
    have h2 := card_zpowers_le hA3
    have h4 := card_zpowers_le hB3
    have h5 : Nat.card (Subgroup.zpowers A ⊔ Subgroup.zpowers B : Subgroup _) ≤
        Nat.card (Subgroup.zpowers A × Subgroup.zpowers B) := by
      refine Nat.card_le_card_of_surjective (fun p => ⟨p.1.1 * p.2.1,
        Subgroup.mul_mem_sup p.1.2 p.2.2⟩) ?_
      rintro ⟨x, hx⟩
      obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup.1 hx
      exact ⟨(⟨y, hy⟩, ⟨z, hz⟩), Subtype.ext hyz⟩
    rw [Nat.card_prod] at h5
    have := Nat.mul_le_mul h2 h4
    omega
  obtain ⟨hC1, hC3⟩ := mem_cubeGroup.1 hC
  have cast : ∀ a : (ZMod (AddMonoid.exponent G))ˣ,
      (((a : ZMod (AddMonoid.exponent G)).val : ℕ) : ZMod (AddMonoid.exponent G)) = a := fun a =>
    ZMod.natCast_zmod_val _
  have key : ∀ a : (ZMod (AddMonoid.exponent G))ˣ, a ^ 3 = 1 →
      ∀ x : G, (a : ZMod (AddMonoid.exponent G)).val ^ 3 • x = x := by
    intro a ha x
    have : (((a : ZMod (AddMonoid.exponent G)).val ^ 3 : ℕ) : ZMod (AddMonoid.exponent G)) =
        (1 : ℕ) := by
      rw [Nat.cast_pow, cast, ← Units.val_pow_eq_pow_val, ha]; simp
    simpa using smul_eq_iff.2 this x
  refine ⟨_, hD', (B : ZMod (AddMonoid.exponent G)).val, (C : ZMod (AddMonoid.exponent G)).val,
    ⟨hinv, hall B hB1, h3, key B hB3, hne, fun i => ?_⟩, hall C hC1, key C hC3, fun i j => ?_⟩
  · by_contra hcon
    push Not at hcon
    have h1 := smul_eq_iff.1 hcon
    rw [Nat.cast_pow, cast] at h1
    exact hBA (by
      have h5 : B = A ^ i := Units.ext (by simpa [A] using h1)
      rw [h5]; exact Subgroup.npow_mem_zpowers A i)
  · by_contra hcon
    push Not at hcon
    have h1 := smul_eq_iff.1 hcon
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, cast, cast] at h1
    have h5 : C = A ^ i * B ^ j := Units.ext (by simpa [A] using h1)
    rw [h5] at hCA
    exact hCA (Subgroup.mul_mem_sup (Subgroup.npow_mem_zpowers A i)
      (Subgroup.npow_mem_zpowers B j))

end AbelianPlanarDifferenceSets
