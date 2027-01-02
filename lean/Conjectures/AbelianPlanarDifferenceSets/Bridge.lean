import Conjectures.AbelianPlanarDifferenceSets.Multiplier
import Mathlib.GroupTheory.SpecificGroups.ZGroup

/-!
# Independent multipliers of prime order

Translation between noncyclicity of the numerical multiplier group (or of its Sylow subgroups)
and pairs of independent scalars of prime order that preserve a normalized translate.
-/

namespace AbelianPlanarDifferenceSets

open Finset
open scoped Classical

universe u

section Group
variable {M : Type*} [CommGroup M] [Finite M]

/-- A finite commutative `p`-group in which all elements of order dividing `p` are powers of each
nontrivial one among them is cyclic. -/
theorem exists_independent_of_not_isCyclic {p : ℕ} [hp : Fact p.Prime] (hM : IsPGroup p M)
    (h : ¬ IsCyclic M) :
    ∃ s t : M, s ^ p = 1 ∧ t ^ p = 1 ∧ s ≠ 1 ∧ t ∉ Subgroup.zpowers s := by
  have := Fintype.ofFinite M
  by_contra hcon
  push Not at hcon
  apply h
  have h1 : #((univ : Finset M).filter (fun a => a ^ p = 1)) ≤ p := by
    by_cases h2 : ∃ s : M, s ^ p = 1 ∧ s ≠ 1
    · obtain ⟨s, hs, hs1⟩ := h2
      have h3 : (univ : Finset M).filter (fun a => a ^ p = 1) ⊆
          (range p).image (fun i => s ^ i) := by
        intro t ht
        have h4 := hcon s t hs (mem_filter.1 ht).2 hs1
        have h5 := orderOf_eq_prime hs hs1
        obtain ⟨i, hi⟩ := (mem_powers_iff_mem_zpowers.2 h4)
        refine mem_image.2 ⟨i % p, mem_range.2 (Nat.mod_lt _ hp.out.pos), ?_⟩
        rw [← h5, pow_mod_orderOf]; exact hi
      exact (card_le_card h3).trans (card_image_le.trans (card_range p).le)
    · push Not at h2
      have h3 : (univ : Finset M).filter (fun a => a ^ p = 1) ⊆ {1} := fun t ht =>
        mem_singleton.2 (h2 t (mem_filter.1 ht).2)
      exact (card_le_card h3).trans (by rw [card_singleton]; exact hp.out.one_le)
  have h2 : ∀ k : ℕ, #((univ : Finset M).filter (fun a => a ^ p ^ k = 1)) ≤ p ^ k := by
    intro k
    induction k with
    | zero =>
      have : (univ : Finset M).filter (fun a => a ^ p ^ 0 = 1) ⊆ {1} := fun t ht =>
        mem_singleton.2 (by simpa using (mem_filter.1 ht).2)
      exact (card_le_card this).trans (by simp)
    | succ k ih =>
      have h4 : #((univ : Finset M).filter (fun a => a ^ p ^ (k + 1) = 1)) ≤
          p * #((univ : Finset M).filter (fun a => a ^ p ^ k = 1)) := by
        refine (card_le_mul_card_image (f := fun a => a ^ p) _ p ?_).trans
          (Nat.mul_le_mul_left _ (card_le_card ?_))
        · intro b _
          rcases ((univ : Finset M).filter (fun a => a ^ p ^ (k + 1) = 1) |>.filter
            (fun a => a ^ p = b)).eq_empty_or_nonempty with h5 | ⟨c, hc⟩
          · rw [h5]; simp
          · refine le_trans (card_le_card_of_injOn (fun a => a * c⁻¹) ?_ ?_) h1
            · intro a ha
              have h6 := (mem_filter.1 (mem_coe.1 ha)).2
              have h7 := (mem_filter.1 hc).2
              refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
              rw [mul_pow, inv_pow, h6, h7, mul_inv_cancel]
            · intro a _ b _ hab
              exact mul_right_cancel hab
        · intro b hb
          obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
          refine mem_filter.2 ⟨mem_univ _, ?_⟩
          rw [← pow_mul, ← pow_succ']
          exact (mem_filter.1 ha).2
      rw [show p ^ (k + 1) = p * p ^ k from pow_succ' p k] at h4 ⊢
      exact h4.trans (Nat.mul_le_mul_left _ ih)
  apply isCyclic_of_card_pow_eq_one_le
  intro n hn
  obtain ⟨r, hr⟩ := IsPGroup.iff_card.1 hM
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp.out).1 (hr ▸ Nat.gcd_dvd_right n (Nat.card M))
  have h3 : (univ : Finset M).filter (fun a => a ^ n = 1) ⊆
      (univ : Finset M).filter (fun a => a ^ p ^ k = 1) := by
    intro a ha
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [← hk]
    exact pow_gcd_eq_one.2 ⟨(mem_filter.1 ha).2, hr ▸ pow_card_eq_one'⟩
  refine (card_le_card h3).trans ((h2 k).trans ?_)
  rw [← hk]
  exact Nat.gcd_le_left _ hn

theorem not_isCyclic_sylow_of_independent {p : ℕ} [hp : Fact p.Prime] {s t : M} (hs : s ^ p = 1)
    (ht : t ^ p = 1) (hs1 : s ≠ 1) (hst : t ∉ Subgroup.zpowers s) (P : Sylow p M) :
    ¬ IsCyclic P := by
  intro hP
  have := Fintype.ofFinite M
  have key : ∀ x : M, x ^ p = 1 → x ∈ P := by
    intro x hx
    have h1 : IsPGroup p (Subgroup.zpowers x) := by
      rintro ⟨y, hy⟩
      obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
      refine ⟨1, Subtype.ext ?_⟩
      simp only [SubmonoidClass.mk_pow, pow_one, Subgroup.coe_one]
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hx, one_zpow]
    obtain ⟨Q, hQ⟩ := h1.exists_le_sylow
    let _ : Unique (Sylow p M) := Sylow.unique_of_normal P inferInstance
    rw [Subsingleton.elim P Q]
    exact hQ (Subgroup.mem_zpowers x)
  have h2 := IsCyclic.card_pow_eq_one_le (α := P) hp.out.pos
  have h3 : ((range p).image (fun i => (⟨s, key s hs⟩ : P) ^ i)) ⊆
      univ.filter (fun a : P => a ^ p = 1) := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    refine mem_filter.2 ⟨mem_univ _, Subtype.ext ?_⟩
    simp only [SubmonoidClass.mk_pow, Subgroup.coe_one]
    rw [← pow_mul, mul_comm, pow_mul, hs, one_pow]
  have h5 := orderOf_eq_prime hs hs1
  have h4 : #((range p).image (fun i => (⟨s, key s hs⟩ : P) ^ i)) = p := by
    rw [card_image_of_injOn, card_range]
    intro i hi j hj hij
    have h6 := congrArg Subtype.val hij
    simp only [SubmonoidClass.mk_pow] at h6
    exact pow_injOn_Iio_orderOf (by rw [h5]; exact mem_range.1 hi)
      (by rw [h5]; exact mem_range.1 hj) h6
  have h6 : (⟨t, key t ht⟩ : P) ∉ (range p).image (fun i => (⟨s, key s hs⟩ : P) ^ i) := by
    intro h7
    obtain ⟨i, -, hi⟩ := mem_image.1 h7
    apply hst
    have := congrArg Subtype.val hi
    simp only [SubmonoidClass.mk_pow] at this
    exact ⟨i, by simpa using this⟩
  have h8 : (⟨t, key t ht⟩ : P) ^ p = 1 := Subtype.ext (by simpa using ht)
  have h9 : (⟨t, key t ht⟩ : P) ∈ univ.filter (fun a : P => a ^ p = 1) :=
    mem_filter.2 ⟨mem_univ _, h8⟩
  have h7 := card_le_card (insert_subset h9 h3)
  rw [card_insert_of_notMem h6, h4] at h7
  exact absurd (h7.trans h2) (by omega)

theorem exists_prime_independent_of_not_isCyclic (h : ¬ IsCyclic M) :
    ∃ p : ℕ, p.Prime ∧ ∃ s t : M, s ^ p = 1 ∧ t ^ p = 1 ∧ s ≠ 1 ∧ t ∉ Subgroup.zpowers s := by
  have h1 : ¬ IsZGroup M := fun h2 => h inferInstance
  rw [isZGroup_iff] at h1
  push Not at h1
  obtain ⟨p, hp, P, hP⟩ := h1
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨s, t, h2, h3, h4, h5⟩ := exists_independent_of_not_isCyclic P.2 hP
  refine ⟨p, hp, s, t, by simpa using congrArg Subtype.val h2,
    by simpa using congrArg Subtype.val h3, fun h => h4 (Subtype.ext h), fun h => h5 ?_⟩
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 h
  exact Subgroup.mem_zpowers_iff.2 ⟨i, Subtype.ext (by simpa using hi)⟩

end Group

variable {G : Type u} [AddCommGroup G]

/-- The numerical multiplier group contains two independent elements of order `ℓ`. -/
def Rank2 (ℓ : ℕ) (D : Finset G) : Prop :=
  ∃ s ∈ multiplierGroup D, ∃ t ∈ multiplierGroup D,
    s ^ ℓ = 1 ∧ t ^ ℓ = 1 ∧ s ≠ 1 ∧ t ∉ Subgroup.zpowers s

theorem exponent_neZero [Finite G] : NeZero (AddMonoid.exponent G) :=
  ⟨AddMonoid.exponent_ne_zero_of_finite⟩

theorem units_finite [Finite G] : Finite (ZMod (AddMonoid.exponent G))ˣ := by
  have := exponent_neZero (G := G)
  infer_instance

theorem exists_rank2_of_not_isCyclic [Finite G] {D : Finset G}
    (h : ¬ IsCyclic (multiplierGroup D)) : ∃ ℓ : ℕ, ℓ.Prime ∧ Rank2 ℓ D := by
  have := units_finite (G := G)
  obtain ⟨p, hp, s, t, h1, h2, h3, h4⟩ := exists_prime_independent_of_not_isCyclic h
  refine ⟨p, hp, s, s.2, t, t.2, by simpa using congrArg Subtype.val h1,
    by simpa using congrArg Subtype.val h2, fun h => h3 (Subtype.ext h), fun h => h4 ?_⟩
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 h
  exact Subgroup.mem_zpowers_iff.2 ⟨i, Subtype.ext (by simpa using hi)⟩

/-- A Sylow subgroup of the numerical multiplier group is noncyclic exactly when there are two
independent multipliers of that prime order. -/
theorem not_isCyclic_sylow_iff [Finite G] {D : Finset G} {ℓ : ℕ} [Fact ℓ.Prime]
    (P : Sylow ℓ (multiplierGroup D)) : ¬ IsCyclic P ↔ Rank2 ℓ D := by
  have := units_finite (G := G)
  constructor
  · intro h
    obtain ⟨s, t, h1, h2, h3, h4⟩ := exists_independent_of_not_isCyclic P.2 h
    refine ⟨s, s.1.2, t, t.1.2, by simpa using congrArg (fun x => x.1.1) h1,
      by simpa using congrArg (fun x => x.1.1) h2, fun h => h3 (Subtype.ext (Subtype.ext h)),
      fun h => h4 ?_⟩
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 h
    exact Subgroup.mem_zpowers_iff.2 ⟨i, Subtype.ext (Subtype.ext (by simpa using hi))⟩
  · rintro ⟨s, hs, t, ht, h1, h2, h3, h4⟩
    refine not_isCyclic_sylow_of_independent (s := (⟨s, hs⟩ : multiplierGroup D))
      (t := ⟨t, ht⟩) (Subtype.ext (by simpa using h1)) (Subtype.ext (by simpa using h2))
      (fun h => h3 (congrArg Subtype.val h)) (fun h => h4 ?_) P
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 h
    exact Subgroup.mem_zpowers_iff.2 ⟨i, by simpa using congrArg Subtype.val hi⟩

/-- Two scalars act equally exactly when they agree modulo the exponent. -/
theorem smul_eq_iff {a b : ℕ} :
    (∀ x : G, a • x = b • x) ↔ (a : ZMod (AddMonoid.exponent G)) = b := by
  rw [ZMod.natCast_eq_natCast_iff]
  constructor
  · intro h
    wlog hab : a ≤ b generalizing a b
    · exact (this (fun x => (h x).symm) (by omega)).symm
    rw [Nat.modEq_iff_dvd' hab]
    apply AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero
    intro x
    rw [sub_nsmul _ hab, h x, add_neg_cancel]
  · intro h x
    rw [AddMonoid.nsmul_eq_mod_exponent (n := a), AddMonoid.nsmul_eq_mod_exponent (n := b), h]

theorem val_natCast_smul (k : ℕ) (x : G) :
    ((k : ZMod (AddMonoid.exponent G))).val • x = k • x := by
  rw [ZMod.val_natCast]
  exact (AddMonoid.nsmul_eq_mod_exponent (n := k) x).symm

theorem coprime_of_pow_smul {ℓ k : ℕ} (hℓ : ℓ ≠ 0) (h : ∀ x : G, k ^ ℓ • x = x) :
    k.Coprime (AddMonoid.exponent G) := by
  have h1 : ((k ^ ℓ : ℕ) : ZMod (AddMonoid.exponent G)) = (1 : ℕ) :=
    smul_eq_iff.1 fun x => by rw [h, one_smul]
  rw [ZMod.natCast_eq_natCast_iff] at h1
  have h2 : Nat.Coprime (k ^ ℓ) (AddMonoid.exponent G) := by
    unfold Nat.Coprime
    rw [Nat.ModEq.gcd_eq h1, Nat.gcd_one_left]
  exact (Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero hℓ) _ _).1 h2

/-- A scalar preserving `D` is a numerical multiplier. -/
theorem mem_of_inv [Finite G] {D : Finset G} {k : ℕ} (hk : k.Coprime (AddMonoid.exponent G))
    (h : Inv D k) : ZMod.unitOfCoprime k hk ∈ multiplierGroup D := by
  refine ⟨0, ?_⟩
  simp only [ZMod.coe_unitOfCoprime, val_natCast_smul, add_zero, image_id']
  have hinj : Function.Injective (fun x : G => k • x) := by
    intro x y hxy
    have h1 := congrArg (fun z => ((ZMod.unitOfCoprime k hk)⁻¹ :
      (ZMod (AddMonoid.exponent G))ˣ).val.val • z) hxy
    simp only [← val_natCast_smul (G := G) k, ← val_mul_smul] at h1
    rw [← ZMod.coe_unitOfCoprime k hk, Units.inv_mul, val_one_smul, val_one_smul] at h1
    exact h1
  exact eq_of_subset_of_card_le (image_subset_iff.2 h) (card_image_of_injective _ hinj).ge

/-- Two scalars preserving `D`, of order dividing `ℓ` and independent. -/
structure Pair (ℓ : ℕ) (D : Finset G) (s t : ℕ) : Prop where
  inv_s : Inv D s
  inv_t : Inv D t
  pow_s : ∀ x : G, s ^ ℓ • x = x
  pow_t : ∀ x : G, t ^ ℓ • x = x
  ne_one : ∃ x : G, s • x ≠ x
  indep : ∀ i : ℕ, ∃ x : G, t • x ≠ s ^ i • x

theorem Pair.rank2 [Finite G] {ℓ : ℕ} (hℓ : ℓ ≠ 0) {D : Finset G} {s t : ℕ} (h : Pair ℓ D s t) :
    Rank2 ℓ D := by
  have hs := coprime_of_pow_smul hℓ h.pow_s
  have ht := coprime_of_pow_smul hℓ h.pow_t
  have := units_finite (G := G)
  have key : ∀ k (hk : k.Coprime (AddMonoid.exponent G)), (∀ x : G, k ^ ℓ • x = x) →
      ZMod.unitOfCoprime k hk ^ ℓ = 1 := by
    intro k hk h1
    have h2 : ((k ^ ℓ : ℕ) : ZMod (AddMonoid.exponent G)) = (1 : ℕ) :=
      smul_eq_iff.1 fun x => by rw [h1, one_smul]
    exact Units.ext (by simpa using h2)
  refine ⟨_, mem_of_inv hs h.inv_s, _, mem_of_inv ht h.inv_t, key s hs h.pow_s, key t ht h.pow_t,
    ?_, ?_⟩
  · intro h1
    obtain ⟨x, hx⟩ := h.ne_one
    have h2 : (s : ZMod (AddMonoid.exponent G)) = (1 : ℕ) := by
      simpa using congrArg Units.val h1
    exact hx (by simpa using smul_eq_iff.2 h2 x)
  · intro h1
    obtain ⟨i, hi⟩ := mem_powers_iff_mem_zpowers.2 h1
    obtain ⟨x, hx⟩ := h.indep i
    have h2 : (t : ZMod (AddMonoid.exponent G)) = (s ^ i : ℕ) := by
      simpa using (congrArg Units.val hi).symm
    exact hx (smul_eq_iff.2 h2 x)

/-- Independent multipliers give a pair of scalars for every normalized translate. -/
theorem Rank2.pair [Finite G] {ℓ : ℕ} {D D' : Finset G} (h : Rank2 ℓ D)
    (hD : ∀ t ∈ multiplierGroup D, Inv D' (t : ZMod (AddMonoid.exponent G)).val) :
    ∃ s t, Pair ℓ D' s t := by
  have := exponent_neZero (G := G)
  obtain ⟨s, hs, t, ht, h1, h2, h3, h4⟩ := h
  have cast : ∀ a : (ZMod (AddMonoid.exponent G))ˣ,
      (((a : ZMod (AddMonoid.exponent G)).val : ℕ) : ZMod (AddMonoid.exponent G)) = a := fun a =>
    ZMod.natCast_zmod_val _
  have key : ∀ a : (ZMod (AddMonoid.exponent G))ˣ, a ^ ℓ = 1 →
      ∀ x : G, (a : ZMod (AddMonoid.exponent G)).val ^ ℓ • x = x := by
    intro a ha x
    have : (((a : ZMod (AddMonoid.exponent G)).val ^ ℓ : ℕ) : ZMod (AddMonoid.exponent G)) =
        (1 : ℕ) := by
      rw [Nat.cast_pow, cast, ← Units.val_pow_eq_pow_val, ha]; simp
    simpa using smul_eq_iff.2 this x
  refine ⟨(s : ZMod (AddMonoid.exponent G)).val, (t : ZMod (AddMonoid.exponent G)).val, hD s hs,
    hD t ht, key s h1, key t h2, ?_, fun i => ?_⟩
  · by_contra hcon
    push Not at hcon
    apply h3
    have : (((s : ZMod (AddMonoid.exponent G)).val : ℕ) : ZMod (AddMonoid.exponent G)) =
        (1 : ℕ) := smul_eq_iff.1 fun x => by rw [hcon, one_smul]
    rw [cast] at this
    exact Units.ext (by simpa using this)
  · by_contra hcon
    push Not at hcon
    apply h4
    have := smul_eq_iff.1 hcon
    rw [Nat.cast_pow, cast, cast] at this
    have h5 : t = s ^ i := Units.ext (by simpa using this)
    rw [h5]
    exact Subgroup.npow_mem_zpowers s i

end AbelianPlanarDifferenceSets
