import GrekosScalarBound

/-! The one-sided natural number case of the quantitative deletion bound.
Embedding into the integers preserves the exact lengths of sums and the
entire set of exceptional deletions, including deletions that destroy the basis. -/

namespace GrekosScalar
open Pointwise
open scoped symmDiff

/-- Translating the nonnegative integers changes only a finite interval. -/
theorem nat_translate (g : ℤ) :
    ((Int.ofNatHom '' Set.univ + {g}) ∆ (Int.ofNatHom '' Set.univ)).Finite := by
  have hnat : Int.ofNatHom '' Set.univ = Set.Ici (0 : ℤ) := by
    ext z
    constructor
    · rintro ⟨n, _, rfl⟩
      exact Int.natCast_nonneg n
    · intro hz
      exact ⟨z.toNat, Set.mem_univ _, Int.toNat_of_nonneg hz⟩
  have hshift : Set.Ici (0 : ℤ) + {g} = Set.Ici g := by
    ext z
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      rw [Set.mem_singleton_iff] at hy
      rw [Set.mem_Ici] at hx ⊢
      change g ≤ x + y
      omega
    · intro hz
      rw [Set.mem_Ici] at hz
      exact ⟨z - g, sub_nonneg.mpr hz, g, rfl, sub_add_cancel _ _⟩
  rw [hnat, hshift]
  apply (Set.finite_Ico (min 0 g) (max 0 g)).subset
  intro z hz
  simp only [Set.mem_symmDiff, Set.mem_Ici, Set.mem_Ico] at hz ⊢
  omega

/-- The exceptional set at any prescribed sum length is carried exactly
to the exceptional set relative to the nonnegative integers in ℤ. -/
theorem nat_exceptions (A : Set ℕ) (k : ℕ) :
    Int.ofNatHom '' {a | a ∈ A ∧ (Set.univ \ k • (A \ {a})).Infinite} =
      {b | b ∈ Int.ofNatHom '' A ∧
        (Int.ofNatHom '' Set.univ \ k • (Int.ofNatHom '' A \ {b})).Infinite} := by
  have hi : Function.Injective Int.ofNatHom := Int.ofNat_injective
  have transfer (a : ℕ) :
      (Int.ofNatHom '' Set.univ \ k • (Int.ofNatHom '' A \ {Int.ofNatHom a})).Infinite ↔
        (Set.univ \ k • (A \ {a})).Infinite := by
    rw [← Set.infinite_image_iff (f := Int.ofNatHom) hi.injOn
      (s := Set.univ \ k • (A \ {a})), Set.image_sdiff hi, Set.image_nsmul,
      Set.image_sdiff hi, Set.image_singleton]
  ext b
  constructor
  · rintro ⟨a, ⟨ha, hbad⟩, rfl⟩
    exact ⟨Set.mem_image_of_mem _ ha, (transfer a).mpr hbad⟩
  · rintro ⟨⟨a, ha, rfl⟩, hbad⟩
    exact ⟨a, ⟨ha, (transfer a).mp hbad⟩, rfl⟩

/-- Preserve any predicate on the finite exceptional count when passing
from the embedded nonnegative integers back to the natural numbers. -/
theorem nat_transfer {h : ℕ} (P : ℕ → Prop) (A : Set ℕ) (base : (Set.univ \ h • A).Finite)
    (cert : (Int.ofNatHom '' Set.univ \ h • (Int.ofNatHom '' A)).Finite →
      let E := {a | a ∈ Int.ofNatHom '' A ∧
        (Int.ofNatHom '' Set.univ \ (2*h-1) • (Int.ofNatHom '' A \ {a})).Infinite}
      E.Finite ∧ P E.ncard) :
    let E := {a | a ∈ A ∧ (Set.univ \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ P E.ncard := by
  have hi : Function.Injective Int.ofNatHom := Int.ofNat_injective
  have hb := base.image Int.ofNatHom
  rw [Set.image_sdiff hi, Set.image_nsmul] at hb
  obtain ⟨fin, sz⟩ := cert hb
  rw [← nat_exceptions] at fin sz
  rw [Set.ncard_image_of_injective _ hi] at sz
  exact ⟨fin.of_finite_image hi.injOn, sz⟩

/-- Quantitative exceptional-deletion bound for asymptotic bases of ℕ. -/
theorem nat_pool {h : ℕ} (hh : 3 ≤ h) (A : Set ℕ) (base : (Set.univ \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (Set.univ \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ E.ncard < dim (h-1) + 1 := by
  exact nat_transfer (· < dim (h-1) + 1) A base (uniform_pool hh _ _ nat_translate)

/-- The new estimate for every order h ≥ 3. -/
theorem nat_rate {h : ℕ} (hh : 3 ≤ h) (A : Set ℕ) (base : (Set.univ \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (Set.univ \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ E.ncard < 2*(16*(h-1)^2)^(2^h) := by
  obtain ⟨fin,sz⟩ := nat_pool hh A base
  have rate := pool_size (show 2 ≤ h-1 by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ h)] at rate
  exact ⟨fin,sz.trans_le rate⟩

end GrekosScalar
