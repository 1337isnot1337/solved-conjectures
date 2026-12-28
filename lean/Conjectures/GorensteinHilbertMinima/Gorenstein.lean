import Conjectures.GorensteinHilbertMinima.Necessity
import Conjectures.GorensteinHilbertMinima.Formula
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Standard graded Artinian Gorenstein algebras

The definition uses the socle: a finite-dimensional graded algebra `A` over `k` with `A_0 = k`,
generated in degree one, is Gorenstein if the annihilator of its homogeneous elements of positive
degree has dimension one. The bounds for a pair of entries of the Hilbert function follow.
-/

namespace GorensteinHilbertMinima

open Module Submodule

universe u

variable {k : Type u} [Field k] {A : Type*} [CommRing A] [Algebra k A]

/-- The socle of a graded algebra: the elements that are killed by all homogeneous elements of
positive degree. -/
def socle (𝒜 : ℕ → Submodule k A) : Submodule k A where
  carrier := {a | ∀ l, 0 < l → ∀ x ∈ 𝒜 l, a * x = 0}
  zero_mem' := fun _ _ x _ ↦ zero_mul x
  add_mem' := fun ha hb l hl x hx ↦ by rw [add_mul, ha l hl x hx, hb l hl x hx, add_zero]
  smul_mem' := fun c a ha l hl x hx ↦ by rw [smul_mul_assoc, ha l hl x hx, smul_zero]

/-- `A` with the grading `𝒜` is a **standard graded Artinian Gorenstein algebra** over `k`
of socle degree `e`. Its Hilbert function is `fun l ↦ finrank k (𝒜 l)`. -/
structure IsStandardGorenstein (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (e : ℕ) : Prop where
  /-- The algebra is Artinian. -/
  finite : Module.Finite k A
  /-- The component of degree zero is `k`. -/
  connected : 𝒜 0 = 1
  /-- The algebra is generated in degree one. -/
  generated : Algebra.adjoin k (𝒜 1 : Set A) = ⊤
  /-- The last nonzero component has degree `e`. -/
  top_ne_bot : 𝒜 e ≠ ⊥
  /-- All later components vanish. -/
  eq_bot_of_lt : ∀ l, e < l → 𝒜 l = ⊥
  /-- The socle has dimension one. -/
  finrank_socle : finrank k (socle 𝒜) = 1

namespace IsStandardGorenstein

variable {𝒜 : ℕ → Submodule k A} [GradedAlgebra 𝒜] {e : ℕ}

lemma pow_le (l : ℕ) : 𝒜 1 ^ l ≤ 𝒜 l := by
  induction l with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    exact SetLike.GradedOne.one_mem
  | succ l ih =>
    rw [pow_succ, mul_le]
    exact fun a ha b hb ↦ SetLike.GradedMul.mul_mem (ih ha) hb

lemma iSup_pow_eq_top (h : IsStandardGorenstein 𝒜 e) : ⨆ l, 𝒜 1 ^ l = ⊤ := by
  let S : Subalgebra k A :=
    { carrier := (⨆ l, 𝒜 1 ^ l : Submodule k A)
      mul_mem' := by
        intro a b ha hb
        have h1 : (⨆ l, 𝒜 1 ^ l) * (⨆ l, 𝒜 1 ^ l) ≤ ⨆ l, 𝒜 1 ^ l := by
          rw [Submodule.iSup_mul]
          refine iSup_le fun l ↦ ?_
          rw [Submodule.mul_iSup]
          refine iSup_le fun l' ↦ ?_
          rw [← pow_add]
          exact le_iSup (fun l ↦ 𝒜 1 ^ l) (l + l')
        exact h1 (mul_mem_mul ha hb)
      add_mem' := fun ha hb ↦ add_mem ha hb
      algebraMap_mem' := fun c ↦ by
        refine mem_iSup_of_mem 0 ?_
        rw [pow_zero]
        exact Submodule.mem_one.2 ⟨c, rfl⟩ }
  have h1 : (⊤ : Subalgebra k A) ≤ S := by
    rw [← h.generated, Algebra.adjoin_le_iff]
    intro x hx
    refine mem_iSup_of_mem 1 ?_
    rwa [pow_one]
  exact eq_top_iff.2 fun x _ ↦ h1 (Algebra.mem_top (x := x))

/-- The components are the powers of the component of degree one. -/
lemma eq_pow (h : IsStandardGorenstein 𝒜 e) (l : ℕ) : 𝒜 l = 𝒜 1 ^ l := by
  refine le_antisymm (fun a ha ↦ ?_) (pow_le l)
  have h1 : ∀ x ∈ (⨆ l, 𝒜 1 ^ l), GradedAlgebra.proj 𝒜 l x ∈ 𝒜 1 ^ l := by
    intro x hx
    induction hx using Submodule.iSup_induction' with
    | mem n x hx =>
      rw [GradedAlgebra.proj_apply]
      by_cases hn : n = l
      · subst hn
        rwa [DirectSum.decompose_of_mem_same 𝒜 (pow_le n hx)]
      · rw [DirectSum.decompose_of_mem_ne 𝒜 (pow_le n hx) hn]
        exact zero_mem _
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  have h2 := h1 a (by rw [h.iSup_pow_eq_top]; exact mem_top)
  rwa [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same 𝒜 ha] at h2

lemma mul_mem_of (h : IsStandardGorenstein 𝒜 e) {l l' : ℕ} {a b : A} (ha : a ∈ 𝒜 l)
    (hb : b ∈ 𝒜 l') (hl : e < l + l') : a * b = 0 := by
  have h1 : a * b ∈ 𝒜 (l + l') := SetLike.GradedMul.mul_mem ha hb
  rwa [h.eq_bot_of_lt _ hl, mem_bot] at h1

/-- The socle is the last component. -/
lemma socle_eq (h : IsStandardGorenstein 𝒜 e) : socle 𝒜 = 𝒜 e := by
  have := h.finite
  symm
  refine eq_of_le_of_finrank_le (fun a ha l hl x hx ↦ h.mul_mem_of ha hx (by omega)) ?_
  rw [h.finrank_socle, Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
  exact h.top_ne_bot

/-- Every nonzero homogeneous element has a nonzero multiple in the last component. -/
lemma exists_mul_ne_zero (h : IsStandardGorenstein 𝒜 e) (n : ℕ) :
    ∀ l, l + n = e → ∀ a ∈ 𝒜 l, a ≠ 0 → ∃ b ∈ 𝒜 n, a * b ≠ 0 := by
  induction n using Nat.strong_induction_on with | _ n ih
  intro l hl a ha ha0
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, SetLike.GradedOne.one_mem, by rwa [mul_one]⟩
  · have h1 : a ∉ socle 𝒜 := by
      rw [h.socle_eq]
      intro h2
      have h3 := DirectSum.decompose_of_mem_same 𝒜 ha
      rw [DirectSum.decompose_of_mem_ne 𝒜 h2 (by omega)] at h3
      exact ha0 h3.symm
    obtain ⟨p, hp, x, hx, hax⟩ : ∃ p, 0 < p ∧ ∃ x ∈ 𝒜 p, a * x ≠ 0 := by
      by_contra! h2
      exact h1 h2
    have hpn : p ≤ n := by
      by_contra! h2
      exact hax (h.mul_mem_of ha hx (by omega))
    obtain ⟨b, hb, hb0⟩ := ih (n - p) (by omega) (l + p) (by omega) _
      (SetLike.GradedMul.mul_mem ha hx) hax
    refine ⟨x * b, ?_, by rwa [← mul_assoc]⟩
    have := SetLike.GradedMul.mul_mem hx hb
    rwa [show p + (n - p) = n by omega] at this

/-- Multiplication followed by a functional is a perfect pairing of complementary degrees. -/
lemma exists_nondeg (h : IsStandardGorenstein 𝒜 e) : ∃ φ : A →ₗ[k] k, Nondeg (𝒜 1) φ e := by
  have h1 : finrank k (𝒜 e) = 1 := by rw [← h.socle_eq, h.finrank_socle]
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 h.top_ne_bot
  obtain ⟨φ, hφ⟩ : ∃ φ : A →ₗ[k] k, φ y ≠ 0 := by
    by_contra! h2
    exact hy0 ((Module.forall_dual_apply_eq_zero_iff k y).1 h2)
  refine ⟨φ, fun l hl a ha h2 ↦ ?_⟩
  by_contra ha0
  rw [← h.eq_pow] at ha
  obtain ⟨b, hb, hab⟩ := h.exists_mul_ne_zero (e - l) l (by omega) a ha ha0
  have h3 : a * b ∈ 𝒜 e := by
    have := SetLike.GradedMul.mul_mem ha hb
    rwa [show l + (e - l) = e by omega] at this
  have h4 := h2 b (by rwa [← h.eq_pow])
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨y, hy⟩ : 𝒜 e)
    fun h' ↦ hy0 (congrArg Subtype.val h')).1 h1 ⟨a * b, h3⟩
  have h5 : c • y = a * b := congrArg Subtype.val hc
  rw [← h5, map_smul, smul_eq_mul, mul_eq_zero] at h4
  rcases h4 with rfl | h4
  · exact hab (by rw [← h5, zero_smul])
  · exact hφ h4

/-- The lower bound for a pair of entries. -/
theorem minEntry_le (h : IsStandardGorenstein 𝒜 e) {i j : ℕ} (hij : i < j) (hje : 2 * j ≤ e) :
    minEntry e i j (finrank k (𝒜 i)) ≤ finrank k (𝒜 j) := by
  have := h.finite
  obtain ⟨φ, hφ⟩ := h.exists_nondeg
  rcases lt_or_ge (finrank k (𝒜 j)) (finrank k (𝒜 i)) with hlt | hge
  · have hlt' := hlt
    rw [h.eq_pow i, h.eq_pow j] at hlt' ⊢
    obtain ⟨x, Δ, h1, h2, h3, h4⟩ := exists_sequence_of_drop hφ hij hje hlt'
    have := le_maxDrop hij hje h1 h2 h3 h4 hlt'
    rw [minEntry]
    omega
  · exact (Nat.sub_le _ _).trans hge

/-- **Macaulay's upper bound** for a pair of entries. -/
theorem le_growthFrom (h : IsStandardGorenstein 𝒜 e) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    finrank k (𝒜 j) ≤ growthFrom i j (finrank k (𝒜 i)) := by
  have := h.finite
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [le_growthFrom_iff hi]
  refine divs_le_of_shad (x := fun l ↦ finrank k (𝒜 l)) (fun l ↦ ?_) i n
  rw [h.eq_pow l, h.eq_pow (l + 1)]
  exact shad_finrank_pow_le (𝒜 1) l

end IsStandardGorenstein

end GorensteinHilbertMinima
