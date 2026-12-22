import Conjectures.BinarySidonSpaces
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Tactic

/-!
# Cyclic codes of binary subspaces at half dimension

Let `E` be a field with `2 ^ (2k)` elements. `Conjectures.BinarySidonSpaces` proves that for
`k ≥ 4` every `k`-dimensional `𝔽₂`-subspace `V` of `E` has a scalar `t ∉ {0, 1}` with
`dim (V ∩ tV) ≥ 2`. This module proves the consequences stated in Section 5 of
`results/binary-sidon-spaces/PROOF.md`.

* `cyclicCode_iff_spread`, `ncard_spread`, `existsUnique_cyclicCode`,
  `isGreatest_ncard_cyclicCode`: for `k ≥ 4` there is exactly one cyclic code of `k`-dimensional
  subspaces of `E` whose distinct members have distance at least `2k - 2`. Its members are the
  scalar copies of the subfield with `2 ^ k` elements, and there are `2 ^ k + 1` of them.
* `isGreatest_minDist_orbit`: for `k ≥ 4` the largest minimum distance among the orbits of
  `k`-dimensional subspaces with the full number `2 ^ (2k) - 1` of members is `2k - 4`.
* `exists_isSidonSpace_iff`, `exists_finrank_inf_le_one_iff`: `E` has a `k`-dimensional binary
  Sidon space if and only if `k ≤ 3`. The first theorem uses the definition by products, the second
  one the dimensions of `V ∩ tV`.

The last section states these results for `GaloisField 2 (2 * k)`.

The scalar copies `a • V` with `a ≠ 0` form Mathlib's orbit `MulAction.orbit Eˣ V`
(`mem_orbit_iff`). The hypothesis `Nat.card E = 2 ^ (2 * k)` makes `E` finite and forces `k ≠ 0`.
-/

namespace BinarySidonCyclicCodes

open Module Pointwise

variable {E : Type*} [Field E] [Algebra (ZMod 2) E]

/-! ## Definitions -/

/-- The subspace distance `dim (U + W) - dim (U ∩ W)`. For finite `E` the subtraction in `ℕ` does
not truncate (`subspaceDist_add`). -/
noncomputable def subspaceDist (U W : Submodule (ZMod 2) E) : ℕ :=
  finrank (ZMod 2) ↥(U ⊔ W) - finrank (ZMod 2) ↥(U ⊓ W)

/-- A binary cyclic code of `k`-dimensional subspaces of `E`: a nonempty set of such subspaces that
is closed under multiplication by the nonzero elements of `E`. -/
structure IsCyclicCode (k : ℕ) (C : Set (Submodule (ZMod 2) E)) : Prop where
  nonempty : C.Nonempty
  finrank_eq : ∀ V ∈ C, finrank (ZMod 2) V = k
  smul_mem : ∀ a : E, a ≠ 0 → ∀ V ∈ C, a • V ∈ C

/-- The minimum distance of a code, that is, the least distance between two distinct members. The
value is `0` by convention if there are no two distinct members. -/
noncomputable def minDist (C : Set (Submodule (ZMod 2) E)) : ℕ :=
  sInf {d | ∃ U ∈ C, ∃ W ∈ C, U ≠ W ∧ subspaceDist U W = d}

/-- A subfield of `E` regarded as an `𝔽₂`-subspace. -/
def subfieldSpace (K : Subfield E) : Submodule (ZMod 2) E :=
  AddSubgroup.toZModSubmodule 2 K.toAddSubgroup

/-- A binary Sidon space: a product of two nonzero elements of `V` determines the unordered pair of
its factors. -/
def IsSidonSpace (V : Submodule (ZMod 2) E) : Prop :=
  ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, ∀ d ∈ V, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
    a * b = c * d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

@[simp] lemma mem_subfieldSpace {K : Subfield E} {x : E} : x ∈ subfieldSpace K ↔ x ∈ K :=
  Iff.rfl

/-! ## Characteristic two and cardinalities -/

lemma charP_two : CharP E 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2

lemma two_eq_zero : (2 : E) = 0 := by
  have : CharP E 2 := charP_two
  exact CharTwo.two_eq_zero

lemma zmod_two_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c
  decide

lemma finite_of_card {α : Type*} {k : ℕ} (hα : Nat.card α = 2 ^ (2 * k)) : Finite α :=
  Nat.finite_of_card_ne_zero (by rw [hα]; positivity)

lemma ne_zero_of_card {α : Type*} [Nontrivial α] {k : ℕ} (hα : Nat.card α = 2 ^ (2 * k)) :
    k ≠ 0 := by
  rintro rfl
  have := finite_of_card hα
  have : 1 < Nat.card α := Finite.one_lt_card
  omega

lemma finrank_of_card {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] {n : ℕ}
    (hM : Nat.card M = 2 ^ n) : finrank (ZMod 2) M = n := by
  have : Finite M := Nat.finite_of_card_ne_zero (by rw [hM]; positivity)
  rw [← FiniteField.pow_finrank_eq_natCard 2] at hM
  exact Nat.pow_right_injective le_rfl hM

/-- If `E` is finite, a binary subspace of `E` has dimension at most one if and only if it has at
most one nonzero vector. -/
lemma finrank_le_one_iff_forall [Finite E] (W : Submodule (ZMod 2) E) :
    finrank (ZMod 2) W ≤ 1 ↔ ∀ x ∈ W, ∀ y ∈ W, x ≠ 0 → y ≠ 0 → x = y := by
  rw [finrank_le_one_iff]
  constructor
  · rintro ⟨v, hv⟩ x hx y hy hx0 hy0
    have key : ∀ z ∈ W, z ≠ 0 → z = v := by
      intro z hz hz0
      obtain ⟨c, hc⟩ := hv ⟨z, hz⟩
      have hc' : c • (v : E) = z := congrArg Subtype.val hc
      rcases zmod_two_cases c with rfl | rfl
      · exact absurd (by simpa using hc'.symm) hz0
      · simpa using hc'.symm
    rw [key x hx hx0, key y hy hy0]
  · intro h
    by_cases h0 : ∃ v ∈ W, v ≠ 0
    · obtain ⟨v, hv, hv0⟩ := h0
      refine ⟨⟨v, hv⟩, fun w => ?_⟩
      by_cases hw : (w : E) = 0
      · exact ⟨0, Subtype.ext (by simp [hw])⟩
      · exact ⟨1, Subtype.ext (by simpa using h v hv w w.2 hv0 hw)⟩
    · push Not at h0
      exact ⟨0, fun w => ⟨0, Subtype.ext (by simpa using (h0 w w.2).symm)⟩⟩

lemma two_le_finrank [Finite E] {W : Submodule (ZMod 2) E} {x y : E} (hx : x ∈ W) (hy : y ∈ W)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hxy : x ≠ y) : 2 ≤ finrank (ZMod 2) W := by
  by_contra h
  exact hxy ((finrank_le_one_iff_forall W).1 (by omega) x hx y hy hx0 hy0)

/-! ## Scalar copies and orbits -/

lemma mem_smul_iff {a : E} (ha : a ≠ 0) {V : Submodule (ZMod 2) E} {x : E} :
    x ∈ a • V ↔ a⁻¹ * x ∈ V :=
  Set.mem_smul_set_iff_inv_smul_mem₀ ha (V : Set E) x

lemma mul_mem_smul {a x : E} {V : Submodule (ZMod 2) E} (hx : x ∈ V) : a * x ∈ a • V :=
  Submodule.smul_mem_pointwise_smul x a V hx

lemma finrank_smul {a : E} (ha : a ≠ 0) (V : Submodule (ZMod 2) E) :
    finrank (ZMod 2) ↥(a • V) = finrank (ZMod 2) V :=
  (DistribMulAction.toLinearEquiv (ZMod 2) E (Units.mk0 a ha)).finrank_map_eq V

lemma smul_inf {a : E} (ha : a ≠ 0) (U W : Submodule (ZMod 2) E) :
    a • (U ⊓ W) = a • U ⊓ a • W := by
  ext x
  simp only [Submodule.mem_inf, mem_smul_iff ha]

/-- The orbit of `V` under the group `Eˣ` is the set of scalar copies `a • V` with `a ≠ 0`. -/
lemma mem_orbit_iff {V W : Submodule (ZMod 2) E} :
    W ∈ MulAction.orbit Eˣ V ↔ ∃ a : E, a ≠ 0 ∧ a • V = W := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, u.ne_zero, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨Units.mk0 a ha, rfl⟩

/-- The orbit of a `k`-dimensional subspace is a cyclic code. -/
lemma isCyclicCode_orbit {k : ℕ} {V : Submodule (ZMod 2) E} (hV : finrank (ZMod 2) V = k) :
    IsCyclicCode k (MulAction.orbit Eˣ V) where
  nonempty := ⟨V, MulAction.mem_orbit_self V⟩
  finrank_eq := by
    intro W hW
    obtain ⟨a, ha, rfl⟩ := mem_orbit_iff.1 hW
    rw [finrank_smul ha, hV]
  smul_mem := by
    intro b hb W hW
    obtain ⟨a, ha, rfl⟩ := mem_orbit_iff.1 hW
    exact mem_orbit_iff.2 ⟨b * a, mul_ne_zero hb ha, mul_smul b a V⟩

/-- Closure under multiplication by one generator `ζ` of the group `Eˣ` is enough in the definition
of a cyclic code. -/
theorem isCyclicCode_iff_generator [Finite E] {k : ℕ} {C : Set (Submodule (ZMod 2) E)} {ζ : Eˣ}
    (hζ : ∀ u : Eˣ, u ∈ Subgroup.zpowers ζ) :
    IsCyclicCode k C ↔
      C.Nonempty ∧ (∀ V ∈ C, finrank (ZMod 2) V = k) ∧ ∀ V ∈ C, (ζ : E) • V ∈ C := by
  constructor
  · intro h
    exact ⟨h.nonempty, h.finrank_eq, h.smul_mem ζ ζ.ne_zero⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun a ha V hV => ?_⟩
    obtain ⟨n, hn⟩ := mem_powers_iff_mem_zpowers.2 (hζ (Units.mk0 a ha))
    have hn' : (ζ : E) ^ n = a := by simpa using congrArg Units.val hn
    rw [← hn']
    clear hn hn' ha
    induction n with
    | zero => rwa [pow_zero, one_smul]
    | succ n ih => rw [pow_succ', mul_smul]; exact h3 _ ih

/-! ## The subspace distance -/

lemma subspaceDist_add [Finite E] (U W : Submodule (ZMod 2) E) :
    subspaceDist U W + finrank (ZMod 2) ↥(U ⊓ W) = finrank (ZMod 2) ↥(U ⊔ W) :=
  Nat.sub_add_cancel (Submodule.finrank_mono (inf_le_left.trans le_sup_left))

lemma subspaceDist_add_two_mul [Finite E] {k : ℕ} {U W : Submodule (ZMod 2) E}
    (hU : finrank (ZMod 2) U = k) (hW : finrank (ZMod 2) W = k) :
    subspaceDist U W + 2 * finrank (ZMod 2) ↥(U ⊓ W) = 2 * k := by
  have h1 := subspaceDist_add U W
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq U W
  omega

/-- If `E` is finite, two subspaces `U, W` of dimension `k` have subspace distance
`2k - 2 dim (U ∩ W)`. -/
theorem subspaceDist_eq [Finite E] {k : ℕ} {U W : Submodule (ZMod 2) E}
    (hU : finrank (ZMod 2) U = k) (hW : finrank (ZMod 2) W = k) :
    subspaceDist U W = 2 * k - 2 * finrank (ZMod 2) ↥(U ⊓ W) := by
  have := subspaceDist_add_two_mul hU hW
  omega

lemma minDist_le {C : Set (Submodule (ZMod 2) E)} {U W : Submodule (ZMod 2) E} (hU : U ∈ C)
    (hW : W ∈ C) (hUW : U ≠ W) : minDist C ≤ subspaceDist U W :=
  Nat.sInf_le ⟨U, hU, W, hW, hUW, rfl⟩

/-- For a code with at least two members, `d ≤ minDist C` says that any two distinct members have
distance at least `d`. -/
theorem le_minDist_iff {C : Set (Submodule (ZMod 2) E)} (hC : C.Nontrivial) {d : ℕ} :
    d ≤ minDist C ↔ C.Pairwise fun U W => d ≤ subspaceDist U W := by
  constructor
  · intro h U hU W hW hUW
    exact h.trans (minDist_le hU hW hUW)
  · intro h
    obtain ⟨U, hU, W, hW, hUW⟩ := hC
    refine le_csInf ⟨_, U, hU, W, hW, hUW, rfl⟩ ?_
    rintro _ ⟨U', hU', W', hW', hne, rfl⟩
    exact h hU' hW' hne

/-! ## Sidon spaces -/

/-- If `E` is finite, `V` is a Sidon space if and only if `dim (V ∩ tV) ≤ 1` for every scalar
`t ∉ {0, 1}`. -/
theorem isSidonSpace_iff [Finite E] (V : Submodule (ZMod 2) E) :
    IsSidonSpace V ↔
      ∀ t : E, t ≠ 0 → t ≠ 1 → finrank (ZMod 2) ↥(V ⊓ t • V) ≤ 1 := by
  constructor
  · intro h t ht0 ht1
    rw [finrank_le_one_iff_forall]
    rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ hx0 hy0
    obtain ⟨v, hv, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx'
    obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hy'
    simp only [smul_eq_mul] at *
    have hv0 : v ≠ 0 := right_ne_zero_of_mul hx0
    have hw0 : w ≠ 0 := right_ne_zero_of_mul hy0
    rcases h (t * v) hx w hw (t * w) hy v hv hx0 hw0 hy0 hv0 (by ring) with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h1
    · exact absurd (mul_right_cancel₀ hv0 (h1.trans (one_mul v).symm)) ht1
  · intro h a ha b hb c hc d hd ha0 hb0 hc0 hd0 habcd
    by_cases hac : a = c
    · subst hac
      exact Or.inl ⟨rfl, mul_left_cancel₀ ha0 habcd⟩
    · have ht0 : a / c ≠ 0 := div_ne_zero ha0 hc0
      have ht1 : a / c ≠ 1 := fun h1 => hac ((div_eq_one_iff_eq hc0).1 h1)
      have ha' : a ∈ (a / c) • V := by
        have := mul_mem_smul (a := a / c) hc
        rwa [div_mul_cancel₀ a hc0] at this
      have hd' : d ∈ (a / c) • V := by
        have := mul_mem_smul (a := a / c) hb
        rwa [show a / c * b = d by field_simp; linear_combination habcd] at this
      have had : a = d :=
        (finrank_le_one_iff_forall _).1 (h _ ht0 ht1) a ⟨ha, ha'⟩ d ⟨hd, hd'⟩ ha0 hd0
      subst had
      exact Or.inr ⟨rfl, mul_left_cancel₀ ha0 (by rw [habcd, mul_comm])⟩

/-- The theorem `BinarySidonSpaces.exists_large_intersection`, with the size of `E` given by
`Nat.card`. -/
theorem exists_two_le_finrank_inf {k : ℕ} (hk : 4 ≤ k) (hE : Nat.card E = 2 ^ (2 * k))
    (V : Submodule (ZMod 2) E) (hV : finrank (ZMod 2) V = k) :
    ∃ t : E, t ≠ 0 ∧ t ≠ 1 ∧ 2 ≤ finrank (ZMod 2) ↥(V ⊓ t • V) := by
  have := finite_of_card hE
  have : CharP E 2 := charP_two
  let _ : Fintype E := Fintype.ofFinite E
  exact BinarySidonSpaces.exists_large_intersection k hk
    (by rw [Fintype.card_eq_nat_card, hE]) V hV

/-- If `E` has `2 ^ (2k)` elements and `k ≥ 4`, then no `k`-dimensional binary subspace of `E` is a
Sidon space. -/
theorem not_isSidonSpace {k : ℕ} (hk : 4 ≤ k) (hE : Nat.card E = 2 ^ (2 * k))
    (V : Submodule (ZMod 2) E) (hV : finrank (ZMod 2) V = k) : ¬ IsSidonSpace V := by
  have := finite_of_card hE
  intro h
  obtain ⟨t, ht0, ht1, ht⟩ := exists_two_le_finrank_inf hk hE V hV
  have := (isSidonSpace_iff V).1 h t ht0 ht1
  omega

/-! ## The subfield with `2 ^ k` elements -/

/-- Two finite subfields of a field with the same number of elements are equal. -/
theorem subfield_eq_of_card {F : Type*} [Field F] {q : ℕ} (hq : q ≠ 0) {K L : Subfield F}
    (hK : Nat.card K = q) (hL : Nat.card L = q) : K = L := by
  classical
  have hq1 : 1 < q := by
    have : Finite K := Nat.finite_of_card_ne_zero (by rwa [hK])
    rw [← hK]
    exact Finite.one_lt_card
  set P : Polynomial F := Polynomial.X ^ q - Polynomial.X with hP
  have hP0 : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F hq1
  have hdeg : P.natDegree = q := FiniteField.X_pow_card_sub_X_natDegree_eq F hq1
  -- Both subfields are the set of roots of `X ^ q - X`.
  have key : ∀ M : Subfield F, Nat.card M = q → (M : Set F) = (P.roots.toFinset : Set F) := by
    intro M hM
    have : Finite M := Nat.finite_of_card_ne_zero (by rwa [hM])
    let _ : Fintype M := Fintype.ofFinite M
    have hsub : (M : Set F) ⊆ (P.roots.toFinset : Set F) := by
      intro x hx
      have h1 : (⟨x, hx⟩ : M) ^ q = ⟨x, hx⟩ := by
        have := FiniteField.pow_card (⟨x, hx⟩ : M)
        rwa [Fintype.card_eq_nat_card, hM] at this
      have h2 : x ^ q = x := congrArg Subtype.val h1
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP0]
      simp [hP, h2]
    refine Set.eq_of_subset_of_ncard_le hsub ?_ (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset]
    calc P.roots.toFinset.card ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := P.card_roots'
      _ = (M : Set F).ncard := by rw [hdeg, ← hM]; rfl
  exact SetLike.coe_injective ((key K hK).trans (key L hL).symm)

lemma exists_subfield {k : ℕ} (hE : Nat.card E = 2 ^ (2 * k)) :
    ∃ K : Subfield E, Nat.card K = 2 ^ k := by
  have := finite_of_card hE
  have hk := ne_zero_of_card hE
  obtain ⟨f⟩ : Nonempty (GaloisField 2 k →ₐ[ZMod 2] E) :=
    FiniteField.nonempty_algHom_of_finrank_dvd (by
      rw [GaloisField.finrank 2 hk, finrank_of_card hE]
      exact dvd_mul_left k 2)
  refine ⟨f.toRingHom.fieldRange, ?_⟩
  rw [← GaloisField.card 2 k hk]
  exact Nat.card_congr (Equiv.ofInjective f f.injective).symm

/-- A field with `2 ^ (2k)` elements has exactly one subfield with `2 ^ k` elements. -/
theorem existsUnique_subfield {k : ℕ} (hE : Nat.card E = 2 ^ (2 * k)) :
    ∃! K : Subfield E, Nat.card K = 2 ^ k := by
  obtain ⟨K, hK⟩ := exists_subfield hE
  exact ⟨K, hK, fun L hL => subfield_eq_of_card (by positivity) hL hK⟩

lemma finrank_subfieldSpace {k : ℕ} {K : Subfield E} (hK : Nat.card K = 2 ^ k) :
    finrank (ZMod 2) (subfieldSpace K) = k :=
  finrank_of_card hK

/-- A subspace of a finite field that contains one and is closed under multiplication is a
subfield. -/
def subfieldOfMulMem [Finite E] (W : Submodule (ZMod 2) E) (h1 : (1 : E) ∈ W)
    (hmul : ∀ x ∈ W, ∀ y ∈ W, x * y ∈ W) : Subfield E where
  carrier := W
  mul_mem' := fun {x y} hx hy => hmul x hx y hy
  one_mem' := h1
  add_mem' := W.add_mem
  zero_mem' := W.zero_mem
  neg_mem' := W.neg_mem
  inv_mem' := fun x hx =>
    (W.toSubalgebra h1 fun y z hy hz => hmul y hy z hz).inv_mem_of_algebraic (x := ⟨x, hx⟩)
      (Algebra.IsAlgebraic.isAlgebraic x)

/-- The only `k`-dimensional subspace that contains one and is closed under multiplication is the
subfield with `2 ^ k` elements. -/
lemma eq_subfieldSpace [Finite E] {k : ℕ} {K : Subfield E} (hK : Nat.card K = 2 ^ k)
    {W : Submodule (ZMod 2) E} (hW : finrank (ZMod 2) W = k) (h1 : (1 : E) ∈ W)
    (hmul : ∀ x ∈ W, ∀ y ∈ W, x * y ∈ W) : W = subfieldSpace K := by
  have hL : Nat.card (subfieldOfMulMem W h1 hmul) = 2 ^ k := by
    rw [← hW]
    exact (FiniteField.pow_finrank_eq_natCard 2 W).symm
  have h := subfield_eq_of_card (by positivity) hL hK
  ext x
  rw [mem_subfieldSpace, ← h]
  rfl

/-! ## The spread of scalar copies of a subfield -/

/-- A scalar copy of `K` that contains `x ≠ 0` is equal to `x • K`. -/
lemma smul_subfieldSpace_eq {K : Subfield E} {a x : E} (ha : a ≠ 0) (hx : x ≠ 0)
    (hxa : x ∈ a • subfieldSpace K) : a • subfieldSpace K = x • subfieldSpace K := by
  rw [mem_smul_iff ha, mem_subfieldSpace] at hxa
  ext y
  rw [mem_smul_iff ha, mem_smul_iff hx, mem_subfieldSpace, mem_subfieldSpace]
  constructor
  · intro hy
    have := K.mul_mem (K.inv_mem hxa) hy
    rwa [show (a⁻¹ * x)⁻¹ * (a⁻¹ * y) = x⁻¹ * y by field_simp] at this
  · intro hy
    have := K.mul_mem hxa hy
    rwa [show a⁻¹ * x * (x⁻¹ * y) = a⁻¹ * y by field_simp] at this

/-- The nonzero elements of the scalar copies of a subfield partition the nonzero elements
of `E`. -/
theorem existsUnique_mem_spread {K : Subfield E} {x : E} (hx : x ≠ 0) :
    ∃! V, V ∈ MulAction.orbit Eˣ (subfieldSpace K) ∧ x ∈ V := by
  refine ⟨x • subfieldSpace K, ⟨mem_orbit_iff.2 ⟨x, hx, rfl⟩, ?_⟩, ?_⟩
  · simpa using mul_mem_smul (a := x) (V := subfieldSpace K) K.one_mem
  · rintro _ ⟨hV, hxV⟩
    obtain ⟨a, ha, rfl⟩ := mem_orbit_iff.1 hV
    exact smul_subfieldSpace_eq ha hx hxV

/-- Two distinct scalar copies of a subfield with `2 ^ k` elements have distance `2k`. -/
theorem subspaceDist_spread [Finite E] {k : ℕ} {K : Subfield E} (hK : Nat.card K = 2 ^ k)
    {U W : Submodule (ZMod 2) E} (hU : U ∈ MulAction.orbit Eˣ (subfieldSpace K))
    (hW : W ∈ MulAction.orbit Eˣ (subfieldSpace K)) (hUW : U ≠ W) : subspaceDist U W = 2 * k := by
  have hbot : U ⊓ W = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxU, hxW⟩
    by_contra hx0
    exact hUW ((existsUnique_mem_spread (K := K) hx0).unique ⟨hU, hxU⟩ ⟨hW, hxW⟩)
  have hC := isCyclicCode_orbit (finrank_subfieldSpace hK)
  rw [subspaceDist_eq (hC.finrank_eq U hU) (hC.finrank_eq W hW), hbot, finrank_bot, mul_zero,
    Nat.sub_zero]

/-- The scalars that preserve the subfield `K` are its nonzero elements, so there are `|K| - 1` of
them. -/
lemma natCard_stabilizer (K : Subfield E) :
    Nat.card (MulAction.stabilizer Eˣ (subfieldSpace K)) = Nat.card K - 1 := by
  have hrange : ((MulAction.stabilizer Eˣ (subfieldSpace K) : Subgroup Eˣ) : Set Eˣ) =
      Set.range (Units.map (K.subtype : K →* E)) := by
    ext u
    rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff]
    constructor
    · intro hu
      have hmem : (u : E) ∈ (u : E) • subfieldSpace K := by
        simpa using mul_mem_smul (a := (u : E)) (V := subfieldSpace K) K.one_mem
      rw [show (u : E) • subfieldSpace K = subfieldSpace K from hu] at hmem
      exact ⟨Units.mk0 ⟨u, hmem⟩ fun h => u.ne_zero (congrArg Subtype.val h), Units.ext rfl⟩
    · rintro ⟨v, rfl⟩
      have hv0 : ((v : K) : E) ≠ 0 := fun h => v.ne_zero (Subtype.ext h)
      have := smul_subfieldSpace_eq (K := K) one_ne_zero hv0
        (by rw [one_smul]; exact (v : K).2)
      rw [one_smul] at this
      exact this.symm
  calc Nat.card (MulAction.stabilizer Eˣ (subfieldSpace K))
      = Nat.card (Set.range (Units.map (K.subtype : K →* E))) := by rw [← hrange]; rfl
    _ = Nat.card Kˣ :=
        Nat.card_congr (Equiv.ofInjective _ (Units.map_injective K.subtype_injective)).symm
    _ = Nat.card K - 1 := Nat.card_units K

/-- There are `2 ^ k + 1` scalar copies of the subfield with `2 ^ k` elements. -/
theorem ncard_spread {k : ℕ} (hE : Nat.card E = 2 ^ (2 * k)) {K : Subfield E}
    (hK : Nat.card K = 2 ^ k) :
    (MulAction.orbit Eˣ (subfieldSpace K)).ncard = 2 ^ k + 1 := by
  have h := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup Eˣ (subfieldSpace K))
  rw [Nat.card_prod, natCard_stabilizer, hK, Nat.card_units, hE, Nat.card_coe_set_eq] at h
  have hq : 1 < 2 ^ k := Nat.one_lt_two_pow (ne_zero_of_card hE)
  have h2 : 2 ^ (2 * k) - 1 = (2 ^ k + 1) * (2 ^ k - 1) := by
    rw [mul_comm 2 k, pow_mul]
    exact Nat.sq_sub_sq (2 ^ k) 1
  rw [h2] at h
  exact Nat.eq_of_mul_eq_mul_right (by omega) h

/-! ## Cyclic codes with distance at least `2k - 2` -/

/-- Let `C` be a cyclic code whose distinct members have distance at least `2k - 2`, with `k ≥ 4`.
A member of `C` that contains one is closed under multiplication. -/
lemma mul_mem_of_mem_code {k : ℕ} (hk : 4 ≤ k) (hE : Nat.card E = 2 ^ (2 * k))
    {C : Set (Submodule (ZMod 2) E)} (hC : IsCyclicCode k C)
    (hd : C.Pairwise fun U W => 2 * k - 2 ≤ subspaceDist U W)
    {W : Submodule (ZMod 2) E} (hW : W ∈ C) (h1 : (1 : E) ∈ W) :
    ∀ x ∈ W, ∀ y ∈ W, x * y ∈ W := by
  have := finite_of_card hE
  -- By the distance condition a copy that meets `W` in dimension at least two is `W` itself.
  have key : ∀ a : E, a ≠ 0 → 2 ≤ finrank (ZMod 2) ↥(W ⊓ a • W) → a • W = W := by
    intro a ha h2
    by_contra hne
    have haW := hC.smul_mem a ha W hW
    have h3 : 2 * k - 2 ≤ subspaceDist W (a • W) := hd hW haW (Ne.symm hne)
    have h4 := subspaceDist_add_two_mul (hC.finrank_eq W hW) (hC.finrank_eq _ haW)
    omega
  obtain ⟨t, ht0, ht1, ht⟩ := exists_two_le_finrank_inf hk hE W (hC.finrank_eq W hW)
  have htW : ∀ x ∈ W, t * x ∈ W := fun x hx => by
    have := mul_mem_smul (a := t) hx
    rwa [key t ht0 ht] at this
  have htmem : t ∈ W := by simpa using htW 1 h1
  intro x hx y hy
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  -- For `x ≠ 0` in `W` the elements `x` and `t * x` lie in both `W` and `x • W`.
  have hxW : x • W = W := by
    have hxx : x ∈ x • W := by simpa using mul_mem_smul (a := x) h1
    have htx : t * x ∈ x • W := by simpa [mul_comm] using mul_mem_smul (a := x) htmem
    refine key x hx0 (two_le_finrank ⟨hx, hxx⟩ ⟨htW x hx, htx⟩ hx0 (mul_ne_zero ht0 hx0) ?_)
    intro h
    exact ht1 (mul_right_cancel₀ hx0 (by rw [one_mul]; exact h.symm))
  have := mul_mem_smul (a := x) hy
  rwa [hxW] at this

/-- **Codes with distance at least `2k - 2`.** Let `k ≥ 4` and let `K` be the subfield of `E` with
`2 ^ k` elements. A set `C` of subspaces is a cyclic code of `k`-dimensional subspaces whose
distinct members have distance at least `2k - 2` if and only if it is the set of all scalar copies
`a • K`, `a ≠ 0`. -/
theorem cyclicCode_iff_spread {k : ℕ} (hk : 4 ≤ k) (hE : Nat.card E = 2 ^ (2 * k))
    {K : Subfield E} (hK : Nat.card K = 2 ^ k) (C : Set (Submodule (ZMod 2) E)) :
    (IsCyclicCode k C ∧ C.Pairwise fun U W => 2 * k - 2 ≤ subspaceDist U W) ↔
      C = MulAction.orbit Eˣ (subfieldSpace K) := by
  have := finite_of_card hE
  constructor
  · rintro ⟨hC, hd⟩
    have hmem : ∀ V ∈ C, ∃ v : E, v ≠ 0 ∧ v • subfieldSpace K = V := by
      intro V hV
      have hpos : 0 < finrank (ZMod 2) V := by rw [hC.finrank_eq V hV]; omega
      have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ZMod 2) hpos
      obtain ⟨⟨v, hv⟩, hne⟩ := exists_ne (0 : V)
      have hv0 : v ≠ 0 := fun h => hne (Subtype.ext h)
      have hW := hC.smul_mem v⁻¹ (inv_ne_zero hv0) V hV
      have h1 : (1 : E) ∈ v⁻¹ • V := by
        simpa [inv_mul_cancel₀ hv0] using mul_mem_smul (a := v⁻¹) hv
      refine ⟨v, hv0, ?_⟩
      rw [← eq_subfieldSpace hK (hC.finrank_eq _ hW) h1 (mul_mem_of_mem_code hk hE hC hd hW h1),
        smul_smul, mul_inv_cancel₀ hv0, one_smul]
    ext V
    constructor
    · intro hV
      exact mem_orbit_iff.2 (hmem V hV)
    · intro hV
      obtain ⟨a, ha, rfl⟩ := mem_orbit_iff.1 hV
      obtain ⟨V₀, hV₀⟩ := hC.nonempty
      obtain ⟨v, hv0, hv⟩ := hmem V₀ hV₀
      have := hC.smul_mem (a * v⁻¹) (mul_ne_zero ha (inv_ne_zero hv0)) V₀ hV₀
      rwa [← hv, smul_smul, inv_mul_cancel_right₀ hv0] at this
  · rintro rfl
    refine ⟨isCyclicCode_orbit (finrank_subfieldSpace hK), fun U hU W hW hUW => ?_⟩
    show 2 * k - 2 ≤ subspaceDist U W
    rw [subspaceDist_spread hK hU hW hUW]
    exact Nat.sub_le _ _

/-- For `k ≥ 4` there is exactly one cyclic code of `k`-dimensional subspaces of `E` whose distinct
members have distance at least `2k - 2`. -/
theorem existsUnique_cyclicCode {k : ℕ} (hk : 4 ≤ k) (hE : Nat.card E = 2 ^ (2 * k)) :
    ∃! C : Set (Submodule (ZMod 2) E),
      IsCyclicCode k C ∧ C.Pairwise fun U W => 2 * k - 2 ≤ subspaceDist U W := by
  obtain ⟨K, hK⟩ := exists_subfield hE
  exact ⟨_, (cyclicCode_iff_spread hk hE hK _).2 rfl,
    fun C hC => (cyclicCode_iff_spread hk hE hK C).1 hC⟩

/-- For `k ≥ 4` the largest number of members of a cyclic code of `k`-dimensional subspaces of `E`
whose distinct members have distance at least `2k - 2` is `2 ^ k + 1`. -/
theorem isGreatest_ncard_cyclicCode {k : ℕ} (hk : 4 ≤ k) (hE : Nat.card E = 2 ^ (2 * k)) :
    IsGreatest {n | ∃ C : Set (Submodule (ZMod 2) E), IsCyclicCode k C ∧
      (C.Pairwise fun U W => 2 * k - 2 ≤ subspaceDist U W) ∧ C.ncard = n} (2 ^ k + 1) := by
  obtain ⟨K, hK⟩ := exists_subfield hE
  constructor
  · obtain ⟨h1, h2⟩ := (cyclicCode_iff_spread hk hE hK _).2 rfl
    exact ⟨_, h1, h2, ncard_spread hE hK⟩
  · rintro n ⟨C, h1, h2, rfl⟩
    rw [(cyclicCode_iff_spread hk hE hK C).1 ⟨h1, h2⟩, ncard_spread hE hK]

/-! ## Orbits of full length -/

/-- If `E` is finite, the orbit of `V` has the full number `|E| - 1` of members if and only if no
nonzero scalar other than one preserves `V`. -/
theorem ncard_orbit_eq_iff [Finite E] (V : Submodule (ZMod 2) E) :
    (MulAction.orbit Eˣ V).ncard = Nat.card E - 1 ↔ ∀ t : E, t ≠ 0 → t • V = V → t = 1 := by
  have h1 : MulAction.orbit Eˣ V = (fun u : Eˣ => u • V) '' Set.univ := Set.image_univ.symm
  rw [h1, ← Nat.card_units, ← Set.ncard_univ, Set.ncard_image_iff]
  constructor
  · intro h t ht0 ht
    have := h (Set.mem_univ (Units.mk0 t ht0)) (Set.mem_univ 1) (by
      show t • V = (1 : Eˣ) • V
      rw [ht, one_smul])
    simpa using congrArg Units.val this
  · intro h u _ v _ huv
    have huv' : (u : E) • V = (v : E) • V := huv
    have := h ((v : E)⁻¹ * u) (mul_ne_zero (inv_ne_zero v.ne_zero) u.ne_zero) (by
      rw [mul_smul, huv', smul_smul, inv_mul_cancel₀ v.ne_zero, one_smul])
    ext
    rwa [inv_mul_eq_one₀ v.ne_zero, eq_comm] at this

/-- Let `E` be finite, let `V` have dimension `k`, and let `dim (V ∩ tV) ≤ m < k` for every
`t ∉ {0, 1}`. Then the orbit of `V` has the full number `|E| - 1` of members, and distinct members
have distance at least `2k - 2m`. -/
lemma orbit_of_finrank_inf_le [Finite E] {k m : ℕ} (hm : m < k) {V : Submodule (ZMod 2) E}
    (hV : finrank (ZMod 2) V = k)
    (h : ∀ t : E, t ≠ 0 → t ≠ 1 → finrank (ZMod 2) ↥(V ⊓ t • V) ≤ m) :
    (MulAction.orbit Eˣ V).ncard = Nat.card E - 1 ∧
      (MulAction.orbit Eˣ V).Pairwise fun U W => 2 * k - 2 * m ≤ subspaceDist U W := by
  constructor
  · rw [ncard_orbit_eq_iff]
    intro t ht0 ht
    by_contra ht1
    have := h t ht0 ht1
    rw [ht, inf_idem, hV] at this
    omega
  · intro U hU W hW hUW
    obtain ⟨a, ha, rfl⟩ := mem_orbit_iff.1 hU
    obtain ⟨b, hb, rfl⟩ := mem_orbit_iff.1 hW
    have hab : a • (a⁻¹ * b) • V = b • V := by rw [smul_smul, mul_inv_cancel_left₀ ha]
    have h1 : a⁻¹ * b ≠ 1 := fun h => hUW (by rw [← hab, h, one_smul])
    have h2 := h _ (mul_ne_zero (inv_ne_zero ha) hb) h1
    rw [← finrank_smul ha, smul_inf ha, hab] at h2
    have h3 := subspaceDist_add_two_mul (k := k) (U := a • V) (W := b • V)
      (by rw [finrank_smul ha, hV]) (by rw [finrank_smul hb, hV])
    show 2 * k - 2 * m ≤ subspaceDist (a • V) (b • V)
    omega

/-- Let `E` be finite and `k ≥ 2`. A `k`-dimensional subspace is a Sidon space if and only if its
orbit has the full number `|E| - 1` of members and distinct members have distance at least
`2k - 2`. -/
theorem isSidonSpace_iff_orbit [Finite E] {k : ℕ} (hk : 2 ≤ k) {V : Submodule (ZMod 2) E}
    (hV : finrank (ZMod 2) V = k) :
    IsSidonSpace V ↔ (MulAction.orbit Eˣ V).ncard = Nat.card E - 1 ∧
      (MulAction.orbit Eˣ V).Pairwise fun U W => 2 * k - 2 ≤ subspaceDist U W := by
  rw [isSidonSpace_iff]
  constructor
  · exact orbit_of_finrank_inf_le (m := 1) hk hV
  · rintro ⟨h1, h2⟩ t ht0 ht1
    have hne : V ≠ t • V := fun h => ht1 ((ncard_orbit_eq_iff V).1 h1 t ht0 h.symm)
    have h3 : 2 * k - 2 ≤ subspaceDist V (t • V) :=
      h2 (MulAction.mem_orbit_self V) (mem_orbit_iff.2 ⟨t, ht0, rfl⟩) hne
    have h4 := subspaceDist_add_two_mul hV (by rw [finrank_smul ht0, hV] : finrank _ ↥(t • V) = k)
    omega

/-- Let `k ≥ 4`. If the orbit of a `k`-dimensional subspace has `2 ^ (2k) - 1` members, then its
minimum distance is at most `2k - 4`. -/
theorem minDist_orbit_le {k : ℕ} (hk : 4 ≤ k) (hE : Nat.card E = 2 ^ (2 * k))
    {V : Submodule (ZMod 2) E} (hV : finrank (ZMod 2) V = k)
    (horb : (MulAction.orbit Eˣ V).ncard = 2 ^ (2 * k) - 1) :
    minDist (MulAction.orbit Eˣ V) ≤ 2 * k - 4 := by
  have := finite_of_card hE
  obtain ⟨t, ht0, ht1, ht⟩ := exists_two_le_finrank_inf hk hE V hV
  have hne : V ≠ t • V := fun h =>
    ht1 ((ncard_orbit_eq_iff V).1 (by rw [horb, hE]) t ht0 h.symm)
  refine (minDist_le (MulAction.mem_orbit_self V) (mem_orbit_iff.2 ⟨t, ht0, rfl⟩) hne).trans ?_
  rw [subspaceDist_eq hV (by rw [finrank_smul ht0, hV])]
  omega

/-! ## The matching family -/

/-- The subspace `{u + g u² : u ∈ K}` for a subfield `K` and an element `g` of `E`. -/
def quadSpace (K : Subfield E) (g : E) : Submodule (ZMod 2) E where
  carrier := {x | ∃ u ∈ K, u + g * u ^ 2 = x}
  zero_mem' := ⟨0, K.zero_mem, by simp⟩
  add_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    refine ⟨u + v, K.add_mem hu hv, ?_⟩
    linear_combination g * u * v * two_eq_zero (E := E)
  smul_mem' := by
    rintro c _ ⟨u, hu, rfl⟩
    rcases zmod_two_cases c with rfl | rfl
    · exact ⟨0, K.zero_mem, by simp⟩
    · exact ⟨u, hu, by simp⟩

/-- If `g ∉ K` then `1, g` are linearly independent over `K`. -/
lemma coeff_unique {F : Type*} [Field F] {K : Subfield F} {g : F} (hg : g ∉ K) {r s r' s' : F}
    (hr : r ∈ K) (hs : s ∈ K) (hr' : r' ∈ K) (hs' : s' ∈ K) (h : r + s * g = r' + s' * g) :
    r = r' ∧ s = s' := by
  have hss : s = s' := by
    by_contra hne
    have hne' : s - s' ≠ 0 := sub_ne_zero.2 hne
    have hg' : g = (r' - r) * (s - s')⁻¹ := by
      field_simp
      linear_combination h
    exact hg (hg' ▸ K.mul_mem (K.sub_mem hr' hr) (K.inv_mem (K.sub_mem hs hs')))
  subst hss
  exact ⟨add_right_cancel h, rfl⟩

/-- If `|F| = 2 ^ (2k)`, `|K| = 2 ^ k` and `g ∉ K` then `1, g` span `F` over `K`. -/
lemma exists_coeff {F : Type*} [Field F] {k : ℕ} (hF : Nat.card F = 2 ^ (2 * k)) {K : Subfield F}
    (hK : Nat.card K = 2 ^ k) {g : F} (hg : g ∉ K) (x : F) :
    ∃ r ∈ K, ∃ s ∈ K, x = r + s * g := by
  have := finite_of_card hF
  let f : K × K → F := fun p => p.1 + p.2 * g
  have hf : Function.Injective f := by
    rintro ⟨r, s⟩ ⟨r', s'⟩ h
    obtain ⟨h1, h2⟩ := coeff_unique hg r.2 s.2 r'.2 s'.2 h
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  obtain ⟨⟨r, s⟩, h⟩ :=
    (hf.bijective_of_nat_card_le (by rw [Nat.card_prod, hK, hF, two_mul, pow_add])).2 x
  exact ⟨r, r.2, s, s.2, h.symm⟩

lemma finrank_quadSpace {k : ℕ} {K : Subfield E} (hK : Nat.card K = 2 ^ k) {g : E} (hg : g ∉ K) :
    finrank (ZMod 2) (quadSpace K g) = k := by
  have hinj : Set.InjOn (fun u : E => u + g * u ^ 2) (K : Set E) := by
    intro u hu v hv h
    have h' : u + u ^ 2 * g = v + v ^ 2 * g := by simpa [mul_comm] using h
    exact (coeff_unique hg hu (K.pow_mem hu 2) hv (K.pow_mem hv 2) h').1
  refine finrank_of_card ?_
  rw [← hK]
  exact hinj.ncard_image

/-- Let `K` be the subfield with `2 ^ k` elements, `g ∉ K` and `V = {u + g u² : u ∈ K}`. For
`t ∉ {0, 1}` the space `V ∩ tV` has dimension at most two. Its elements are of the form
`t (u + g u²)` with `u` a root of one nonzero polynomial of degree at most four. -/
lemma finrank_quadSpace_inf_le {k : ℕ} (hE : Nat.card E = 2 ^ (2 * k)) {K : Subfield E}
    (hK : Nat.card K = 2 ^ k) {g : E} (hg : g ∉ K) {t : E} (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    finrank (ZMod 2) ↥(quadSpace K g ⊓ t • quadSpace K g) ≤ 2 := by
  classical
  have := finite_of_card hE
  obtain ⟨r, hr, s, hs, rfl⟩ := exists_coeff hE hK hg t
  obtain ⟨A, hA, B, hB, hAB⟩ := exists_coeff hE hK hg (g ^ 2)
  let P : Polynomial E := Polynomial.C (s ^ 2 * A ^ 2) * Polynomial.X ^ 4 +
    Polynomial.C (2 * r * s * A) * Polynomial.X ^ 3 +
    Polynomial.C (r ^ 2 - r - s * B) * Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X
  have hdeg : P.natDegree ≤ 4 := by unfold P; compute_degree
  have hP0 : P ≠ 0 := by
    intro h
    have h1 : P.coeff 1 = 0 := by rw [h, Polynomial.coeff_zero]
    have h2 : P.coeff 2 = 0 := by rw [h, Polynomial.coeff_zero]
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X] at h1 h2
    norm_num at h1 h2
    subst h1
    have h3 : r * (r - 1) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact ht0 (by rw [h4]; ring)
    · exact ht1 (by rw [sub_eq_zero.1 h4]; ring)
  have hsub : ((quadSpace K g ⊓ (r + s * g) • quadSpace K g : Submodule (ZMod 2) E) : Set E) ⊆
      ((P.roots.toFinset.image fun u => (r + s * g) * (u + g * u ^ 2) : Finset E) : Set E) := by
    rintro x ⟨⟨w, hw, hwx⟩, hx⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, hux⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
    rw [Finset.coe_image]
    refine ⟨u, ?_, hux⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
    -- Compare the coefficients of `1` and `g` in `(r + s g) (u + g u²) = w + g w²`.
    have hu2 := K.pow_mem hu 2
    have hsA := K.mul_mem hs hA
    have hsB := K.mul_mem hs hB
    obtain ⟨h1, h2⟩ := coeff_unique hg (r := r * u + s * A * u ^ 2)
      (s := r * u ^ 2 + s * u + s * B * u ^ 2) (r' := w) (s' := w ^ 2)
      (K.add_mem (K.mul_mem hr hu) (K.mul_mem hsA hu2))
      (K.add_mem (K.add_mem (K.mul_mem hr hu2) (K.mul_mem hs hu)) (K.mul_mem hsB hu2))
      hw (K.pow_mem hw 2) (by
        rw [smul_eq_mul] at hux
        linear_combination hux - hwx - s * u ^ 2 * hAB)
    simp only [P, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← h1] at h2
    linear_combination -h2
  have hcard : Nat.card ↥(quadSpace K g ⊓ (r + s * g) • quadSpace K g) ≤ 2 ^ 2 := by
    refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    exact Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans
      (P.card_roots'.trans hdeg))
  rw [← FiniteField.pow_finrank_eq_natCard 2] at hcard
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 hcard

/-- Let `K` be the subfield with `2 ^ k` elements and `g ∉ K`. For `k ≥ 3` the orbit of
`{u + g u² : u ∈ K}` has `2 ^ (2k) - 1` members, and distinct members have distance at
least `2k - 4`. -/
theorem orbit_quadSpace {k : ℕ} (hk : 3 ≤ k) (hE : Nat.card E = 2 ^ (2 * k)) {K : Subfield E}
    (hK : Nat.card K = 2 ^ k) {g : E} (hg : g ∉ K) :
    (MulAction.orbit Eˣ (quadSpace K g)).ncard = 2 ^ (2 * k) - 1 ∧
      (MulAction.orbit Eˣ (quadSpace K g)).Pairwise fun U W => 2 * k - 4 ≤ subspaceDist U W := by
  have := finite_of_card hE
  rw [← hE]
  exact orbit_of_finrank_inf_le (m := 2) hk (finrank_quadSpace hK hg)
    fun t ht0 ht1 => finrank_quadSpace_inf_le hE hK hg ht0 ht1

/-- Let `K` be the subfield with `2 ^ k` elements and `g ∉ K`. For `k ≥ 4` the orbit of
`{u + g u² : u ∈ K}` has minimum distance `2k - 4`. -/
theorem minDist_orbit_quadSpace {k : ℕ} (hk : 4 ≤ k) (hE : Nat.card E = 2 ^ (2 * k))
    {K : Subfield E} (hK : Nat.card K = 2 ^ k) {g : E} (hg : g ∉ K) :
    minDist (MulAction.orbit Eˣ (quadSpace K g)) = 2 * k - 4 := by
  obtain ⟨h1, h2⟩ := orbit_quadSpace (by omega) hE hK hg
  refine le_antisymm (minDist_orbit_le hk hE (finrank_quadSpace hK hg) h1)
    ((le_minDist_iff ?_).2 h2)
  have := finite_of_card hE
  have h3 : 2 ^ 2 ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact Set.one_lt_ncard_iff_nontrivial.1 (by omega)

/-- **Orbits of full length.** For `k ≥ 4` the largest minimum distance among the orbits of
`k`-dimensional subspaces of `E` with `2 ^ (2k) - 1` members is `2k - 4`. -/
theorem isGreatest_minDist_orbit {k : ℕ} (hk : 4 ≤ k) (hE : Nat.card E = 2 ^ (2 * k)) :
    IsGreatest {d | ∃ V : Submodule (ZMod 2) E, finrank (ZMod 2) V = k ∧
      (MulAction.orbit Eˣ V).ncard = 2 ^ (2 * k) - 1 ∧ minDist (MulAction.orbit Eˣ V) = d}
      (2 * k - 4) := by
  constructor
  · obtain ⟨K, hK⟩ := exists_subfield hE
    obtain ⟨g, hg⟩ : ∃ g : E, g ∉ K := by
      by_contra! hall
      have h := Nat.card_congr (Equiv.subtypeUnivEquiv hall)
      rw [show Nat.card {x // x ∈ K} = 2 ^ k from hK, hE] at h
      have := Nat.pow_right_injective le_rfl h
      omega
    exact ⟨quadSpace K g, finrank_quadSpace hK hg, (orbit_quadSpace (by omega) hE hK hg).1,
      minDist_orbit_quadSpace hk hE hK hg⟩
  · rintro d ⟨V, hV, horb, rfl⟩
    exact minDist_orbit_le hk hE hV horb

/-! ## Sidon spaces of dimension two and three -/

/-- Suppose that every nonzero element of `V` is a power of `α` with exponent in `S`, and that the
sum of two elements of `S` modulo the order of `α` determines the unordered pair of summands. Then
`V` is a Sidon space. -/
lemma isSidonSpace_of_exponents {V : Submodule (ZMod 2) E} {α : E} (hα0 : α ≠ 0) {n : ℕ}
    (hα : orderOf α = n) (S : Finset ℕ) (hV : ∀ v ∈ V, v ≠ 0 → ∃ i ∈ S, v = α ^ i)
    (hS : ∀ i ∈ S, ∀ j ∈ S, ∀ l ∈ S, ∀ m ∈ S, (i + j) % n = (l + m) % n →
      (i = l ∧ j = m) ∨ (i = m ∧ j = l)) : IsSidonSpace V := by
  intro a ha b hb c hc d hd ha0 hb0 hc0 hd0 h
  obtain ⟨i, hi, rfl⟩ := hV a ha ha0
  obtain ⟨j, hj, rfl⟩ := hV b hb hb0
  obtain ⟨l, hl, rfl⟩ := hV c hc hc0
  obtain ⟨m, hm, rfl⟩ := hV d hd hd0
  have hu : orderOf (Units.mk0 α hα0) = n := by rw [← hα, ← orderOf_units]; rfl
  have h1 : Units.mk0 α hα0 ^ (i + j) = Units.mk0 α hα0 ^ (l + m) := by
    ext
    simpa [pow_add] using h
  rw [pow_eq_pow_iff_modEq, hu] at h1
  rcases hS i hi j hj l hl m hm h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- A polynomial over a finite field `F` that divides `X ^ |F| - X` and is not constant has a root
in `F`. -/
lemma exists_root_of_dvd {F : Type*} [Field F] [Finite F] {p : Polynomial F}
    (hp : p ∣ Polynomial.X ^ Nat.card F - Polynomial.X) (hdeg : p.degree ≠ 0) :
    ∃ α : F, p.eval α = 0 :=
  ((Polynomial.splits_X_pow_nat_card_sub_X (K := F)).of_dvd
    (FiniteField.X_pow_card_sub_X_ne_zero F Finite.one_lt_card) hp).exists_eval_eq_zero hdeg

lemma add_add_one_sq {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (a b : R) :
    (a + b + 1) ^ 2 = a ^ 2 + b ^ 2 + 1 := by
  linear_combination (a * b + a + b) * h2

/-- `X⁴ + X + 1` divides `X¹⁶ - X` in characteristic two. -/
lemma dvd_pow_sixteen_sub {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (x : R) :
    x ^ 4 + x + 1 ∣ x ^ 16 - x := by
  have e2 := add_add_one_sq h2 (x ^ 4) x
  have e4 := add_add_one_sq h2 ((x ^ 4) ^ 2) (x ^ 2)
  rw [← e2] at e4
  refine ⟨1 + (x ^ 4 + x + 1) ^ 3, ?_⟩
  linear_combination -e4 - (x ^ 4 + x + 1) * h2

/-- `X⁶ + X + 1` divides `X⁶⁴ - X` in characteristic two. -/
lemma dvd_pow_sixtyfour_sub {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (x : R) :
    x ^ 6 + x + 1 ∣ x ^ 64 - x := by
  have e2 := add_add_one_sq h2 (x ^ 6) x
  have e4 := add_add_one_sq h2 ((x ^ 6) ^ 2) (x ^ 2)
  rw [← e2] at e4
  have e8 := add_add_one_sq h2 (((x ^ 6) ^ 2) ^ 2) ((x ^ 2) ^ 2)
  rw [← e4] at e8
  refine ⟨x ^ 16 * (x ^ 6 + x + 1) ^ 7 + (x ^ 6 + x + 1) ^ 3 + x ^ 4 * (x ^ 6 + x + 1) + 1, ?_⟩
  linear_combination -x ^ 16 * e8 - e4 - x ^ 4 * e2 -
    (x ^ 24 + x ^ 16 + x ^ 6 + x ^ 4 + x + 1) * h2

lemma exists_pow_four_eq (hE : Nat.card E = 2 ^ (2 * 2)) : ∃ α : E, α ^ 4 = α + 1 := by
  have := finite_of_card hE
  have : CharP E 2 := charP_two
  have hdeg : (Polynomial.X ^ 4 + Polynomial.X + 1 : Polynomial E).degree = 4 := by
    compute_degree!
  obtain ⟨α, hα⟩ := exists_root_of_dvd (F := E) (p := Polynomial.X ^ 4 + Polynomial.X + 1)
    (by rw [hE]; exact dvd_pow_sixteen_sub CharTwo.two_eq_zero _) (by rw [hdeg]; decide)
  refine ⟨α, ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at hα
  linear_combination hα - (α + 1) * two_eq_zero (E := E)

lemma exists_pow_six_eq (hE : Nat.card E = 2 ^ (2 * 3)) : ∃ α : E, α ^ 6 = α + 1 := by
  have := finite_of_card hE
  have : CharP E 2 := charP_two
  have hdeg : (Polynomial.X ^ 6 + Polynomial.X + 1 : Polynomial E).degree = 6 := by
    compute_degree!
  obtain ⟨α, hα⟩ := exists_root_of_dvd (F := E) (p := Polynomial.X ^ 6 + Polynomial.X + 1)
    (by rw [hE]; exact dvd_pow_sixtyfour_sub CharTwo.two_eq_zero _) (by rw [hdeg]; decide)
  refine ⟨α, ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at hα
  linear_combination hα - (α + 1) * two_eq_zero (E := E)

lemma pow_natCard_sub_one {F : Type*} [Field F] [Finite F] {a : F} (ha : a ≠ 0) :
    a ^ (Nat.card F - 1) = 1 := by
  have h := pow_card_eq_one' (x := Units.mk0 a ha)
  rw [Nat.card_units] at h
  simpa using congrArg Units.val h

section DimensionTwo

variable {α : E} (hα : α ^ 4 = α + 1)

include hα

/-- A root of `X⁴ + X + 1` in the field with sixteen elements has multiplicative order `15`. -/
lemma orderOf_eq_fifteen (hE : Nat.card E = 2 ^ (2 * 2)) : orderOf α = 15 := by
  have := finite_of_card hE
  have h2 : (2 : E) = 0 := two_eq_zero
  have hα0 : α ≠ 0 := by rintro rfl; simp at hα
  refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num) ?_ ?_
  · have := pow_natCard_sub_one hα0
    rwa [hE] at this
  · intro p hp hdvd h
    have hp' : p ∈ Nat.primeFactors 15 := Nat.mem_primeFactors.2 ⟨hp, hdvd, by norm_num⟩
    rw [show Nat.primeFactors 15 = {3, 5} by decide +kernel, Finset.mem_insert,
      Finset.mem_singleton] at hp'
    refine one_ne_zero (α := E) ?_
    rcases hp' with rfl | rfl
    · norm_num at h
      linear_combination (α ^ 2 + α) * h + (α ^ 3 + α ^ 2 + 1) * hα -
        (α ^ 7 + α ^ 6 - α ^ 3 - α ^ 2 - α - 1) * h2
    · norm_num at h
      linear_combination α * h + hα - (α ^ 4 - α - 1) * h2

/-- A combination of `1, α` over `𝔽₂` whose coefficients are not both zero is a power of `α` with
exponent `0`, `1` or `4`. -/
lemma exists_exponent_two (a b : ZMod 2) (h0 : ¬ (a = 0 ∧ b = 0)) :
    ∃ i ∈ ({0, 1, 4} : Finset ℕ), a • (1 : E) + b • α = α ^ i := by
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl
  · exact absurd ⟨rfl, rfl⟩ h0
  · exact ⟨1, by decide, by simp⟩
  · exact ⟨0, by decide, by simp⟩
  · exact ⟨4, by decide, by simp [hα, add_comm]⟩

/-- **Dimension two.** If `E` has sixteen elements and `α⁴ = α + 1`, then the span of `1, α` is a
Sidon space of dimension two. -/
theorem sidonSpace_two (hE : Nat.card E = 2 ^ (2 * 2)) :
    finrank (ZMod 2) (Submodule.span (ZMod 2) ({1, α} : Set E)) = 2 ∧
      IsSidonSpace (Submodule.span (ZMod 2) ({1, α} : Set E)) := by
  have hα0 : α ≠ 0 := by rintro rfl; simp at hα
  constructor
  · have hli : LinearIndependent (ZMod 2) ![1, α] := by
      rw [LinearIndependent.pair_iff]
      intro a b h
      by_contra h0
      obtain ⟨i, -, hi⟩ := exists_exponent_two hα a b h0
      exact pow_ne_zero i hα0 (hi.symm.trans h)
    have h := finrank_span_eq_card hli
    rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union, Fintype.card_fin] at h
  · refine isSidonSpace_of_exponents hα0 (orderOf_eq_fifteen hα hE) {0, 1, 4} ?_ (by decide)
    intro v hv hv0
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hv
    exact exists_exponent_two hα a b (by rintro ⟨rfl, rfl⟩; simp at hv0)

end DimensionTwo

section DimensionThree

variable {α : E} (hα : α ^ 6 = α + 1)

include hα

/-- A root of `X⁶ + X + 1` in the field with 64 elements has multiplicative order `63`. -/
lemma orderOf_eq_sixtythree (hE : Nat.card E = 2 ^ (2 * 3)) : orderOf α = 63 := by
  have := finite_of_card hE
  have h2 : (2 : E) = 0 := two_eq_zero
  have hα0 : α ≠ 0 := by rintro rfl; simp at hα
  refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num) ?_ ?_
  · have := pow_natCard_sub_one hα0
    rwa [hE] at this
  · intro p hp hdvd h
    have hp' : p ∈ Nat.primeFactors 63 := Nat.mem_primeFactors.2 ⟨hp, hdvd, by norm_num⟩
    rw [show Nat.primeFactors 63 = {3, 7} by decide +kernel, Finset.mem_insert,
      Finset.mem_singleton] at hp'
    refine one_ne_zero (α := E) ?_
    rcases hp' with rfl | rfl
    · norm_num at h
      linear_combination (α ^ 5 + α ^ 4 + α ^ 3 + α + 1) * h + (α ^ 20 + α ^ 19 + α ^ 18 +
        α ^ 16 + α ^ 12 + α ^ 11 + α ^ 10 + α ^ 7 + α ^ 4 + α ^ 2 + α) * hα -
        (α ^ 26 + α ^ 25 + α ^ 24 + α ^ 22 - α ^ 20 - α ^ 19 - α ^ 12 - α ^ 11 - α ^ 5 - α ^ 4 -
          α ^ 3 - α ^ 2 - α - 1) * h2
    · norm_num at h
      linear_combination (α ^ 3 + α ^ 2 + α + 1) * h +
        (α ^ 6 + α ^ 5 + α ^ 4 + α ^ 3 + α) * hα -
        (α ^ 12 + α ^ 11 + α ^ 10 + α ^ 9 - α ^ 6 - α ^ 5 - α ^ 4 - α ^ 3 - α ^ 2 - α - 1) * h2

/-- A combination of `1, α, α⁴` over `𝔽₂` whose coefficients are not all zero is a power of `α` with
exponent `0`, `1`, `4`, `6`, `16`, `24` or `33`. -/
lemma exists_exponent_three (a b c : ZMod 2) (h0 : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) :
    ∃ i ∈ ({0, 1, 4, 6, 16, 24, 33} : Finset ℕ),
      a • (1 : E) + b • α + c • α ^ 4 = α ^ i := by
  have h2 : (2 : E) = 0 := two_eq_zero
  have h12 : α ^ 12 = α ^ 2 + 1 := by
    linear_combination (α ^ 6 + α + 1) * hα + α * h2
  have h16 : α ^ 16 = 1 + α + α ^ 4 := by
    linear_combination α ^ 4 * h12 + hα
  have h24 : α ^ 24 = 1 + α ^ 4 := by
    linear_combination (α ^ 12 + α ^ 2 + 1) * h12 + α ^ 2 * h2
  have h33 : α ^ 33 = α + α ^ 4 := by
    linear_combination α ^ 9 * h24 + ((α ^ 4 + 1) * α ^ 3 + α ^ 2 + α) * hα +
      (α ^ 3 + α ^ 2) * h2
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;>
    rcases zmod_two_cases c with rfl | rfl
  · exact absurd ⟨rfl, rfl, rfl⟩ h0
  · exact ⟨4, by decide, by simp⟩
  · exact ⟨1, by decide, by simp⟩
  · exact ⟨33, by decide, by simp [h33]⟩
  · exact ⟨0, by decide, by simp⟩
  · exact ⟨24, by decide, by simp [h24]⟩
  · exact ⟨6, by decide, by simp [hα, add_comm]⟩
  · exact ⟨16, by decide, by simp [h16]⟩

/-- **Dimension three.** If `E` has 64 elements and `α⁶ = α + 1`, then the span of `1, α, α⁴` is a
Sidon space of dimension three. -/
theorem sidonSpace_three (hE : Nat.card E = 2 ^ (2 * 3)) :
    finrank (ZMod 2) (Submodule.span (ZMod 2) ({1, α, α ^ 4} : Set E)) = 3 ∧
      IsSidonSpace (Submodule.span (ZMod 2) ({1, α, α ^ 4} : Set E)) := by
  have hα0 : α ≠ 0 := by rintro rfl; simp at hα
  constructor
  · have hli : LinearIndependent (ZMod 2) ![1, α, α ^ 4] := by
      rw [Fintype.linearIndependent_iff]
      intro c h
      have h' : c 0 • (1 : E) + c 1 • α + c 2 • α ^ 4 = 0 := by
        simpa [Fin.sum_univ_three] using h
      by_contra hne
      obtain ⟨i, -, hi⟩ := exists_exponent_three hα (c 0) (c 1) (c 2) fun h0 => hne (by
        intro j
        fin_cases j
        exacts [h0.1, h0.2.1, h0.2.2])
      exact pow_ne_zero i hα0 (hi.symm.trans h')
    have h := finrank_span_eq_card hli
    rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty,
      Set.union_empty, Set.singleton_union, Set.singleton_union, Fintype.card_fin] at h
  · refine isSidonSpace_of_exponents hα0 (orderOf_eq_sixtythree hα hE)
      {0, 1, 4, 6, 16, 24, 33} ?_ (by decide +kernel)
    intro v hv hv0
    obtain ⟨a, b, c, rfl⟩ := Submodule.mem_span_triple.1 hv
    exact exists_exponent_three hα a b c (by rintro ⟨rfl, rfl, rfl⟩; simp at hv0)

end DimensionThree

/-- **The threshold.** A field `E` with `2 ^ (2k)` elements has a `k`-dimensional binary Sidon space
if and only if `k ≤ 3`. -/
theorem exists_isSidonSpace_iff {k : ℕ} (hE : Nat.card E = 2 ^ (2 * k)) :
    (∃ V : Submodule (ZMod 2) E, finrank (ZMod 2) V = k ∧ IsSidonSpace V) ↔ k ≤ 3 := by
  have := finite_of_card hE
  constructor
  · rintro ⟨V, hV, h⟩
    by_contra hk
    exact not_isSidonSpace (by omega) hE V hV h
  · intro hk
    have hk0 := ne_zero_of_card hE
    interval_cases k
    · exact absurd rfl hk0
    · have h1 : finrank (ZMod 2) (Submodule.span (ZMod 2) {(1 : E)}) = 1 :=
        finrank_span_singleton one_ne_zero
      exact ⟨_, h1, (isSidonSpace_iff _).2 fun t _ _ =>
        (Submodule.finrank_mono inf_le_left).trans h1.le⟩
    · obtain ⟨α, hα⟩ := exists_pow_four_eq hE
      exact ⟨_, sidonSpace_two hα hE⟩
    · obtain ⟨α, hα⟩ := exists_pow_six_eq hE
      exact ⟨_, sidonSpace_three hα hE⟩

/-- A field `E` with `2 ^ (2k)` elements has a `k`-dimensional binary subspace `V` with
`dim (V ∩ tV) ≤ 1` for every `t ∉ {0, 1}` if and only if `k ≤ 3`. -/
theorem exists_finrank_inf_le_one_iff {k : ℕ} (hE : Nat.card E = 2 ^ (2 * k)) :
    (∃ V : Submodule (ZMod 2) E, finrank (ZMod 2) V = k ∧
      ∀ t : E, t ≠ 0 → t ≠ 1 → finrank (ZMod 2) ↥(V ⊓ t • V) ≤ 1) ↔ k ≤ 3 := by
  have := finite_of_card hE
  simp only [← isSidonSpace_iff, exists_isSidonSpace_iff hE]

/-- For `k = 2` and `k = 3` there is a `k`-dimensional subspace of `E` whose orbit has
`2 ^ (2k) - 1` members, any two of them at distance at least `2k - 2`. So `k ≥ 4` cannot be replaced
by `k ≥ 3` in `cyclicCode_iff_spread` or in `isGreatest_minDist_orbit`. -/
theorem exists_orbit_of_le_three {k : ℕ} (hk2 : 2 ≤ k) (hk3 : k ≤ 3)
    (hE : Nat.card E = 2 ^ (2 * k)) :
    ∃ V : Submodule (ZMod 2) E, finrank (ZMod 2) V = k ∧
      (MulAction.orbit Eˣ V).ncard = 2 ^ (2 * k) - 1 ∧
      (MulAction.orbit Eˣ V).Pairwise fun U W => 2 * k - 2 ≤ subspaceDist U W := by
  have := finite_of_card hE
  obtain ⟨V, hV, h⟩ := (exists_isSidonSpace_iff hE).2 hk3
  have := (isSidonSpace_iff_orbit hk2 hV).1 h
  rw [hE] at this
  exact ⟨V, hV, this⟩

/-! ## The Galois field with `2 ^ (2k)` elements -/

/-- Let `k ≥ 4`. The field `GaloisField 2 (2 * k)` has a subfield `K` with `2 ^ k` elements, `K` has
`2 ^ k + 1` scalar copies, and a set `C` of subspaces is a cyclic code of `k`-dimensional subspaces
whose distinct members have distance at least `2k - 2` if and only if it is the set of these
copies. -/
theorem galoisField_cyclicCode {k : ℕ} (hk : 4 ≤ k) :
    ∃ K : Subfield (GaloisField 2 (2 * k)), Nat.card K = 2 ^ k ∧
      (MulAction.orbit (GaloisField 2 (2 * k))ˣ (subfieldSpace K)).ncard = 2 ^ k + 1 ∧
      ∀ C : Set (Submodule (ZMod 2) (GaloisField 2 (2 * k))),
        (IsCyclicCode k C ∧ C.Pairwise fun U W => 2 * k - 2 ≤ subspaceDist U W) ↔
          C = MulAction.orbit (GaloisField 2 (2 * k))ˣ (subfieldSpace K) := by
  have hE := GaloisField.card 2 (2 * k) (by omega)
  obtain ⟨K, hK⟩ := exists_subfield hE
  exact ⟨K, hK, ncard_spread hE hK, cyclicCode_iff_spread hk hE hK⟩

/-- `isGreatest_ncard_cyclicCode` for `GaloisField 2 (2 * k)`. -/
theorem galoisField_isGreatest_ncard_cyclicCode {k : ℕ} (hk : 4 ≤ k) :
    IsGreatest {n | ∃ C : Set (Submodule (ZMod 2) (GaloisField 2 (2 * k))), IsCyclicCode k C ∧
      (C.Pairwise fun U W => 2 * k - 2 ≤ subspaceDist U W) ∧ C.ncard = n} (2 ^ k + 1) :=
  isGreatest_ncard_cyclicCode hk (GaloisField.card 2 (2 * k) (by omega))

/-- `isGreatest_minDist_orbit` for `GaloisField 2 (2 * k)`. -/
theorem galoisField_isGreatest_minDist_orbit {k : ℕ} (hk : 4 ≤ k) :
    IsGreatest {d | ∃ V : Submodule (ZMod 2) (GaloisField 2 (2 * k)), finrank (ZMod 2) V = k ∧
      (MulAction.orbit (GaloisField 2 (2 * k))ˣ V).ncard = 2 ^ (2 * k) - 1 ∧
      minDist (MulAction.orbit (GaloisField 2 (2 * k))ˣ V) = d} (2 * k - 4) :=
  isGreatest_minDist_orbit hk (GaloisField.card 2 (2 * k) (by omega))

/-- `exists_isSidonSpace_iff` for `GaloisField 2 (2 * k)`. -/
theorem galoisField_exists_isSidonSpace_iff {k : ℕ} (hk : k ≠ 0) :
    (∃ V : Submodule (ZMod 2) (GaloisField 2 (2 * k)), finrank (ZMod 2) V = k ∧
      IsSidonSpace V) ↔ k ≤ 3 :=
  exists_isSidonSpace_iff (GaloisField.card 2 (2 * k) (by omega))

/-- `exists_finrank_inf_le_one_iff` for `GaloisField 2 (2 * k)`. -/
theorem galoisField_exists_finrank_inf_le_one_iff {k : ℕ} (hk : k ≠ 0) :
    (∃ V : Submodule (ZMod 2) (GaloisField 2 (2 * k)), finrank (ZMod 2) V = k ∧
      ∀ t : GaloisField 2 (2 * k), t ≠ 0 → t ≠ 1 → finrank (ZMod 2) ↥(V ⊓ t • V) ≤ 1) ↔ k ≤ 3 :=
  exists_finrank_inf_le_one_iff (GaloisField.card 2 (2 * k) (by omega))

end BinarySidonCyclicCodes
