import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.TFAE

/-!
# Generic solutions, circuits, affine slices and the greedy lower bound

Section 1 of `results/frederickson-yepremyan-odd-affine/PROOF.md`: the definitions,
Proposition 1.1 (`proposition_1_1`), Lemma 1.2 (`lemma_1_2`) and
Proposition 1.3 (`proposition_1_3`).
-/

namespace FredericksonYepremyanOddAffine

open Finset
open scoped Classical

variable {F : Type*} [Field F]
variable {V : Type*} [AddCommGroup V] [Module F V]
variable {ι : Type*} [Fintype ι]

/-- Frederickson and Yepremyan, Definition 1.13 (one equation): `x` solves
`∑ i, lam i • x i = 0`, and satisfies no linear equation whose coefficient vector is not a scalar
multiple of `lam`. -/
def IsGenericSolution (lam : ι → F) (x : ι → V) : Prop :=
  ∑ i, lam i • x i = 0 ∧
    ∀ mu : ι → F, (¬ ∃ c : F, mu = c • lam) → ∑ i, mu i • x i ≠ 0

variable (F) in
/-- A circuit: a finite linearly dependent set all of whose proper subsets are linearly
independent. -/
def IsCircuit (C : Finset V) : Prop :=
  ¬ LinearIndepOn F id (C : Set V) ∧ ∀ D : Finset V, D ⊂ C → LinearIndepOn F id (D : Set V)

variable (F) in
/-- `B` contains a circuit with exactly `m` elements. -/
def HasCircuit (B : Finset V) (m : ℕ) : Prop :=
  ∃ C : Finset V, C ⊆ B ∧ C.card = m ∧ IsCircuit F C

/-- `g` is a relation with support exactly `C`, and spans the relations supported in `C`. -/
structure CircRel [Fintype V] (g : V → F) (C : Finset V) : Prop where
  nonempty : C.Nonempty
  supp : ∀ v, g v ≠ 0 ↔ v ∈ C
  sum : ∑ v, g v • v = 0
  uniq : ∀ h : V → F, (∀ v, v ∉ C → h v = 0) → ∑ v, h v • v = 0 → ∃ c : F, h = c • g

theorem sum_univ_eq_of_supp [Fintype V] {h : V → F} {C : Finset V}
    (hC : ∀ v, v ∉ C → h v = 0) : ∑ v, h v • v = ∑ v ∈ C, h v • v :=
  (Finset.sum_subset (subset_univ C) fun v _ hv => by rw [hC v hv, zero_smul]).symm

theorem isCircuit_iff [Fintype V] {C : Finset V} :
    IsCircuit F C ↔ ∃ g : V → F, CircRel g C := by
  constructor
  · rintro ⟨hdep, hmin⟩
    rw [linearIndepOn_finset_iff] at hdep
    push Not at hdep
    obtain ⟨g₀, hg₀, v₀, hv₀, hne⟩ := hdep
    have hzero : ∀ h : V → F, ∑ v ∈ C, h v • v = 0 → ∀ u ∈ C, h u = 0 → ∀ v ∈ C, h v = 0 := by
      intro h hh u hu hu0 v hv
      by_cases hvu : v = u
      · rwa [hvu]
      have := linearIndepOn_finset_iff.1 (hmin (C.erase u) (erase_ssubset hu)) h
        (by rw [← hh, ← add_sum_erase C _ hu]; simp [hu0])
      exact this v (mem_erase.2 ⟨hvu, hv⟩)
    have hsum : ∑ v, (if v ∈ C then g₀ v else 0) • v = 0 := by
      rw [sum_univ_eq_of_supp (C := C) (by simp +contextual)]
      rw [← hg₀]
      exact sum_congr rfl fun v hv => by simp [hv]
    refine ⟨fun v => if v ∈ C then g₀ v else 0, ⟨v₀, hv₀⟩, ?_, hsum, ?_⟩
    · intro v
      by_cases hv : v ∈ C
      · simp only [hv, ite_true, iff_true]
        exact fun h0 => hne (hzero g₀ hg₀ v hv h0 v₀ hv₀)
      · simp [hv]
    · intro h hs hh
      refine ⟨h v₀ / g₀ v₀, ?_⟩
      have key := hzero (fun v => h v - (h v₀ / g₀ v₀) * g₀ v) (by
        rw [sum_univ_eq_of_supp hs] at hh
        simp only [sub_smul, sum_sub_distrib, mul_smul, ← smul_sum]
        change ∑ v ∈ C, g₀ v • v = 0 at hg₀
        rw [hh, hg₀, smul_zero, sub_zero]) v₀ hv₀ (by field_simp; simp)
      funext v
      by_cases hv : v ∈ C
      · simpa [hv] using sub_eq_zero.1 (key v hv)
      · simp [hv, hs v hv]
  · rintro ⟨g, hg⟩
    constructor
    · intro hind
      obtain ⟨v, hv⟩ := hg.nonempty
      have h0 := hg.sum
      rw [sum_univ_eq_of_supp (C := C) (fun v hv => by
        by_contra h; exact hv ((hg.supp v).1 h))] at h0
      exact (hg.supp v).2 hv (linearIndepOn_finset_iff.1 hind g h0 v hv)
    · intro D hD
      rw [linearIndepOn_finset_iff]
      intro h hh v hv
      have hsD : ∀ v, v ∉ D → (if v ∈ D then h v else 0) = 0 := by simp +contextual
      obtain ⟨c, hc⟩ := hg.uniq (fun v => if v ∈ D then h v else 0)
        (fun v hv => hsD v fun h => hv (hD.1 h)) (by
          rw [sum_univ_eq_of_supp hsD, ← hh]
          exact sum_congr rfl fun v hv => by simp [hv])
      obtain ⟨u, huC, huD⟩ := Finset.exists_of_ssubset hD
      have hu := congrFun hc u
      simp only [huD, ite_false, Pi.smul_apply, smul_eq_mul] at hu
      have hc0 : c = 0 := by
        rcases mul_eq_zero.1 hu.symm with h | h
        · exact h
        · exact absurd h ((hg.supp u).2 huC)
      simpa [hv, hc0] using congrFun hc v

theorem sum_extend [Fintype V] {x : ι → V} (hx : Function.Injective x) (mu : ι → F) :
    ∑ v, Function.extend x mu 0 v • v = ∑ i, mu i • x i := by
  rw [sum_univ_eq_of_supp (C := univ.image x), sum_image fun a _ b _ h => hx h]
  · exact sum_congr rfl fun i _ => by rw [hx.extend_apply]
  · intro v hv
    rw [Function.extend_apply']
    · rfl
    · rintro ⟨i, rfl⟩
      exact hv (mem_image_of_mem _ (mem_univ i))

/-- For an injective family and nonzero coefficients, generic solutions are circuits. -/
theorem isGenericSolution_iff_isCircuit [Fintype V] [Nonempty ι] {x : ι → V}
    (hx : Function.Injective x) {lam : ι → F} (hlam : ∀ i, lam i ≠ 0)
    (h0 : ∑ i, lam i • x i = 0) :
    IsGenericSolution lam x ↔ IsCircuit F (univ.image x) := by
  have hoff : ∀ (mu : ι → F) v, v ∉ univ.image x → Function.extend x mu 0 v = 0 := by
    intro mu v hv
    rw [Function.extend_apply']
    · rfl
    · rintro ⟨i, rfl⟩
      exact hv (mem_image_of_mem _ (mem_univ i))
  constructor
  · rintro ⟨-, hgen⟩
    refine isCircuit_iff.2 ⟨Function.extend x lam 0, univ_nonempty.image x, ?_, ?_, ?_⟩
    · intro v
      constructor
      · intro h
        by_contra hv
        exact h (hoff _ _ hv)
      · intro hv
        obtain ⟨i, -, rfl⟩ := mem_image.1 hv
        rw [hx.extend_apply]
        exact hlam i
    · rw [sum_extend hx, h0]
    · intro h hs hh
      have hext : Function.extend x (h ∘ x) 0 = h := by
        funext v
        by_cases hv : v ∈ univ.image x
        · obtain ⟨i, -, rfl⟩ := mem_image.1 hv
          rw [hx.extend_apply]; rfl
        · rw [hoff _ _ hv, hs _ hv]
      rw [← hext, sum_extend hx] at hh
      by_contra hc
      refine hgen (h ∘ x) ?_ hh
      rintro ⟨c, hc'⟩
      refine hc ⟨c, ?_⟩
      funext v
      by_cases hv : v ∈ univ.image x
      · obtain ⟨i, -, rfl⟩ := mem_image.1 hv
        rw [Pi.smul_apply, hx.extend_apply]
        exact congrFun hc' i
      · rw [Pi.smul_apply, hoff _ _ hv, hs _ hv, smul_zero]
  · intro hC
    obtain ⟨g, hg⟩ := isCircuit_iff.1 hC
    refine ⟨h0, fun mu hmu hsum => hmu ?_⟩
    obtain ⟨c, hc⟩ := hg.uniq (Function.extend x lam 0) (hoff _) (by rw [sum_extend hx, h0])
    obtain ⟨d, hd⟩ := hg.uniq (Function.extend x mu 0) (hoff _) (by rw [sum_extend hx, hsum])
    have hc' : ∀ i, lam i = c * g (x i) := fun i => by
      simpa [hx.extend_apply] using congrFun hc (x i)
    have hd' : ∀ i, mu i = d * g (x i) := fun i => by
      simpa [hx.extend_apply] using congrFun hd (x i)
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hlam (Classical.arbitrary ι) (by rw [hc']; simp)
    refine ⟨d / c, funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, hc', hd']
    field_simp

/-- A generic solution with at least three nonzero coefficients has distinct entries. -/
theorem IsGenericSolution.injective {lam : ι → F} {x : ι → V} (h : IsGenericSolution lam x)
    (hlam : ∀ i, lam i ≠ 0) (hm : 3 ≤ Fintype.card ι) : Function.Injective x := by
  intro i j hij
  by_contra hne
  obtain ⟨t, ht⟩ : ∃ t : ι, t ∉ ({i, j} : Finset ι) := by
    by_contra hall
    push Not at hall
    have h1 : (univ : Finset ι).card ≤ ({i, j} : Finset ι).card :=
      card_le_card fun t _ => hall t
    have h2 := card_le_two (a := i) (b := j)
    rw [card_univ] at h1
    omega
  simp only [mem_insert, mem_singleton, not_or] at ht
  refine h.2 (Pi.single i 1 - Pi.single j 1) ?_ ?_
  · rintro ⟨c, hc⟩
    have h1 := congrFun hc t
    have h2 := congrFun hc i
    simp only [Pi.sub_apply, Pi.single_eq_of_ne ht.1, Pi.single_eq_of_ne ht.2, sub_zero,
      Pi.smul_apply, smul_eq_mul, zero_eq_mul, hlam t, or_false] at h1
    simp [h1, Pi.single_eq_of_ne hne] at h2
  · simp [sub_smul, sum_sub_distrib, Pi.single_apply, ite_smul, hij]

/-- **Proposition 1.1.** For `m ≥ 3`, nonzero coefficients and a solution `x`, let `M` be the
matrix with columns `x`. Then `x` is generic iff `ker M = F · lam`, iff `rank M = m - 1`, iff the
`x i` are distinct and form a circuit. -/
theorem proposition_1_1 [Fintype F] {n m : ℕ} (hm : 3 ≤ m) (lam : Fin m → F)
    (hlam : ∀ i, lam i ≠ 0) (x : Fin m → Fin n → F) (h0 : ∑ i, lam i • x i = 0) :
    List.TFAE [IsGenericSolution lam x,
      LinearMap.ker (Matrix.of fun r i => x i r).mulVecLin = Submodule.span F {lam},
      (Matrix.of fun r i => x i r).rank = m - 1,
      Function.Injective x ∧ IsCircuit F (univ.image x)] := by
  have : NeZero m := ⟨by omega⟩
  have hker : ∀ mu : Fin m → F,
      mu ∈ LinearMap.ker (Matrix.of fun r i => x i r).mulVecLin ↔ ∑ i, mu i • x i = 0 := by
    intro mu
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have : (Matrix.of fun r i => x i r).mulVec mu = ∑ i, mu i • x i := by
      funext r
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [this]
  have hle : Submodule.span F {lam} ≤ LinearMap.ker (Matrix.of fun r i => x i r).mulVecLin := by
    rw [Submodule.span_singleton_le_iff_mem, hker, h0]
  have hlam0 : lam ≠ 0 := fun h => hlam 0 (by rw [h]; rfl)
  have hrn := (Matrix.of fun r i => x i r).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at hrn
  tfae_have 1 ↔ 2 := by
    constructor
    · rintro ⟨-, hg⟩
      refine le_antisymm (fun mu hmu => ?_) hle
      rw [Submodule.mem_span_singleton]
      by_contra hc
      exact hg mu (fun ⟨c, h⟩ => hc ⟨c, h.symm⟩) ((hker mu).1 hmu)
    · intro h
      refine ⟨h0, fun mu hmu hs => hmu ?_⟩
      have := (hker mu).2 hs
      rw [h, Submodule.mem_span_singleton] at this
      obtain ⟨c, hc⟩ := this
      exact ⟨c, hc.symm⟩
  tfae_have 2 ↔ 3 := by
    unfold Matrix.rank
    constructor
    · intro h
      rw [h, finrank_span_singleton hlam0] at hrn
      omega
    · intro h
      refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
      rw [finrank_span_singleton hlam0]
      omega
  tfae_have 1 ↔ 4 := by
    constructor
    · intro h
      have hinj := h.injective hlam (by simpa using hm)
      exact ⟨hinj, by convert (isGenericSolution_iff_isCircuit hinj hlam h0).1 h⟩
    · rintro ⟨hinj, h⟩
      exact (isGenericSolution_iff_isCircuit hinj hlam h0).2 (by convert h)
  tfae_finish

/-- A generic solution in `B` with `m ≥ 3` nonzero coefficients gives an `m`-circuit in `B`. -/
theorem IsGenericSolution.hasCircuit [Fintype V] {lam : ι → F} {x : ι → V}
    (h : IsGenericSolution lam x) (hlam : ∀ i, lam i ≠ 0) (hm : 3 ≤ Fintype.card ι)
    {B : Finset V} (hB : ∀ i, x i ∈ B) : HasCircuit F B (Fintype.card ι) := by
  have hinj := h.injective hlam hm
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  refine ⟨univ.image x, ?_, ?_, (isGenericSolution_iff_isCircuit hinj hlam h.1).1 h⟩
  · intro v hv
    obtain ⟨i, -, rfl⟩ := mem_image.1 hv
    exact hB i
  · rw [card_image_of_injective _ hinj, card_univ]

/-- An `m`-circuit in `B` gives a generic solution in `B` with `m` nonzero coefficients. -/
theorem HasCircuit.exists_generic [Fintype V] {B : Finset V} {m : ℕ} (h : HasCircuit F B m) :
    ∃ lam : Fin m → F, (∀ i, lam i ≠ 0) ∧ ∃ x : Fin m → V, (∀ i, x i ∈ B) ∧
      IsGenericSolution lam x := by
  obtain ⟨C, hCB, rfl, hC⟩ := h
  obtain ⟨g, hg⟩ := isCircuit_iff.1 hC
  let x : Fin C.card → V := fun i => (C.equivFin.symm i : V)
  have hx : Function.Injective x := fun i j h => C.equivFin.symm.injective (Subtype.ext h)
  have himg : univ.image x = C := by
    ext v
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (C.equivFin.symm i).2
    · intro hv
      exact ⟨C.equivFin ⟨v, hv⟩, by simp [x]⟩
  have hlam : ∀ i, (g ∘ x) i ≠ 0 := fun i => (hg.supp _).2 (C.equivFin.symm i).2
  have : Nonempty (Fin C.card) := ⟨⟨0, hg.nonempty.card_pos⟩⟩
  refine ⟨g ∘ x, hlam, x, fun i => hCB (C.equivFin.symm i).2, ?_⟩
  refine (isGenericSolution_iff_isCircuit hx hlam ?_).2 (by rw [himg]; exact hC)
  have h1 := hg.sum
  rw [sum_univ_eq_of_supp (C := C) (fun v hv => by
    by_contra h; exact hv ((hg.supp v).1 h)), ← himg, sum_image fun a _ b _ h => hx h] at h1
  exact h1

/-! ### Affine hyperplane slices -/

/-- The slice `{v ∈ A : φ v = 1}`. -/
noncomputable def slice (φ : Module.Dual F V) (A : Finset V) : Finset V := A.filter fun v => φ v = 1

theorem card_dual_fiber [Fintype F] [Fintype V] [Fintype (Module.Dual F V)] {v : V} (hv : v ≠ 0) :
    Fintype.card F * (univ.filter fun φ : Module.Dual F V => φ v = 1).card =
      Fintype.card (Module.Dual F V) := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual F V, ψ v = 1 := by
    obtain ⟨f, hf⟩ : ∃ f : Module.Dual F V, f v ≠ 0 := by
      by_contra h
      push Not at h
      exact hv ((Module.forall_dual_apply_eq_zero_iff F v).1 h)
    exact ⟨(f v)⁻¹ • f, by simp [hf]⟩
  have hfib : ∀ c : F, (univ.filter fun φ : Module.Dual F V => φ v = c).card =
      (univ.filter fun φ : Module.Dual F V => φ v = 1).card := by
    intro c
    refine card_bij' (fun φ _ => φ + (1 - c) • ψ) (fun φ _ => φ - (1 - c) • ψ) ?_ ?_ ?_ ?_
    · intro φ h; simp_all
    · intro φ h; simp_all
    · intro φ _; simp
    · intro φ _; simp
  have := card_eq_sum_card_fiberwise (s := (univ : Finset (Module.Dual F V))) (t := (univ : Finset F))
    (f := fun φ => φ v) (fun _ _ => mem_univ _)
  rw [card_univ] at this
  rw [this, sum_congr rfl fun c _ => hfib c, sum_const, card_univ, smul_eq_mul]

theorem slice_pair {φ : Module.Dual F V} {u v : V} (hu : φ u = 1) (hv : φ v = 1) (huv : u ≠ v)
    {α β : F} (h : α • u + β • v = 0) : α = 0 ∧ β = 0 := by
  have h1 := congrArg φ h
  simp only [map_add, map_smul, hu, hv, smul_eq_mul, mul_one, map_zero] at h1
  have h2 : β = -α := by linear_combination h1
  subst h2
  have h3 : α • (u - v) = 0 := by rw [← h]; module
  rcases smul_eq_zero.1 h3 with h | h
  · simp [h]
  · exact absurd (sub_eq_zero.1 h) huv

/-- **Lemma 1.2.** Some slice `A' = {v ∈ A : φ v = 1}` satisfies `|A'| ≥ (|A| - 1) / q`; it
omits `0`, any two distinct members are independent, and each circuit in it of size `m ≥ 3` gives a
generic solution of an equation with nonzero coefficients that sum to zero. -/
theorem lemma_1_2 [Fintype F] [Fintype V] (A : Finset V) : ∃ φ : Module.Dual F V,
    ((A.card : ℝ) - 1) / Fintype.card F ≤ (slice φ A).card ∧
    (0 : V) ∉ slice φ A ∧
    (∀ u ∈ slice φ A, ∀ v ∈ slice φ A, u ≠ v → LinearIndependent F ![u, v]) ∧
    ∀ m, 3 ≤ m → HasCircuit F (slice φ A) m →
      ∃ lam : Fin m → F, (∀ i, lam i ≠ 0) ∧ ∑ i, lam i = 0 ∧
        ∃ x : Fin m → V, (∀ i, x i ∈ slice φ A) ∧ IsGenericSolution lam x := by
  have : Finite (Module.Dual F V) := Finite.of_injective (fun φ : Module.Dual F V => (φ : V → F))
    DFunLike.coe_injective
  have : Fintype (Module.Dual F V) := Fintype.ofFinite _
  have hq : 0 < Fintype.card F := Fintype.card_pos
  have hφ : ∃ φ : Module.Dual F V, (A.erase 0).card ≤ Fintype.card F * (slice φ A).card := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ φ : Module.Dual F V, Fintype.card F * (slice φ A).card <
        ∑ φ : Module.Dual F V, (A.erase 0).card :=
      sum_lt_sum_of_nonempty univ_nonempty fun φ _ => hcon φ
    have h2 : ∑ φ : Module.Dual F V, (slice φ A).card =
        ∑ v ∈ A, (univ.filter fun φ : Module.Dual F V => φ v = 1).card := by
      unfold slice
      simp_rw [card_filter]
      exact sum_comm
    have h3 : ∑ v ∈ A.erase 0, Fintype.card F *
        (univ.filter fun φ : Module.Dual F V => φ v = 1).card =
        (A.erase 0).card * Fintype.card (Module.Dual F V) := by
      rw [sum_congr rfl fun v hv => card_dual_fiber (F := F) (ne_of_mem_erase hv), sum_const,
        smul_eq_mul]
    have h4 : ∑ v ∈ A.erase 0, (univ.filter fun φ : Module.Dual F V => φ v = 1).card ≤
        ∑ v ∈ A, (univ.filter fun φ : Module.Dual F V => φ v = 1).card :=
      sum_le_sum_of_subset (erase_subset _ _)
    rw [← mul_sum, h2, sum_const, card_univ, smul_eq_mul] at h1
    rw [← mul_sum] at h3
    have h5 := Nat.mul_le_mul_left (Fintype.card F) h4
    rw [h3, mul_comm] at h5
    omega
  obtain ⟨φ, hφ⟩ := hφ
  refine ⟨φ, ?_, by simp [slice], ?_, ?_⟩
  · rw [div_le_iff₀ (by exact_mod_cast hq)]
    have h1 : A.card ≤ (A.erase 0).card + 1 := by
      have := pred_card_le_card_erase (a := (0 : V)) (s := A)
      omega
    have h2 : (A.card : ℝ) ≤ Fintype.card F * (slice φ A).card + 1 := by exact_mod_cast h1.trans (by omega)
    linarith
  · intro u hu v hv huv
    rw [LinearIndependent.pair_iff]
    exact fun s t h => slice_pair (mem_filter.1 hu).2 (mem_filter.1 hv).2 huv h
  · intro m _ h
    obtain ⟨lam, hlam, x, hx, hg⟩ := h.exists_generic
    refine ⟨lam, hlam, ?_, x, hx, hg⟩
    have := congrArg φ hg.1
    simpa [map_sum, fun i => (mem_filter.1 (hx i)).2] using this

/-! ### Greedy lower bound -/

/-- **Proposition 1.3.** For `n ≥ 1` and `k ≥ 1` there is a set of size at least
`q⁻¹ N ^ (1 / (2 k))`, `N = q ^ n`, without circuits of size at most `2 k + 1`, hence without
generic solutions of any equation in `2 k + 1` variables with nonzero coefficients. -/
theorem proposition_1_3 [Fintype F] {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∃ A : Finset (Fin n → F),
      (Fintype.card F : ℝ)⁻¹ * ((Fintype.card F : ℝ) ^ n) ^ (1 / (2 * k : ℝ)) ≤ A.card ∧
      (∀ m ≤ 2 * k + 1, ¬ HasCircuit F A m) ∧
      ∀ lam : Fin (2 * k + 1) → F, (∀ i, lam i ≠ 0) → ∀ x : Fin (2 * k + 1) → Fin n → F,
        (∀ i, x i ∈ A) → ¬ IsGenericSolution lam x := by
  let P : Finset (Fin n → F) → Prop := fun A =>
    ∀ D ⊆ A, D.card ≤ 2 * k + 1 → LinearIndepOn F id (D : Set (Fin n → F))
  obtain ⟨A, hA⟩ := (Set.toFinite {A | P A}).exists_maximal ⟨∅, by
    intro D hD _
    rw [subset_empty.1 hD]
    simp⟩
  have hPA : P A := hA.prop
  have hcirc : ∀ m ≤ 2 * k + 1, ¬ HasCircuit F A m := by
    rintro m hm ⟨C, hCA, rfl, hC⟩
    exact hC.1 (hPA C hCA hm)
  have hspan : ∀ v : Fin n → F, ∃ D ⊆ A, D.card ≤ 2 * k ∧ v ∈ Submodule.span F (D : Set (Fin n → F)) := by
    intro v
    by_cases hvA : v ∈ A
    · exact ⟨{v}, by simpa using hvA, by simp; omega, Submodule.subset_span (by simp)⟩
    have hnot : ¬ P (insert v A) := fun h => hvA (hA.le_of_ge h (subset_insert v A) (mem_insert_self v A))
    simp only [P] at hnot
    push Not at hnot
    obtain ⟨D, hDs, hDc, hD⟩ := hnot
    have hvD : v ∈ D := by
      by_contra hv
      exact hD (hPA D (fun u hu => (mem_insert.1 (hDs hu)).resolve_left fun h => hv (h ▸ hu)) hDc)
    have hsub : D.erase v ⊆ A := fun u hu =>
      (mem_insert.1 (hDs (mem_of_mem_erase hu))).resolve_left (ne_of_mem_erase hu)
    have hc : (D.erase v).card ≤ 2 * k := by rw [card_erase_of_mem hvD]; omega
    refine ⟨D.erase v, hsub, hc, ?_⟩
    by_contra hns
    refine hD ?_
    have := (hPA _ hsub (by omega)).id_insert hns
    rwa [← coe_insert, insert_erase hvD] at this
  have hAne : A.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    obtain ⟨D, hD, -, hv⟩ := hspan (fun _ => 1)
    rw [h, subset_empty] at hD
    simp only [hD, coe_empty, Submodule.span_empty, Submodule.mem_bot] at hv
    exact one_ne_zero (congrFun hv ⟨0, hn⟩)
  obtain ⟨a₀, ha₀⟩ := hAne
  have hsurj : Function.Surjective
      (fun p : Fin (2 * k) → A × F => ∑ i, (p i).2 • ((p i).1 : Fin n → F)) := by
    intro v
    obtain ⟨D, hDA, hDc, hv⟩ := hspan v
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hv
    let e := D.equivFin
    refine ⟨fun i => if h : (i : ℕ) < D.card then
      (⟨(e.symm ⟨i, h⟩ : Fin n → F), hDA (e.symm ⟨i, h⟩).2⟩, f (e.symm ⟨i, h⟩)) else (⟨a₀, ha₀⟩, 0), ?_⟩
    rw [← hf]
    have h1 : ∑ v ∈ D, f v • v = ∑ i : Fin D.card, f (e.symm i) • (e.symm i : Fin n → F) := by
      rw [← sum_coe_sort D, ← e.symm.sum_comp]
    rw [h1]
    have hemb : ∑ i : Fin D.card, f (e.symm i) • (e.symm i : Fin n → F) =
        ∑ i ∈ univ.map (Fin.castLEEmb hDc), (if h : (i : ℕ) < D.card then
          f (e.symm ⟨i, h⟩) • (e.symm ⟨i, h⟩ : Fin n → F) else 0) := by
      rw [sum_map]
      exact sum_congr rfl fun i _ => by simp
    rw [hemb]
    symm
    dsimp only
    rw [← sum_subset (subset_univ (univ.map (Fin.castLEEmb hDc)))]
    · refine sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    · intro i _ hi
      have : ¬ (i : ℕ) < D.card := fun h => hi (mem_map.2 ⟨⟨i, h⟩, mem_univ _, by ext; simp⟩)
      simp [this]
  have hcard := Fintype.card_le_of_surjective _ hsurj
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_coe] at hcard
  refine ⟨A, ?_, hcirc, fun lam hlam x hx hg => ?_⟩
  · have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
    have hc : ((Fintype.card F : ℝ) ^ n) ≤ ((A.card : ℝ) * Fintype.card F) ^ (2 * k) := by
      exact_mod_cast hcard
    have hk0 : (2 * k : ℕ) ≠ 0 := by omega
    have h1 := Real.rpow_le_rpow (by positivity) hc (by positivity : (0 : ℝ) ≤ ((2 * k : ℕ) : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by positivity) hk0] at h1
    rw [inv_mul_le_iff₀ hq]
    calc _ = ((Fintype.card F : ℝ) ^ n) ^ (((2 * k : ℕ) : ℝ)⁻¹) := by push_cast; rw [one_div]
      _ ≤ _ := h1
      _ = _ := mul_comm _ _
  · have := hg.hasCircuit hlam (by simp; omega) hx
    rw [Fintype.card_fin] at this
    exact hcirc _ le_rfl this

end FredericksonYepremyanOddAffine
