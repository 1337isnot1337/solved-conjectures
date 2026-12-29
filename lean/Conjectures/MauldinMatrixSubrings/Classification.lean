import Conjectures.MauldinMatrixSubrings.MatrixAlgebra
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The possible dimensions of analytic matrix rings

Assuming the gap theorem for analytic subrings of `ℝ × ℝ` with coordinatewise operations, the
dimension of an analytic ring of real two by two matrices is at most one, or is two, three or four.
-/

namespace MauldinMatrixSubrings

open Set MeasureTheory Filter Topology Metric Module
open scoped ENNReal NNReal

noncomputable section

instance : PolishSpace Mat := inferInstanceAs (PolishSpace (Fin 2 → Fin 2 → ℝ))

/-- The gap statement for coordinatewise rings in `ℝ^m`: positive dimension is at least one. -/
def Gap (m : ℕ) : Prop :=
  ∀ B : NonUnitalSubring (Fin m → ℝ), AnalyticSet (B : Set (Fin m → ℝ)) →
    0 < dimH (B : Set (Fin m → ℝ)) → 1 ≤ dimH (B : Set (Fin m → ℝ))

/-- The set `[0,1] ∪ {2,3,4}`. -/
def spec : Set ℝ≥0∞ := ENNReal.ofReal '' Icc 0 1 ∪ {2, 3, 4}

theorem mem_spec_of_le_one {x : ℝ≥0∞} (h : x ≤ 1) : x ∈ spec := by
  refine Or.inl ⟨x.toReal, ⟨ENNReal.toReal_nonneg, ?_⟩, ENNReal.ofReal_toReal
    (ne_top_of_le_ne_top ENNReal.one_ne_top h)⟩
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top h

theorem dimH_cpow_one {𝕜 : Type*} [RCLike 𝕜] (X : Set 𝕜) : dimH (cpow X 1) = dimH X := by
  have : cpow X 1 = (IsometryEquiv.funUnique (Fin 1) 𝕜).symm '' X := by
    ext x
    rw [← IsometryEquiv.preimage_symm, IsometryEquiv.symm_symm]
    simp only [cpow, mem_ofPred_eq, Fin.forall_fin_one]
    rfl
  rw [this, IsometryEquiv.dimH_image]

/-- The projection of a coordinatewise ring to one coordinate. -/
def proj (D : NonUnitalSubring (Fin 2 → ℝ)) (i : Fin 2) : NonUnitalSubring ℝ :=
  D.map (Pi.evalRingHom (fun _ => ℝ) i)

theorem mem_proj {D : NonUnitalSubring (Fin 2 → ℝ)} {i : Fin 2} {t : ℝ} :
    t ∈ proj D i ↔ ∃ x ∈ D, x i = t := NonUnitalSubring.mem_map

theorem analyticSet_proj {D : NonUnitalSubring (Fin 2 → ℝ)} (hD : AnalyticSet (D : Set (Fin 2 → ℝ)))
    (i : Fin 2) : AnalyticSet (proj D i : Set ℝ) := by
  have : (proj D i : Set ℝ) = (fun x : Fin 2 → ℝ => x i) '' D := by ext t; exact mem_proj
  rw [this]
  exact hD.image_of_continuous (continuous_apply i)

/-- If a coordinate projection is proper, the ring has dimension at most one. -/
theorem dimH_le_one_of_proper {D : NonUnitalSubring (Fin 2 → ℝ)}
    (hD : AnalyticSet (D : Set (Fin 2 → ℝ))) (i : Fin 2) (h : (proj D i : Set ℝ) ≠ univ) :
    dimH (D : Set (Fin 2 → ℝ)) ≤ 1 := by
  let L : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ (Equiv.swap 1 i)
  have h0 : dimH (cpow (proj D i : Set ℝ) 1) = 0 := by
    by_contra hne
    exact h (edgar_miller_real _ (analyticSet_proj hD i) (pos_iff_ne_zero.2 hne))
  have hsub : L '' D ⊆ cyl (cpow (proj D i : Set ℝ) 1) := by
    rintro _ ⟨x, hx, rfl⟩ j
    refine mem_proj.2 ⟨x, hx, ?_⟩
    have : j = 0 := Subsingleton.elim _ _
    subst this
    simp [Fin.tail, L, LinearEquiv.funCongrLeft, LinearMap.funLeft]
  calc dimH (D : Set (Fin 2 → ℝ)) = dimH (L '' D) := (dimH_image_inj L.toLinearMap L.injective _).symm
    _ ≤ _ := dimH_mono hsub
    _ ≤ _ := dimH_cyl_le _
    _ = 1 := by rw [h0, zero_add]

/-- The dimension of a coordinatewise ring in the plane is zero, one or two. -/
theorem dimH_diag (hgap : Gap 2) (D : NonUnitalSubring (Fin 2 → ℝ))
    (hD : AnalyticSet (D : Set (Fin 2 → ℝ))) (h1 : (1 : Fin 2 → ℝ) ∈ D)
    (hpos : 0 < dimH (D : Set (Fin 2 → ℝ))) :
    dimH (D : Set (Fin 2 → ℝ)) = 1 ∨ dimH (D : Set (Fin 2 → ℝ)) = 2 := by
  have hge := hgap D hD hpos
  by_cases hp0 : (proj D 0 : Set ℝ) = univ
  swap
  · exact Or.inl (le_antisymm (dimH_le_one_of_proper hD 0 hp0) hge)
  by_cases hp1 : (proj D 1 : Set ℝ) = univ
  swap
  · exact Or.inl (le_antisymm (dimH_le_one_of_proper hD 1 hp1) hge)
  have s0 : ∀ t, ∃ x ∈ D, x 0 = t := fun t => mem_proj.1 (by
    rw [← SetLike.mem_coe, hp0]; trivial)
  have s1 : ∀ t, ∃ x ∈ D, x 1 = t := fun t => mem_proj.1 (by
    rw [← SetLike.mem_coe, hp1]; trivial)
  by_cases hU : ∃ y, y ≠ 0 ∧ ![0, y] ∈ D
  · right
    obtain ⟨y, hy, hyD⟩ := hU
    have h2 : ∀ t, ![0, t] ∈ D := by
      intro t
      obtain ⟨x, hx, hxt⟩ := s1 (t / y)
      have := mul_mem hx hyD
      convert this using 1
      ext i; fin_cases i <;> simp [hxt, hy]
    have : (D : Set (Fin 2 → ℝ)) = univ := by
      refine eq_univ_of_forall fun x => ?_
      obtain ⟨z, hz, hzx⟩ := s0 (x 0)
      have := add_mem hz (h2 (x 1 - z 1))
      rw [SetLike.mem_coe]
      convert this using 1
      ext i; fin_cases i <;> simp [hzx]
    rw [this, Real.dimH_univ_pi_fin]; rfl
  · left
    push Not at hU
    have huniq : ∀ x ∈ D, ∀ y ∈ D, x 0 = y 0 → x 1 = y 1 := by
      intro x hx y hy hxy
      by_contra hne
      refine hU (x 1 - y 1) (sub_ne_zero.2 hne) ?_
      have := sub_mem hx hy
      convert this using 1
      ext i; fin_cases i <;> simp [hxy]
    choose g hgD hg using s0
    let f : ℝ →+* ℝ :=
      { toFun := fun t => g t 1
        map_one' := huniq _ (hgD 1) _ h1 (by simp [hg])
        map_mul' := fun s t => huniq _ (hgD _) _ (mul_mem (hgD s) (hgD t)) (by simp [hg])
        map_zero' := huniq _ (hgD 0) _ (zero_mem D) (by simp [hg])
        map_add' := fun s t => huniq _ (hgD _) _ (add_mem (hgD s) (hgD t)) (by simp [hg]) }
    have hf : f = RingHom.id ℝ := Subsingleton.elim _ _
    have hdiag : ∀ x ∈ D, x 1 = x 0 := fun x hx => by
      rw [huniq x hx (g (x 0)) (hgD _) (hg _).symm]
      exact congrArg (fun F : ℝ →+* ℝ => F (x 0)) hf
    refine le_antisymm ?_ hge
    let L : ℝ →ₗ[ℝ] (Fin 2 → ℝ) := LinearMap.pi fun _ => LinearMap.id
    calc _ ≤ dimH (L '' univ) := dimH_mono fun x hx => ⟨x 0, trivial, by
            ext i; fin_cases i
            · rfl
            · exact (hdiag x hx).symm⟩
      _ ≤ _ := dimH_image_linear_le L _
      _ = 1 := Real.dimH_univ

/-! ### Upper triangular rings -/

/-- An upper triangular matrix with given corner and diagonal. -/
def triL : (Fin 3 → ℝ) →ₗ[ℝ] Mat where
  toFun x := !![x 1, x 0; 0, x 2]
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' r x := by ext i j; fin_cases i <;> fin_cases j <;> simp

theorem triL_injective : Function.Injective triL := by
  intro x y h
  have h0 := congrFun (congrFun h 0) 1
  have h1 := congrFun (congrFun h 0) 0
  have h2 := congrFun (congrFun h 1) 1
  ext i; fin_cases i
  · simpa [triL] using h0
  · simpa [triL] using h1
  · simpa [triL] using h2

/-- The ring of diagonals of a ring of upper triangular matrices. -/
def diagRing (A : NonUnitalSubring Mat) (htri : ∀ a ∈ A, a 1 0 = 0) :
    NonUnitalSubring (Fin 2 → ℝ) where
  carrier := (fun a : Mat => fun i => a i i) '' A
  zero_mem' := ⟨0, zero_mem A, by ext; simp⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, add_mem ha hb, by ext; simp⟩
  neg_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨-a, neg_mem ha, by ext; simp⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    refine ⟨a * b, mul_mem ha hb, ?_⟩
    ext i; fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two, htri a ha, htri b hb]

/-- Finite sums of products of two subrings of the line. -/
def prodRing (S T : NonUnitalSubring ℝ) : NonUnitalSubring ℝ where
  carrier := ⋃ n : ℕ, (fun p : (Fin n → ℝ) × (Fin n → ℝ) => ∑ i, p.1 i * p.2 i) ''
    (cpow (S : Set ℝ) n ×ˢ cpow (T : Set ℝ) n)
  zero_mem' := mem_iUnion.2 ⟨0, (0, 0), ⟨fun i => i.elim0, fun i => i.elim0⟩, by simp⟩
  add_mem' := by
    rintro x y hx hy
    obtain ⟨n, ⟨p, q⟩, ⟨hp, hq⟩, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨k, ⟨p', q'⟩, ⟨hp', hq'⟩, rfl⟩ := mem_iUnion.1 hy
    refine mem_iUnion.2 ⟨n + k, (Fin.append p p', Fin.append q q'), ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa using hp i
      · simpa using hp' i
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa using hq i
      · simpa using hq' i
    · simp [Fin.sum_univ_add]
  neg_mem' := by
    rintro x hx
    obtain ⟨n, ⟨p, q⟩, ⟨hp, hq⟩, rfl⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨n, (-p, q), ⟨fun i => neg_mem (hp i), hq⟩, by simp⟩
  mul_mem' := by
    rintro x y hx hy
    obtain ⟨n, ⟨p, q⟩, ⟨hp, hq⟩, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨k, ⟨p', q'⟩, ⟨hp', hq'⟩, rfl⟩ := mem_iUnion.1 hy
    refine mem_iUnion.2 ⟨n * k, (fun i => p (finProdFinEquiv.symm i).1 * p' (finProdFinEquiv.symm i).2,
      fun i => q (finProdFinEquiv.symm i).1 * q' (finProdFinEquiv.symm i).2),
      ⟨fun i => mul_mem (hp _) (hp' _), fun i => mul_mem (hq _) (hq' _)⟩, ?_⟩
    simp only
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← finProdFinEquiv.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Equiv.symm_apply_apply]; ring

theorem mem_prodRing {S T : NonUnitalSubring ℝ} {x : ℝ} : x ∈ prodRing S T ↔
    ∃ n : ℕ, ∃ p q : Fin n → ℝ, (∀ i, p i ∈ S) ∧ (∀ i, q i ∈ T) ∧ ∑ i, p i * q i = x := by
  refine mem_iUnion.trans (exists_congr fun n => ⟨?_, ?_⟩)
  · rintro ⟨⟨p, q⟩, ⟨hp, hq⟩, h⟩; exact ⟨p, q, hp, hq, h⟩
  · rintro ⟨p, q, hp, hq, h⟩; exact ⟨(p, q), ⟨hp, hq⟩, h⟩

theorem analyticSet_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    [T2Space Y] {s : Set X} {t : Set Y} (hs : AnalyticSet s) (ht : AnalyticSet t) :
    AnalyticSet (s ×ˢ t) := by
  rcases analyticSet_iff_exists_polishSpace_range.1 hs with ⟨α, _, _, f, hf, rfl⟩
  rcases analyticSet_iff_exists_polishSpace_range.1 ht with ⟨β, _, _, g, hg, rfl⟩
  rw [← range_prodMap]
  exact analyticSet_range_of_polishSpace (hf.prodMap hg)

theorem analyticSet_prodRing {S T : NonUnitalSubring ℝ} (hS : AnalyticSet (S : Set ℝ))
    (hT : AnalyticSet (T : Set ℝ)) : AnalyticSet (prodRing S T : Set ℝ) := by
  refine AnalyticSet.iUnion fun n => AnalyticSet.image_of_continuous
    (analyticSet_prod (analyticSet_cpow hS n) (analyticSet_cpow hT n)) (by fun_prop)

theorem triangular (hgap : Gap 2) (A : NonUnitalSubring Mat) (hA : AnalyticSet (A : Set Mat))
    (h1 : (1 : Mat) ∈ A) (htri : ∀ a ∈ A, a 1 0 = 0) : matDim (A : Set Mat) ∈ spec := by
  set D := diagRing A htri with hDdef
  have hmemD : ∀ a ∈ A, (fun i => a i i) ∈ D := fun a ha => ⟨a, ha, rfl⟩
  have hD : AnalyticSet (D : Set (Fin 2 → ℝ)) := hA.image_of_continuous (by fun_prop)
  have h1D : (1 : Fin 2 → ℝ) ∈ D := ⟨1, h1, by ext; simp⟩
  -- coordinates
  set T : Set (Fin 3 → ℝ) := triL ⁻¹' A with hT
  have hAT : (A : Set Mat) = triL '' T := by
    refine (image_preimage_eq_of_subset fun a ha => ⟨![a 0 1, a 0 0, a 1 1], ?_⟩).symm
    ext i j; fin_cases i <;> fin_cases j <;> simp [triL, htri a ha]
  have hdim : matDim (A : Set Mat) = dimH T := by rw [hAT]; exact matDim_image _ triL_injective _
  have hTD : T ⊆ cyl (D : Set (Fin 2 → ℝ)) := fun x hx => ⟨triL x, hx, by
    ext i; fin_cases i <;> simp [triL, Fin.tail]⟩
  rcases eq_or_ne (dimH (D : Set (Fin 2 → ℝ))) 0 with h0 | h0
  · refine mem_spec_of_le_one ?_
    rw [hdim]
    exact (dimH_mono hTD).trans ((dimH_cyl_le _).trans (by rw [h0, zero_add]))
  have hDd := dimH_diag hgap D hD h1D (pos_iff_ne_zero.2 h0)
  -- the two projections generate the line
  have hR : (prodRing (proj D 0) (proj D 1) : Set ℝ) = univ := by
    refine edgar_miller_real (k := 2) _ (analyticSet_prodRing (analyticSet_proj hD 0)
      (analyticSet_proj hD 1)) ((pos_iff_ne_zero.2 h0).trans_le (dimH_mono fun x hx i => ?_))
    refine mem_prodRing.2 ?_
    fin_cases i
    · exact ⟨1, fun _ => x 0, fun _ => 1, fun _ => mem_proj.2 ⟨x, hx, rfl⟩,
        fun _ => mem_proj.2 ⟨1, h1D, rfl⟩, by simp⟩
    · exact ⟨1, fun _ => 1, fun _ => x 1, fun _ => mem_proj.2 ⟨1, h1D, rfl⟩,
        fun _ => mem_proj.2 ⟨x, hx, rfl⟩, by simp⟩
  by_cases hU : ∃ u : ℝ, u ≠ 0 ∧ !![0, u; 0, 0] ∈ A
  · -- the whole corner belongs to the ring
    obtain ⟨u, hu, huA⟩ := hU
    have hmul : ∀ v, !![0, v; 0, 0] ∈ A → ∀ s ∈ proj D 0, ∀ t ∈ proj D 1,
        !![0, s * t * v; 0, 0] ∈ A := by
      rintro v hv s hs t ht
      obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := mem_proj.1 hs
      obtain ⟨_, ⟨b, hb, rfl⟩, rfl⟩ := mem_proj.1 ht
      convert mul_mem (mul_mem ha hv) hb using 1
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, htri a ha, htri b hb]; ring
    have hall : ∀ v, !![0, v; 0, 0] ∈ A := by
      intro v
      have hv : v / u ∈ prodRing (proj D 0) (proj D 1) := by
        rw [← SetLike.mem_coe, hR]; trivial
      obtain ⟨n, p, q, hp, hq, hs⟩ := mem_prodRing.1 hv
      have := sum_mem (fun i (_ : i ∈ Finset.univ) => hmul u huA (p i) (hp i) (q i) (hq i))
      convert this using 1
      ext i j
      rw [Matrix.sum_apply]
      fin_cases i <;> fin_cases j <;> simp
      rw [← Finset.sum_mul, hs, div_mul_cancel₀ _ hu]
    have hcyl : T = cyl (D : Set (Fin 2 → ℝ)) := by
      refine hTD.antisymm fun x hx => ?_
      obtain ⟨a, ha, hax⟩ := hx
      have e0 : a 0 0 = x 1 := congrFun hax 0
      have e1 : a 1 1 = x 2 := congrFun hax 1
      have := add_mem ha (hall (x 0 - a 0 1))
      rw [hT, mem_preimage, SetLike.mem_coe]
      convert this using 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [triL, e0, e1, htri a ha]
    rw [hdim, hcyl, dimH_cyl hD ⟨1, h1D⟩]
    right
    rcases hDd with h | h <;> rw [h]
    · left; norm_num
    · right; left; norm_num
  · push Not at hU
    -- the diagonal determines the matrix
    have hcomm : ∀ a ∈ A, ∀ b ∈ A, a 0 0 * b 0 1 + a 0 1 * b 1 1 = b 0 0 * a 0 1 + b 0 1 * a 1 1 := by
      intro a ha b hb
      by_contra hne
      refine hU _ (sub_ne_zero.2 hne) ?_
      convert sub_mem (mul_mem ha hb) (mul_mem hb ha) using 1
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, htri a ha, htri b hb] <;> ring
    -- in both cases the corner is a fixed multiple of the difference of the diagonal entries
    obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, ∀ b ∈ A, b 0 1 = κ * (b 0 0 - b 1 1) := by
      by_cases hsc : ∃ a ∈ A, a 0 0 ≠ a 1 1
      · obtain ⟨a, ha, hne⟩ := hsc
        have hne' := sub_ne_zero.2 hne
        refine ⟨a 0 1 / (a 0 0 - a 1 1), fun b hb => ?_⟩
        field_simp
        linear_combination hcomm a ha b hb
      · push Not at hsc
        refine ⟨0, fun b hb => ?_⟩
        rw [zero_mul]
        have hproj : proj D 0 = proj D 1 := by
          ext t
          constructor <;> intro ht <;> obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := mem_proj.1 ht
          · exact mem_proj.2 ⟨_, hmemD a ha, (hsc a ha).symm⟩
          · exact mem_proj.2 ⟨_, hmemD a ha, hsc a ha⟩
        have hS : ∀ t, ∃ a ∈ A, a 0 0 = t := by
          intro t
          have ht : t ∈ prodRing (proj D 0) (proj D 1) := by rw [← SetLike.mem_coe, hR]; trivial
          obtain ⟨n, p, q, hp, hq, hs⟩ := mem_prodRing.1 ht
          have : t ∈ proj D 0 := by
            rw [← hs]; exact sum_mem fun i _ => mul_mem (hp i) (hproj ▸ hq i)
          obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := mem_proj.1 this
          exact ⟨a, ha, rfl⟩
        have huniq : ∀ a ∈ A, ∀ b ∈ A, a 0 0 = b 0 0 → a 0 1 = b 0 1 := by
          intro a ha b hb hab
          by_contra hne
          refine hU _ (sub_ne_zero.2 hne) ?_
          convert sub_mem ha hb using 1
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [htri a ha, htri b hb, hab, ← hsc a ha, ← hsc b hb]
        choose g hgA hg using hS
        let f : ℝ →+ ℝ := AddMonoidHom.mk' (fun t => g t 0 1) fun s t =>
          huniq _ (hgA _) _ (add_mem (hgA s) (hgA t)) (by simp [hg])
        have himg : ∀ O : Set ℝ, (fun t => g t 0 1) ⁻¹' O =
            (fun a : Mat => a 0 0) '' ((A : Set Mat) ∩ (fun a : Mat => a 0 1) ⁻¹' O) := by
          intro O; ext t; constructor
          · exact fun ht => ⟨g t, ⟨hgA t, ht⟩, hg t⟩
          · rintro ⟨a, ⟨ha, haO⟩, rfl⟩
            rw [mem_preimage, huniq _ (hgA _) a ha (hg _)]; exact haO
        have hent : ∀ i j, Continuous fun a : Mat => a i j := fun i j => by fun_prop
        have han : ∀ O : Set ℝ, MeasurableSet O → AnalyticSet ((fun t => g t 0 1) ⁻¹' O) := by
          intro O hO
          rw [himg]
          exact (analyticSet_inter hA (hO.analyticSet.preimage (hent 0 1))).image_of_continuous
            (hent 0 0)
        have hmeas : Measurable f := fun O hO =>
          (han O hO).measurableSet_of_compl (by rw [← preimage_compl]; exact han _ hO.compl)
        have hcont : Continuous f :=
          MeasureTheory.Measure.AddMonoidHom.continuous_of_measurable f hmeas
        have hf1 : f 1 = 0 := by
          have : g 1 0 1 = (1 : Mat) 0 1 := huniq _ (hgA 1) 1 h1 (by simp [hg])
          exact this.trans (by simp)
        have h2 : f (b 0 0 • (1 : ℝ)) = b 0 0 • f 1 := map_real_smul f hcont _ _
        rw [hf1, smul_zero, smul_eq_mul, mul_one] at h2
        rw [← h2]
        exact huniq b hb _ (hgA _) (hg _).symm
    let L : (Fin 2 → ℝ) →ₗ[ℝ] Mat :=
      { toFun := fun x => !![x 0, κ * (x 0 - x 1); 0, x 1]
        map_add' := fun x y => by
          ext i j; fin_cases i <;> fin_cases j <;> simp; ring
        map_smul' := fun r x => by
          ext i j; fin_cases i <;> fin_cases j <;> simp; ring }
    have hL : Function.Injective L := fun x y h => by
      ext i; fin_cases i
      · simpa [L] using congrFun (congrFun h 0) 0
      · simpa [L] using congrFun (congrFun h 1) 1
    have hAL : (A : Set Mat) = L '' D := by
      have : ∀ a ∈ A, L (fun i => a i i) = a := fun a ha => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [L, htri a ha, hκ a ha]
      ext a; constructor
      · exact fun ha => ⟨_, hmemD a ha, this a ha⟩
      · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; rw [this b hb]; exact hb
    rw [hAL, matDim_image L hL]
    rcases hDd with h | h
    · exact mem_spec_of_le_one h.le
    · rw [h]; right; left; rfl

/-- Rings with a common real eigenvector. -/
theorem commonLine (hgap : Gap 2) (A : NonUnitalSubring Mat) (hA : AnalyticSet (A : Set Mat))
    (h1 : (1 : Mat) ∈ A) {x y : ℝ} (hxy : x ≠ 0 ∨ y ≠ 0) (h : CommonEigen (A : Set Mat) x y) :
    matDim (A : Set Mat) ∈ spec := by
  have hN : x ^ 2 + y ^ 2 ≠ 0 := by rcases hxy with h | h <;> positivity
  set P : Mat := !![x, -y; y, x] with hP
  set Q : Mat := (x ^ 2 + y ^ 2)⁻¹ • !![x, y; -y, x] with hQ
  have hPQ : P * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hP, hQ, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> ring
  have hQP : Q * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hP, hQ, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> ring
  let Φ : Mat ≃ₗ[ℝ] Mat :=
    { toFun := fun b => P * b * Q
      invFun := fun b => Q * b * P
      map_add' := fun a b => by rw [mul_add, add_mul]
      map_smul' := fun r a => by simp
      left_inv := fun a => by
        change Q * (P * a * Q) * P = a
        rw [show Q * (P * a * Q) * P = (Q * P) * a * (Q * P) by simp only [mul_assoc], hQP]; simp
      right_inv := fun a => by
        change P * (Q * a * P) * Q = a
        rw [show P * (Q * a * P) * Q = (P * Q) * a * (P * Q) by simp only [mul_assoc], hPQ]; simp }
  let φ : Mat →ₙ+* Mat :=
    { toFun := Φ
      map_mul' := fun a b => by
        change P * (a * b) * Q = P * a * Q * (P * b * Q)
        rw [show P * a * Q * (P * b * Q) = P * a * (Q * P) * b * Q by simp only [mul_assoc], hQP]
        simp only [mul_assoc, one_mul]
      map_zero' := map_zero Φ
      map_add' := map_add Φ }
  have hcoe : (A.comap φ : Set Mat) = Φ ⁻¹' A := rfl
  have hdim : matDim (A.comap φ : Set Mat) = matDim (A : Set Mat) := by
    rw [hcoe, ← matDim_image_mat Φ, image_preimage_eq _ Φ.surjective]
  have hΦ : Continuous Φ := by change Continuous fun b => P * b * Q; fun_prop
  rw [← hdim]
  refine triangular hgap _ (hcoe ▸ hA.preimage hΦ) ?_ fun b hb => ?_
  · change P * 1 * Q ∈ A
    rwa [mul_one, hPQ]
  · have hb' : P * b * Q ∈ A := hb
    have e : b = Q * (P * b * Q) * P := (Φ.left_inv b).symm
    set a := P * b * Q
    have := h a hb'
    rw [e]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    simp [hP, hQ]
    linear_combination (-(x ^ 2 + y ^ 2)⁻¹) * this

/-- Rings inside a copy of the complex numbers. -/
theorem complexCase (A : NonUnitalSubring Mat) (hA : AnalyticSet (A : Set Mat)) {J : Mat}
    (hJ : J * J = -1) (h : ∀ a ∈ A, ∃ x y : ℝ, a = x • (1 : Mat) + y • J) :
    matDim (A : Set Mat) ∈ spec := by
  let L := Complex.liftAux J hJ
  have hL : ∀ z : ℂ, L z = z.re • (1 : Mat) + z.im • J := fun z => by
    rw [Complex.liftAux_apply, Algebra.algebraMap_eq_smul_one]
  have hinj : Function.Injective L := (L : ℂ →+* Mat).injective
  have hAL : (A : Set Mat) = L '' (L ⁻¹' A) := by
    refine (image_preimage_eq_of_subset fun a ha => ?_).symm
    obtain ⟨x, y, rfl⟩ := h a ha
    exact ⟨⟨x, y⟩, hL _⟩
  have hcont : Continuous L := by
    have : (L : ℂ → Mat) = fun z => z.re • (1 : Mat) + z.im • J := funext hL
    rw [this]; fun_prop
  let E : NonUnitalSubring ℂ := A.comap (L : ℂ →+* Mat)
  have hE : (E : Set ℂ) = L ⁻¹' A := rfl
  have hdim : matDim (A : Set Mat) = dimH (E : Set ℂ) := by
    rw [hAL]; exact matDim_image L.toLinearMap hinj _
  rcases eq_or_ne (dimH (E : Set ℂ)) 0 with h0 | h0
  · rw [hdim, h0]; exact mem_spec_of_le_one zero_le
  rcases edgar_miller_complex E (hA.preimage hcont) (k := 1)
    (by rw [dimH_cpow_one]; exact pos_iff_ne_zero.2 h0) with h1 | h1
  · refine mem_spec_of_le_one (le_of_eq ?_)
    rw [hdim, h1, ← image_univ]
    exact (Complex.isometry_ofReal.dimH_image univ).trans Real.dimH_univ
  · rw [hdim, h1, Real.dimH_univ_eq_finrank, Complex.finrank_real_complex]
    right; left; rfl

/-- The trace functionals which send the ring into its scalar part. -/
theorem trace_scalar (X b c e : Mat) : (X * b - b * X) * (c * e - e * c) +
    (c * e - e * c) * (X * b - b * X) =
      ((X * b - b * X) * (c * e - e * c)).trace • (1 : Mat) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace] <;> ring

/-- Rings spanning the full matrix algebra. -/
theorem fullCase (A : NonUnitalSubring Mat) (hA : AnalyticSet (A : Set Mat))
    (hspan : Submodule.span ℝ (A : Set Mat) = ⊤) : matDim (A : Set Mat) ∈ spec := by
  let σ : ℝ →ₙ+* Mat := (algebraMap ℝ Mat : ℝ →ₙ+* Mat)
  have hσ : ∀ z, σ z = z • (1 : Mat) := fun z => Algebra.algebraMap_eq_smul_one z
  let Z : NonUnitalSubring ℝ := A.comap σ
  have hZ : ∀ z, z ∈ Z ↔ z • (1 : Mat) ∈ A := fun z => by rw [← hσ]; rfl
  have hZa : AnalyticSet (Z : Set ℝ) := by
    have : (Z : Set ℝ) = (fun z : ℝ => z • (1 : Mat)) ⁻¹' A := by ext z; exact hZ z
    rw [this]; exact hA.preimage (by fun_prop)
  by_cases hZu : (Z : Set ℝ) = univ
  · have hsm : ∀ (r : ℝ), ∀ a ∈ A, r • a ∈ A := fun r a ha => by
      have hr : r • (1 : Mat) ∈ A := (hZ r).1 (by rw [← SetLike.mem_coe, hZu]; trivial)
      simpa using mul_mem hr ha
    have : (A : Set Mat) = univ := eq_univ_of_forall fun a => by
      have ha : a ∈ Submodule.span ℝ (A : Set Mat) := by rw [hspan]; trivial
      induction ha using Submodule.span_induction with
      | mem x hx => exact hx
      | zero => exact zero_mem A
      | add x y _ _ hx hy => exact add_mem hx hy
      | smul r x _ hx => exact hsm r x hx
    rw [this, matDim_univ]; right; right; right; rfl
  · -- a finite spanning set
    obtain ⟨t, htA, ht⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℝ) (A : Set Mat)).1
      (IsNoetherian.noetherian _)
    rw [hspan] at ht
    let ι := {x // x ∈ t} × {x // x ∈ t} × {x // x ∈ t} × {x // x ∈ t}
    let ev : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    let fn : Mat → Mat → Mat → Mat → ℝ := fun X b c e =>
      ((X * b - b * X) * (c * e - e * c)).trace
    let Λ : Mat →ₗ[ℝ] (Fin (Fintype.card ι) → ℝ) :=
      { toFun := fun X i => fn (X * (ev i).1) (ev i).2.1 (ev i).2.2.1 (ev i).2.2.2
        map_add' := fun X Y => by
          funext i; simp only [fn, Pi.add_apply, ← Matrix.trace_add]; congr 1; noncomm_ring
        map_smul' := fun r X => by
          funext i
          simp only [fn, Pi.smul_apply, RingHom.id_apply, ← Matrix.trace_smul, smul_mul_assoc,
            mul_smul_comm, smul_sub, sub_mul] }
    have hZΛ : Λ '' A ⊆ cpow (Z : Set ℝ) (Fintype.card ι) := by
      rintro _ ⟨X, hX, rfl⟩ i
      have m1 := htA (ev i).1.2
      have m2 := htA (ev i).2.1.2
      have m3 := htA (ev i).2.2.1.2
      have m4 := htA (ev i).2.2.2.2
      refine (hZ _).2 ?_
      change fn _ _ _ _ • (1 : Mat) ∈ A
      rw [← trace_scalar]
      have k1 := sub_mem (mul_mem (mul_mem hX m1) m2) (mul_mem m2 (mul_mem hX m1))
      have k2 := sub_mem (mul_mem m3 m4) (mul_mem m4 m3)
      exact add_mem (mul_mem k1 k2) (mul_mem k2 k1)
    have hinj : Function.Injective Λ := by
      refine (injective_iff_map_eq_zero Λ).2 fun X hX => ?_
      have hsp : ∀ (g : Mat →ₗ[ℝ] ℝ), (∀ x ∈ t, g x = 0) → ∀ x, g x = 0 := fun g hg x => by
        have hx : x ∈ Submodule.span ℝ (t : Set Mat) := by rw [← ht]; trivial
        exact (Submodule.span_le (p := LinearMap.ker g)).2 (fun y hy => hg y hy) hx
      have e1 : ∀ z ∈ t, ∀ b ∈ t, ∀ c ∈ t, ∀ e ∈ t, fn (X * z) b c e = 0 := by
        intro z hz b hb c hc e he
        have := congrFun hX (ev.symm (⟨z, hz⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨e, he⟩))
        simpa [Λ] using this
      have e2 : ∀ z b c e, fn (X * z) b c e = 0 := by
        have k1 : ∀ z ∈ t, ∀ b ∈ t, ∀ c ∈ t, ∀ e, fn (X * z) b c e = 0 := fun z hz b hb c hc =>
          hsp { toFun := fun e => fn (X * z) b c e
                map_add' := fun x y => by
                  simp only [fn, ← Matrix.trace_add]; congr 1; noncomm_ring
                map_smul' := fun r x => by
                  simp only [fn, RingHom.id_apply, ← Matrix.trace_smul, smul_mul_assoc,
                    mul_smul_comm, ← smul_sub] } (e1 z hz b hb c hc)
        have k2 : ∀ z ∈ t, ∀ b ∈ t, ∀ c e, fn (X * z) b c e = 0 := fun z hz b hb c e =>
          hsp { toFun := fun c => fn (X * z) b c e
                map_add' := fun x y => by
                  simp only [fn, ← Matrix.trace_add]; congr 1; noncomm_ring
                map_smul' := fun r x => by
                  simp only [fn, RingHom.id_apply, ← Matrix.trace_smul, smul_mul_assoc,
                    mul_smul_comm, ← smul_sub] } (fun c hc => k1 z hz b hb c hc e) c
        have k3 : ∀ z ∈ t, ∀ b c e, fn (X * z) b c e = 0 := fun z hz b c e =>
          hsp { toFun := fun b => fn (X * z) b c e
                map_add' := fun x y => by
                  simp only [fn, ← Matrix.trace_add]; congr 1; noncomm_ring
                map_smul' := fun r x => by
                  simp only [fn, RingHom.id_apply, ← Matrix.trace_smul, smul_mul_assoc,
                    mul_smul_comm, ← smul_sub] } (fun b hb => k2 z hz b hb c e) b
        exact fun z b c e =>
          hsp { toFun := fun z => fn (X * z) b c e
                map_add' := fun x y => by
                  simp only [fn, ← Matrix.trace_add]; congr 1; noncomm_ring
                map_smul' := fun r x => by
                  simp only [fn, RingHom.id_apply, ← Matrix.trace_smul, smul_mul_assoc,
                    mul_smul_comm, ← smul_sub] } (fun z hz => k3 z hz b c e) z
      have key : ∀ z : Mat, (X * z) 0 1 = 0 ∧ (X * z) 1 0 = 0 := fun z => by
        have q1 := e2 z !![0, 1; 0, 0] !![1, 0; 0, 0] !![0, 1; 0, 0]
        have q2 := e2 z !![1, 0; 0, 0] !![1, 0; 0, 0] !![0, 1; 0, 0]
        have q3 := e2 z !![1, 0; 0, 0] !![1, 0; 0, 0] !![0, 0; 1, 0]
        simp [fn, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] at q1 q2 q3
        constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
      have r1 := key 1
      have r2 := key !![0, 1; 1, 0]
      simp [Matrix.mul_apply, Fin.sum_univ_two] at r1 r2
      ext i j; fin_cases i <;> fin_cases j <;> simp [r1, r2]
    have h0 : dimH (cpow (Z : Set ℝ) (Fintype.card ι)) = 0 := by
      by_contra hne
      exact hZu (edgar_miller_real Z hZa (pos_iff_ne_zero.2 hne))
    refine mem_spec_of_le_one ?_
    rw [matDim_eq Λ hinj]
    exact (dimH_mono hZΛ).trans (h0.le.trans zero_le_one)

/-- Analytic matrix rings have dimension in `[0,1] ∪ {2,3,4}`, given the gap theorem in the plane. -/
theorem matDim_mem_spec (hgap : Gap 2) (A : NonUnitalSubring Mat) (hA : AnalyticSet (A : Set Mat)) :
    matDim (A : Set Mat) ∈ spec := by
  rw [← matDim_adj]
  have hA' := analyticSet_adj hA
  rcases trichotomy (adj A) (one_mem_adj A) with ⟨x, y, hxy, h⟩ | h | ⟨J, hJ, h⟩
  · exact commonLine hgap _ hA' (one_mem_adj A) hxy h
  · exact fullCase _ hA' h
  · exact complexCase _ hA' hJ h

end

end MauldinMatrixSubrings
