import Conjectures.PureOTypeFive.Restriction
import Conjectures.PureOTypeFive.Triangle
import Conjectures.ZanelloLevelInterval.Points

/-!
# Points on parallel lines and forms of a given degree

Let `s : ℕ → K` be injective. To a pair `(x, y)` of natural numbers belongs the point
`(s x, s y, 1)`. If the lines `y = const` that meet a finite set `B` of pairs can be numbered by
distinct `π y` so that line `y` contains at most `d + 1 - π y` members of `B`, then forms of degree
`d` take arbitrary values at the points of `B` (`exists_form`).
-/

namespace PureOTypeFive

open MvPolynomial Module ZanelloLevelInterval

variable {K : Type*} [Field K] (s : ℕ → K)

/-- The point of a pair. -/
def pnt (p : ℕ × ℕ) : Fin 3 → K := ![s p.1, s p.2, 1]

/-- A linear form that vanishes on the points with first coordinate `s x`. -/
noncomputable def colForm (x : ℕ) : MvPolynomial (Fin 3) K := X 0 - C (s x) * X 2

/-- A linear form that vanishes on the points with second coordinate `s y`. -/
noncomputable def rowForm (y : ℕ) : MvPolynomial (Fin 3) K := X 1 - C (s y) * X 2

theorem colForm_mem (x : ℕ) : colForm s x ∈ Pol (Fin 3) K 1 :=
  Submodule.sub_mem _ (isHomogeneous_X K 0) (isHomogeneous_C_mul_X _ _)

theorem rowForm_mem (x : ℕ) : rowForm s x ∈ Pol (Fin 3) K 1 :=
  Submodule.sub_mem _ (isHomogeneous_X K 1) (isHomogeneous_C_mul_X _ _)

@[simp] theorem eval_colForm (x : ℕ) (p : ℕ × ℕ) :
    eval (pnt s p) (colForm s x) = s p.1 - s x := by simp [colForm, pnt]

@[simp] theorem eval_rowForm (y : ℕ) (p : ℕ × ℕ) :
    eval (pnt s p) (rowForm s y) = s p.2 - s y := by simp [rowForm, pnt]

@[simp] theorem eval_X2 (p : ℕ × ℕ) : eval (pnt s p) (X 2 : MvPolynomial (Fin 3) K) = 1 := by
  simp [pnt]

theorem prod_mem_pol {ι : Type*} (I : Finset ι) (f : ι → MvPolynomial (Fin 3) K)
    (h : ∀ i, f i ∈ Pol (Fin 3) K 1) : ∏ i ∈ I, f i ∈ Pol (Fin 3) K I.card := by
  have := IsHomogeneous.prod I f (fun _ => 1) fun i _ => h i
  simpa using this

theorem X2_pow_mem (r : ℕ) : (X 2 : MvPolynomial (Fin 3) K) ^ r ∈ Pol (Fin 3) K r :=
  isHomogeneous_X_pow _ _

/-- The lines that meet `B` are numbered so that forms of degree `d` separate the points of `B`. -/
structure Sparse (B : Finset (ℕ × ℕ)) (π : ℕ → ℕ) (d : ℕ) : Prop where
  inj : ∀ p ∈ B, ∀ q ∈ B, π p.2 = π q.2 → p.2 = q.2
  card_le : ∀ p ∈ B, (B.filter fun q => q.2 = p.2).card + π p.2 ≤ d + 1

theorem Sparse.mono {B : Finset (ℕ × ℕ)} {π : ℕ → ℕ} {d d' : ℕ} (h : Sparse B π d) (hd : d ≤ d') :
    Sparse B π d' := ⟨h.inj, fun p hp => (h.card_le p hp).trans (by omega)⟩

variable {s} (hs : Function.Injective s)
include hs

/-- A combination of values at sparse points that vanishes on all forms of degree `d` is zero. -/
theorem Sparse.eq_zero {B : Finset (ℕ × ℕ)} {π : ℕ → ℕ} {d : ℕ} (h : Sparse B π d)
    (w : ℕ × ℕ → K) (hw : ∀ g ∈ Pol (Fin 3) K d, ∑ p ∈ B, w p * eval (pnt s p) g = 0) :
    ∀ p ∈ B, w p = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨p1, hp1, hwp1⟩ := hcon
  obtain ⟨p0, hp0, hmax⟩ := Finset.exists_max_image (B.filter fun p => w p ≠ 0) (fun p => π p.2)
    ⟨p1, Finset.mem_filter.2 ⟨hp1, hwp1⟩⟩
  obtain ⟨hB0, hw0⟩ := Finset.mem_filter.1 hp0
  set Y := (B.image Prod.snd).filter fun y => π y < π p0.2
  set Z := (B.filter fun q => q.2 = p0.2).erase p0
  have hY : Y.card ≤ π p0.2 := by
    rw [← Finset.card_range (π p0.2)]
    refine Finset.card_le_card_of_injOn π (fun y hy => ?_) fun y hy y' hy' hyy => ?_
    · exact Finset.mem_coe.2 (Finset.mem_range.2 (Finset.mem_filter.1 hy).2)
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hy).1
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hy').1
      exact h.inj q hq q' hq' hyy
  have hp0' : p0 ∈ B.filter fun q => q.2 = p0.2 := Finset.mem_filter.2 ⟨hB0, rfl⟩
  have hZ : Z.card + 1 = (B.filter fun q => q.2 = p0.2).card := Finset.card_erase_add_one hp0'
  have hc := h.card_le p0 hB0
  set g : MvPolynomial (Fin 3) K := (∏ y ∈ Y, rowForm s y) * (∏ q ∈ Z, colForm s q.1) *
    X 2 ^ (d - Y.card - Z.card)
  have hg : g ∈ Pol (Fin 3) K d := by
    have := ((prod_mem_pol Y _ (rowForm_mem s)).mul
      (prod_mem_pol Z (fun q => colForm s q.1) fun q => colForm_mem s q.1)).mul
        (X2_pow_mem (K := K) (d - Y.card - Z.card))
    rwa [show Y.card + Z.card + (d - Y.card - Z.card) = d by omega] at this
  have hval : ∀ p, eval (pnt s p) g = (∏ y ∈ Y, (s p.2 - s y)) * ∏ q ∈ Z, (s p.1 - s q.1) := by
    intro p
    simp only [g, map_mul, map_prod, map_pow, eval_rowForm, eval_colForm, eval_X2, one_pow, mul_one]
  have h1 := hw g hg
  rw [Finset.sum_eq_single_of_mem p0 hB0 fun p hp hpne => ?_, hval] at h1
  · refine mul_ne_zero hw0 (mul_ne_zero ?_ ?_) h1
    · refine Finset.prod_ne_zero_iff.2 fun y hy h2 => ?_
      have h3 := (Finset.mem_filter.1 hy).2
      rw [hs (sub_eq_zero.1 h2)] at h3
      exact lt_irrefl _ h3
    · refine Finset.prod_ne_zero_iff.2 fun q hq h2 => ?_
      obtain ⟨h3, h4⟩ := Finset.mem_erase.1 hq
      exact h3 (Prod.ext (hs (sub_eq_zero.1 h2)).symm (Finset.mem_filter.1 h4).2)
  · by_cases hwp : w p = 0
    · rw [hwp, zero_mul]
    · have h2 := hmax p (Finset.mem_filter.2 ⟨hp, hwp⟩)
      rw [hval]
      rcases eq_or_lt_of_le h2 with h3 | h3
      · have h4 := h.inj p hp p0 hB0 h3
        have h5 : p ∈ Z := Finset.mem_erase.2 ⟨hpne, Finset.mem_filter.2 ⟨hp, h4⟩⟩
        rw [Finset.prod_eq_zero h5 (sub_self (s p.1)), mul_zero, mul_zero]
      · have h5 : p.2 ∈ Y := Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hp, h3⟩
        rw [Finset.prod_eq_zero h5 (sub_self (s p.2)), zero_mul, mul_zero]

/-- The values of forms of degree `d` at the points of `B`. -/
theorem Sparse.surjective {B : Finset (ℕ × ℕ)} {π : ℕ → ℕ} {d : ℕ} (h : Sparse B π d) :
    Function.Surjective (LinearMap.pi fun p : B =>
      (aeval (pnt s p.1) : MvPolynomial (Fin 3) K →ₐ[K] K).toLinearMap ∘ₗ
        (Pol (Fin 3) K d).subtype) := by
  classical
  set L := LinearMap.pi fun p : B =>
      (aeval (pnt s p.1) : MvPolynomial (Fin 3) K →ₐ[K] K).toLinearMap ∘ₗ
        (Pol (Fin 3) K d).subtype
  rw [← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨φ, hφ, hle⟩ := (LinearMap.range L).exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hne)
  refine hφ (LinearMap.pi_ext' fun p => LinearMap.ext_ring ?_)
  have h1 : ∀ f : B → K, φ f = ∑ p : B, φ (Pi.single p 1) * f p := fun f => by
    conv_lhs => rw [← Finset.univ_sum_single f]
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show Pi.single p (f p) = f p • (Pi.single p (1 : K) : B → K) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
  have h2 := h.eq_zero hs (fun p => if hp : p ∈ B then φ (Pi.single ⟨p, hp⟩ 1) else 0)
    (fun g hg => by
      have h3 : φ (L ⟨g, hg⟩) = 0 := hle ⟨_, rfl⟩
      rw [h1] at h3
      rw [← Finset.sum_coe_sort B, ← h3]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [dite_eq_left p.2]
      rfl) p.1 p.2
  rw [dite_eq_left p.2] at h2
  exact h2

/-- Forms of degree `d` take arbitrary values at the points of `B`. -/
theorem Sparse.exists_form {B : Finset (ℕ × ℕ)} {π : ℕ → ℕ} {d : ℕ} (h : Sparse B π d)
    (φ : ℕ × ℕ → K) : ∃ g ∈ Pol (Fin 3) K d, ∀ p ∈ B, eval (pnt s p) g = φ p := by
  obtain ⟨g, hg⟩ := h.surjective hs fun p => φ p.1
  exact ⟨g.1, g.2, fun p hp => congrFun hg ⟨p, hp⟩⟩

/-- If `B` has as many points as the space of forms of degree `d` has dimensions, a form that
vanishes on `B` is zero. -/
theorem Sparse.form_eq_zero {B : Finset (ℕ × ℕ)} {π : ℕ → ℕ} {d : ℕ} (h : Sparse B π d)
    (hB : finrank K (Pol (Fin 3) K d) = B.card) {j : ℕ} (hj : j ≤ d) {g : MvPolynomial (Fin 3) K}
    (hg : g ∈ Pol (Fin 3) K j) (h0 : ∀ p ∈ B, eval (pnt s p) g = 0) : g = 0 := by
  have h1 := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [hB, finrank_fintype_fun_eq_card, Fintype.card_coe])).2 (h.surjective hs)
  have hg' : g * X 2 ^ (d - j) ∈ Pol (Fin 3) K d := by
    have := IsHomogeneous.mul hg (X2_pow_mem (K := K) (d - j))
    rwa [Nat.add_sub_cancel' hj] at this
  have h2 : (⟨g * X 2 ^ (d - j), hg'⟩ : Pol (Fin 3) K d) = 0 := h1 (by
    rw [map_zero]
    funext p
    change eval (pnt s p.1) (g * X 2 ^ (d - j)) = 0
    rw [map_mul, h0 p.1 p.2, zero_mul])
  exact (mul_eq_zero.1 (congrArg Subtype.val h2)).resolve_right (pow_ne_zero _ (X_ne_zero 2))

/-- Evaluations at sparse points are linearly independent. -/
theorem Sparse.finrank_span {B : Finset (ℕ × ℕ)} {π : ℕ → ℕ} {d : ℕ} (h : Sparse B π d)
    (W : Submodule K (Fun (Fin 3) K)) [FiniteDimensional K W]
    (hW : ∀ p ∈ B, pt d (pnt s p) ∈ W) : B.card ≤ finrank K W := by
  classical
  have h1 : LinearIndependent K fun p : B => pt d (pnt s p.1) := by
    rw [Fintype.linearIndependent_iff]
    intro w hw p
    have h2 := h.eq_zero hs (fun p => if hp : p ∈ B then w ⟨p, hp⟩ else 0) (fun g hg => by
      have h3 := LinearMap.congr_fun hw g
      rw [LinearMap.sum_apply, LinearMap.zero_apply] at h3
      rw [← Finset.sum_coe_sort B, ← h3]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [dite_eq_left p.2, LinearMap.smul_apply, smul_eq_mul, pt_apply _ hg]) p.1 p.2
    rwa [dite_eq_left p.2] at h2
  have h2 := finrank_span_eq_card h1
  rw [Fintype.card_coe] at h2
  rw [← h2]
  refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
  rintro _ ⟨p, rfl⟩
  exact hW p.1 p.2

omit hs in
theorem two_mul_finrank_pol (j : ℕ) :
    2 * finrank K (Pol (Fin 3) K j) = (j + 1) * (j + 2) := by
  rw [finrank_pol, Fintype.card_fin]
  induction j with
  | zero => simp
  | succ j ih =>
    have h2 : ∀ n, Nat.multichoose 2 n = n + 1 := fun n => Nat.multichoose_two n
    rw [show Nat.multichoose 3 (j + 1) = Nat.multichoose 2 (j + 1) + Nat.multichoose 3 j from
      Nat.multichoose_succ_succ 2 j, h2, mul_add, ih]
    ring

end PureOTypeFive
