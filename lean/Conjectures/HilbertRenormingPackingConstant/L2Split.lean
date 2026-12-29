import Conjectures.HilbertRenormingPackingConstant.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The norm `max(|x'|₂, |x''|₂)` on `ℓ₂(ι)`

For a finite set `S` of coordinates of `ℓ₂(ι)`, `x'` is the restriction of `x` to `S` and `x''`
the restriction to the other coordinates. `MaxNormL2 S` is `ℓ₂(ι)` with the norm
`max(|x'|₂, |x''|₂)`. It is isometric to `ℓ₂(S) ⊕∞ ℓ₂(ι ∖ S)`, and the norm is equivalent to the
Hilbert norm (Remark 4).
-/

namespace HilbertRenormingPackingConstant

open Set

variable {ι : Type*} (S : Finset ι)

/-- The complement `ι ∖ S` as a type. -/
abbrev Compl (S : Finset ι) : Type _ := ↥((S : Set ι)ᶜ)

theorem memℓp_restrict (T : Set ι) (x : lp (fun _ : ι => ℝ) 2) :
    Memℓp (fun i : T => x i) 2 := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have := (memℓp_gen_iff hp).1 x.2
  exact (memℓp_gen_iff hp).2 (this.subtype T)

/-- The restriction `x'` to the coordinates in `S`. -/
noncomputable def restrictS (x : lp (fun _ : ι => ℝ) 2) : EuclideanSpace ℝ S :=
  WithLp.toLp 2 fun i => x i

/-- The restriction `x''` to the other coordinates. -/
noncomputable def restrictC (x : lp (fun _ : ι => ℝ) 2) : lp (fun _ : Compl S => ℝ) 2 :=
  ⟨fun i => x i, memℓp_restrict _ x⟩

/-- `x ↦ (x', x'')` as an additive map. -/
noncomputable def splitHom : lp (fun _ : ι => ℝ) 2 →+ EuclideanSpace ℝ S × lp (fun _ : Compl S => ℝ) 2 where
  toFun x := (restrictS S x, restrictC S x)
  map_zero' := by
    ext i
    · simp [restrictS]
    · simp [restrictC]
  map_add' x y := by
    ext i
    · simp [restrictS]
    · simp only [restrictC, lp.coeFn_add]; rfl

theorem splitHom_injective : Function.Injective (splitHom S) := by
  intro x y h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  ext i
  by_cases hi : i ∈ S
  · have := congrArg (fun v : EuclideanSpace ℝ S => v ⟨i, hi⟩) h1
    simpa [splitHom, restrictS] using this
  · have := congrArg (fun v : lp (fun _ : Compl S => ℝ) 2 => v ⟨i, hi⟩) h2
    simpa [splitHom, restrictC] using this

theorem splitHom_surjective : Function.Surjective (splitHom S) := by
  classical
  rintro ⟨u, w⟩
  let f : ι → ℝ := fun i => if h : i ∈ S then u ⟨i, h⟩ else w ⟨i, by simpa using h⟩
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have hfC : ∀ i : Compl S, f i = w i := fun i => by
    have : (i : ι) ∉ S := i.2
    simp only [f, this, dite_false]
  have hfS : ∀ i : S, f i = u i := fun i => by
    simp only [f, i.2, dite_true]
  have hf : Memℓp f 2 := by
    refine (memℓp_gen_iff hp).2 ?_
    have hw := (memℓp_gen_iff hp).1 w.2
    have hC : Summable fun i : Compl S => ‖f i‖ ^ (2 : ENNReal).toReal :=
      hw.congr fun i => by rw [hfC i]
    have hS : Summable fun i : ((S : Set ι)) => ‖f i‖ ^ (2 : ENNReal).toReal := Summable.of_finite
    exact (summable_subtype_and_compl (f := fun i => ‖f i‖ ^ (2 : ENNReal).toReal)
      (s := (S : Set ι))).1 ⟨hS, hC⟩
  refine ⟨⟨f, hf⟩, ?_⟩
  refine Prod.ext ?_ ?_
  · ext i
    exact hfS i
  · ext i
    exact hfC i

/-- `ℓ₂(ι)` with the norm `max(|x'|₂, |x''|₂)`. -/
def MaxNormL2 (_S : Finset ι) : Type _ := lp (fun _ : ι => ℝ) 2

noncomputable instance : AddCommGroup (MaxNormL2 S) :=
  inferInstanceAs (AddCommGroup (lp (fun _ : ι => ℝ) 2))

noncomputable instance : NormedAddCommGroup (MaxNormL2 S) :=
  NormedAddCommGroup.induced _ _ (splitHom S) (splitHom_injective S)

/-- The identity map from `ℓ₂(ι)` with its Hilbert norm to `MaxNormL2 S`. -/
noncomputable def toMaxNorm : lp (fun _ : ι => ℝ) 2 ≃+ MaxNormL2 S := AddEquiv.refl _

/-- The norm of `MaxNormL2 S` is `max(|x'|₂, |x''|₂)`. -/
theorem norm_toMaxNorm (x : lp (fun _ : ι => ℝ) 2) :
    ‖toMaxNorm S x‖ = max ‖restrictS S x‖ ‖restrictC S x‖ := rfl

/-- **Remark 4.** The norm is equivalent to the Hilbert norm:
`|x|₂ / √2 ≤ max(|x'|₂, |x''|₂) ≤ |x|₂`. -/
theorem norm_toMaxNorm_equiv (x : lp (fun _ : ι => ℝ) 2) :
    ‖x‖ / Real.sqrt 2 ≤ ‖toMaxNorm S x‖ ∧ ‖toMaxNorm S x‖ ≤ ‖x‖ := by
  classical
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  have hx := lp.norm_rpow_eq_tsum hp x
  have hsum := (memℓp_gen_iff hp).1 x.2
  have hC := lp.norm_rpow_eq_tsum hp (restrictC S x)
  rw [h2] at hx hC hsum
  simp only [Real.rpow_two] at hx hC hsum
  have hS : ‖restrictS S x‖ ^ 2 = ∑' i : ((S : Set ι)), ‖x i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, tsum_fintype]
    rfl
  have hsplit : ‖x‖ ^ 2 = ‖restrictS S x‖ ^ 2 + ‖restrictC S x‖ ^ 2 := by
    rw [hx, hS, hC, ← hsum.tsum_subtype_add_tsum_subtype_compl (S : Set ι)]
    rfl
  rw [norm_toMaxNorm]
  set a := ‖restrictS S x‖
  set b := ‖restrictC S x‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hn : 0 ≤ ‖x‖ := norm_nonneg _
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := by positivity
  constructor
  · rw [div_le_iff₀ hs0]
    have hm : 0 ≤ max a b := le_max_of_le_left ha
    have : ‖x‖ ^ 2 ≤ (max a b * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, hs2, hsplit]
      have := le_max_left a b; have := le_max_right a b
      nlinarith
    exact (pow_le_pow_iff_left₀ hn (by positivity) two_ne_zero).1 this
  · refine max_le ?_ ?_
    · exact (pow_le_pow_iff_left₀ ha hn two_ne_zero).1 (by nlinarith)
    · exact (pow_le_pow_iff_left₀ hb hn two_ne_zero).1 (by nlinarith)

/-- `MaxNormL2 S` is isometric to `ℓ₂(S) ⊕∞ ℓ₂(ι ∖ S)`. -/
noncomputable def maxNormEquiv :
    MaxNormL2 S ≃+ EuclideanSpace ℝ S × lp (fun _ : Compl S => ℝ) 2 :=
  AddEquiv.ofBijective (splitHom S) ⟨splitHom_injective S, splitHom_surjective S⟩

theorem norm_maxNormEquiv (x : MaxNormL2 S) : ‖maxNormEquiv S x‖ = ‖x‖ := rfl

/-! ### `γ` is invariant under norm-preserving additive bijections -/

theorem gamma_le_of_addEquiv {X X' : Type*} [NormedAddCommGroup X] [NormedAddCommGroup X']
    (e : X ≃+ X') (he : ∀ x, ‖e x‖ = ‖x‖) : gamma X' ≤ gamma X := by
  refine le_gamma fun r hr D hD hDr => gamma_le hr (D := e '' D) ?_ ?_
  · rintro _ ⟨d, hd, rfl⟩ _ ⟨d', hd', rfl⟩ hne
    rw [← map_sub, he]
    exact hD d hd d' hd' fun h => hne (by rw [h])
  · intro x'
    obtain ⟨d, hd, h⟩ := hDr (e.symm x')
    refine ⟨e d, mem_image_of_mem _ hd, ?_⟩
    have : x' - e d = e (e.symm x' - d) := by rw [map_sub, AddEquiv.apply_symm_apply]
    rw [this, he]; exact h

theorem gamma_eq_of_addEquiv {X X' : Type*} [NormedAddCommGroup X] [NormedAddCommGroup X']
    (e : X ≃+ X') (he : ∀ x, ‖e x‖ = ‖x‖) : gamma X' = gamma X := by
  refine le_antisymm (gamma_le_of_addEquiv e he) (gamma_le_of_addEquiv e.symm fun x => ?_)
  rw [← he (e.symm x), AddEquiv.apply_symm_apply]

theorem not_finiteDimensional_lp {κ : Type*} [Infinite κ] :
    ¬ FiniteDimensional ℝ (lp (fun _ : κ => ℝ) 2) := by
  intro h
  exact Module.Finite.not_linearIndependent_of_infinite _
    (default : HilbertBasis κ ℝ (lp (fun _ : κ => ℝ) 2)).orthonormal.linearIndependent

end HilbertRenormingPackingConstant
