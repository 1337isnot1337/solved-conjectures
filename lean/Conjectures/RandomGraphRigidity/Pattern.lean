import Conjectures.RandomGraphRigidity.Density
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic

/-!
# Lemma 6 for general densities

`Exw v f` is the expectation of `f` at a random set that contains each element `e` independently
with probability `v e`.  `betaW κ w M` is the number `β_M(w)` of the text for a measurable function
`w` on the unit square: the points `x_i`, `y_j` are independent and uniform, and then the pair
`(i, j)` is chosen with probability `w (x_i, y_j)`.
-/

open Finset Filter Topology MeasureTheory ProbabilityTheory
open unitInterval

namespace RandomGraphRigidity

set_option linter.unusedSectionVars false

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The expectation at a random set with the inclusion probabilities `v`. -/
def Exw (v : α → ℝ) (f : Finset α → ℝ) : ℝ :=
  ∑ F, (∏ e, if e ∈ F then v e else 1 - v e) * f F

/-- For a constant density this is the expectation `Ex`. -/
theorem Exw_const (q : ℝ) (f : Finset α → ℝ) : Exw (fun _ => q) f = Ex q f := rfl

theorem weight_nonneg {v : α → ℝ} (h : ∀ e, 0 ≤ v e ∧ v e ≤ 1) (F : Finset α) :
    0 ≤ ∏ e, if e ∈ F then v e else 1 - v e :=
  Finset.prod_nonneg fun e _ => by split_ifs <;> linarith [h e]

theorem Exw_prod (v a b : α → ℝ) :
    Exw v (fun F : Finset α => ∏ e, if e ∈ F then a e else b e) =
      ∏ e, (v e * a e + (1 - v e) * b e) := by
  rw [Finset.prod_add, Exw, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_prod_compl F, Finset.compl_eq_univ_sdiff]
  congr 1
  · exact Finset.prod_congr rfl fun e he => by simp [he]
  · exact Finset.prod_congr rfl fun e he => by simp [(Finset.mem_sdiff.1 he).2]

theorem Exw_one (v : α → ℝ) : Exw v (fun _ => 1) = 1 := by
  have h := Exw_prod v 1 1
  simpa using h

theorem Exw_mono {v : α → ℝ} (h : ∀ e, 0 ≤ v e ∧ v e ≤ 1) {f g : Finset α → ℝ}
    (hfg : ∀ F, f F ≤ g F) : Exw v f ≤ Exw v g :=
  Finset.sum_le_sum fun F _ => mul_le_mul_of_nonneg_left (hfg F) (weight_nonneg h F)

theorem Exw_sum {ι : Type*} (v : α → ℝ) (S : Finset ι) (f : ι → Finset α → ℝ) :
    Exw v (fun F => ∑ i ∈ S, f i F) = ∑ i ∈ S, Exw v (f i) := by
  unfold Exw
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- The trace of the random set under an injection. -/
theorem Exw_preimage (v : α → ℝ) {g : β → α} (hg : Function.Injective g) (f : Finset β → ℝ) :
    Exw v (fun F : Finset α => f (univ.filter fun b => g b ∈ F)) = Exw (v ∘ g) f := by
  have h0 : Exw v (fun F : Finset α => f (univ.filter fun b => g b ∈ F)) =
      ∑ H, Exw v (fun F => ind ((univ.filter fun b => g b ∈ F) = H)) * f H := by
    unfold Exw
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [Finset.sum_eq_single_of_mem (univ.filter fun b => g b ∈ F) (mem_univ _)
      fun H _ hH => by rw [ind_false (Ne.symm hH), mul_zero, zero_mul], ind_true rfl, mul_one]
  rw [h0]
  refine Finset.sum_congr rfl fun H _ => ?_
  congr 1
  have h1 : ∀ F : Finset α, ind ((univ.filter fun b => g b ∈ F) = H) =
      ∏ e, if e ∈ F then (if e ∈ univ.image g then ind (e ∈ H.image g) else 1) else
        (if e ∈ univ.image g then ind (e ∉ H.image g) else 1) := by
    intro F
    rw [ind_eq_prod, ← Finset.prod_subset (Finset.subset_univ (univ.image g)),
      Finset.prod_image fun a _ b _ h => hg h]
    · refine Finset.prod_congr rfl fun b _ => ?_
      simp [hg.eq_iff]
    · intro e _ he
      simp only [he, ite_false, ite_self]
  simp only [h1]
  rw [Exw_prod, ← Finset.prod_subset (Finset.subset_univ (univ.image g)),
      Finset.prod_image fun a _ b _ h => hg h]
  · refine Finset.prod_congr rfl fun b _ => ?_
    by_cases h : b ∈ H <;> simp [hg.eq_iff, h, ind]
  · intro e _ he
    simp only [he, ite_false]; ring

/-! ## The random points -/

/-- A choice of the points `x_i` and `y_j`. -/
abbrev Pts (M : ℕ) : Type := (Fin M → I) × (Fin M → I)

/-- The inclusion probabilities for given points. -/
def prob (w : I × I → ℝ) {M : ℕ} (z : Pts M) (e : Fin M × Fin M) : ℝ := w (z.1 e.1, z.2 e.2)

/-- The expected value of `f` at `𝔾(M, w)`. -/
noncomputable def meanW (w : I × I → ℝ) (M : ℕ) (f : Finset (Fin M × Fin M) → ℝ) : ℝ :=
  ∫ z : Pts M, Exw (prob w z) f

/-- The number `β_M(w)`. -/
noncomputable def betaW (κ : ℝ) (w : I × I → ℝ) (M : ℕ) : ℝ :=
  meanW w M (fun F => (s ⌊κ * M⌋₊ F : ℝ)) / (M : ℝ) ^ 2

/-- For constant `w` this is the number `beta` of Proposition 7. -/
theorem betaW_const (κ q : ℝ) (M : ℕ) : betaW κ (fun _ => q) M = beta κ q M := by
  unfold betaW meanW beta mean
  congr 1
  change ∫ _ : Pts M, Exw (fun _ => q) _ = _
  rw [integral_const, probReal_univ, one_smul, Exw_const]

variable {w : I × I → ℝ}

theorem measurable_Exw (hw : Measurable w) {M : ℕ} (f : Finset (Fin M × Fin M) → ℝ) :
    Measurable fun z : Pts M => Exw (prob w z) f := by
  unfold Exw prob
  refine Finset.measurable_sum _ fun F _ => Measurable.mul_const ?_ _
  refine Finset.measurable_prod _ fun e _ => ?_
  have : Measurable fun z : Pts M => w (z.1 e.1, z.2 e.2) := by fun_prop
  by_cases h : e ∈ F
  · simpa only [h, ite_true] using this
  · simpa only [h, ite_false] using this.const_sub 1

theorem integrable_Exw (hw : Measurable w) (h01 : ∀ z, 0 ≤ w z ∧ w z ≤ 1) {M : ℕ}
    (f : Finset (Fin M × Fin M) → ℝ) : Integrable fun z : Pts M => Exw (prob w z) f := by
  refine Integrable.of_bound (measurable_Exw hw f).aestronglyMeasurable (∑ F, |f F|)
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  unfold Exw
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun F _ => ?_)
  rw [abs_mul]
  refine mul_le_of_le_one_left (abs_nonneg _) ?_
  have h : ∀ e, 0 ≤ prob w z e ∧ prob w z e ≤ 1 := fun e => h01 _
  rw [abs_of_nonneg (weight_nonneg h F)]
  exact Finset.prod_le_one₀ (fun e _ => by split_ifs <;> linarith [h e])
    fun e _ => by split_ifs <;> linarith [h e]

theorem measurePreserving_comp {M M' : ℕ} {φ : Fin M → Fin M'} (hφ : Function.Injective φ) :
    MeasurePreserving (fun x : Fin M' → I => x ∘ φ) := by
  refine ⟨by fun_prop, ?_⟩
  have h1 : iIndepFun (fun (i : Fin M') (x : Fin M' → I) => x i)
      (volume : Measure (Fin M' → I)) :=
    iIndepFun_pi (X := fun _ (t : I) => t) fun _ => measurable_id.aemeasurable
  have h2 := (h1.precomp hφ).map_fun_eq_pi_map fun i => (measurable_pi_apply _).aemeasurable
  refine Eq.trans ?_ (h2.trans ?_)
  · rfl
  · rw [volume_pi]
    congr 1
    funext i
    exact (measurePreserving_eval (fun _ : Fin M' => (volume : Measure I)) (φ i)).map_eq

/-- The pattern on a subset of the rows and columns is distributed like a smaller pattern. -/
theorem meanW_pull (hw : Measurable w) {M M' : ℕ} {φ ψ : Fin M → Fin M'}
    (hφ : Function.Injective φ) (hψ : Function.Injective ψ) (f : Finset (Fin M × Fin M) → ℝ) :
    meanW w M' (fun F => f (univ.filter fun e => (φ e.1, ψ e.2) ∈ F)) = meanW w M f := by
  have h1 : MeasurePreserving (fun z : Pts M' => ((z.1 ∘ φ, z.2 ∘ ψ) : Pts M)) :=
    (measurePreserving_comp hφ).prod (measurePreserving_comp hψ)
  have h2 := h1.map_eq
  unfold meanW
  rw [← h2, integral_map h1.measurable.aemeasurable (measurable_Exw hw f).aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  exact Exw_preimage (prob w z) (g := fun e : Fin M × Fin M => (φ e.1, ψ e.2))
    (fun a b h => Prod.ext (hφ (Prod.ext_iff.1 h).1) (hψ (Prod.ext_iff.1 h).2)) f

theorem meanW_mono (hw : Measurable w) (h01 : ∀ z, 0 ≤ w z ∧ w z ≤ 1) {M : ℕ}
    {f g : Finset (Fin M × Fin M) → ℝ} (h : ∀ F, f F ≤ g F) : meanW w M f ≤ meanW w M g :=
  integral_mono (integrable_Exw hw h01 f) (integrable_Exw hw h01 g)
    fun _ => Exw_mono (fun _ => h01 _) h

theorem meanW_const (M : ℕ) (c : ℝ) : meanW w M (fun _ => c) = c := by
  have h : ∀ z : Pts M, Exw (prob w z) (fun _ => c) = c := by
    intro z
    have h1 := Exw_one (prob w z)
    unfold Exw at h1 ⊢
    rw [← Finset.sum_mul]
    simp only [mul_one] at h1
    rw [h1, one_mul]
  unfold meanW
  simp only [h]
  rw [integral_const, probReal_univ, one_smul]

/-- The block inequality for the ranks of all patterns, in the form for `Fin M'`. -/
theorem sum_pull_le {k k' m M M' : ℕ} (h : m * M ≤ M') (hk : m * k' ≤ k)
    (F : Finset (Fin M' × Fin M')) :
    ∑ x : Fin m × Fin m, s k' (univ.filter fun e : Fin M × Fin M =>
      (Fin.castLE h (finProdFinEquiv (x.1, e.1)), Fin.castLE h (finProdFinEquiv (x.2, e.2))) ∈ F) ≤
      s k F := by
  let φ : Fin m × Fin M → Fin M' := fun x => Fin.castLE h (finProdFinEquiv x)
  have hφ : Function.Injective φ := (Fin.castLE_injective h).comp finProdFinEquiv.injective
  let E : Finset ((Fin m × Fin M) × (Fin m × Fin M)) := univ.filter fun e => Prod.map φ φ e ∈ F
  have h1 := sum_blk_le hk E
  have h2 : s k E ≤ s k F := by
    rw [← s_image hφ hφ E]
    refine s_mono fun e he => ?_
    obtain ⟨e', he', rfl⟩ := mem_image.1 he
    exact (mem_filter.1 he').2
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) (h1.trans h2)
  congr 1
  ext e
  simp [blk, E, φ]

/-- The block property of `β_M(w)`. -/
theorem betaW_block {κ : ℝ} (hκ : 0 ≤ κ) (hw : Measurable w) (h01 : ∀ z, 0 ≤ w z ∧ w z ≤ 1)
    (m M M' : ℕ) (h : m * M ≤ M') :
    ((m * M : ℕ) : ℝ) ^ 2 * betaW κ w M ≤ (M' : ℝ) ^ 2 * betaW κ w M' := by
  have hnn : ∀ N : ℕ, 0 ≤ betaW κ w N := fun N => div_nonneg (by
    rw [← meanW_const (w := w) N 0]
    exact meanW_mono hw h01 fun F => Nat.cast_nonneg _) (sq_nonneg _)
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simpa using mul_nonneg (sq_nonneg (M' : ℝ)) (hnn M')
  rcases Nat.eq_zero_or_pos M' with rfl | hM'
  · have : m * M = 0 := by omega
    simp [this]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hM0' : (M' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM'.ne'
  have h1 : (m * m : ℝ) * meanW w M (fun F => (s ⌊κ * M⌋₊ F : ℝ)) ≤
      meanW w M' (fun F => (s ⌊κ * M'⌋₊ F : ℝ)) := by
    refine le_trans (le_of_eq ?_) (meanW_mono hw h01 (f := fun F => ∑ x : Fin m × Fin m,
      (s ⌊κ * M⌋₊ (univ.filter fun e : Fin M × Fin M => (Fin.castLE h (finProdFinEquiv (x.1, e.1)),
        Fin.castLE h (finProdFinEquiv (x.2, e.2))) ∈ F) : ℝ)) fun F => by
        exact_mod_cast sum_pull_le h (floor_mul_le hκ m M M' h) F)
    have h2 : ∀ a : Fin m, Function.Injective fun i : Fin M =>
        Fin.castLE h (finProdFinEquiv (a, i)) := fun a i j hij =>
      (Prod.ext_iff.1 (finProdFinEquiv.injective (Fin.castLE_injective h hij))).2
    unfold meanW
    simp only [Exw_sum]
    rw [integral_finsetSum _ fun x _ => integrable_Exw hw h01 _]
    rw [Finset.sum_congr rfl fun x _ => meanW_pull hw (h2 x.1) (h2 x.2)
      fun F => (s ⌊κ * M⌋₊ F : ℝ)]
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    rfl
  unfold betaW
  rw [mul_div_cancel₀ _ (pow_ne_zero 2 hM0')]
  refine le_trans (le_of_eq ?_) h1
  push_cast
  field_simp

/-- **Lemma 6**, second part: the limit of `β_M(w)` exists and is the supremum. -/
theorem lemma_six {κ : ℝ} (hκ : 0 ≤ κ) (hw : Measurable w) (h01 : ∀ z, 0 ≤ w z ∧ w z ≤ 1) :
    BddAbove (Set.range (betaW κ w)) ∧ Tendsto (betaW κ w) atTop (𝓝 (⨆ M, betaW κ w M)) := by
  have hb : BddAbove (Set.range (betaW κ w)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨M, rfl⟩
    refine div_le_of_le_mul₀ (sq_nonneg _) zero_le_one ?_
    rw [one_mul, ← meanW_const (w := w) M ((M : ℝ) ^ 2)]
    refine meanW_mono hw h01 fun F => ?_
    have h1 : s ⌊κ * M⌋₊ F ≤ M ^ 2 := (s_le_card F).trans ((card_le_univ F).trans_eq (by
      rw [Fintype.card_prod, Fintype.card_fin, sq]))
    exact_mod_cast h1
  refine ⟨hb, tendsto_iSup_of_block (fun M => div_nonneg ?_ (sq_nonneg _)) hb
    (betaW_block hκ hw h01) (by simp [betaW])⟩
  rw [← meanW_const (w := w) M 0]
  exact meanW_mono hw h01 fun F => Nat.cast_nonneg _

end RandomGraphRigidity
