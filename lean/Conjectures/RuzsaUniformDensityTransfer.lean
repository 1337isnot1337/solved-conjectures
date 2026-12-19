import Conjectures.RuzsaUniformDensityAdjust

/-! Quantitative transfer for a finite family, including exact cardinalities.
The order of the cyclic group is n+1, so that every positive order occurs. -/

noncomputable section
namespace Conjectures.Ruzsa
open Finset Filter
open scoped BigOperators Topology

variable {T I F : Type*} [Fintype T] [Fintype I] [Nonempty T]

def maximumDensity (a : T → I → ℤ) {n : ℕ} (A : Finset (Cyclic n)) :=
  univ.sup' univ_nonempty fun t => patternDensity (a t) A

def Realizes (s : ℕ) (α β : ℝ) (a : T → I → ℤ) : Prop :=
  ∃ A : ∀ n, Finset (Cyclic n),
    (∀ n, (A n).card = ⌈α * (n+1 : ℕ)⌉₊) ∧
    Tendsto (fun n => cubeAverage s α (A n)) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, ∀ t, patternDensity (a t) (A n) ≤ β) ∧
    limsup (fun n => maximumDensity a (A n)) atTop ≤ β

theorem realizes_of_samples {s M L : ℕ} {α β : ℝ} (hs : 0 < s)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (hβ : (L+1 : ℝ) * (2 / M) < β)
    (a : T → I → ℤ) (c : ∀ n, Cyclic n → UnitAddCircle)
    (hp : ∀ n (b : Cyclic n) t, patternDensity (a t) (sample s α (c n) b) ≤
      (L+1 : ℝ) * (2 / M + 3 / (n+1 : ℕ))) :
    Realizes s α β a := by
  obtain ⟨b,hd,hu⟩ := sampleUniform hs c ha ha'
  let A (n : ℕ) := sample s α (c n) (b n)
  obtain ⟨B,hB,he,hd'⟩ := roundSets ha ha' A
  let err (n : ℕ) := |density (B n) - density (A n)|
  have herr : Tendsto err atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero] using (hd'.sub hd).abs
  have hdiff : Tendsto (fun n => cubeAverage s α (B n) - cubeAverage s α (A n)) atTop
      (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero (fun _ => abs_nonneg _) (fun n => cubeChange s ha ha' (he n))
    simpa using herr.const_mul (Fintype.card (Vertex s) : ℝ)
  have hlimit : Tendsto (fun n : ℕ =>
      (L+1 : ℝ) * (2 / M + 3 / (n+1 : ℕ)) + Fintype.card I * err n)
      atTop (𝓝 ((L+1 : ℝ) * (2 / M))) := by
    have h3 : Tendsto (fun n : ℕ => (3 : ℝ) / (n+1 : ℕ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 3
    simpa using ((h3.const_add (2 / (M : ℝ))).const_mul (L+1 : ℝ)).add
      (herr.const_mul (Fintype.card I : ℝ))
  have hall : ∀ᶠ n in atTop, ∀ t, patternDensity (a t) (B n) ≤ β := by
    filter_upwards [hlimit.eventually (gt_mem_nhds hβ)] with n hn t
    have change := (le_abs_self _).trans (patternChange (a t) (he n))
    exact (sub_le_iff_le_add'.mp change).trans ((add_le_add_left (hp n (b n) t) _).trans hn.le)
  refine ⟨B,hB,?_,hall,?_⟩
  · simpa only [A, sub_add_cancel, add_zero] using hdiff.add hu
  · apply limsup_le_of_le
    · apply isCoboundedUnder_le_of_le _ (x := 0)
      intro n
      let t := Classical.arbitrary T
      apply le_trans _ (le_sup' (fun i => patternDensity (a i) (B n)) (mem_univ t))
      exact expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
        prod_nonneg fun _ _ => by unfold ind; split <;> norm_num
    · exact hall.mono fun n hn => (sup'_le_iff _ _).mpr fun i _ => hn i

theorem pattern_translate {n : ℕ} (A : Finset (Cyclic n)) (a : I → ℤ) (z : ℤ) :
    patternDensity a A = patternDensity (fun i => a i - z) A := by
  refine expect_congr rfl fun d _ => ?_
  refine Fintype.expect_equiv (Equiv.addRight (z * d)) _ _ fun x => ?_
  apply prod_congr rfl
  intro i _
  congr 1
  simp only [Equiv.coe_addRight, Int.cast_sub]
  ring

/-- Once the height and step budgets hold, the density conclusion follows
for the original integer nodes, including negative initial positions. -/
theorem transfer [Nonempty I] [Fintype F] {s H M J W : ℕ} {α β : ℝ} (hs : 0 < s)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (hH : 1 ≤ H) (hM : 1 ≤ M) (hW : 0 < W)
    (a : T → I → ℤ) (z : T → ℤ) (u : T → I → ℤ) (hu : ∀ t i, u t i = a t i - z t)
    (hb : ∀ t i, 0 ≤ u t i ∧ u t i ≤ H) (hi : ∀ t, Function.Injective (u t))
    (w : T → I → ℤ) (hw : ∀ t i, w t i ≠ 0)
    (he : ∀ t (x d : ℤ), (∑ i, w t i * (x + u t i * d) ^ s) = 0)
    (hw' : ∀ t, (∑ i, |w t i|) ≤ (W : ℤ))
    (χ : ℤ → F) (hχ : ∀ t, Separates (u t) M χ)
    (hJ : Fintype.card T * Fintype.card (Label H F) ^ Fintype.card I < J)
    (hsize : 2 * (W : ℝ)^2 * J * α < 1)
    (hβ : (H.factorial+1 : ℝ) * (2 / M) < β) :
    Realizes s α β a := by
  classical
  obtain ⟨h,hh⟩ := chooseHeights (F := Label H F) w hJ
  let D : ℤ := 2 * W * J
  have hj : 0 < J := Nat.zero_lt_of_lt hJ
  have hd : 0 < D := by unfold D; positivity
  refine realizes_of_samples hs ha ha' hβ a (fun n => centers H M χ h D α) ?_
  intro n b t
  rw [pattern_translate _ _ (z t), show (fun i => a t i - z t) = u t from
    funext (fun i => (hu t i).symm)]
  apply patternBound hM (Nat.factorial_pos H)
  intro x d hp
  refine patternStep (hb t) (hi t) hH (hχ t) (w t) (hw t) (he t) h (hh t)
    hd ?_ ?_ b x d hp
  · have hle := mul_le_mul_of_nonneg_right (hw' t) (Int.natCast_nonneg J)
    unfold D
    nlinarith [show 0 < (W : ℤ)*J by positivity]
  · have hle : (∑ i, |(w t i : ℝ)|) ≤ (W : ℝ) := by exact_mod_cast hw' t
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle
      (mul_nonneg (by exact_mod_cast hd.le) ha))
    unfold D
    push_cast
    nlinarith

end Conjectures.Ruzsa
