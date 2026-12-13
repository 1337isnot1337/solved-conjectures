import Conjectures.RuzsaUniformDensityCharts

/-! The horizontal label and its small-step consequence. -/

noncomputable section
namespace Conjectures.Ruzsa

open Finset

variable {I F : Type*} [Fintype I]

/-- Balanced labels have no singleton when all weights are nonzero. -/
theorem noSingleton [DecidableEq F] (w : I → ℤ) (hw : ∀ i, w i ≠ 0) (c : I → F)
    (hc : ∀ f, (∑ i with c i = f, w i) = 0) (i : I) :
    ∃ j, j ≠ i ∧ c j = c i := by
  by_contra! h
  have e := hc (c i)
  rw [sum_eq_single_of_mem i (by simp) (fun j hj hji =>
    False.elim (h j hji (mem_filter.mp hj).2))] at e
  exact hw i e

/-- The only interface needed from the coloring: any nonconstant affine
copy of the pattern inside [0,M] has a singleton. -/
def Separates (a : I → ℤ) (M : ℕ) (χ : ℤ → F) : Prop :=
  ∀ u d : ℤ, d ≠ 0 → (∀ i, 0 ≤ u + a i*d ∧ u + a i*d ≤ M) →
    ∃ i, ∀ j, j ≠ i → χ (u+a j*d) ≠ χ (u+a i*d)

abbrev Label (H : ℕ) (F : Type*) :=
  Fin (4*H*H.factorial+1) × Fin (4*H*H.factorial+1) × (Bool → Bool → F)

def label (H M : ℕ) (χ : ℤ → F) (x : ℝ) : Label H F :=
  (bin (4*H*H.factorial) x, bin (4*H*H.factorial) (M*x),
    fun b c => χ (digit H.factorial M b c x))

theorem label_periodic (H M : ℕ) (χ : ℤ → F) (x : ℝ) (z : ℤ) :
    label H M χ (x+z) = label H M χ x := by
  have e (A : ℕ) (u : ℝ) :
      Int.fract (A*(x+z)+u) = Int.fract (A*x+u) :=
    Int.fract_eq_fract.mpr ⟨A*z, by push_cast; ring⟩
  have e' : Int.fract (M*(x+z)) = Int.fract (M*x) := by simpa using e M 0
  simp only [label, bin, digit, Int.fract_add_intCast, e', e]

theorem label_fract (H M : ℕ) (χ : ℤ → F) (x : ℝ) :
    label H M χ (Int.fract x) = label H M χ x := by
  simpa [Int.fract_add_floor] using (label_periodic H M χ (Int.fract x) ⌊x⌋).symm

omit [Fintype I] in
/-- Two-scale lifting with matched bins. The same pair works at both scales.
The integer step is obtained directly, even for nonprimitive patterns. -/
theorem smallStep {H M : ℕ} (hH : 1 ≤ H) {a : I → ℤ}
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ H) (hinj : Function.Injective a)
    [Nonempty I] {χ : ℤ → F} (hχ : Separates a M χ) (x t : ℝ)
    (hc : ∀ i, ∃ j, j ≠ i ∧ label H M χ (x + a j*t) = label H M χ (x + a i*t)) :
    ∃ k : ℤ, (M : ℝ) * |H.factorial * t - k| < 1 := by
  obtain ⟨i,j,hij,e⟩ : ∃ i j, a i < a j ∧
      label H M χ (x + a j*t) = label H M χ (x + a i*t) := by
    let i := Classical.arbitrary I
    obtain ⟨j,hj,he⟩ := hc i
    rcases lt_or_gt_of_ne (hinj.ne hj) with h | h
    · exact ⟨j,i,h,he.symm⟩
    · exact ⟨i,j,h,he⟩
  have hq : 0 < a j - a i := sub_pos.mpr hij
  have hd : a j - a i ∣ (H.factorial : ℤ) := by
    have h := Nat.dvd_factorial (m := (a j - a i).toNat) (n := H) (by omega)
      (by have := ha i; have := ha j; omega)
    simpa [Int.toNat_of_nonneg hq.le] using (Int.natCast_dvd_natCast.mpr h)
  obtain ⟨k, hk⟩ := bin_step hq hd
    (show (x + a j*t) - (x + a i*t) = ((a j - a i : ℤ) : ℝ)*t by push_cast; ring)
    (congrArg Prod.fst e)
  obtain ⟨l, hl⟩ := bin_step hq hd
    (show M*(x + a j*t) - M*(x + a i*t) = ((a j - a i : ℤ) : ℝ)*(M*t) by push_cast; ring)
    (congrArg (fun z => z.2.1) e)
  obtain ⟨b,c,he⟩ := affine_digits (x := x) hk hl
  have hz : l - M*k = 0 := by
    by_contra hn
    have eq (r : I) := he (a r) (ha r).1 (ha r).2
    obtain ⟨r,hr⟩ := hχ (digit H.factorial M b c x) (l-M*k) hn (fun i => by
      rw [← eq]; exact digit_bounds _ _ _ _ _)
    obtain ⟨s,hs,hes⟩ := hc r
    apply hr s hs
    rw [← eq, ← eq]
    exact congrArg (fun z => z.2.2 b c) hes
  rw [sub_eq_zero.mp hz, Int.cast_mul, Int.cast_natCast,
    show (H.factorial : ℝ)*(M*t) - M*k = M*(H.factorial*t-k) by ring,
    abs_mul, abs_of_nonneg (Nat.cast_nonneg M)] at hl
  refine ⟨k, ?_⟩
  apply lt_of_le_of_lt _ (hl.trans (by norm_num : (1 : ℝ)/4 < 1))
  exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hH)

end Conjectures.Ruzsa
