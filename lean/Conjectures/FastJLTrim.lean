import Conjectures.FastJLCap

/-!
Cut at a threshold instead of sorting coordinates. At most k exceed r²/k
in squared modulus, and those remaining have a fourth moment controlled by
the next larger support size.
-/
namespace FastJL
open Finset Real
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {x y : V I} {k j : ℕ} {r R : ℝ}

theorem count_above {f : I → ℝ} (hk : 0 < k)
    (h : ∀ s : Finset I, s.card ≤ k → (∑ i ∈ s, f i) ≤ r) :
    (univ.filter (fun i => r/k < f i)).card ≤ k := by
  by_contra! hl
  obtain ⟨s,hs,hc⟩ := exists_subset_card_eq hl.le
  have h₁ : (∑ _i ∈ s, r/(k:ℝ)) < ∑ i ∈ s, f i :=
    sum_lt_sum_of_nonempty (card_pos.mp (hc.symm ▸ hk)) (fun i hi => (mem_filter.mp (hs hi)).2)
  have h₂ := h₁.trans_le (h s hc.le)
  rw [sum_const,nsmul_eq_mul,hc,mul_div_cancel₀ _ (by positivity)] at h₂
  exact lt_irrefl _ h₂

def high (k : ℕ) (r : ℝ) (x : V I) := univ.filter (fun i => r^2/k < x i^2)
def topPart (k : ℕ) (r : ℝ) (x : V I) := part (high k r x) x
def trim (k : ℕ) (r : ℝ) (x : V I) := part (high k r x)ᶜ x
def four (x : V I) := ∑ i, (x i^2)^2

theorem Cap.high (h : Cap k x r) (hk : 0 < k) : (high k r x).card ≤ k :=
  count_above (f:=fun i => x i^2) hk fun _ hs => h.sum hs
theorem Cap.top (h : Cap k x r) (hk : 0 < k) : len (topPart k r x) ≤ r :=
  h _ (h.high hk)
theorem Cap.sparse (h : Cap k x r) (hk : 0 < k) : Sparse k (topPart k r x) :=
  part_sparse (h.high hk) _
theorem top_trim (k : ℕ) (r : ℝ) (x : V I) : topPart k r x + trim k r x = x :=
  part_pair _ _
theorem trim_sq (k : ℕ) (r : ℝ) (x : V I) (i : I) : trim k r x i ^ 2 ≤ r^2/k := by
  by_cases hi : i ∈ high k r x
  · simp [trim,part,hi]; positivity
  rw [trim,part_of_mem _ (mem_compl.mpr hi)]
  exact le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
theorem trim_le (k : ℕ) (r : ℝ) (x : V I) (i : I) : trim k r x i ^ 2 ≤ x i ^ 2 := by
  by_cases hi : i ∈ high k r x <;> simp [trim,part,hi,sq_nonneg]
theorem trim_len (k : ℕ) (r : ℝ) (x : V I) : len (trim k r x) ≤ len x :=
  part_len _ _

theorem four_le {t : ℝ} (h : ∀ i, x i ^ 2 ≤ t) : four x ≤ t * en x := by
  rw [four,en,mul_sum]
  exact sum_le_sum fun i _ => by
    rw [sq (x i^2)]
    exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

theorem trim_base (k : ℕ) (r : ℝ) (h : len x ≤ 1) : four (trim k r x) ≤ r^2/k :=
  (four_le (trim_sq _ _ _)).trans
    (mul_le_of_le_one_right (by positivity) (unit_en ((trim_len _ _ _).trans h)))

theorem trim_next (k : ℕ) (r : ℝ) (h : Cap j x R) (hj : 0 < j) :
    four (trim k r x) ≤ four (trim j R x) + r^2/k * R^2 := by
  have hh := h.sum (h.high hj)
  refine le_trans ?_ (add_le_add (le_refl (four (trim j R x)))
    (mul_le_mul_of_nonneg_left hh (by positivity)))
  rw [four,four,mul_sum,high,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : R^2/j < x i^2
  · rw [ite_eq_left hi]
    apply le_add_of_nonneg_of_le (sq_nonneg _)
    rw [sq (trim k r x i ^ 2)]
    exact mul_le_mul (trim_sq _ _ _ _) (trim_le _ _ _ _) (sq_nonneg _) (by positivity)
  have ht : i ∉ high j R x := fun h' => hi (mem_filter.mp h').2
  rw [ite_eq_right hi,add_zero,
    show trim j R x i = x i from part_of_mem x (mem_compl.mpr ht)]
  exact pow_le_pow_left₀ (sq_nonneg _) (trim_le _ _ _ _) _

end
end FastJL
