import Conjectures.CliqueFreePackingSharpResidual

/-! Separate the residual common-neighbor variance into the light,
medium and heavy contributions. Bound the grouped part by its first
moment and the maximum load. -/

namespace CliqueFreePacking.Sharp
open Finset
noncomputable section

def residualCost (R p g δ T : ℝ) :=
  δ*R^2 + T*(g*R+p*(R^2/δ)) + R*(R*(p*R/(T-g)))

variable {I : Type} [DecidableEq I] {N : I → Finset I} {x : I → ℝ} {p g R δ T : ℝ}
    {F : Finset (Finset I)} {A B : Finset I}

private theorem split_cost {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hr : a ≤ R)
    (hd : 0 ≤ δ) (ht : 0 ≤ T) :
    x*a^2 ≤ δ*(x*a) + T*(if δ ≤ a then x*a else 0) + R*(if T ≤ a then x*a else 0) := by
  have hp := mul_nonneg hx ha
  have hR := ha.trans hr
  have h (s : ℝ) : 0 ≤ (if s ≤ a then x*a else 0) := by split <;> positivity
  have h1 := mul_nonneg hd hp
  have h2 := mul_nonneg ht (h δ)
  have h3 := mul_nonneg hR (h T)
  rcases le_total a δ with hl|hl
  · linarith only [mul_le_mul_of_nonneg_right hl hp,h2,h3]
  rcases le_total a T with hu|hu
  · rw [ite_eq_left hl]
    linarith only [mul_le_mul_of_nonneg_right hu hp,h1,h3]
  rw [ite_eq_left hu]
  linarith only [mul_le_mul_of_nonneg_right hr hp,h1,h2]

theorem Groups.residual_square (h : Groups N x p g F) (hs : ∀ i j, j ∈ N i → i ∈ N j)
    (hx : ∀ i, 0 ≤ x i) (hr : ∀ i, mass x (N i) ≤ R)
    (hp : 0 ≤ p) (hg : 0 ≤ g) (hδ : 0 < δ) (ht : g < T) {i : I}
    (ha : A ⊆ N i) (hd : Disjoint A (covered F)) (hb : Disjoint B (covered F)) :
    ∑ z ∈ B, x z * (load N x z A)^2 ≤ residualCost R p g δ T := by
  let a z := load N x z A
  have hR := (mass_nonneg hx (N i)).trans (hr i)
  have hT := hg.trans ht.le
  have h0 : links N x B A ≤ R^2 := by
    rw [pow_two]
    exact (links_limit hs hx hr A B).trans (mul_le_mul_of_nonneg_left
      ((mass_mono hx ha).trans (hr i)) hR)
  have h1 := h.medium hs hx hr hp hg hδ ha hd (B:=B.filter fun z => δ ≤ a z)
    fun _ hz => (mem_filter.mp hz).2
  have h2 := h.heavy hs hx hr hp ht ha
    (hb.mono_left (filter_subset (fun z => T ≤ a z) B)) fun _ hz => (mem_filter.mp hz).2
  have hy (z : I) := split_cost (hx z) (load_nonneg (N:=N) hx z A)
    ((load_le hx z A).trans (hr z)) hδ.le hT
  apply (sum_le_sum (s:=B) (fun z _ => hy z)).trans
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    ← sum_filter,← sum_filter]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h0 hδ.le)
    (mul_le_mul_of_nonneg_left h1 hT)) (mul_le_mul_of_nonneg_left h2 hR)

private theorem grouped_square (hs : ∀ i j, j ∈ N i → i ∈ N j)
    (hx : ∀ i, 0 ≤ x i) (hr : ∀ i, mass x (N i) ≤ R) (hR : 0 ≤ R) (A B : Finset I) :
    ∑ z ∈ B, x z * (load N x z A)^2 ≤ R^2 * mass x A := by
  rw [pow_two,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (links_limit hs hx hr A B) hR)
  rw [links,mul_sum]
  refine sum_le_sum fun z _ => ?_
  have h := mul_le_mul_of_nonneg_right ((load_le hx z A).trans (hr z))
    (mul_nonneg (hx z) (load_nonneg (N:=N) hx z A))
  linarith only [h]

theorem Groups.variance (h : Groups N x p g F) (hs : ∀ i j, j ∈ N i → i ∈ N j)
    (hx : ∀ i, 0 ≤ x i) (hr : ∀ i, mass x (N i) ≤ R)
    (hp : 0 ≤ p) (hg : 0 ≤ g) (hδ : 0 < δ) (ht : g < T) (i : I)
    (hb : Disjoint B (covered F)) :
    ∑ z ∈ B, x z * (mass x (N i ∩ N z))^2 ≤
      2*residualCost R p g δ T + 2*R^2*load N x i (covered F) := by
  let A := N i \ covered F
  let D := N i ∩ covered F
  have he (z : I) : mass x (N i ∩ N z) = load N x z A + load N x z D := by
    have eq : A = N i \ D := by
      unfold A D
      ext
      simp
    rw [load_sum,load_sum,eq,sum_sdiff (show D ⊆ N i from inter_subset_left),
      ← load_sum,load,inter_comm]
  have h1 := h.residual_square hs hx hr hp hg hδ ht
    (show A ⊆ N i from sdiff_subset) sdiff_disjoint hb
  have h2 := grouped_square hs hx hr ((mass_nonneg hx _).trans (hr i)) D B
  rw [mul_assoc 2 (R^2)]
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 2)))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  rw [he]
  linarith only [mul_nonneg (hx z) (sq_nonneg (load N x z A-load N x z D))]

end
end CliqueFreePacking.Sharp
