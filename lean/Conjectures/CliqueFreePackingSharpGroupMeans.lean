import Conjectures.CliqueFreePackingSharpJoint
import Conjectures.CliqueFreePackingSharpLinear

/-! Factor the mean of variables using disjoint groups by swapping the
other coordinates of two copies. The tests at i use no coordinate of
the group containing i, so the prefactor averages to one. -/

namespace CliqueFreePacking.Sharp.Multiplier
open Finset Drift
noncomputable section

variable {S I : Type} [Fintype S] [DecidableEq I] {R p α β ε U g : ℝ}
    (D : Multiplier S R p α β ε U) {N : I → Finset I} {x : I → ℝ}
    {F : Finset (Finset I)} {i j : I}

theorem split_mean {A : Type} [Fintype A] [DecidableEq A] (P : A → Prop)
    (f k : (A → S) → ℝ)
    (hf : ∀ σ τ, (∀ a, P a → σ a = τ a) → f σ = f τ)
    (hk : ∀ σ τ, (∀ a, ¬P a → σ a = τ a) → k σ = k τ) :
    mean (groupLaw D.prob) (fun σ => f σ * k σ) =
      mean (groupLaw D.prob) f * mean (groupLaw D.prob) k := by
  classical
  let w := groupLaw (A:=A) D.prob
  let mix (σ τ : A → S) (a : A) := if P a then σ a else τ a
  let swap (z : (A → S) × (A → S)) := (mix z.1 z.2,mix z.2 z.1)
  have inv (z) : swap (swap z) = z := by
    refine Prod.ext ?_ ?_ <;> funext a <;> by_cases h : P a <;> simp [swap,mix,h]
  have prob (z) : w (swap z).1 * w (swap z).2 = w z.1 * w z.2 := by
    simp only [w,groupLaw,← prod_mul_distrib]
    refine prod_congr rfl fun a _ => ?_
    by_cases h : P a <;> simp [swap,mix,h,mul_comm]
  rw [mean,mean,mean,← mul_one (∑ σ, w σ * (f σ * k σ)),
      ← groupLaw_sum (A:=A) D.total,sum_mul_sum,sum_mul_sum,← Fintype.sum_prod_type',
      ← Fintype.sum_prod_type']
  refine sum_bij' (fun z _ => swap z) (fun z _ => swap z) (fun _ _ => mem_univ _)
    (fun _ _ => mem_univ _) (fun z _ => inv z) (fun z _ => inv z) ?_
  intro z _
  have h1 := hf z.1 (swap z).1 (fun a ha => by simp [swap,mix,ha])
  have h2 := hk z.1 (swap z).2 (fun a ha => by simp [swap,mix,ha])
  change w z.1 * (f z.1 * k z.1) * w z.2 =
    w (swap z).1 * f (swap z).1 * (w (swap z).2 * k (swap z).2)
  rw [← h1,← h2,mul_mul_mul_comm (w (swap z).1),prob]
  ring

theorem Z_mean (h : Groups N x p g F) (i : I) :
    mean (groupLaw D.prob) (D.Z F i) = 1 := by
  by_cases hi : i ∈ covered F
  · obtain ⟨A,ha,hj⟩ := mem_covered.mp hi
    rw [funext (D.Z_mem h ⟨A,ha⟩ hj),groupLaw_at D.total,D.first]
  rw [funext (D.Z_out hi),expect_const _ (groupLaw_sum D.total)]

theorem Z_unrelated (h : Groups N x p g F) (i : I) (f : (↥F → S) → ℝ)
    (hf : ∀ σ τ, (∀ a : ↥F, i ∉ a.val → σ a = τ a) → f σ = f τ) :
    mean (groupLaw D.prob) (fun σ => D.Z F i σ * f σ) = mean (groupLaw D.prob) f := by
  rw [D.split_mean (fun a : ↥F => i ∈ a.val) _ _
    (fun σ τ hs => D.member i σ τ fun a ha => hs a (mem_memberOf.mp ha)) hf,
    D.Z_mean h,one_mul]

theorem Z_update (h : Groups N x p g F) (i : I) :
    mean (groupLaw D.prob) (fun σ => D.Z F i σ * D.markAt F i σ) =
      β * (if i ∈ covered F then 1 else 0) := by
  by_cases hi : i ∈ covered F
  · obtain ⟨A,ha,hj⟩ := mem_covered.mp hi
    simp only [D.Z_mem h ⟨A,ha⟩ hj,D.mark_mem h ⟨A,ha⟩ hj,hi,ite_true,mul_one]
    exact (groupLaw_at D.total (⟨A,ha⟩ : ↥F) (fun s => D.value s * D.mark s)).trans D.update
  simp [D.mark_out hi,hi,mean]

theorem loads_le (h : Groups N x p g F) (hx : ∀ i, 0 ≤ x i)
    (hr : ∀ i, mass x (N i) ≤ R) (i : I) : (∑ a : ↥F, load N x i a.val) ≤ R := by
  rw [show (∑ a : ↥F, load N x i a.val) = load N x i (covered F) from
    (sum_attach F (load N x i)).trans (h.sum_load i)]
  exact (load_le hx _ _).trans (hr i)

theorem tests (h : Groups N x p g F) (tri : ∀ i j k, j ∈ N i → k ∈ N i → k ∉ N j)
    (i : I) : mean (groupLaw D.prob) (D.M N x F i) =
      ∏ a : ↥F, mean D.prob (fun s => gate R (load N x i a.val) (D.value s)) := by
  let f (a : ↥F) s := gate R (load N x i a.val) (D.value s)
  refine (D.Z_unrelated h i (fun σ => ∏ a, f a (σ a)) ?_).trans (groupLaw_product _ f)
  intro σ τ hs
  refine prod_congr rfl fun a _ => ?_
  by_cases ha : i ∈ a.val
  · simp [f,gate,h.self tri a.property ha]
  rw [hs a ha]

private theorem union_bound {A : Type} (T : Finset A) (f : A → ℝ)
    (h : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    1 - ∏ a ∈ T, f a ≤ ∑ a ∈ T, (1 - f a) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T hn ih =>
    rw [prod_insert hn,sum_insert hn]
    have ht : 0 ≤ 1 - ∏ b ∈ T, f b :=
      sub_nonneg.mpr (prod_le_one₀ (fun b _ => (h b).1) (fun b _ => (h b).2))
    linarith only [ih,mul_nonneg (sub_nonneg.mpr (h a).2) ht]

theorem lower (h : Groups N x p g F) (tri : ∀ i j k, j ∈ N i → k ∈ N i → k ∉ N j)
    (hx : ∀ i, 0 ≤ x i) (hr : ∀ i, mass x (N i) ≤ R)
    (hR : 0 < R) (hb : 0 ≤ β) (he : 0 ≤ ε) (i : I) :
    1-α*D.payment N x F i/R-β*ε ≤ mean (groupLaw D.prob) (D.M N x F i) := by
  let l (a : ↥F) := load N x i a.val
  let f (a : ↥F) := mean D.prob (fun s => gate R (l a) (D.value s))
  have hf (a) : 0 ≤ f a ∧ f a ≤ 1 := by
    constructor
    · exact expect_nn _ D.nn fun _ => by unfold gate; split <;> norm_num
    rw [← expect_const _ D.total 1]
    exact expect_le _ D.nn fun _ => by unfold gate; split <;> norm_num
  have hl (a : ↥F) : 1-f a ≤ α*β/R*(l a * D.psi (l a)) + β*ε/R*l a := by
    have u := D.fail (l a) (load_nonneg hx _ _) ((load_le hx _ _).trans (hr i))
    rw [expect_sub,expect_const _ D.total] at u
    exact u.trans_eq (by ring)
  have e := (union_bound univ f hf).trans (sum_le_sum fun a _ => hl a)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at e
  have hε := mul_le_mul_of_nonneg_left (loads_le h hx hr i) (by positivity : 0 ≤ β*ε/R)
  rw [div_mul_cancel₀ _ hR.ne'] at hε
  rw [D.tests h tri,payment]
  change 1-α*(β*∑ a, l a * D.psi (l a))/R-β*ε ≤ ∏ a, f a
  change β*ε/R*(∑ a, l a) ≤ β*ε at hε
  simp only [div_eq_mul_inv] at e hε ⊢
  linarith only [e,hε]

end
end CliqueFreePacking.Sharp.Multiplier
