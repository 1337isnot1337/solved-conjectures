import Conjectures.CliqueFreePackingSharpGroupMeans

/-! For an adjacent pair retain just the test of each endpoint's
group by the opposite endpoint. The two remaining factors are
independent because no group contains both endpoints. -/

namespace CliqueFreePacking.Sharp.Multiplier
open Finset Drift
noncomputable section

variable {S I : Type} [Fintype S] [DecidableEq I] {R p α β ε U g : ℝ}
    (D : Multiplier S R p α β ε U) {N : I → Finset I} {x : I → ℝ}
    {F : Finset (Finset I)} {i j : I}

def loss (N : I → Finset I) (x : I → ℝ) (F : Finset (Finset I)) (i j : I) :=
  ∑ a : ↥F, if i ∈ a.val then D.psi (load N x j a.val) else 0

theorem loss_mem (h : Groups N x p g F) (a : ↥F) (ha : i ∈ a.val) (j : I) :
    D.loss N x F i j = D.psi (load N x j a.val) := by
  rw [loss,sum_eq_single a]
  · exact ite_eq_left ha
  · intro b _ hn
    exact ite_eq_right fun hb => hn (Subtype.ext (h.unique b.property a.property hb ha))
  simp

theorem loss_out (hi : i ∉ covered F) (N : I → Finset I) (x : I → ℝ) (j : I) :
    D.loss N x F i j = 0 :=
  sum_eq_zero fun a _ => ite_eq_right fun ha => hi (subset_covered a.property ha)

theorem loss_bounds (h : Groups N x p g F) (i j : I) :
    0 ≤ D.loss N x F i j ∧ D.loss N x F i j ≤ 1 := by
  by_cases hi : i ∈ covered F
  · obtain ⟨A,ha,hj⟩ := mem_covered.mp hi
    rw [D.loss_mem h ⟨A,ha⟩ hj j]
    exact D.losses _
  simp [D.loss_out hi]

private def clip (N : I → Finset I) (x : I → ℝ) (F : Finset (Finset I))
    (i j : I) (σ : ↥F → S) :=
  if ∀ a : ↥F, i ∈ a.val → load N x j a.val * D.value (σ a) ≤ R then D.Z F i σ else 0

private theorem clip_reads (N : I → Finset I) (x : I → ℝ) (i j : I) (σ τ : ↥F → S)
    (hs : ∀ a : ↥F, i ∈ a.val → σ a = τ a) : D.clip N x F i j σ = D.clip N x F i j τ := by
  have he : (∀ a : ↥F, i ∈ a.val → load N x j a.val * D.value (σ a) ≤ R) ↔
      (∀ a : ↥F, i ∈ a.val → load N x j a.val * D.value (τ a) ≤ R) := by
    constructor <;> intro e a ha
    · rw [← hs a ha]
      exact e a ha
    rw [hs a ha]
    exact e a ha
  simp only [clip,he,D.member i σ τ fun a ha => hs a (mem_memberOf.mp ha)]

private theorem clip_mean (h : Groups N x p g F) (hx : ∀ i, 0 ≤ x i)
    (hr : ∀ i, mass x (N i) ≤ R) (i j : I) :
    mean (groupLaw D.prob) (D.clip N x F i j) = 1-β*D.loss N x F i j := by
  by_cases hi : i ∈ covered F
  · obtain ⟨A,ha,hj⟩ := mem_covered.mp hi
    let a : ↥F := ⟨A,ha⟩
    let f (s : S) := D.value s * gate R (load N x j A) (D.value s)
    have eq (σ : ↥F → S) : D.clip N x F i j σ = f (σ a) := by
      have he : (∀ b : ↥F, i ∈ b.val → load N x j b.val * D.value (σ b) ≤ R) ↔
          load N x j A * D.value (σ a) ≤ R := by
        refine ⟨fun t => t a hj,fun t b hb => ?_⟩
        rw [show b = a from Subtype.ext (h.unique b.property ha hb hj)]
        exact t
      simp only [clip,he,D.Z_mem h a hj]
      simp [f,gate,mul_ite]
    rw [funext eq,groupLaw_at D.total,D.loss_mem h a hj]
    exact D.pass _ (load_nonneg hx _ _) ((load_le hx _ _).trans (hr _))
  have he (σ : ↥F → S) : D.clip N x F i j σ = 1 := by
    rw [clip,ite_eq_left (fun a ha => (hi (subset_covered a.property ha)).elim),D.Z_out hi]
  rw [funext he,expect_const _ (groupLaw_sum D.total),D.loss_out hi,mul_zero,sub_zero]

private theorem clip_pair (h : Groups N x p g F) (hu : 1 ≤ U) (i j : I) (σ : ↥F → S) :
    D.M N x F i σ * D.M N x F j σ ≤ D.clip N x F i j σ * D.clip N x F j i σ := by
  have hn (i j) : 0 ≤ D.clip N x F i j σ := by
    rw [clip]
    split
    · exact (D.Z_bounds h hu i σ).1
    exact le_rfl
  rw [D.factor,D.factor]
  split
  next hi =>
    split
    next hj =>
      rw [clip,clip,ite_eq_left (fun a _ => hj a),ite_eq_left (fun a _ => hi a)]
    rw [mul_zero]
    exact mul_nonneg (hn i j) (hn j i)
  rw [zero_mul]
  exact mul_nonneg (hn i j) (hn j i)

theorem adjacent (h : Groups N x p g F) (tri : ∀ i j k, j ∈ N i → k ∈ N i → k ∉ N j)
    (hj : j ∈ N i) (f k : (↥F → S) → ℝ)
    (hf : ∀ σ τ, (∀ a : ↥F, i ∈ a.val → σ a = τ a) → f σ = f τ)
    (hk : ∀ σ τ, (∀ a : ↥F, j ∈ a.val → σ a = τ a) → k σ = k τ) :
    mean (groupLaw D.prob) (fun σ => f σ * k σ) =
      mean (groupLaw D.prob) f * mean (groupLaw D.prob) k :=
  D.split_mean _ f k hf fun σ τ hs => hk σ τ fun a ha =>
    hs a fun hb => h.free tri a.property hb ha hj

theorem pair_loss (h : Groups N x p g F) (tri : ∀ i j k, j ∈ N i → k ∈ N i → k ∉ N j)
    (hx : ∀ i, 0 ≤ x i) (hr : ∀ i, mass x (N i) ≤ R)
    (hu : 1 ≤ U) (hb : 0 ≤ β) (hs : β ≤ 1) (hj : j ∈ N i) :
    mean (groupLaw D.prob) (fun σ => D.M N x F i σ * D.M N x F j σ) ≤
      1-(β * D.loss N x F j i + β * D.loss N x F i j)/2 := by
  refine (expect_le _ (groupLaw_nonneg D.nn) (D.clip_pair h hu i j)).trans ?_
  rw [D.adjacent h tri hj _ _ (D.clip_reads N x i j) (D.clip_reads N x j i),
      D.clip_mean h hx hr,D.clip_mean h hx hr]
  have ht (i j) : 0 ≤ β * D.loss N x F i j ∧ β * D.loss N x F i j ≤ 1 :=
    ⟨mul_nonneg hb (D.loss_bounds h i j).1,
      (mul_le_of_le_one_left (D.loss_bounds h i j).1 hs).trans (D.loss_bounds h i j).2⟩
  linarith only [mul_nonneg (ht i j).1 (sub_nonneg.mpr (ht j i).2),
    mul_nonneg (ht j i).1 (sub_nonneg.mpr (ht i j).2)]

end
end CliqueFreePacking.Sharp.Multiplier
