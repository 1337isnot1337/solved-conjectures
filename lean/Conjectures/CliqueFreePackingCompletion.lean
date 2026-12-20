import Conjectures.CliqueFreePackingRectangles
import Conjectures.CliqueFreePackingExposure

/-! The single-board failure estimate for sparse completion. A cell in
the support has a row and a column. The cell weights need not be uniform. -/

namespace CliqueFreePacking.Sampling
open Finset Real
open scoped Classical
noncomputable section

variable {I J K Ω : Type*} {R : Finset I} {C : Finset J} {S : Finset K}
  {p : Ω → ℝ} {w : K → ℝ} {N : K → Finset K} {L c D : ℝ}

def resource (S : Finset K) (r : K → I) (i : I) := S.filter fun a => r a = i

def box (S : Finset K) (r : K → I) (s : K → J) (X : Finset I) (Y : Finset J) :=
  S.filter fun a => r a ∈ X ∧ s a ∈ Y

private theorem sum_loss (hw : ∀ a, 0 ≤ w a) (r : K → I) (X : Finset I)
    (A : Finset K) (hd : ∀ a ∈ A, a ∈ S ∧ r a ∈ X)
    (ω : K → Bool) (hl : ∀ i ∈ X, unavailable (resource S r i) N w ω ≤ c / 2) :
    unavailable A N w ω ≤ c * X.card / 2 := by
  let pay := fun a => if ∃ i ∈ N a, ω i = true then w a else 0
  have hp : ∀ a, 0 ≤ pay a := fun a => by unfold pay; split <;> simp [hw]
  have eq (T : Finset K) : unavailable T N w ω = prob pay T := by
    simp only [unavailable,sum_filter,pay,prob]
  rw [eq]
  have h := cover_bound hp A X (resource S r) (fun _ => c/2)
    (fun a ha => ⟨r a,(hd a ha).2,mem_filter.mpr ⟨(hd a ha).1,rfl⟩⟩)
    (fun i hi => by rw [← eq]; exact hl i hi)
  rw [sum_const,nsmul_eq_mul] at h
  linarith

/-- Summing over the shorter side keeps half the required rectangle mass. -/
theorem available_weight (hw : ∀ a, 0 ≤ w a) (r : K → I) (s : K → J)
    (X : Finset I) (Y : Finset J) (ω : K → Bool)
    (rows : ∀ i ∈ X, unavailable (resource S r i) N w ω ≤ c / 2)
    (cols : ∀ j ∈ Y, unavailable (resource S s j) N w ω ≤ c / 2)
    (hm : c * min X.card Y.card ≤ ∑ a ∈ box S r s X Y, w a) :
    c * min X.card Y.card / 2 ≤ ∑ a ∈ available (box S r s X Y) N ω, w a := by
  have h := available_add_unavailable (box S r s X Y) N w ω
  rcases le_total X.card Y.card with hxy|hyx
  · have ht := sum_loss hw r X (box S r s X Y)
      (fun _ ha => ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.1⟩) ω rows
    rw [min_eq_left hxy] at hm ⊢
    linarith
  · have ht := sum_loss hw s Y (box S r s X Y)
      (fun _ ha => ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.2⟩) ω cols
    rw [min_eq_right hyx] at hm ⊢
    linarith

variable [Fintype K] [DecidableEq K]

def excess (S : Finset K) (N : K → Finset K) (w : K → ℝ) (r : K → I)
    (R : Finset I) (c : ℝ) :=
  univ.filter fun ω => ∃ i ∈ R, c/2 < unavailable (resource S r i) N w ω

def mean_bound (S : Finset K) (N : K → Finset K) (w : K → ℝ) (r : K → I)
    (R : Finset I) (L c : ℝ) :=
  ∀ i ∈ R, L * ∑ a ∈ resource S r i, w a * ∑ b ∈ N a, w b ≤ c / 4

theorem excess_bound (r : K → I) (hw : ∀ a, 0 ≤ w a) (hL : 0 ≤ L)
    (hp : ∀ a, L * w a ≤ 1) (hD : 0 ≤ D) (hd : ∀ a ∈ S, D * w a ≤ 1)
    (matching : ∀ a ∈ S, ∀ b ∈ S, ∀ i ∈ N a, i ∈ N b → a = b)
    (hm : mean_bound S N w r R L c) :
    prob (law (fun a => L * w a)) (excess S N w r R c) ≤
      R.card * exp (-(3 - exp 1) * c * D / 4) := by
  let E := fun i => univ.filter fun ω => c/2 < unavailable (resource S r i) N w ω
  have h := cover_bound (law_nonneg (fun i => mul_nonneg hL (hw i)) hp)
    (excess S N w r R c) R E (fun _ => exp (-(3 - exp 1) * c * D / 4))
    (by
      intro ω hω
      obtain ⟨i,hi,he⟩ := (mem_filter.mp hω).2
      exact ⟨i,hi,mem_filter.mpr ⟨mem_univ _,he⟩⟩)
    (fun i hi => resource_loss_bound _ _ hw hL hp hD
      (fun a ha => hd a (mem_filter.mp ha).1)
      (fun a ha b hb => matching a (mem_filter.mp ha).1 b (mem_filter.mp hb).1)
      (hm i hi))
  simpa only [sum_const,nsmul_eq_mul] using h

private theorem split_bound [DecidableEq Ω] (hp : ∀ ω, 0 ≤ p ω) (A E : Finset Ω) :
    prob p A ≤ prob p E + prob p (A \ E) := by
  have hs := sum_sdiff (show A ∩ E ⊆ A from inter_subset_left) (f:=p)
  rw [show A \ (A ∩ E) = A \ E by ext; simp] at hs
  have he : prob p (A ∩ E) ≤ prob p E := sum_le_sum_of_subset_of_nonneg
    inter_subset_right (fun ω _ _ => hp ω)
  unfold prob at *
  linarith

/-- An explicit bound for the probability of a failed board. S contains
its eligible cells, and N gives the conflicting cells on other boards. -/
theorem board_bound (r : K → I) (s : K → J) (hs : C.card = R.card)
    (hw : ∀ a, 0 ≤ w a) (hL : 0 ≤ L) (hp : ∀ a, L * w a ≤ 1)
    (hD : 0 ≤ D) (hd : ∀ a ∈ S, D * w a ≤ 1)
    (matching : ∀ a ∈ S, ∀ b ∈ S, ∀ i ∈ N a, i ∈ N b → a = b)
    (outside : ∀ a ∈ S, Disjoint (N a) S)
    (hr : mean_bound S N w r R L c) (hc : mean_bound S N w s C L c)
    (hm : ∀ X ⊆ R, ∀ Y ⊆ C, X.card + Y.card = R.card + 1 →
      c * min X.card Y.card ≤ ∑ a ∈ box S r s X Y, w a)
    (small : (R.card:ℝ)^2 * exp (-L*c/2) ≤ 1)
    (A : Finset (K → Bool))
    (fails : ∀ ω ∈ A, ∃ X ⊆ R, ∃ Y ⊆ C, X.card + Y.card = R.card + 1 ∧
      ∀ a ∈ available (box S r s X Y) N ω, ω a = false) :
    prob (law (fun a => L * w a)) A ≤
      2 * R.card * exp (-(3 - exp 1)*c*D/4) + R.card * (2 * ((R.card:ℝ)^2 * exp (-L*c/2))) := by
  let er := excess S N w r R c
  let ec := excess S N w s C c
  have hn := law_nonneg (fun i => mul_nonneg hL (hw i)) hp
  have row := excess_bound r hw hL hp hD hd matching hr
  have col := excess_bound s hw hL hp hD hd matching hc
  rw [hs] at col
  let miss := fun X Y => univ.filter fun ω =>
    c * min X.card Y.card / 2 ≤ (∑ i ∈ available (box S r s X Y) N ω, w i) ∧
    ∀ i ∈ available (box S r s X Y) N ω, ω i = false
  refine (split_bound hn A er).trans ?_
  rw [show 2 * (R.card:ℝ) * exp (-(3 - exp 1)*c*D/4) =
    R.card * exp (-(3 - exp 1)*c*D/4) + R.card * exp (-(3 - exp 1)*c*D/4) by ring,add_assoc]
  refine add_le_add row ((split_bound hn (A \ er) ec).trans (add_le_add col ?_))
  apply empty_union hn hs miss _ _ (exp_pos _).le small
  · intro X _ Y _ _
    have hdis : ∀ a ∈ box S r s X Y, Disjoint (N a) (box S r s X Y) := by
      intro a ha
      exact (outside a (mem_filter.mp ha).1).mono_right (filter_subset _ _)
    have h := fixed_rectangle (c:=c) _ _ hdis (min X.card Y.card) hL hw hp
    rw [show -L*c*(min X.card Y.card : ℕ)/2 =
      ((min X.card Y.card:ℕ):ℝ) * (-L*c/2) by ring,Real.exp_nat_mul] at h
    exact h
  · intro ω hω
    obtain ⟨hr',hcol⟩ := mem_sdiff.mp hω
    obtain ⟨ha,hrow⟩ := mem_sdiff.mp hr'
    obtain ⟨X,hx,Y,hy,he,hem⟩ := fails ω ha
    refine ⟨X,hx,Y,hy,he,mem_filter.mpr ⟨mem_univ _,?_,hem⟩⟩
    refine available_weight hw r s X Y ω ?_ ?_ (hm X hx Y hy he)
    · exact fun i hi => le_of_not_gt fun ht => hrow (mem_filter.mpr ⟨mem_univ _,i,hx hi,ht⟩)
    · exact fun i hi => le_of_not_gt fun ht => hcol (mem_filter.mpr ⟨mem_univ _,i,hy hi,ht⟩)

end
end CliqueFreePacking.Sampling
