import Conjectures.UlamOddAlignSecond
import Conjectures.UlamOddAlignDegree

namespace Ulam.Odd.Align
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {n d : ℕ} {R : System (Fin n)} {U : Finset (Fin n)}
    {p : Trial (Fin n)} {e : Finset (Fin n)}

theorem fresh_targets (f g : Fin n → Fin n)
    (a e : Finset (Fin n)) (w : Fin n)
    (h : hit R {w} e (mix (e \ a) f g)) :
    ∃ t ∈ (R.filter (fun t => (a ∩ e).image f ⊆ t)).filter (fun t => w ∈ t),
      ∀ y ∈ e \ a, g y ∈ t := by
  let t := {w} ∪ e.image (mix (e \ a) f g)
  refine ⟨t,mem_filter.mpr ⟨mem_filter.mpr ⟨h,?_⟩,mem_union_left _ (mem_singleton_self _)⟩,?_⟩
  · intro y m
    obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    obtain ⟨j,k⟩ := mem_inter.mp hx
    exact mem_union_right _ (mem_image.mpr ⟨x,k,by simp [mix,j]⟩)
  intro y m
  exact mem_union_right _ (mem_image.mpr ⟨y,(mem_sdiff.mp m).1,by rw [mix,ite_eq_left m]⟩)

theorem overlap_cost [NeZero n] (r : Uniform (d+1) R) (U : Finset (Fin n))
    (f : Fin n → Fin n) (a e : Finset (Fin n)) :
    ∑ w ∈ U, prob (fun g => hit R {w} e (mix (e \ a) f g)) ≤
      ((d:ℝ)+1)*codegree R ((a ∩ e).image f)*(((d:ℝ)+1)/n)^(e \ a).card := by
  let T := R.filter (fun t => (a ∩ e).image f ⊆ t)
  let c := (((d:ℝ)+1)/n)^(e \ a).card
  have hc : 0 ≤ c := by unfold c; positivity
  have uniform : Uniform (d+1) T := fun _ h => r _ (mem_filter.mp h).1
  let E (t : Finset (Fin n)) (g : Fin n → Fin n) := ∀ y ∈ e \ a, g y ∈ t
  have one (w : Fin n) (_ : w ∈ U) :
      prob (fun g => hit R {w} e (mix (e \ a) f g)) ≤ (degree T w:ℝ)*c := by
    have b (t) (m : t ∈ T.filter (fun t => w ∈ t)) : prob (E t) = c := by
      unfold E c
      rw [inside_prob,uniform _ (mem_filter.mp m).1,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    refine (prob_mono (fun g => fresh_targets f g a e w)).trans
      ((prob_exists (T.filter (fun t => w ∈ t)) E).trans ?_)
    rw [sum_congr rfl b,sum_const,nsmul_eq_mul]
    exact le_rfl
  refine (sum_le_sum one).trans ?_
  rw [← sum_mul,show codegree R ((a ∩ e).image f) = T.card from rfl,← degree_sum uniform]
  exact mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _) hc

theorem conditional_rows [NeZero n] (U : Finset (Fin n)) (p : Trial (Fin n))
    (e : Finset (Fin n)) {c : ℝ}
    (b : ∀ f, occurs R p f →
      ∑ w ∈ U, prob (fun g => hit R {w} e (mix (e \ p.2) f g)) ≤ c) :
    ∑ w ∈ U, both R p (w,e) ≤ c * prob (occurs R p) := by
  let S := e \ p.2
  have step (w) : both R p (w,e) =
      avg (fun f => prob (fun g => occurs R p (mix S f g) ∧ hit R {w} e (mix S f g))) := by
    rw [both,← prob_mix S,prob_bind]
    rfl
  simp only [step]
  rw [← avg_sum]
  conv_rhs => arg 2; unfold prob
  rw [← avg_mul]
  apply avg_mono
  intro f
  have r (g) : occurs R p (mix S f g) ↔ occurs R p f :=
    hit.read _ _ _ _ _ fun y m => by simp [mix,S,m]
  by_cases h : occurs R p f
  · simp only [r,h,true_and,ite_true,mul_one]
    exact b _ h
  simp [r,h,prob,avg_const]

end
end Ulam.Odd.Align
