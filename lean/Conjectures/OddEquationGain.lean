import Conjectures.OddEquationWeight

/-! Odd degrees cancel in pairs. The even degrees give a positive gain. -/
namespace OddEquation
open Finset
open scoped Classical
noncomputable section

namespace Design
variable {B : Type} {E : B → Law} (P : Design E) {b : B} {s : Choice E (E b)}
    {θ : B → ℝ}

def part (θ : B → ℝ) (b : B) (s : Choice E (E b)) : ℝ :=
  if (marks s).Nonempty ∧ Even (marks s).card then -P.weight θ b s else 0

theorem pair_identity (θ : B → ℝ) (b : B) (s : Choice E (E b)) :
    P.weight θ b s + P.weight (-θ) b s =
      2*(P.weight 0 b s - P.part θ b s) := by
  by_cases h : (marks s).Nonempty
  · have h0 : P.weight 0 b s = 0 := by rw [weight,scale_zero h,zero_mul]
    rcases Nat.even_or_odd (marks s).card with he|ho
    · rw [h0,part,ite_eq_left ⟨h,he⟩,weight,weight,scale_flip,he.neg_one_pow]
      ring
    · have he : ¬ Even (marks s).card := by
        rintro ⟨u,hu⟩
        obtain ⟨v,hv⟩ := ho
        omega
      rw [h0,part,ite_eq_right (fun q => he q.2),weight,weight,scale_flip,ho.neg_one_pow]
      ring
  · rw [part,ite_eq_right (fun q => h q.1),weight,weight,weight,scale_empty θ h,scale_empty (-θ) h]
    ring

variable [Fintype B]

def gain (θ : B → ℝ) (b : B) := ∑ s, P.part θ b s
def total (θ : B → ℝ) (b : B) := ∑ s, P.weight θ b s

theorem total_pair (θ : B → ℝ) (b : B) :
    P.total θ b + P.total (-θ) b = 2*(P.total 0 b-P.gain θ b) := by
  rw [total,total,total,gain,← sum_add_distrib,← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun s _ => P.pair_identity θ b s

theorem gain_pos (hθ : ∀ c, (E c).d < (E b).d → θ c = 0) (hb : 0 < θ b) :
    0 < P.gain θ b := by
  obtain ⟨s,hs,he,hn⟩ := P.weight_neg hb
  apply sum_pos'
  · intro u _
    unfold part
    split
    · rename_i hu
      exact neg_nonneg.mpr (P.weight_nonpos hu.1 hu.2 hθ)
    · exact le_rfl
  · exact ⟨s,mem_univ _,by rw [part,ite_eq_left ⟨hs,he⟩]; exact neg_pos.mpr hn⟩

theorem gain_homogeneous (hθ : ∀ c, (E c).d < (E b).d → θ c = 0)
    (t : ℝ) : P.gain (fun c => t*θ c) b = t^(E b).d * P.gain θ b := by
  rw [gain,gain,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  unfold part
  split
  · rename_i h
    by_cases hp : ∃ c, Nonempty (Match (e:=E b) u c)
    · obtain ⟨c,⟨p⟩⟩ := hp
      rw [weight,weight,scale_matched _ p,scale_matched _ p,mul_pow]
      ring
    · have hv : P.weight θ b u = 0 := by
        by_contra! hn
        exact hp (P.support_or_zero h.1 h.2 hθ hn)
      have hu : P.weight (fun c => t*θ c) b u = 0 := by
        by_contra! hn
        exact hp (P.support_or_zero h.1 h.2 (fun c hc => by rw [hθ c hc,mul_zero]) hn)
      rw [hv,hu,neg_zero,mul_zero]
  · rw [mul_zero]

end Design
end
end OddEquation
