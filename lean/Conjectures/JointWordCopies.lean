import Conjectures.JointWordShortBins

/-! Add one copy of each outcome in an event. This changes uniform weights
by a factor between one half and two and allows events of probability zero.
The enlarged samples remain finite uniform samples. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X] [Nonempty X]

abbrev Copies (E : X → Prop) := X ⊕ {x // E x}

def sampleOf (E : X → Prop) (p : Copies E) : X := Sum.elim id Subtype.val p

def boost (E : X → Prop) (x : X) : ℝ := 1 + ticket (E x)

def scaleOf (E : X → Prop) := uniformMean (boost E)

def biased (E : X → Prop) (f : X → ℝ) := uniformMean fun p : Copies E => f (sampleOf E p)

omit [Fintype X] [Nonempty X] in
theorem boost_range (E : X → Prop) (x : X) : boost E x ∈ Set.Icc (1 : ℝ) 2 := by
  obtain ⟨ha,hb⟩ := ticket_range (E x)
  unfold boost
  exact ⟨by linarith,by linarith⟩

theorem scale_range (E : X → Prop) : scaleOf E ∈ Set.Icc (1 : ℝ) 2 :=
  ⟨(mean_const (X := X) 1).ge.trans (mean_mono fun x => (boost_range E x).1),
    (mean_mono fun x => (boost_range E x).2).trans_eq (mean_const 2)⟩

omit [Nonempty X] in
theorem copies_sum (E : X → Prop) (f : X → ℝ) :
    ∑ p : Copies E, f (sampleOf E p) = ∑ x, boost E x * f x := by
  rw [Fintype.sum_sum_type]
  change (∑ x, f x) + (∑ x : {x // E x}, f x.val) = _
  rw [← sum_subtype (univ.filter E) (fun x => by simp) f,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases he : E x <;> simp [boost,ticket,he,add_mul]

omit [Nonempty X] in
theorem scale_card (E : X → Prop) :
    scaleOf E = (Fintype.card (Copies E) : ℝ) / Fintype.card X := by
  have he := copies_sum E (fun _ => 1)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at he
  rw [scaleOf,uniformMean,← he]

theorem scaled_biased (E : X → Prop) (f : X → ℝ) :
    scaleOf E * biased E f = uniformMean fun x => boost E x * f x := by
  rw [scale_card,biased,uniformMean,copies_sum,uniformMean]
  have hp : 0 < (Fintype.card (Copies E) : ℝ) := by positivity
  field_simp

theorem bias_bound (E : X → Prop) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    biased E f ≤ 2 * uniformMean f := by
  have h0 : 0 ≤ biased E f :=
    (mean_const (X := Copies E) 0).ge.trans (mean_mono fun _ => hf _)
  have hh := le_mul_of_one_le_left h0 (scale_range E).1
  rw [scaled_biased] at hh
  rw [← mean_smul]
  exact hh.trans (mean_mono fun x => mul_le_mul_of_nonneg_right (boost_range E x).2 (hf x))

theorem bias_identity (E : X → Prop) (f : X → ℝ) (r : ℝ) :
    uniformMean (fun x => ticket (E x) * f x) - uniformMean (fun x => ticket (E x)) * r =
      scaleOf E * (biased E f - r) - (uniformMean f - r) := by
  rw [mul_sub,scaled_biased]
  have he : scaleOf E = 1 + uniformMean (fun x => ticket (E x)) := by
    unfold scaleOf boost
    rw [mean_add,mean_const]
  simp only [he,boost,add_mul,one_mul,mean_add]
  ring

end
end FerayNonpower.Joint
