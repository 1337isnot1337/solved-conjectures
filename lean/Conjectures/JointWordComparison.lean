import Conjectures.JointWordRestrict

/-! Quantitative drift comparison for any one circuit inside the joint
system. The full row distance pays for the test on a single circuit.
The independent collision bound is the same as for positive words. -/

namespace FerayNonpower.Joint

open Finset Equiv
open scoped Classical
noncomputable section

namespace Circuits

variable {I J A V C : Type*} [Fintype I] [Fintype J] [Fintype V] [Fintype C] [Nonempty V]
    {c : Circuits I A} {target : A → Bool} {i : I}
    (ht : ∀ a, target (c.flip a) = !target a) (b : {a // target a = true})
    (g : {a // target a = true} → Perm V) (s : c.Starts) (colors : I → V → C)
    (e : J ↪ I)

def sample (v : V) : J → V := lifted ht b g s v ∘ e

def error : ℝ := distance (empirical (shifted b ht g (row ht g s colors)))

theorem sample_test (he : ∀ k, s.base (e k) = i) (f : (J → C) → ℝ) {M : ℝ}
    (hf : ∀ z, |f z| ≤ M) :
    |uniformMean (fun v => f (colors i ∘ sample ht b g s e v)) -
      uniformMean (fun x : J → V => f (colors i ∘ x))| ≤ 2 * M * error ht b g s colors := by
  let read := fun z : I → C => f (z ∘ e)
  have hh := color_test _ (fun j => colors (s.base j))
    (shifted_marginal b ht g s colors) read (fun _ => hf _)
  have hr (v : V) : read (shifted b ht g (row ht g s colors) v) =
      f (colors i ∘ sample ht b g s e v) := by
    apply congrArg f
    funext k
    simp only [Function.comp_apply,lifted_color,he,sample]
  have hp (y : I → V) : read (paint (fun j => colors (s.base j)) y) =
      f (colors i ∘ (y ∘ e)) := by
    apply congrArg f
    funext k
    simp [paint,he]
  simp_rw [hr,hp] at hh
  rw [mean_restrict e (fun x => f (colors i ∘ x))] at hh
  exact hh

theorem pair_test (he : ∀ k, s.base (e k) = i)
    (f : (J → C) → (J → C) → ℝ) {M : ℝ} (hf : ∀ z w, |f z w| ≤ M) :
    |pairMean (fun u v => f (colors i ∘ sample ht b g s e u) (colors i ∘ sample ht b g s e v)) -
      pairMean (fun x y : J → V => f (colors i ∘ x) (colors i ∘ y))| ≤
      4 * M * error ht b g s colors := by
  refine (double_test (fun u => colors i ∘ sample ht b g s e u) (fun x : J → V => colors i ∘ x)
    f hf (fun φ hφ => sample_test ht b g s colors e he φ hφ)).trans_eq ?_
  ring

private theorem upper (he : ∀ k, s.base (e k) = i)
    {F : (J → V) → (J → V) → ℝ} {M η β : ℝ}
    (hM : 0 ≤ M) (hη : 0 ≤ η) (hb : 0 ≤ β) (hc : Thin (colors i) β)
    (hF : ∀ x y, |F x y| ≤ M) (hs : ColorStable (colors i) F η) :
    pairMean (fun u v => F (sample ht b g s e u) (sample ht b g s e v)) - pairMean F ≤
      cutCost (Fintype.card J) M β η (error ht b g s colors) := by
  obtain ⟨H,hH,hlo,hhi⟩ := color_envelope hM hη hF hs
  let T := fun x y : J → V =>
    if ¬ Function.Injective (bothRows (colors i ∘ x) (colors i ∘ y)) then (1 : ℝ) else 0
  have h₁ := pairMean_mono fun u v => hlo (sample ht b g s e u) (sample ht b g s e v)
  have h₂ := (abs_le.mp (pair_test ht b g s colors e he H hH)).2
  have h₃ : pairMean (fun x y => H (colors i ∘ x) (colors i ∘ y)) ≤
      pairMean (fun x y => F x y + η + 2 * M * T x y) := pairMean_mono hhi
  rw [pairMean_add_cost] at h₃
  have h₄ : pairMean T ≤ (2 * (Fintype.card J : ℝ))^2 * β :=
    both_collisions (I := J) hb hc
  unfold cutCost
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ 2 * M)]

theorem sample_estimate (he : ∀ k, s.base (e k) = i)
    {F : (J → V) → (J → V) → ℝ} {M η β : ℝ}
    (hM : 0 ≤ M) (hη : 0 ≤ η) (hb : 0 ≤ β) (hc : Thin (colors i) β)
    (hF : ∀ x y, |F x y| ≤ M) (hs : ColorStable (colors i) F η) :
    |pairMean (fun u v => F (sample ht b g s e u) (sample ht b g s e v)) - pairMean F| ≤
      cutCost (Fintype.card J) M β η (error ht b g s colors) := by
  refine abs_sub_le_iff.mpr ⟨upper ht b g s colors e he hM hη hb hc hF hs,?_⟩
  have hn (x y) : |-F x y| ≤ M := by rw [abs_neg]; exact hF x y
  have hs' : ColorStable (colors i) (fun x y => -F x y) η := by
    intro x y u v hx hy hi
    rw [neg_sub_neg,abs_sub_comm]
    exact hs x y u v hx hy hi
  have hm := upper ht b g s colors e he hM hη hb hc hn hs'
  rwa [pairMean_neg,pairMean_neg,neg_sub_neg] at hm

end Circuits

end
end FerayNonpower.Joint
