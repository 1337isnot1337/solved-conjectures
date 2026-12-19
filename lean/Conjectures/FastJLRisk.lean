import Conjectures.FastJLExtend
import Conjectures.FastJLSignedPair

/-! Bounds for failure probabilities in finite sample spaces. -/
namespace FastJL
open Finset Real
open scoped Classical
noncomputable section

def risk {A : Type} [Fintype A] (P : A → Prop) := avg (fun a => hit (¬P a))

namespace risk
variable {A B J : Type} [Fintype A] [Fintype B] {P Q : A → Prop} {u v : ℝ}

theorem mono (h : ∀ a, P a → Q a) : risk Q ≤ risk P :=
  avg_mono fun a => hit_mono (mt (h a))

theorem slant (h : risk P ≤ u) (e : ∀ a, P a → Q a) : risk Q ≤ u := (mono e).trans h

theorem good [Nonempty A] (h : risk P < 1) : ∃ a, P a := by
  obtain ⟨a,ha⟩ := exists_avoid (P:=fun a => ¬P a) h
  exact ⟨a,not_not.mp ha⟩

theorem both (hp : risk P ≤ u) (hq : risk Q ≤ v) :
    risk (fun a => P a ∧ Q a) ≤ u+v := by
  refine le_trans ?_ (add_le_add hp hq)
  rw [risk,risk,risk,← avg_add]
  apply avg_mono
  intro a
  by_cases p : P a <;> by_cases q : Q a <;> simp [hit,p,q]

theorem union (s : Finset J) (P : J → A → Prop) (h : ∀ j ∈ s, risk (P j) ≤ u) :
    risk (fun a => ∀ j ∈ s, P j a) ≤ s.card*u := by
  have hh := (event_union s (fun i a => ¬P i a)).trans
    (sum_le_sum (g:=fun _ => u) (fun i hi => h i hi))
  simpa [risk] using hh

theorem prod (P : A → B → Prop) (h : ∀ a, risk (P a) ≤ u) [Nonempty A] :
    risk (fun z : A × B => P z.1 z.2) ≤ u := by
  rw [risk,avg_prod]
  exact avg_le h

theorem prod' (P : A → B → Prop) (h : ∀ b, risk (fun a => P a b) ≤ u) [Nonempty B] :
    risk (fun z : A × B => P z.1 z.2) ≤ u := by
  rw [risk,avg_prod,avg_swap]
  exact avg_le h

theorem given [Nonempty A] [Nonempty B] {R : A → B → Prop} (hp : risk P ≤ u)
    (h : ∀ a, P a → risk (R a) ≤ v) (hv : 0 ≤ v) :
    risk (fun z : A × B => R z.1 z.2) ≤ u+v := by
  rw [risk,avg_prod]
  apply le_trans _ (add_le_add hp (le_refl v))
  rw [risk,← avg_const (A:=A) v,← avg_add]
  apply avg_mono
  intro a
  by_cases ha : P a
  · rw [hit_false (not_not.mpr ha),zero_add]
    exact h _ ha
  rw [hit_true ha]
  exact avg_le fun _ => (hit_le _).trans (le_add_of_nonneg_right hv)

theorem tail {f : A → ℝ} (r : ℝ)
    (h : avg (fun a => hit (r < f a)) ≤ u) : risk (fun a => f a ≤ r) ≤ u := by
  simpa [risk] using h

theorem pair {I : Type} {S : Finset I} {L H : ℝ}
    (hs : (S.card:ℝ) ≤ exp L) (P : I → I → A → Prop)
    (h : ∀ x ∈ S, ∀ y ∈ S, risk (P x y) ≤ 2*exp (-(2*L+H))) :
    risk (fun a => ∀ x ∈ S, ∀ y ∈ S, P x y a) ≤ 2*exp (-H) := by
  refine (union S (fun x a => ∀ y ∈ S, P x y a) fun x hx =>
    union S (P x) (h x hx)).trans ?_
  calc
    _ ≤ exp L * (exp L * (2*exp (-(2*L+H)))) := by gcongr
    _ = _ := by
      rw [← mul_assoc,← exp_add,mul_left_comm,← exp_add]
      ring_nf

end risk
end
end FastJL
