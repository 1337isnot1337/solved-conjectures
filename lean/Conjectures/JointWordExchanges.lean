import Conjectures.JointWordCovariance

/-! Residues along a fixed history of the unmarked moves. Two slots share
a constraint if the conditional law permits transferring any amount from
one to the other. The slots need not be a finite type. -/

namespace FerayNonpower.Joint

open Finset Equiv
open scoped Classical
noncomputable section

variable {P Ω G : Type*} [Fintype Ω] [AddCommGroup G]
  {X : Ω → P → G} {i j k : P}

def spike (i : P) (a : G) (t : P) := if t = i then a else 0

def exchange (i j : P) (a : G) (x : P → G) : P → G := x + spike i a - spike j a

def Shares (X : Ω → P → G) (i j : P) : Prop :=
  ∀ (a : G) (f : (P → G) → ℝ), uniformMean (fun w => f (exchange i j a (X w))) =
    uniformMean (fun w => f (X w))

theorem Shares.refl (X : Ω → P → G) (i : P) : Shares X i i := by
  intro a f
  simp only [exchange,add_sub_cancel_right]

theorem Shares.symm (h : Shares X i j) : Shares X j i := by
  intro a f
  have he (x : P → G) : exchange j i a (exchange i j a x) = x := by
    unfold exchange
    abel
  have hh := h a (fun x => f (exchange j i a x))
  simp only [he] at hh
  exact hh.symm

theorem Shares.trans (h : Shares X i j) (h' : Shares X j k) : Shares X i k := by
  intro a f
  have he (x : P → G) : exchange j k a (exchange i j a x) = exchange i k a x := by
    unfold exchange
    abel
  have hh := h a (fun x => f (exchange j k a x))
  simp only [he] at hh
  exact hh.trans (h' a f)

theorem Shares.transport {Q : Type*} {s t : Q} (h : Shares X i j)
    (T : (P → G) → Q → G)
    (he : ∀ x a, T (exchange i j a x) = exchange s t a (T x)) :
    Shares (fun w => T (X w)) s t := by
  intro a f
  simpa only [he] using h a (fun x => f (T x))

theorem Shares.read {K : Type*} (e : K ↪ P) {l : K} (h : Shares X (e l) j)
    (hj : j ∉ Set.range e) (a : G) (f : (K → G) → ℝ) :
    uniformMean (fun w => f (X w ∘ e + spike l a)) = uniformMean (fun w => f (X w ∘ e)) := by
  have he (x : P → G) : exchange (e l) j a x ∘ e = x ∘ e + spike l a := by
    funext t
    have hn : e t ≠ j := fun he => hj ⟨t,he⟩
    simp [exchange,spike,hn]
  simpa only [he] using h a (fun x => f (x ∘ e))

variable {K : Type*} [Fintype K] (e : K ↪ P)

theorem translates_free (h : ∀ l, ∃ j ∉ Set.range e, Shares X (e l) j)
    (y : K → G) (f : (K → G) → ℝ) :
    uniformMean (fun w => f (X w ∘ e + y)) = uniformMean (fun w => f (X w ∘ e)) := by
  have hs (S : Finset K) : uniformMean (fun w =>
      f (X w ∘ e + ∑ i ∈ S, spike i (y i))) = uniformMean (fun w => f (X w ∘ e)) := by
    induction S using Finset.induction_on with
    | empty => simp only [sum_empty,add_zero]
    | @insert i s hi ih =>
      obtain ⟨j,hj,hx⟩ := h i
      simp only [Finset.sum_insert hi,← add_assoc]
      exact (hx.read e hj (y i) (fun x => f (x + ∑ l ∈ s, spike l (y l)))).trans ih
  have hy : ∑ i, spike i (y i) = y := by
    funext l
    simp [Finset.sum_apply,spike]
  simpa only [hy] using hs univ

/-- A spare slot in each observed component absorbs the conservation
constraint. The visible slots have the independent uniform law. -/
theorem uniform_slots [Nonempty Ω] [Fintype G]
    (h : ∀ l, ∃ j ∉ Set.range e, Shares X (e l) j) (f : (K → G) → ℝ) :
    uniformMean (fun w => f (X w ∘ e)) = uniformMean f := by
  have ha (w : Ω) : uniformMean (fun y => f (X w ∘ e + y)) = uniformMean f :=
    mean_equiv (Equiv.addLeft (X w ∘ e)) f
  have hh := mean_comm (fun (y : K → G) w => f (X w ∘ e + y))
  simp only [translates_free e h _ f,ha,mean_const] at hh
  exact hh

end
end FerayNonpower.Joint
