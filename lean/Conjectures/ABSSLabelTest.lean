import Conjectures.ABSSLabelMap

/-! Two tests within a parent ensure the row means and column excesses of each resulting rectangle. -/

namespace ABSS.Label
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G}
  {g : V → V} {b C B d Q p K : ℝ} {e : V → V → ℝ}
  {π : V → (V → V) → ℝ}

def low (S : State G) (g : V → V) (z x : V) (f : V → V) :=
  (∑ y ∈ Y S g z, S.w (x,f y)) < (98/100-1/1000)*((Y S g z).card:ℝ)

def high (S : State G) (g : V → V) (e : V → V → ℝ) (z i : V) (f : V → V) :=
  (1/1000+1/1000)*((Y S g z).card:ℝ) < ∑ y ∈ Y S g z, e i (f y)

def fail (S : State G) (g : V → V) (e : V → V → ℝ) (z : V) (f : V → V) :=
  (∃ x ∈ Y S g z, low S g z x f) ∨
    (∃ i ∈ S.part true (G.g z), high S g e z i f)

theorem Ready.same (ready : Ready S B d Q p K e) (r : Rows S g b C e) {z x i : V}
    (hx : x ∈ Y S g z) (hi : i ∈ S.part true (G.g z)) :
    0 ≤ S.w (x,i) ∧ S.w (x,i) ≤ K :=
  ready.entry _ ⟨(mem_fiber.mp hx).1,(G.mem_pool.mp hi).1,
    (G.mem_pool.mp (r.sub _ hx)).2.trans (G.mem_pool.mp hi).2.symm⟩

theorem Ready.error (ready : Ready S B d Q p K e) {z i j : V}
    (hi : i ∈ S.part true (G.g z)) (hj : j ∈ S.part true (G.g z)) :
    0 ≤ e i j ∧ e i j ≤ K^2 :=
  ready.err i (G.mem_pool.mp hi).1 j (by rw [(G.mem_pool.mp hi).2]; exact hj)

theorem test_pass (ready : Ready S B d Q p K e) (r : Rows S g b C e)
    {ω : V → V → V} (live : Live S ω) {z : V}
    (ok : ¬fail S g e z (ω (G.g z))) :
    Block (Y S g z) (J S g ω z) (fun x i => S.w (x,i)) b K := by
  refine ⟨(r.card live z).symm,r.large z,fun x hx i hi => ready.same r hx (r.Jsub live z hi),
    ?_,fun i hi => r.column z i (r.Jsub live z hi),?_⟩
  · intro x hx
    have bound := le_of_not_gt (show ¬ low S g z x (ω (G.g z)) from
      fun q => ok (Or.inl ⟨x,hx,q⟩))
    rw [J,sum_image (r.inj live z)]
    linarith [Nat.cast_nonneg (α:=ℝ) (Y S g z).card]
  intro i hi
  have pi := r.Jsub live z hi
  have cap := le_of_not_gt (show ¬ high S g e z i (ω (G.g z)) from
    fun q => ok (Or.inr ⟨i,pi,q⟩))
  have upper : ∑ j ∈ J S g ω z, e i j ≤ (1/1000+1/1000)*((Y S g z).card:ℝ) := by
    rw [J,sum_image (r.inj live z)]
    exact cap
  have nn : 0 ≤ ((Y S g z).card:ℝ) := Nat.cast_nonneg _
  calc
    _ ≤ ∑ j ∈ J S g ω z, ((Y S g z).card:ℝ)*(e i j + 1/1000) := by
      refine sum_le_sum fun j hj => max_le ?_ ?_
      · linarith only [r.product z i pi j (r.Jsub live z hj)]
      exact mul_nonneg nn (by linarith only [(ready.error pi (r.Jsub live z hj)).1])
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,r.card live z]
      nlinarith [mul_le_mul_of_nonneg_left upper nn]

end
end ABSS.Label
