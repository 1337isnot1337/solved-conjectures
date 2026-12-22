import Conjectures.ABSSLabelLayer
import Conjectures.ABSSDrawMatchingMgf

/-! Partition neighboring positions by parent. Positions in the home parent exclude the fixed block. -/

namespace ABSS.Label
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G}
  {g : V → V} {b C B d Q p K : ℝ} {e : V → V → ℝ}
  {π : V → (V → V) → ℝ}

def T (S : State G) (g : V → V) (z A : V) := fiber (selected S g z) G.g A

theorem T_sub (S : State G) (g : V → V) (z A : V) :
    T S g z A ⊆ S.part false A := by
  intro y hy
  obtain ⟨m,a⟩ := mem_fiber.mp hy
  exact G.mem_pool.mpr ⟨(mem_filter.mp m).1,a⟩

theorem T_dis (r : Rows S g b C e) (z : V) :
    Disjoint (T S g z (G.g z)) (Y S g z) := by
  apply disjoint_left.mpr
  intro y hy hx
  have h := (mem_filter.mp (mem_fiber.mp hy).1).2
  rw [(mem_fiber.mp hx).2] at h
  exact r.not_self _ h

theorem T_link (r : Rows S g b C e) {z A : V} (h : (T S g z A).Nonempty) :
    G.linked (G.g z) A := by
  obtain ⟨y,hy⟩ := h
  obtain ⟨m,eq⟩ := mem_fiber.mp hy
  exact eq ▸ r.link m

theorem few (ready : Ready S B d Q p K e) (r : Rows S g b C e)
    (budget : Budget B d Q p K b C) (z : V) :
    2*(Y S g z).card ≤ (S.part false (G.g z)).card := by
  rw [ready.balanced (G.g z)]
  have t : 2*((Y S g z).card:ℝ) ≤ ((S.part true (G.g z)).card:ℝ) := by
    linarith only [r.small z,budget.short,ready.size z]
  exact_mod_cast t

def term (S : State G) (g : V → V) (b : ℝ) (z : V) (f : V → V) (A : V) (u : V → V) :=
  ∑ y ∈ T S g z A, score S g b z f (u y)

theorem total_eq (S : State G) (g : V → V) (b : ℝ) (z : V) (ω : V → V → V) :
    total S g b z ω = ∑ A, term S g b z (ω (G.g z)) A (ω A) := by
  unfold total
  rw [← sum_fiberwise (selected S g z) G.g]
  refine sum_congr rfl fun A _ => sum_congr rfl fun y hy => ?_
  rw [(mem_filter.mp hy).2]

theorem T_size (S : State G) (g : V → V) (z : V) :
    ∑ A, ((T S g z A).card:ℝ) = ((selected S g z).card:ℝ) := by
  simpa only [T,fiber,sum_const,nsmul_eq_mul,mul_one] using
    sum_fiberwise (selected S g z) G.g (fun _ => (1:ℝ))

end
end ABSS.Label
