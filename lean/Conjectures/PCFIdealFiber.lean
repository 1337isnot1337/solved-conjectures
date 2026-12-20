import Conjectures.PCFProb

/-! Conditional averages on a finite sample space after exposing
a set of output coordinates. -/

namespace PCF
open Finset Real
open scoped Classical
noncomputable section

variable {Ω V D : Type} [Fintype Ω] {F : Ω → V → Option D}
  {S T : Finset V} {ω ν : Ω}

def Agrees (F : Ω → V → Option D) (S : Finset V) (ω ν : Ω) :=
  ∀ i ∈ S, F ω i = F ν i

omit [Fintype Ω] in
theorem Agrees.symm (h : Agrees F S ω ν) : Agrees F S ν ω :=
  fun i hi => (h i hi).symm

def viewFiber (F : Ω → V → Option D) (S : Finset V) (ω : Ω) : Finset Ω :=
  univ.filter (Agrees F S ω)

theorem mem_fiber : ν ∈ viewFiber F S ω ↔ Agrees F S ω ν := by simp [viewFiber]

theorem Agrees.fiber_eq (h : Agrees F S ω ν) : viewFiber F S ω = viewFiber F S ν := by
  ext ρ
  rw [mem_fiber,mem_fiber]
  exact ⟨fun k i hi => (h i hi).symm.trans (k i hi), fun k i hi => (h i hi).trans (k i hi)⟩

theorem fiber_pos (F : Ω → V → Option D) (S : Finset V) (ω : Ω) :
    0 < ((viewFiber F S ω).card:ℝ) := by
  have h : 0 < (viewFiber F S ω).card := card_pos.mpr ⟨ω,mem_fiber.mpr (fun _ _ => rfl)⟩
  exact_mod_cast h

def exposed (F : Ω → V → Option D) (S : Finset V) (f : Ω → ℝ) (ω : Ω) : ℝ :=
  ((viewFiber F S ω).card:ℝ)⁻¹ * ∑ ν ∈ viewFiber F S ω, f ν

theorem Agrees.exposed_eq (h : Agrees F S ω ν) (f : Ω → ℝ) :
    exposed F S f ω = exposed F S f ν := by rw [exposed,exposed,h.fiber_eq]

theorem exposed_empty (F : Ω → V → Option D) (f : Ω → ℝ) (ω : Ω) :
    exposed F ∅ f ω = avg f := by
  have e : viewFiber F ∅ ω = univ := by ext; simp [mem_fiber,Agrees]
  rw [exposed,e,card_univ,avg_eq]

theorem exposed_fixed {f : Ω → ℝ} (h : ∀ ν, Agrees F S ω ν → f ν = f ω) :
    exposed F S f ω = f ω := by
  rw [exposed,sum_congr rfl (fun ν hn => h ν (mem_fiber.mp hn)),sum_const,nsmul_eq_mul,
    inv_mul_cancel_left₀ (fiber_pos F S ω).ne']

theorem exposed_sum (f g : Ω → ℝ) (hg : ∀ ω ν, Agrees F S ω ν → g ω = g ν) :
    ∑ ω, g ω * exposed F S f ω = ∑ ω, g ω * f ω := by
  simp only [exposed,viewFiber,sum_filter,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro ν _
  have pair (ω : Ω) : g ω * (((viewFiber F S ω).card:ℝ)⁻¹ *
        (if Agrees F S ω ν then f ν else 0)) =
      if Agrees F S ν ω then ((viewFiber F S ν).card:ℝ)⁻¹ * (g ν * f ν) else 0 := by
    by_cases h : Agrees F S ω ν
    · rw [ite_eq_left h,ite_eq_left h.symm,h.fiber_eq,hg ω ν h,mul_left_comm]
    · rw [ite_eq_right h,ite_eq_right (fun e => h (Agrees.symm e)),mul_zero,mul_zero]
  change (∑ ω, g ω * (((viewFiber F S ω).card:ℝ)⁻¹ *
    (if Agrees F S ω ν then f ν else 0))) = g ν * f ν
  simp only [pair,← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_inv_cancel_left₀ (fiber_pos F S ν).ne' _

end
end PCF
