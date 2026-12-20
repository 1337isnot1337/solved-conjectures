import Conjectures.PCFIdealFiber

namespace PCF
open Finset Real
open scoped Classical
noncomputable section

variable {Ω V D : Type} [Fintype Ω] {F : Ω → V → Option D}
  {S T : Finset V} {ω ν : Ω}

theorem exposed_tower (sub : S ⊆ T) (F : Ω → V → Option D) (f : Ω → ℝ) (ω : Ω) :
    exposed F S (exposed F T f) ω = exposed F S f ω := by
  let w (ν : Ω) : ℝ := if Agrees F S ω ν then 1 else 0
  have hw (ρ ν : Ω) (e : Agrees F T ρ ν) : w ρ = w ν := by
    have eq : Agrees F S ω ρ ↔ Agrees F S ω ν :=
      ⟨fun h i hi => (h i hi).trans (e i (sub hi)),
       fun h i hi => (h i hi).trans (e i (sub hi)).symm⟩
    simp only [w,eq]
  rw [exposed,exposed]
  congr 1
  simpa only [w,ite_mul,one_mul,zero_mul,← sum_filter,viewFiber] using exposed_sum f w hw

theorem exposed_diff {f g : Ω → ℝ} {d : ℝ} (h : ∀ ν ∈ viewFiber F S ω, |f ν - g ν| ≤ d) :
    |exposed F S f ω - exposed F S g ω| ≤ d := by
  have pos := fiber_pos F S ω
  rw [exposed,exposed,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr pos),
    ← sum_sub_distrib]
  have b := (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)
  rw [sum_const,nsmul_eq_mul] at b
  exact (mul_le_mul_of_nonneg_left b (inv_pos.mpr pos).le).trans_eq
    (inv_mul_cancel_left₀ pos.ne' d)

theorem exposed_increment (sub : S ⊆ T) {f : Ω → ℝ} {d : ℝ}
    (h : ∀ ω ν, Agrees F S ω ν → |exposed F T f ω - exposed F T f ν| ≤ d) (ω : Ω) :
    |exposed F T f ω - exposed F S f ω| ≤ d := by
  have b := exposed_diff (F:=F) (S:=S) (ω:=ω)
    (f:=fun _ => exposed F T f ω) (g:=exposed F T f) (d:=d)
    (fun ν hn => h ω ν (mem_fiber.mp hn))
  rwa [exposed_tower sub,exposed_fixed (fun _ _ => rfl)] at b

end
end PCF
