import Conjectures.EightCyclePairBound
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Module.Pi

namespace EightCycle.Shifts
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}
variable [Fintype K] [Field F]

def border (v x : K → F) : Option K → F
  | none => -(∑ i, x i * v i)
  | some i => x i

def fill (v : K → F) (A : K × K → F) : Mat K F :=
  fun z => border v (fun j => border v (fun i => A (i,j)) z.1) z.2

theorem fill_inj (v : K → F) : Injective (fill v) := by
  intro A B h
  funext z
  exact congrFun h (some z.1,some z.2)

theorem border_add (v x y : K → F) (j : Option K) :
    border v (fun i => x i + y i) j = border v x j + border v y j := by
  cases j <;> simp [border,add_mul,sum_add_distrib,add_comm]

theorem border_scale (v x : K → F) (s : F) (j : Option K) :
    border v (fun i => s * x i) j = s * border v x j := by
  cases j <;> simp [border,mul_assoc,mul_sum]

def fillMap (v : K → F) : (K × K → F) →ₗ[F] Mat K F where
  toFun := fill v
  map_add' A B := by
    funext z
    simp only [fill,Pi.add_apply,border_add]
  map_smul' s A := by
    funext z
    simp only [fill,Pi.smul_apply,smul_eq_mul,border_scale,RingHom.id_apply]

def space (v : K → F) : Submodule F (Mat K F) := LinearMap.range (fillMap v)

theorem mem_space {v : K → F} {B : Mat K F} :
    B ∈ space v ↔ ∃ A, fill v A = B := Iff.rfl

theorem counts [Fintype F] (v : K → F) [h : Fintype ↥(space v)] :
    Fintype.card ↥(space v) = Fintype.card F ^ (Fintype.card K)^2 := by
  let e : (K × K → F) ≃ ↥(space v) := Equiv.ofInjective (fill v) (fill_inj v)
  rw [← Fintype.card_congr e,Fintype.card_fun,Fintype.card_prod,sq]

end
end EightCycle.Shifts
