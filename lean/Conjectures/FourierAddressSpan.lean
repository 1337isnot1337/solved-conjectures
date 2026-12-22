import Conjectures.FourierAddressSupport
import Conjectures.FourierCircuitBasic

namespace FourierDim.Address
open Finset Project Module
open scoped Classical

theorem span_top (A : Type) [AddCommGroup A] [Module (ZMod 2) A] [Fintype A]
    [Fintype (Input A)] :
    Submodule.span (ZMod 2) (Pairs.support (coeff (A:=A)) : Set (Space A)) = ⊤ := by
  let D := Submodule.span (ZMod 2) (Pairs.support (coeff (A:=A)) : Set (Space A))
  have rows (a : A) (t : Input A) : row (a,t) ∈ D :=
    Submodule.subset_span (row_mem _)
  apply eq_top_iff.mpr
  rintro ⟨a,g⟩ _
  have addr : ((a,0) : Space A) ∈ D := by
    have eq : ((a,0) : Space A) = row (a,0) - row ((0:A),0) := by
      ext <;> simp [row]
    rw [eq]
    exact D.sub_mem (rows a 0) (rows 0 0)
  have data : ((0,g) : Space A) ∈ D := by
    have eq : ((0,g) : Space A) = ∑ t : Input A, g t • row (0,t) := by
      ext t
      · simp [Prod.fst_sum,row]
      simp only [Prod.snd_sum,Prod.smul_snd,Finset.sum_apply,Pi.smul_apply,row]
      rw [sum_eq_single_of_mem t (mem_univ _)]
      · simp
      intro u _ ne
      simp [ne.symm]
    rw [eq]
    exact D.sum_mem (fun t _ => D.smul_mem _ (rows 0 t))
  simpa using D.add_mem addr data

theorem rank (A : Type) [AddCommGroup A] [Module (ZMod 2) A] [Fintype A]
    [Fintype (Input A)] :
    finrank (ZMod 2) (Submodule.span (ZMod 2) (Pairs.support (coeff (A:=A)) : Set (Space A))) =
      Fintype.card A + finrank (ZMod 2) A := by
  rw [span_top,finrank_top]
  unfold Space
  rw [finrank_prod,finrank_pi,input_card A,add_comm]

end FourierDim.Address
