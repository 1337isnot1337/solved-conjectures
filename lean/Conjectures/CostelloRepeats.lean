import Conjectures.CostelloProjection
import Conjectures.CostelloUnits

namespace Costello
open Finset
noncomputable section

open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {n m : ℕ} {a : I → ℤ}

def repeats (a : I → ℤ) (n : ℕ) :=
  (solutions a n).filter fun x => ¬ Function.Injective x

theorem Rich.size (ha : Rich a) : 3 ≤ Fintype.card I := by
  obtain ⟨i,j,k,hij,hjk,hik,_⟩ := ha
  simpa [hij,hik,hjk] using card_le_univ ({i,j,k} : Finset I)

theorem Rich.total_le (ha : Rich a) (n : ℕ) : total a n ≤ n^(Fintype.card I-1) := by
  obtain ⟨m,_,_,_,_,_,hm,_⟩ := ha
  let π : solutions a n → (↥(univ.erase m) → Fin n) := fun x j => x.val j.val
  have hπ : Function.Injective π := fun x y h => Subtype.ext
    (recover x.property y.property m hm fun i hi =>
      congrFun h ⟨i,mem_erase.mpr ⟨hi,mem_univ _⟩⟩)
  have hu := Fintype.card_le_of_injective π hπ
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
    card_erase_of_mem (mem_univ _),card_univ] at hu
  exact hu

theorem repeats_le (ha : Rich a) (n : ℕ) : (repeats a n).card ≤ (Fintype.card I)^2*n^(Fintype.card I - 1 - 1) := by
  let s := fun p : I × I => (solutions a n).filter fun x => p.1 ≠ p.2 ∧ x p.1 = x p.2
  have h (p : I × I) : (s p).card ≤ n^(Fintype.card I - 1 - 1) := by
    obtain ⟨i,j⟩ := p
    by_cases hij : i = j
    · simp [s,hij]
    obtain ⟨m,hmi,hmj,hm⟩ := ha.spare i j
    apply projection (filter_subset _ _) m i hm hmi.symm
    intro x hx y hy hd
    exact (mem_filter.mp hx).2.2.trans
      ((hd j (Ne.symm hij) hmj.symm).trans (mem_filter.mp hy).2.2.symm)
  have hsub : repeats a n ⊆ univ.biUnion s := by
    intro x hx
    obtain ⟨hs,hn⟩ := mem_filter.mp hx
    unfold Function.Injective at hn
    push Not at hn
    obtain ⟨i,j,hij,hne⟩ := hn
    exact mem_biUnion.mpr ⟨(i,j),mem_univ _,mem_filter.mpr ⟨hs,hne,hij⟩⟩
  apply (card_le_card hsub).trans
  apply card_biUnion_le.trans
  exact (sum_le_sum fun i _ => h i).trans (by
    rw [sum_const,card_univ,Fintype.card_prod,smul_eq_mul,sq])

end
end Costello
