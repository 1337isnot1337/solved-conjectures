import Conjectures.OddEquationProjection

namespace OddEquation.Law
open Finset
noncomputable section

open scoped Classical
variable (e : Law) {n : ℕ}

def hits (j : Fin n) := (e.sols n).filter fun x => ∃ i, x i = j

def simple (n : ℕ) := (e.sols n).filter Function.Injective

def repeats (n : ℕ) := (e.sols n).filter fun x => ¬ Function.Injective x

theorem hits_le (j : Fin n) : (e.hits j).card ≤ (e.d+1)*n^(e.d-1) := by
  let s := fun i : e.I => (e.sols n).filter fun x => x i = j
  have h (i : e.I) : (s i).card ≤ n^(e.d-1) := by
    obtain ⟨m,hm⟩ := e.off_nonempty i
    apply e.projection (filter_subset _ _) m i (mem_erase.mp hm).1.symm
    exact fun _ hx _ hy _ => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  have hsub : e.hits j ⊆ univ.biUnion s := by
    intro x hx
    obtain ⟨hs,i,hi⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hs,hi⟩⟩
  apply (card_le_card hsub).trans
  apply card_biUnion_le.trans
  exact (sum_le_sum fun i _ => h i).trans (by rw [sum_const,card_univ,e.size,smul_eq_mul])

theorem repeats_le (n : ℕ) : (e.repeats n).card ≤ (e.d+1)^2*n^(e.d-1) := by
  let s := fun p : e.I × e.I => (e.sols n).filter fun x => p.1 ≠ p.2 ∧ x p.1 = x p.2
  have h (p : e.I × e.I) : (s p).card ≤ n^(e.d-1) := by
    obtain ⟨i,j⟩ := p
    by_cases hij : i = j
    · simp [s,hij]
    have he : ((univ.erase i).erase j).Nonempty := by
      rw [← Finset.card_pos,card_erase_of_mem (mem_erase.mpr ⟨(Ne.symm hij),mem_univ _⟩),e.erase_card]
      have := e.lower
      omega
    obtain ⟨m,hm⟩ := he
    have hm' := mem_erase.mp hm
    apply e.projection (filter_subset _ _) m i (mem_erase.mp hm'.2).1.symm
    intro x hx y hy hd
    exact (mem_filter.mp hx).2.2.trans
      ((hd j (Ne.symm hij) hm'.1.symm).trans (mem_filter.mp hy).2.2.symm)
  have hsub : e.repeats n ⊆ univ.biUnion s := by
    intro x hx
    obtain ⟨hs,hn⟩ := mem_filter.mp hx
    unfold Function.Injective at hn
    push Not at hn
    obtain ⟨i,j,hij,hne⟩ := hn
    exact mem_biUnion.mpr ⟨(i,j),mem_univ _,mem_filter.mpr ⟨hs,hne,hij⟩⟩
  apply (card_le_card hsub).trans
  apply card_biUnion_le.trans
  exact (sum_le_sum fun i _ => h i).trans (by
    rw [sum_const,card_univ,Fintype.card_prod,e.size,smul_eq_mul,sq])

end
end OddEquation.Law
