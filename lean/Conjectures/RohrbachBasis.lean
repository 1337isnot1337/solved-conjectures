import Conjectures.RohrbachCore

namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


/-- Ordinary bases, with 0 counted and repeated summands allowed. -/
def BasisAt (n : ℕ) (A : Finset ℤ) :=
  A ⊆ Icc (0:ℤ) n ∧ ∀ i : ℕ, i ≤ n → ∃ x ∈ A, ∃ y ∈ A, x+y = (i:ℤ)

def g (n : ℕ) := sInf {k : ℕ | ∃ A, BasisAt n A ∧ A.card = k}

def reach (k : ℕ) := sSup {n : ℕ | ∃ A, BasisAt n A ∧ A.card ≤ k}

theorem rep_two {x : ℤ} : Rep A 2 x ↔ ∃ a ∈ A, ∃ b ∈ A, a+b=x := by
  constructor
  · rintro ⟨f,hf,h⟩
    rw [Fin.sum_univ_two] at h
    exact ⟨_,hf 0,_,hf 1,h⟩
  rintro ⟨a,ha,b,hb,h⟩
  refine ⟨fun i => if i = 0 then a else b,fun i => ?_,?_⟩
  · dsimp only; split <;> assumption
  simpa [Fin.sum_univ_two] using h

theorem BasisAt.zero (h : BasisAt n A) : 0 ∈ A := by
  obtain ⟨x,hx,y,hy,he⟩ := h.2 0 (Nat.zero_le _)
  have h₁ := (mem_Icc.mp (h.1 hx)).1
  have h₂ := (mem_Icc.mp (h.1 hy)).1
  rwa [show (0:ℤ) = x by omega]

theorem BasisAt.lower (h : BasisAt n A) : F true 2 n + 1 ≤ A.card := by
  have he : Basis true (A.erase 0) 2 n := by
    refine ⟨fun _ _ hx => (mem_Icc.mp (h.1 (mem_erase.mp hx).2)).1,?_⟩
    rw [insert_erase h.zero]
    exact fun i hi => rep_two.mpr (h.2 i (by omega))
  exact (Nat.add_le_add_right (F_le he) 1).trans_eq (card_erase_add_one h.zero)

theorem BasisAt.truncate (h : Basis true A 2 n) : BasisAt n (insert 0 A ∩ Icc (0:ℤ) n) := by
  refine ⟨inter_subset_right,fun i hi => ?_⟩
  obtain ⟨x,hx,y,hy,he⟩ := rep_two.mp (h.2 i (by omega))
  have hx' := h.1.zero rfl x hx
  have hy' := h.1.zero rfl y hy
  exact ⟨x,mem_inter.mpr ⟨hx,mem_Icc.mpr (by omega)⟩,
    y,mem_inter.mpr ⟨hy,mem_Icc.mpr (by omega)⟩,he⟩

theorem optimal (n : ℕ) : ∃ A, BasisAt n A ∧ A.card = g n := by
  have h := BasisAt.truncate (full true (by decide : 0 < 2) n)
  exact Nat.sInf_mem (s:={k : ℕ | ∃ A, BasisAt n A ∧ A.card = k}) ⟨_,_,h,rfl⟩

theorem BasisAt.g_le (h : BasisAt n A) : g n ≤ A.card :=
  Nat.sInf_le (show A.card ∈ {k : ℕ | ∃ B, BasisAt n B ∧ B.card = k} from ⟨A,h,rfl⟩)

theorem zero_counted (n : ℕ) : g n = F true 2 n + 1 := by
  obtain ⟨B,hB,hek⟩ := optimal n
  obtain ⟨A,hA,he⟩ := attained true (by decide : 0 < 2) n
  refine le_antisymm ?_ (hB.lower.trans_eq hek)
  exact (BasisAt.truncate hA).g_le.trans ((card_le_card inter_subset_left).trans
    ((card_insert_le _ _).trans_eq (by rw [he])))

end
end Rohrbach
