import Conjectures.SumCurveOutput
import Mathlib.Data.Int.Interval

namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

def family (n k : ℕ) := (Icc (1:ℤ) n).powersetCard k

def maximum (n k : ℕ) := (family n k).sup fun A => (sums A).card

def ratio (n k : ℕ) : ℝ := (maximum n k : ℝ)/n

@[simp] theorem mem_family : A ∈ family n k ↔ Inside n A ∧ A.card = k :=
  mem_powersetCard

theorem coat (n : ℕ) : (Icc (1:ℤ) n).card = n := by
  rw [Int.card_Icc];omega

theorem optimum (hk : k ≤ n) :
    ∃ A, Inside n A ∧ A.card = k ∧ (sums A).card = maximum n k := by
  obtain ⟨A,ha,hc⟩ := exists_subset_card_eq (hk.trans_eq (coat n).symm)
  have h : (family n k).Nonempty := ⟨_,mem_family.mpr ⟨ha,hc⟩⟩
  obtain ⟨B,hB,hb⟩ := exists_mem_eq_sup (family n k) h (fun A => (sums A).card)
  exact ⟨B,(mem_family.mp hB).1,(mem_family.mp hB).2,hb.symm⟩

theorem extend (ha : Inside n A) (hb : A.card ≤ k) (hk : k ≤ n) :
    (sums A).card ≤ maximum n k := by
  obtain ⟨B,hAB,hB,hc⟩ := exists_subsuperset_card_eq ha hb (hk.trans_eq (coat n).symm)
  exact (card_le_card (sums_mono hAB)).trans
    (le_sup (f:=fun X => (sums X).card) (mem_family.mpr ⟨hB,hc⟩))

theorem Inside.sums_le (ha : Inside n A) : (sums A).card ≤ 2*n := by
  rw [← coat (2*n)]
  apply card_le_card
  intro z hz
  obtain ⟨⟨i,j⟩,hp,rfl⟩ := mem_image.mp hz
  obtain ⟨hi,hj⟩ := mem_product.mp hp
  have := mem_Icc.mp (ha hi)
  have := mem_Icc.mp (ha hj)
  simp only [mem_Icc]
  omega

theorem ratio_nonneg (n k : ℕ) : 0 ≤ ratio n k := by unfold ratio;positivity

theorem ratio_upper (n k : ℕ) : ratio n k ≤ 2 := by
  by_cases hn : n = 0
  · simp [ratio,hn]
  have hm : maximum n k ≤ 2*n :=
    Finset.sup_le fun A h => (mem_family.mp h).1.sums_le
  rw [ratio,div_le_iff₀ (by positivity : 0 < (n:ℝ))]
  exact_mod_cast hm

end
end SumCurve
