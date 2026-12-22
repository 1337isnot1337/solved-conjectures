import Conjectures.YanPengBalanceDefs

namespace YanPengSparsePerfection.Turan
open Finset

variable {V : Type} {q : ℕ} {U : Finset V} {c : V → Fin q}

theorem exists_balanced (hq : 0 < q) (U : Finset V) :
    ∃ c : V → Fin q, Balanced c U := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0,hq⟩, by simp [Balanced,part]⟩
  | @insert x U hx ih =>
    obtain ⟨c,hc⟩ := ih
    obtain ⟨i,_,hmin⟩ := exists_min_image (univ : Finset (Fin q))
      (fun j => (part c U j).card) ⟨⟨0,hq⟩,mem_univ _⟩
    let d := Function.update c x i
    have he (j : Fin q) : (part d (insert x U) j).card =
        (part c U j).card + if i = j then 1 else 0 := by
      have hsub : x ∉ part c U j := fun h => hx (mem_filter.mp h).1
      have hbase : part d U j = part c U j := by
        apply filter_congr
        intro y hy
        have hne : y ≠ x := fun h => hx (h ▸ hy)
        simp [d,hne]
      unfold part at hbase hsub ⊢
      rw [filter_insert,hbase]
      by_cases h : i = j
      · simp [d,h,card_insert_of_notMem hsub]
      · simp [d,h]
    refine ⟨d,fun j l => ?_⟩
    rw [he,he]
    split_ifs with hj hl hl
    · subst j
      subst l
      omega
    · subst j
      exact Nat.add_le_add_right ((hmin l (mem_univ l)).trans (by omega)) _
    · have := hc j l
      omega
    · have := hc j l
      omega

theorem Balanced.lower (hc : Balanced c U) (i : Fin q) :
    U.card ≤ q * ((part c U i).card + 1) := by
  rw [← sum_parts c U]
  simpa using sum_le_sum (s := univ) (fun j _ => hc j i)

theorem Balanced.positive (hc : Balanced c U) (hs : q ≤ U.card) (i : Fin q) :
    0 < (part c U i).card := by
  by_contra! he
  have h : ∑ j, (part c U j).card < ∑ _ : Fin q, 1 := by
    refine sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ i,by omega⟩
    have := hc j i
    omega
  simp [sum_parts] at h
  omega

end YanPengSparsePerfection.Turan
