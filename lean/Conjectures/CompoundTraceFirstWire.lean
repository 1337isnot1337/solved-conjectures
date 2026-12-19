import Conjectures.CompoundTraceCompounds

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}

variable [Fintype I] [Fintype J] [Fintype K]
  {a b : J ↪ I}


theorem first_wire (E : I → I → ℝ) (i j : I) :
    Z E (put 0 i 1) (put 0 j 1) univ univ = Z (wire E i j) 0 0 univ univ := by
  have hr : perfect E (univ.erase i) univ = 0 :=
    unbalanced _ (by
      rw [card_erase_of_mem (mem_univ i)]
      have := card_pos.mpr (⟨i,mem_univ _⟩ : (univ : Finset I).Nonempty)
      omega)
  have hc : perfect E univ (univ.erase j) = 0 :=
    unbalanced _ (by
      rw [card_erase_of_mem (mem_univ j)]
      have := card_pos.mpr (⟨j,mem_univ _⟩ : (univ : Finset I).Nonempty)
      omega)
  unfold perfect at hr hc
  have he := opened E (mem_univ i) (mem_univ j) (r:=0) (c:=0) rfl rfl (x:=1) one_pos
  rw [inv_one,hr,hc,mul_zero,add_zero,add_zero] at he
  exact he.trans (attach E (mem_univ i) (mem_univ j)).symm

omit [Fintype I] in
theorem fill_first (a : J ↪ I) (k : J) (z : J → ℝ) (hz : z k = 1) :
    fill a univ z = put 0 (a k) 1 + fill a (univ.erase k) z := by
  have hm := fill_new a (notMem_erase k univ) (0 : I → ℝ) rfl z z (fun _ _ => rfl)
  rwa [zero_add,insert_erase (mem_univ _),hz] at hm

theorem unroll (hE : Positive E) (a b : J ↪ I) (k : J) {ε : ℝ} (he : 0 < ε) :
    ∃ z : J → ℝ, (∀ j, 0 < z j) ∧
      Z E (fill a univ z) (fill b univ z⁻¹) univ univ ≤
        2^(Fintype.card J-1) * Z (wires E a b univ) 0 0 univ univ + ε := by
  let s := univ.erase k
  have hn (i : I) : ∀ j, 0 ≤ put 0 i 1 j := by
    intro j
    unfold put
    split <;> simp
  have h0 (f : J ↪ I) : ∀ j ∈ s, put 0 (f k) 1 (f j) = 0 :=
    fun j hj => by simp [put,(mem_erase.mp hj).1]
  obtain ⟨z,hz,hu⟩ := unfurl hE a b s (R:=univ) (C:=univ)
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
    (hn (a k)) (hn (b k)) (h0 a) (h0 b) he
  let w := put z k 1
  have hw : w k = 1 := put_self _ _ _
  have hwe (j : J) (hj : j ∈ s) : w j = z j := put_else _ _ _ _ (mem_erase.mp hj).1
  have hq := wires_cons E a b (notMem_erase k univ)
  rw [insert_erase (mem_univ k)] at hq
  refine ⟨w,fun j => ?_,?_⟩
  · unfold w put
    split
    · exact one_pos
    exact hz _
  rw [fill_first _ _ _ hw,fill_first b k w⁻¹ (by rw [Pi.inv_apply,hw,inv_one]),
    fill_eq a hwe,fill_eq b (s:=s) (z:=w⁻¹) (w:=z⁻¹)
      (fun j hj => congrArg Inv.inv (hwe j hj)),hq,← first_wire]
  simpa only [s,card_erase_of_mem (mem_univ k),card_univ] using hu

end
end CompoundTrace
