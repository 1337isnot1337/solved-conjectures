import Conjectures.JointWordCluster

/-! The finite cluster can be tracked without ranking the rest of the
partition. These identities apply both to real mass and to residue sums. -/

namespace FerayNonpower.Joint

open Finset Equiv
open scoped Classical
noncomputable section

variable {P G : Type*} [AddCommGroup G] {i j : P} {S : Finset P}

theorem slots_image (i j : P) (S : Finset P) :
    S.image (joinedSlot i j) = if j ∈ S then insert i (S.erase j) else S := by
  have he (T : Finset P) (hj : j ∉ T) : T.image (joinedSlot i j) = T := by
    refine (image_congr (g := id) (fun k hk => ?_)).trans image_id
    exact ite_eq_right (show k ≠ j from fun h => hj (h ▸ hk))
  split
  · next hj =>
    conv_lhs => rw [← insert_erase hj,image_insert]
    rw [he _ (notMem_erase _ _)]
    simp only [joinedSlot,ite_true]
  exact he _ (by assumption)

theorem pool_on (x : P → G) (i : P) (hj : j ∉ S) :
    ∑ k ∈ S, pool i j x k = (∑ k ∈ S, x k) + if i ∈ S then x j else 0 := by
  have he (k : P) (hk : k ∈ S) :
      pool i j x k = x k + if k = i then x j else 0 := by
    have hn : k ≠ j := fun h => hj (h ▸ hk)
    by_cases hi : k = i <;> simp [pool,hn,hi]
  rw [sum_congr rfl he,Finset.sum_add_distrib]
  simp

def gain (x : P → G) (S : Finset P) (i j : P) :=
  if i ∈ S then if j ∈ S then 0 else x j else if j ∈ S then x i else 0

theorem pool_sum (x : P → G) (hij : i ≠ j) (S : Finset P) :
    ∑ k ∈ S.image (joinedSlot i j), pool i j x k = (∑ k ∈ S, x k) + gain x S i j := by
  rw [slots_image,gain]
  by_cases hj : j ∈ S
  · rw [ite_eq_left hj,pool_on _ _ (by simp [Ne.symm hij]),ite_eq_left (mem_insert_self _ _)]
    have he := Finset.sum_erase_add S x hj
    by_cases hi : i ∈ S
    · have hi' := mem_erase.mpr ⟨hij,hi⟩
      rw [insert_eq_of_mem hi',he]
      simp [hi,hj]
    rw [Finset.sum_insert (by simp [hi])]
    simp only [ite_eq_right hi,ite_eq_left hj]
    rw [← he]
    abel
  rw [ite_eq_right hj,pool_on x i hj]
  simp [hj]

theorem children_sum (x : P → G) (a : G) (i : P) (S : Finset P) :
    ∑ k ∈ children i S, branch i a x k = ∑ k ∈ S, x k := by
  have he : ∑ k ∈ S.image some, branch i a x k =
      (∑ k ∈ S, x k) - if i ∈ S then a else 0 := by
    rw [sum_image (fun _ _ _ _ => Option.some.inj)]
    simp [branch,spike,Finset.sum_sub_distrib]
  unfold children
  split
  · next hi =>
    rw [Finset.sum_insert (by simp),he,ite_eq_left hi]
    simp only [branch]
    abel
  · next hi => rw [he,ite_eq_right hi,sub_zero]

end
end FerayNonpower.Joint
