import Conjectures.SaxtonDerivative
import Conjectures.SaxtonFactor
import Conjectures.SaxtonSlices

namespace Saxton
open Finset
noncomputable section

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

abbrev ones (_ : I) : ℕ := 1

omit [DecidableEq J] in
theorem single_lower {i : I} (hi : i ∈ R) :
    target ones R = Finsupp.single i 1 + target ones (R.erase i) := by
  rw [target,← add_sum_erase R _ hi];rfl

theorem delete_zero {i : I} (hi : i ∈ R) (hc : B.card = (R.erase i).card) :
    (product c R B).coeff (target ones (R.erase i)) = weight c ones (R.erase i) B := by
  let a : I → ℕ := fun k => if k = i then 0 else 1
  have ht : target a (R.erase i) = target ones (R.erase i) := by
    unfold target
    exact sum_congr rfl fun k hk => by simp [a,(mem_erase.mp hk).1,ones]
  have hb : B.card = budget a (R.erase i) := by
    rw [hc,budget]
    apply Eq.trans _ (sum_congr (s₁:=R.erase i) (f:=ones) rfl
       fun k hk => (show ones k = a k by simp [a,(mem_erase.mp hk).1,ones]))
    simp [ones]
  have hd : Disjoint (R.erase i) {i} := by simp
  have he := weight_factor (c:=c) hd (disjoint_empty_right (s:=B))
    (by simp) hb
  have hu : R.erase i ∪ {i} = R := by simp [hi]
  have h₀ : target a R = target ones (R.erase i) := by
    rw [← ht,target,← add_sum_erase R _ hi]
    simp [a,target]
  have h₁ : weight c a {i} ∅ = 1 := by simp [weight,product,target,a]
  rw [hu,union_empty,h₁,mul_one,weight,h₀,weight,ht] at he
  exact he

theorem missing_zeros {i : I} (hi : i ∈ R) (hn : ¬ Survives c ones R D) :
    ZeroSum D (R.erase i).card (c i) (weight c ones (R.erase i)) := by
  intro T ht hs
  have he : weight c ones R T = 0 := by
    by_contra h
    apply hn
    exact ⟨T,ht,by simpa [budget,ones,card_erase_add_one hi] using hs,h⟩
  rw [weight,single_lower hi,add_comm] at he
  have hd := derivative_id hi c T (target ones (R.erase i))
  rw [he,zero_mul] at hd
  refine Eq.trans ?_ hd.symm
  exact sum_congr rfl fun j hj => by rw [delete_zero hi (by rw [card_erase_of_mem hj,hs];omega)]
end
end Saxton
