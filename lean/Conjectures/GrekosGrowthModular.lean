import Conjectures.GrekosGrowthRep

/-! A complete labelled row accounts for distinct summands. The other
summands form a representation of length exactly the size difference. -/

namespace GrekosOrderGrowth
open Finset
open scoped Classical
noncomputable section

variable {P S T : Set ℕ} {h k m R b H N : ℕ}

namespace GapRows

theorem add_term {u v : ℕ} (h : Rep P k u) (hv : v ∈ P) : Rep P (k+1) (v+u) := by
  obtain ⟨x,mem,total⟩ := h
  refine ⟨Fin.cons v x,?_,?_⟩
  · intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact hv
    simpa using mem i
  rw [Fin.sum_univ_succ]
  simp [total]

theorem sum_of_set {I : Type} {J : Finset I} {x : I → ℕ}
    (mem : ∀ i ∈ J, x i ∈ S) : Rep S J.card (∑ i ∈ J, x i) := by
  induction J using Finset.induction_on with
  | empty =>
    rw [sum_empty,card_empty]
    exact ⟨Fin.elim0,fun i => i.elim0,by simp⟩
  | @insert i J h ih =>
    rw [sum_insert h,card_insert_of_notMem h]
    exact add_term (ih (fun j hj => mem _ (mem_insert_of_mem hj))) (mem _ (mem_insert_self _ _))

private theorem sum_mod {I : Type} (J : Finset I) {x y : I → ℕ}
    (hm : ∀ i, x i ≡ y i [MOD m]) : (∑ i ∈ J, x i) ≡ ∑ i ∈ J, y i [MOD m] := by
  induction J using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]
  | @insert i J h ih =>
    rw [sum_insert h,sum_insert h]
    exact (hm i).add ih

/-- A possible complement of the row in a sum congruent to zero. -/
def Complement (S : Set ℕ) (h m z : ℕ) : Prop :=
  ∃ x : Fin (h-2) → ℕ, (∀ j, x j ∈ S) ∧ z + (∑ j, x j) ≡ 0 [MOD m]

theorem complement_of_row {r l : ℕ} {x : Fin r → ℕ} {y : Fin l → ℕ}
    (hx : ∀ j, x j ∈ S) (ht : ∑ j, x j = N) (target : m ∣ N)
    (f : Fin l ↪ Fin r) (hv : ∀ j, x (f j) ≡ y j [MOD m])
    (h0 : 0 ∈ S) (hl : r-l ≤ h-2) : Complement S h m (∑ j, y j) := by
  let J := univ.image f
  let K := univ \ J
  have size : K.card = r-l := by
    rw [show K = univ \ J from rfl,card_sdiff_of_subset (subset_univ _)]
    simp [J,card_image_of_injective _ f.injective]
  have p : Rep S (r-l) (∑ j ∈ K, x j) :=
    size ▸ sum_of_set (J:=K) (fun j _ => hx j)
  obtain ⟨z,hz,e⟩ := p.longer h0 hl
  have total : (∑ j, x (f j)) + (∑ j ∈ K, x j) = N := by
    have w : ∑ i ∈ J, x i = ∑ j, x (f j) := sum_image (fun _ _ _ _ => fun e => f.injective e)
    rw [← w,add_comm,sum_sdiff (subset_univ _),ht]
  refine ⟨z,hz,?_⟩
  rw [e]
  exact ((sum_mod univ (x:=fun j => x (f j)) hv).symm.add_right _).trans
    (total.symm ▸ Nat.modEq_zero_iff_dvd.mpr target)

theorem no_double {y z : ℕ} (sep : Separated S h m b)
    (hy : Complement S h m y) (hz : z+b ≡ y [MOD m]) : ¬ Complement S h m z := by
  obtain ⟨v,hv,ev⟩ := hy
  rintro ⟨u,hu,eu⟩
  apply sep u v hu hv
  apply Nat.ModEq.add_left_cancel' z
  rw [← add_assoc]
  exact eu.trans (((hz.add_right _).trans ev).symm)

end GapRows
end
end GrekosOrderGrowth
