import Conjectures.JointWordSameRoot
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-! Choose shortest blocks for a finite family, identifying the two
orientations and all starting points before assigning the root indices. -/

namespace FerayNonpower.Joint

open FreeGroup
open scoped Classical
noncomputable section

variable {α K : Type}

/-- Cyclic reduction preserves conjugacy and does not increase length. -/
theorem cyclic_representative (v : List (α × Bool)) :
    ∃ u : List (α × Bool), IsCyclicallyReduced u ∧ SameRoot (mk v) (mk u) ∧
      u.length ≤ v.length := by
  let l := (mk v).toWord
  have he := reduceCyclically.conj_conjugator_reduceCyclically l
  refine ⟨reduceCyclically l, reduceCyclically.isCyclicallyReduced isReduced_toWord,
    SameRoot.symm (Or.inl (isConj_iff.mpr ⟨mk (reduceCyclically.conjugator l), ?_⟩)), ?_⟩
  · rw [inv_mk, mul_mk, mul_mk, he]
    exact mk_toWord
  · apply le_trans _ (show l.length ≤ v.length from norm_mk_le)
    have h := congrArg List.length he
    simp only [List.length_append] at h
    omega

/-- Minimize over positive powers as well as conjugation and inversion.
A shorter block of the representative would shorten the original choice. -/
theorem shortest_block (x : FreeGroup α) (hx : x ≠ 1) :
    ∃ (r : List (α × Bool)) (d : ℕ), 0 < d ∧ SameRoot x (mk r ^ d) ∧
      0 < r.length ∧ IsCyclicallyReduced r ∧
      ∀ (v : List (α × Bool)) (n : ℕ), 0 < n → SameRoot (mk r) (mk v ^ n) →
        r.length ≤ v.length := by
  let P (m : ℕ) := ∃ (u : List (α × Bool)) (d : ℕ), 0 < d ∧
    SameRoot x (mk u ^ d) ∧ IsCyclicallyReduced u ∧ u.length = m
  have he : ∃ m, P m := by
    obtain ⟨u,hr,hu,_⟩ := cyclic_representative x.toWord
    exact ⟨u.length,u,1,Nat.one_pos,by simpa only [pow_one, mk_toWord] using hu,hr,rfl⟩
  obtain ⟨r,d,hd,hr,hc,hl⟩ := Nat.find_spec he
  refine ⟨r,d,hd,hr,?_,hc,?_⟩
  · by_contra! h
    have hz := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simp [hz, ← one_eq_mk, SameRoot, hx] at hr
  · intro v n hn hv
    obtain ⟨u,hu,heq,hlen⟩ := cyclic_representative v
    have hs := hr.trans ((hv.trans (heq.power n)).power d)
    rw [← pow_mul] at hs
    rw [hl]
    exact le_trans (Nat.find_min' he ⟨u,n*d,Nat.mul_pos hn hd,hs,hu,rfl⟩) hlen

/-- Quotient the indices of the input family, so every root is used
and the empty family requires no dummy representative. -/
theorem choose_blocks [Fintype K] (w : K → FreeGroup α) (hw : ∀ k, w k ≠ 1) :
    ∃ (J : Type) (_ : Fintype J) (b : J → List (α × Bool)) (pick : K → J) (d : K → ℕ),
      Function.Surjective pick ∧ (∀ k, 0 < d k) ∧
      (∀ k, SameRoot (w k) (mk (b (pick k)) ^ d k)) ∧ (∀ i, 0 < (b i).length) ∧
      (∀ i, IsCyclicallyReduced (b i)) ∧
      (∀ i (v : List (α × Bool)) (n : ℕ), 0 < n → SameRoot (mk (b i)) (mk v ^ n) →
        (b i).length ≤ v.length) ∧ (∀ i j, SameRoot (mk (b i)) (mk (b j)) → i = j) := by
  choose r d hd hr hp hc hm using fun k => shortest_block (w k) (hw k)
  let S : Setoid K := {
    r := fun i j => SameRoot (mk (r i)) (mk (r j))
    iseqv := ⟨fun _ => SameRoot.refl _, fun h => SameRoot.symm h,
      fun h h' => SameRoot.trans h h'⟩ }
  let q := Quotient.mk S
  have hq : Function.Surjective q := fun i => ⟨i.out,Quotient.out_eq i⟩
  refine ⟨Quotient S,Fintype.ofSurjective q hq,fun i => r i.out,q,d,hq,hd,?_,
    fun i => hp i.out,fun i => hc i.out,fun i => hm i.out,?_⟩
  · intro k
    have h : SameRoot (mk (r (q k).out)) (mk (r k)) := Quotient.mk_out (s := S) k
    exact (hr k).trans (h.symm.power (d k))
  · intro i j hij
    exact (Quotient.out_eq i).symm.trans ((Quotient.sound hij).trans (Quotient.out_eq j))

end
end FerayNonpower.Joint
