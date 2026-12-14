import Conjectures.FerayWordConjugateOverlap

/-! A starting point in a marked set reaches either an exit or a
representative of its cycle before visiting more points than the size
of the set. An exit is the last marked point of a run. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

def cycleAnchors (g : S n) : Finset (Fin n) :=
  Finset.univ.image (fun q : Quotient (SameCycle.setoid g) => q.out)

theorem cycleAnchors_card (g : S n) : (cycleAnchors g).card ≤ cycleCount g := by
  unfold cycleAnchors cycleCount
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact Finset.card_image_le

private theorem anchor_or_exit (g : S n) (A : Finset (Fin n)) (x : Fin n) :
    ∃ k : ℕ, (g^k) x ∈ leavingMarks A g ∪ cycleAnchors g := by
  let q := Quotient.mk (SameCycle.setoid g) x
  have he : g.SameCycle q.out x := Quotient.mk_out (s := SameCycle.setoid g) x
  obtain ⟨j,_,_,hj⟩ := SameCycle.exists_pow_eq g he.symm
  exact ⟨j, Finset.mem_union_right _ (hj.symm ▸
    (Finset.mem_image_of_mem (fun p : Quotient (SameCycle.setoid g) => p.out)
      (Finset.mem_univ q)))⟩

private theorem first_visit {g : S n} {x : Fin n} {E : Finset (Fin n)}
    (h : ∃ k : ℕ, (g^k) x ∈ E) {i j : ℕ} (hij : i < j) (hj : j ≤ Nat.find h) :
    (g^i) x ≠ (g^j) x := by
  intro he
  let m := Nat.find h - j
  apply Nat.find_min h (show m + i < Nat.find h by unfold m; omega)
  rw [pow_add, Perm.mul_apply, he, ← Perm.mul_apply, ← pow_add,
    show m + j = Nat.find h by unfold m; omega]
  exact Nat.find_spec h

theorem marked_run (g : S n) (A : Finset (Fin n)) {x : Fin n} (hx : x ∈ A) :
    ∃ k < A.card, (g^k) x ∈ leavingMarks A g ∪ cycleAnchors g := by
  have h := anchor_or_exit g A x
  let k := Nat.find h
  have hm : ∀ j ≤ k, (g^j) x ∈ A := by
    intro j
    induction j with
    | zero => simpa
    | succ j ih =>
      intro hj
      rw [pow_succ', Perm.mul_apply]
      by_contra h₀
      exact Nat.find_min h (show j < k from hj) (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨ih (by omega),h₀⟩))
  have hc : (Finset.range (k+1)).card ≤ A.card := by
    apply Finset.card_le_card_of_injOn (fun i : ℕ => (g^i) x)
    · exact fun j hj => hm j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    · intro i hi j hj he
      rcases lt_trichotomy i j with hlt | h₀ | hgt
      · exact False.elim (first_visit h hlt (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) he)
      · exact h₀
      · exact False.elim (first_visit h hgt (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) he.symm)
  rw [Finset.card_range] at hc
  exact ⟨k,hc,Nat.find_spec h⟩


end
end FerayConjugatePowerWord.Mixture
