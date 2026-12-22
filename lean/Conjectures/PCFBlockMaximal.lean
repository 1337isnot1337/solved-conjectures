import Conjectures.PCFBlockCore
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max

/-! Maximize the number of centers with disjoint cores. Every rigid
vertex then has a core meeting one in the family. -/

namespace PCF
open Finset
noncomputable section

variable {V C : Type} [DecidableEq V] [DecidableEq C]

structure Centers (N : V → Finset V) (A : V → Finset C) (Q : ℕ) (a : ℝ)
    (I : Finset V) : Prop where
  rigid : ∀ x ∈ I, Rigid N A Q a x
  disjoint : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → Disjoint (core N A Q a x) (core N A Q a y)
  meet : ∀ z, Rigid N A Q a z → ∃ x ∈ I, ¬ Disjoint (core N A Q a x) (core N A Q a z)

variable {N : V → Finset V} {A : V → Finset C} {Q : ℕ} {a : ℝ} {x y z : V}

theorem centers_exist [Fintype V] (hd : ∀ v, (N v).card ≤ Q)
    (ha : 0 < a) (small : a ≤ 1/100) (big : 1 ≤ a^2*Q) :
    ∃ I, Centers N A Q a I := by
  classical
  let D := core N A Q a
  let P (I : Finset V) := (∀ x ∈ I, Rigid N A Q a x) ∧
    (∀ x ∈ I, ∀ y ∈ I, x ≠ y → Disjoint (D x) (D y))
  let F := univ.filter P
  have ne : F.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [P]⟩⟩
  obtain ⟨I,hI,hmax⟩ := exists_max_image F card ne
  obtain ⟨hr,disj⟩ := (mem_filter.mp hI).2
  refine ⟨I,hr,disj,?_⟩
  intro z hz
  by_contra! none
  have out : z ∉ I := by
    intro inside
    have hQ : 0 < (Q:ℝ) := by
      by_contra! bad
      linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) bad,big]
    have pos := lt_of_lt_of_le (mul_pos (by linarith : 0 < 1-4*a) hQ)
      (hz.core_size (hd z) ha small big)
    obtain ⟨v,hv⟩ := card_pos.mp (Nat.cast_pos.mp pos)
    exact disjoint_left.mp (none z inside) hv hv
  have valid : insert z I ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · intro v hv
      rcases mem_insert.mp hv with rfl|hv
      · exact hz
      exact hr v hv
    intro i hi j hj hne
    rcases mem_insert.mp hi with rfl|hi'
    · rcases mem_insert.mp hj with rfl|hj'
      · exact absurd rfl hne
      exact (none _ hj').symm
    rcases mem_insert.mp hj with rfl|hj'
    · exact none i hi'
    exact disj i hi' j hj' hne
  have := hmax _ valid
  rw [card_insert_of_notMem out] at this
  omega

end
end PCF
