import Conjectures.GrekosGrowthOptions
import Conjectures.GrekosOrderGrowth

/-! Identify exact finite sums of natural numbers with the pointwise
sumsets used to define the order of a subset of the integers. -/

namespace GrekosOrderGrowth
open Pointwise Finset
noncomputable section

variable {A : Set ℕ} {b k : ℕ → ℕ} {h l : ℕ} {J : Set ℕ}

def integers (A : Set ℕ) : Set ℤ := (fun n : ℕ => (n : ℤ)) '' A

theorem integers_bdd (A : Set ℕ) : BddBelow (integers A) := by
  refine ⟨0,?_⟩
  rintro _ ⟨n,_,rfl⟩
  exact Int.natCast_nonneg _

theorem without_eq (A : Set ℕ) (b : ℕ → ℕ) (J : Set ℕ) :
    integers (without A b J) = integers A \ (fun i => (b i : ℤ)) '' J := by
  ext z
  constructor
  · rintro ⟨x,⟨hx,he⟩,rfl⟩
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    rintro ⟨i,hi,h⟩
    exact he i hi (Int.ofNat_inj.mp h)
  rintro ⟨⟨x,hx,rfl⟩,he⟩
  refine ⟨x,⟨hx,?_⟩,rfl⟩
  intro i hi e
  exact he ⟨i,hi,by simp [e]⟩

theorem sumset_iff (A : Set ℕ) (l : ℕ) (z : ℤ) :
    z ∈ l • integers A ↔ ∃ n : ℕ, Rep A l n ∧ (n:ℤ) = z := by
  induction l generalizing z with
  | zero =>
    rw [zero_nsmul,Set.mem_zero]
    constructor
    · rintro rfl
      exact ⟨0,⟨Fin.elim0,fun i => i.elim0,by simp⟩,rfl⟩
    rintro ⟨_,⟨v,_,rfl⟩,rfl⟩
    simp
  | succ l ih =>
    rw [succ_nsmul,Set.mem_add]
    constructor
    · rintro ⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩
      obtain ⟨_,⟨v,hv,rfl⟩,rfl⟩ := (ih x).mp hx
      refine ⟨_,⟨Fin.cons y v,?_,rfl⟩,?_⟩
      · intro j
        cases j using Fin.cases with
        | zero => simpa using hy
        | succ i => simpa using hv i
      simp [Fin.sum_univ_succ,add_comm]
    rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    let t : ℕ := ∑ i : Fin l, v i.succ
    refine ⟨t,(ih _).mpr ⟨t,⟨fun i => v i.succ,fun i => hv i.succ,rfl⟩,rfl⟩,
      v 0,⟨_,hv 0,rfl⟩,?_⟩
    simp [t,Fin.sum_univ_succ,add_comm]

theorem cast_mem (A : Set ℕ) (l n : ℕ) : (n:ℤ) ∈ l • integers A ↔ Rep A l n := by
  simp [sumset_iff]

theorem maximum_exists (h : ℕ) (k : ℕ → ℕ) (hk : ∀ i, h ≤ k i ∧ k i ≤ 2*h-2)
    (J : Set ℕ) : ∃ l, Maximum h k J l := by
  let U := insert h (k '' J)
  have bdd : BddAbove U := by
    refine ⟨2*h-2,?_⟩
    rintro _ (rfl|⟨i,_,rfl⟩)
    · exact (hk 0).1.trans (hk 0).2
    exact (hk i).2
  have mem : h ∈ U := Set.mem_insert _ _
  exact ⟨sSup U,le_csSup bdd mem,fun i hi => le_csSup bdd (.inr ⟨i,hi,rfl⟩),
    Nat.sSup_mem ⟨h,mem⟩ bdd⟩
end
end GrekosOrderGrowth
