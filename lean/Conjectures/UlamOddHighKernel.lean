import Conjectures.UlamOddCount

/-! A sunflower of at most b petals. Its size either reaches b or controls the size of the whole family. -/

namespace Ulam.Odd.High
open Finset Filter
open scoped Classical
noncomputable section

open Ulam.Duo Real
variable {V : Type} [DecidableEq V] {n m d r j k i h b : ℕ} {A B J : System V}
  {S T I U : Finset V} {x : V} {t z : ℝ}

variable [Fintype V]

theorem sunflower (a : Uniform d J) (big : (d*(h-1))^d < J.card) :
    ∃ I : Finset V, I.card < d ∧ ∃ M ⊆ around J I, Matching M ∧ M.card = h := by
  have ne : (sizes J d h).Nonempty := by
    by_contra! empty
    have whole := branches_aux a ∅ (by simp) h (Nat.le_refl _)
    rw [← around_card,around_empty,card_empty,Nat.Ico_zero_eq_range,empty] at whole
    exact big.not_ge (by simpa using whole)
  obtain ⟨i,hi⟩ := ne
  obtain ⟨lt,I,eq,G,sub,matchG,cap⟩ := mem_sizes.mp hi
  obtain ⟨M,same,card⟩ := exists_subset_card_eq cap
  exact ⟨I,eq.trans_lt lt,M,same.trans sub,matchG.mono same,card⟩

theorem flower (hd : 0 < d) (a : Uniform d J) (pos : 0 < J.card) (pb : 0 < b) :
    ∃ I : Finset V, I.card < d ∧ ∃ M ⊆ around J I, Matching M ∧ 0 < M.card ∧
      M.card ≤ b ∧ (M.card = b ∨ J.card ≤ (d*M.card)^d) := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases le_or_gt J.card ((d*b)^d) with low | high
    · have p : 0 < b := by
        by_contra! hn
        rw [Nat.eq_zero_of_le_zero hn,mul_zero,zero_pow hd.ne'] at low
        omega
      obtain ⟨I,l,M,sub,mat,hp,c,y⟩ := ih p
      refine ⟨I,l,M,sub,mat,hp,by omega,Or.inr ?_⟩
      rcases y with e | ok
      · rwa [e]
      exact ok
    obtain ⟨I,l,M,sub,mat,c⟩ := sunflower (h:=b+1) a high
    exact ⟨I,l,M,sub,mat,by omega,c.le,Or.inl c⟩

end
end Ulam.Odd.High
