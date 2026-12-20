import Conjectures.UlamOddHeavyCount

namespace Ulam.Odd.Align.Heavy
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {d K n j : ℕ} {C t z N : ℝ}

variable {V Ω : Type} [DecidableEq V] {R Q F : System V}
    {P : Batch V} {l : Finset V → Finset V} {b : Ω → Finset V}
    {p : Finset V × Finset V} {L : ℝ}

theorem covered_size {A : System V} (a : Uniform j A) : (A.biUnion id).card ≤ A.card*j := by
  refine card_biUnion_le.trans ?_
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun _ h => (a _ h).le

theorem choose_cores (Q : System V) (lo : 1 ≤ j) (L : ℝ) (m : ℕ)
    (step : ∀ S : Finset V, S.card ≤ m*j → ∃ e : Finset V,
      e.card = j ∧ Disjoint e S ∧ L ≤ (codegree Q e:ℝ)) :
    ∃ A : System V, Uniform j A ∧ A.card = m ∧ (↑A : Set (Finset V)).PairwiseDisjoint id ∧
      ∀ e ∈ A, L ≤ (codegree Q e:ℝ) := by
  suffices ∀ i ≤ m, ∃ A : System V, Uniform j A ∧ A.card = i ∧
      (↑A : Set (Finset V)).PairwiseDisjoint id ∧ ∀ e ∈ A, L ≤ (codegree Q e:ℝ)
    from this m le_rfl
  intro i
  induction i with
  | zero =>
    intro _
    exact ⟨∅,by simp [Uniform],rfl,by simp,by simp⟩
  | succ i ih =>
    intro h
    obtain ⟨A,u,sz,d,s⟩ := ih (by omega)
    obtain ⟨e,ce,dis,g⟩ := step (A.biUnion id)
      ((covered_size u).trans (Nat.mul_le_mul_right j (by omega)))
    have fresh (x) (hx : x ∈ A) : Disjoint e x :=
      dis.mono_right (fun _ k => mem_biUnion.mpr ⟨x,hx,k⟩)
    have out : e ∉ A := by
      intro h
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by omega)
      exact disjoint_left.mp (fresh e h) hx hx
    refine ⟨insert e A,?_,by rw [card_insert_of_notMem out,sz],?_,?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|a
      · exact ce
      exact u _ a
    · intro x hx y hy ne
      rcases mem_insert.mp hx with rfl|a <;> rcases mem_insert.mp hy with rfl|b
      · exact (ne rfl).elim
      · exact fresh _ b
      · exact (fresh _ a).symm
      exact d a b ne
    intro x hx
    rcases mem_insert.mp hx with rfl|a
    · exact g
    exact s _ a

end
end Ulam.Odd.Align.Heavy
