import Conjectures.OddEquationVariation

/-! Turn on whole blocks in descending order of length. The new blocks
improve the current length and can be made small enough to preserve all
earlier strict inequalities. -/
namespace OddEquation.Design
open Finset
noncomputable section

variable {B : Type} [Fintype B] {E : B → Law} (P : Design E)

theorem varying_gain {v : ℝ → B → ℝ} {θ : B → ℝ} (hv : ∀ b, Variation (fun t => v t b) (θ b))
    (b : B) : Variation (fun t => P.gain (v t) b) (P.gain θ b) := by
  apply Variation.sum
  intro s
  unfold part
  split
  · apply Variation.neg
    apply Variation.mul _ (Variation.const _)
    apply Variation.prod
    intro i
    cases s i with
    | inl j => exact Variation.const _
    | inr j => exact (Variation.const _).mul (hv j.1)
  · exact Variation.const _

def Stage (m : ℕ) (ε : ℝ) (θ : B → ℝ) : Prop :=
  ∀ b, Q (θ b) ∧ (θ b ≤ ε) ∧ ((E b).d < m → θ b = 0) ∧
    (m ≤ (E b).d → 0 < θ b ∧ 0 < P.gain θ b)

theorem stage_step {m : ℕ} {ε : ℝ} (hε : 0 < ε) {θ : B → ℝ}
    (h : P.Stage (m+1) ε θ) : ∃ w, P.Stage m ε w := by
  let v : ℝ → B → ℝ := fun t c => if (E c).d = m then t else θ c
  have hv : ∀ b, Variation (fun t => v t b) (θ b) := by
    intro b
    by_cases he : (E b).d = m
    · have hh := (h b).2.2.1 (by omega)
      simp only [v,ite_eq_left he,hh];exact Variation.id
    · simp only [v,ite_eq_right he];exact Variation.const _
  have hu : Near (fun t => ∀ b, m < (E b).d → 0 < P.gain (v t) b) := by
    apply Near.all
    intro b
    by_cases he : m < (E b).d
    · exact ((P.varying_gain hv b).pos ((h b).2.2.2 he).2).mono fun _ z _ => z
    · exact Near.always fun _ _ ht => (he ht).elim
  have hb : Near fun t => t < ε := ⟨ε,hε,fun _ _ hl => hl⟩
  obtain ⟨t,hq,ht,hg,hl⟩ := (hu.and hb).choose
  have hs (c : B) (hc : (E c).d < m) : v t c = 0 := by
    simp only [v,ite_eq_right hc.ne]
    exact (h c).2.2.1 (by omega)
  refine ⟨v t,fun b => ⟨?_,?_,hs b,?_⟩⟩
  · unfold v;split
    · exact hq
    · exact (h b).1
  · unfold v;split
    · exact hl.le
    · exact (h b).2.1
  · intro he
    rcases he.eq_or_lt with h'|h'
    · have ht' : 0 < v t b := by rw [show v t b = t by simp [v,h'.symm]];exact ht
      exact ⟨ht',P.gain_pos (fun c hc => hs c (hc.trans_eq h'.symm)) ht'⟩
    · have ht' := ((h b).2.2.2 h').1
      exact ⟨by simpa [v,h'.ne'] using ht',hg b h'⟩

theorem amplitudes {ε : ℝ} (hε : 0 < ε) :
    ∃ θ : B → ℝ, (∀ b, Q (θ b) ∧ 0 < θ b ∧ θ b ≤ ε) ∧ ∀ b, 0 < P.gain θ b := by
  have stages (n : ℕ) : ∃ θ, P.Stage (P.k-n) ε θ := by
    induction n with
    | zero =>
      refine ⟨0,fun b => ⟨Q.zero,hε.le,fun _ => rfl,fun h => ?_⟩⟩
      have := P.large b
      omega
    | succ n ih =>
      by_cases h : P.k ≤ n
      · simpa only [Nat.sub_eq_zero_of_le h,Nat.sub_eq_zero_of_le (show P.k ≤ n+1 by omega)] using ih
      · obtain ⟨θ,hθ⟩ := ih
        rw [show P.k-n = P.k-(n+1)+1 by omega] at hθ
        exact P.stage_step hε hθ
  obtain ⟨θ,hθ⟩ := stages P.k
  rw [Nat.sub_self] at hθ
  exact ⟨θ,fun b => ⟨(hθ b).1,((hθ b).2.2.2 (Nat.zero_le _)).1,(hθ b).2.1⟩,
    fun b => ((hθ b).2.2.2 (Nat.zero_le _)).2⟩

end
end OddEquation.Design
