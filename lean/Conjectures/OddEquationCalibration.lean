import Conjectures.OddEquationTilt

/-! Finiteness allows the same translation and radius in every block. -/
namespace OddEquation
open Finset
noncomputable section

variable {B : Type} [Fintype B] {E : B → Law}

theorem small_eta (E : B → Law) : ∃ η, Q η ∧ 0 < η ∧ ∀ b (m : (E b).I),
    0 < η * mass (E b).a (univ.erase m) ∧ η * mass (E b).a (univ.erase m) < 2 := by
  have h : Near fun t => ∀ b (m : (E b).I),
      0 < t * mass (E b).a (univ.erase m) ∧ t * mass (E b).a (univ.erase m) < 2 := by
    apply Near.all
    intro b
    apply Near.all
    intro m
    have hp : 0 < mass (E b).a (univ.erase m) :=
      sum_pos (fun i _ => abs_pos.mpr ((E b).nonzero i)) ((E b).off_nonempty m)
    refine ⟨2/mass (E b).a (univ.erase m),by positivity,fun t ht h => ?_⟩
    exact ⟨mul_pos ht hp,(lt_div_iff₀ hp).mp h⟩
  exact h.choose

def impulse (E : B → Law) (k : ℕ) (η : ℝ) : Slot (Center E) → ℝ
  | .inl _ => 0
  | .inr j => tilt E k η j

omit [Fintype B] in
theorem score_moved (e : Law) (s : Choice E e) (z : Center E → ℝ) (k : ℕ) (η ρ : ℝ) :
    score e.a s (moved z k η ρ) =
      score e.a s z + ρ * form e.a (impulse E k η ∘ s) := by
  simp only [score,form,Function.comp_apply]
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases s i <;> simp [base,moved,impulse]
  ring

def Stable (E : B → Law) (z : Center E → ℝ) (k : ℕ) (η ρ : ℝ) : Prop :=
  (∀ j, ∀ u : Arm k, 0 < moved z k η ρ j + ρ*node u ∧ moved z k η ρ j + ρ*node u < 1) ∧
  ∀ b (s : Choice E (E b)), score (E b).a s z ≠ 0 →
    (∀ x : (E b).I → Arm k, 0 ≤ score (E b).a s (moved z k η ρ) +
      ρ*wave (E b).a (marks s) x) ∨
    (∀ x : (E b).I → Arm k, score (E b).a s (moved z k η ρ) +
      ρ*wave (E b).a (marks s) x ≤ 0)

theorem stability {z : Center E → ℝ} (hz : inside E z) (k : ℕ) (η : ℝ) :
    ∃ ρ, Q ρ ∧ 0 < ρ ∧ Stable E z k η ρ := by
  classical
  apply Near.choose
  unfold Stable
  apply Near.and
  · apply Near.all
    intro j
    apply Near.all
    intro u
    simp only [moved,add_assoc,← mul_add]
    exact Near.interior (hz j).1 (hz j).2 _
  · apply Near.all
    intro b
    apply Near.all
    intro s
    rcases lt_trichotomy 0 (score (E b).a s z) with h|h|h
    · have h' := Near.all (fun x : (E b).I → Arm k =>
        Near.pos h (form (E b).a (impulse E k η ∘ s) + wave (E b).a (marks s) x))
      exact h'.mono fun t ht _ => Or.inl fun x => by
        rw [score_moved,add_assoc,← mul_add]; exact (ht x).le
    · exact Near.always fun _ _ hn => (hn h.symm).elim
    · have h' := Near.all (fun x : (E b).I → Arm k =>
        Near.pos (neg_pos.mpr h) (-(form (E b).a (impulse E k η ∘ s) + wave (E b).a (marks s) x)))
      exact h'.mono fun t ht _ => Or.inr fun x => by
        rw [score_moved,add_assoc,← mul_add]; linarith [ht x]

end
end OddEquation
