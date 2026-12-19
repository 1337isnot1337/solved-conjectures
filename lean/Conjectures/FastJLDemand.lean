import Conjectures.FastJLPhase

/-! The induction keeps a stronger estimate at each dyadic starting
level. Monotonicity then covers all intermediate support sizes. -/
namespace FastJL
open Real
noncomputable section

variable {I : Type} [Fintype I] {b l p : ℕ} {P Q : Rotation I}

def Demand (b p l : ℕ) (P Q : Rotation I) : Prop :=
  (l ≤ p → Aligned (width (b^1024) p l) P Q (bound 64 b l)) ∧
  ∀ j : ℕ, l ≤ j → j ≤ p →
    Aligned (width (b^1024) p j) P Q (allowance 64 * (rate b 8)^j)

theorem Demand.idle (hl : p < l) (P Q : Rotation I) : Demand b p l P Q :=
  ⟨fun _ => by omega,fun _ _ _ => by omega⟩

theorem Demand.child (h : Demand b p (2*l) P Q) (hb : 1 < b) :
    Aligned (FastJL.child (b^1024) p l) P Q (bound 64 b (2*l)) := by
  unfold FastJL.child
  split
  · exact h.1 (by assumption)
  intro x y hx _
  rw [hx.1.zero,P.forward.map_zero,zero_ip,abs_zero]
  exact (bound_pos hb _ _).le

theorem Demand.join (h : Demand b p (2*l) P Q) (hb : 1 < b)
    (ht : Aligned (width (b^1024) p l) P Q (bound 64 b l)) :
    Demand b p l P Q := by
  refine ⟨fun _ => ht,?_⟩
  intro j hj h₁
  rcases le_total (2*l) j with hj'|hj'
  · exact h.2 _ hj' h₁
  exact ht.mono (width_mono (grid_big hb) p hj)
    (mul_le_mul_of_nonneg_left (damp_interpolate hb hj') (by linarith [allowance_ge 64]))

theorem Demand.transfer {U W : Rotation I} (h : Demand b p l P Q)
    (h₁ : ∀ x, P.act x = U.act x) (h₂ : ∀ x, Q.act x = W.act x) : Demand b p l U W := by
  have hh {k : ℕ} {t : ℝ} (he : Aligned k P Q t) : Aligned k U W t := by
    intro x y hx hy
    rw [← h₁,← h₂]
    exact he _ _ hx hy
  exact ⟨fun hl => hh (h.1 hl),fun j hj hl => hh (h.2 j hj hl)⟩

theorem Demand.finish (h : Demand b p 1 P Q) :
    Profile (b^1024) p (allowance 64) (rate b 8) (P.seq Q.tr) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl|hp
  · rw [pow_zero,mul_one]
    exact (mix_one _ _).mono le_rfl (allowance_ge _)
  have hs : 0 ≤ allowance 64 * rate b 8^j :=
    mul_nonneg (by linarith [allowance_ge 64]) (pow_nonneg (by unfold rate; positivity) _)
  refine mix_pair hs ?_
  intro x y hx hy
  change |ip (Q.rev (P.act x)) y| ≤ _
  rw [ip_comm,← Q.adj,ip_comm]
  exact h.2 j hp hj x y hx hy

end
end FastJL
