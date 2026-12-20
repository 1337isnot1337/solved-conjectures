import Conjectures.PCFLoss

namespace PCF.Fine
open Finset Real
noncomputable section

variable {Q R q m r J : ℕ} {a α ε : ℝ}

theorem alpha_bound (scale : Scale a α ε R q m r J) : α ≤ 1/100000 := by
  nlinarith [scale.apos,scale.asmall,scale.alpha]

theorem alpha_a (scale : Scale a α ε R q m r J) : 4*α ≤ a := by
  nlinarith [scale.apos,scale.asmall,scale.alpha]

theorem mesh_a (scale : Scale a α ε R q m r J) : 3/(R:ℝ) ≤ a := by
  have he := scale.pos
  have hε := scale.small
  have hα := alpha_bound scale
  have hε' : ε^4 ≤ ε^1 := pow_le_pow_of_le_one he.le (by linarith) (by decide)
  rw [pow_one] at hε'
  rw [show (3:ℝ)/R = 3*(1/(R:ℝ)) by ring]
  linarith only [he,hε,hε',scale.mesh,alpha_a scale]

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {S : Finset V} {n : ℕ}
  {f : V → Option C} {σ : V → Fin R}

theorem prefix_tail (scale : Scale a α ε R q m r J) (simple : Simple N)
    (degree : ∀ i, (N i).card ≤ Q) (lists : ∀ i, (A i).card = Q) (hq : 0 < Q)
    (hs : S.card ≤ 2*n) (hn : n ≤ Q) (sched : Scheduled f σ S n (ε^2))
    (ini : ∀ x ∈ S, Initial N A f σ Q a α ε x) :
    prob (lossPrefix N A f σ S n r J ε) ≤ R*exp (-((ε/(100*R))^2/16)*n) := by
  have : NeZero R := ⟨scale.rpos.ne'⟩
  have hε := scale.pos
  have hα := alpha_bound scale
  have he := scale.small
  have hδ : ε^2 ≤ 1 := pow_le_one₀ hε.le (by linarith)
  have hrates : Discard.Rates ε Q R J :=
    ⟨hε,by linarith,hq,scale.rpos,scale.mesh,scale.early⟩
  apply discard_tail hrates simple lists scale.rR hn
  · exact fun i hi => sched.slot_upper' hs hδ i (hi.trans_le scale.rR)
  · exact fun i hi x hx => (ini x hx).schedule.slot_upper (degree x) hδ i (hi.trans_le scale.rR)
  · intro i hi x hx ω
    have hle : (i:ℝ)/R ≤ (r:ℝ)/R :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hi.le) (by positivity)
    exact (ini x hx).usable (lists x) (degree x) hε he (by linarith) ω i
      (hi.le.trans scale.rR) (by linarith only [hle,scale.r_time])

end
end PCF.Fine
