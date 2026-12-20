import Conjectures.PCFStepTail
import Conjectures.PCFFineCoupling
import Conjectures.PCFCoupleFinish

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {f g : V → Option C} {R i j : ℕ}
  {σ : V → Fin R} {ω : Tape V C} {x y : V} {c : C} {U : Finset V}
variable {Q q m r J : ℕ} {a α ε : ℝ} {I T : Finset V} {B : V → Finset V}

variable [NeZero R]

def thinStart (N : V → Finset V) (A : V → Finset C) (I : Finset V) (B : V → Finset V)
    (f : V → Option C) (σ : V → Fin R) (q : ℕ) (T : Finset V) (ω : Tape V C) :=
  99*(T.card:ℝ) ≤ 100*((T ∩ I.biUnion B).card:ℝ) ∧
    ((singles (stage N A f σ ω q) T).card:ℝ) < (T.card:ℝ)/20

omit [NeZero R] in
theorem thin_tail (z : Scale a α ε R q m r J) (h : Fine N A I B f σ Q a α ε T)
    (simple : Simple N) (degree : ∀ x, (N x).card ≤ Q) (lists : ∀ x, (A x).card = Q)
    (hq : 0 < Q) (hs : T.card ≤ Q) (blocks : Blocks N A Q a I B) :
    prob (thinStart N A I B f σ q T) ≤
      2*Q*R*exp (-((ε/(100*R))^2/16)*T.card) +
        exp (-(T.card:ℝ)/10000000) + exp (-(T.card:ℝ)/10000000) +
        (T.card:ℝ)*(2*(Q:ℝ)+1)*exp (-(a^2)*Q/10) := by
  by_cases m : 99*(T.card:ℝ) ≤ 100*((T ∩ I.biUnion B).card:ℝ)
  · have p := (h.coupling z degree lists blocks hs m).bound z.apos z.asmall hq z.tiny
    refine (prob_mono (fun ω e => (show thinStart N A I B f σ q T ω from e).2)).trans
      (p.trans ?_)
    exact add_le_add_left (add_le_add_left (add_le_add_left
      (h.loss_tail z simple degree lists blocks hq hs) _) _) _
  have eq : prob (thinStart N A I B f σ q T) = 0 := by
    simp [prob,thinStart,m,avg_const]
  rw [eq]
  positivity

theorem joint_survival (z : Scale a α ε R q m r J) (h : Fine N A I B f σ Q a α ε T)
    (degree : ∀ x, (N x).card ≤ Q) (lists : ∀ x, (A x).card = Q)
    (hq : 0 < Q) (hs : T.card ≤ Q) (ω : Tape V C)
    (blocks : Blocks N A Q a I B) (ok : ¬ failsStep N A f σ T ε r ω)
    (start : ¬ thinStart N A I B f σ q T ω) :
    25*ε*T.card ≤ ((singles (stage N A f σ ω r) T).card:ℝ) := by
  have v : ∀ l < r, stepOK N A f σ T (ε/R) l ω :=
    fun l hl => Classical.byContradiction fun n => ok ⟨l,hl,n⟩
  by_cases m : 99*(T.card:ℝ) ≤ 100*((T ∩ I.biUnion B).card:ℝ)
  · apply survive_block z h degree lists hq hs ω v
    exact le_of_not_gt fun e => start ⟨m,e⟩
  exact survive_flex z h degree lists hq hs ω v blocks (not_le.mp m).le

end
end PCF
