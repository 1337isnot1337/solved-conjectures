import Conjectures.PCFSurviveLoss

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {f g : V → Option C} {R i j : ℕ}
  {σ : V → Fin R} {ω : Tape V C} {x y : V} {c : C} {U : Finset V}

def stepOK (N : V → Finset V) (A : V → Finset C) (f : V → Option C)
    (σ : V → Fin R) (S : Finset V) (δ : ℝ) (i : ℕ) (ω : Tape V C) :=
  let g := stage N A f σ ω i
  (1 - cost N A g (slot f σ i S)) * (singles g S).card ≤
    ((singles (stage N A f σ ω (i+1)) S).card:ℝ) + δ*S.card

theorem step_tail (N : V → Finset V) (A : V → Finset C) (f : V → Option C)
    (σ : V → Fin R) (S : Finset V) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (i : ℕ) :
    prob (fun ω => ¬ stepOK N A f σ S δ i ω) ≤ exp (-(δ^2/16)*S.card) := by
  let U := slot f σ i univ
  have su : S ∩ U = slot f σ i S := by ext; simp [slot,U]
  rw [← prob_mix U,prob_bind]
  refine le_trans (avg_mono ?_) (avg_const _).le
  intro u
  let g := stage N A f σ u i
  apply le_trans _ (strikes_tail N A g S U hd hd')
  apply prob_mono
  intro v h
  by_contra! le
  apply h
  let w := mix U u v
  have old : stage N A f σ w i = g := by
    apply stage_read
    intro x hx
    have n : x ∉ U := by
      obtain ⟨_,_,k⟩ := mem_filter.mp hx
      simp [U,slot,k.ne]
    exact ite_eq_right n
  have e : strikes N A g S (S ∩ U) w = strikes N A g S (S ∩ U) v :=
    filter_congr fun x hx => by simp [w,mix,(mem_inter.mp hx).2]
  have l := strike_loss (N:=N) (A:=A) (g:=g) (U:=U) (fun _ h => stage_hole h) S w
  rw [e] at l
  have r : ((singles g S).card:ℝ) ≤ (singles (updateRound N A g U w) S).card +
      ((strikes N A g S (S ∩ U) v).card:ℝ) := by exact_mod_cast l
  change stepOK N A f σ S δ i w
  unfold stepOK
  rw [stage,old,← su]
  change (1-cost N A g (S ∩ U)) * (singles g S).card ≤
    ((singles (updateRound N A g U w) S).card:ℝ) + δ*S.card
  linarith only [le,r]

end
end PCF
