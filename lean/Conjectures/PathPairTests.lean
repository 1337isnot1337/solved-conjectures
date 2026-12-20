import Conjectures.PathPairTails

namespace PathPair.Price
open Real PCF Finset
open scoped Classical
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] {r : ℕ}

def column (H : X → Y → ℝ) (y : Y) := avg fun x => H x y

def high (H : X → Y → ℝ) (δ : ℝ) (u : Fin r → X) (y : Y) :=
  column H y + δ < avg fun i => H (u i) y

def rare (H : X → Y → ℝ) (δ : ℝ) (u : Fin r → X) :=
  exp (-(ν δ)*r) < prob (high H δ u)

def bias (H : X → Y → ℝ) (δ : ℝ) (v : Fin r → Y) :=
  avg (column H) + δ < avg fun j => column H (v j)

def crowded (H : X → Y → ℝ) (δ : ℝ) (u : Fin r → X) (v : Fin r → Y) :=
  δ*r < ((univ.filter fun j => high H δ u (v j)).card : ℝ)

variable [Nonempty X] [Nonempty Y] [NeZero r] {δ : ℝ} {H : X → Y → ℝ}

theorem prob_rare (hδ : 0 < δ) (hd : δ ≤ 1) (hH : ∀ x y, 0 ≤ H x y ∧ H x y ≤ 1) :
    prob (rare (r:=r) H δ) ≤ exp (-(ν δ)*r) := by
  apply le_of_mul_le_mul_left _ (exp_pos (-(ν δ)*r))
  refine le_trans (prob_markov (fun u : Fin r → X => prob (high H δ u))
    (fun _ => prob_nonneg _) _ (fun _ h => le_of_lt h)) ?_
  unfold prob
  rw [avg_swap (fun (u : Fin r → X) (y : Y) => if high H δ u y then 1 else 0)]
  refine (avg_mono ?_).trans (avg_const _).le
  intro y
  exact sample_bound hδ hd (fun x => H x y) fun x => hH x y

theorem prob_bias (hδ : 0 < δ) (hd : δ ≤ 1) (hH : ∀ x y, 0 ≤ H x y ∧ H x y ≤ 1) :
    prob (bias (r:=r) H δ) ≤ exp (-(ν δ)*r) := by
  refine (sample_bound hδ hd (column H) ?_).trans ?_
  · intro y
    exact ⟨(avg_const (S:=X) 0).symm.le.trans (avg_mono fun x => (hH x y).1),
      (avg_mono fun x => (hH x y).2).trans (avg_const _).le⟩
  · refine mul_le_of_le_one_left (exp_pos _).le ?_
    rw [exp_le_one_iff]
    unfold ν
    exact mul_nonpos_of_nonpos_of_nonneg (by exact neg_nonpos.mpr (by positivity))
      (Nat.cast_nonneg _)

omit [Nonempty X] [NeZero r] in
theorem prob_crowded (u : Fin r → X) (hu : ¬rare H δ u) :
    prob (crowded H δ u) ≤ 2^r * exp (-(ν δ)*δ*r*r) := by
  have hν : 0 ≤ ν δ := by unfold ν; positivity
  have hp := many (V:=Fin r) (s:=δ*r) (b:=ν δ*r) (by positivity) (high H δ u)
    (by simpa only [neg_mul] using le_of_not_gt hu)
  rw [Fintype.card_fin,show -(ν δ*r)*(δ*r) = -(ν δ)*δ*r*r by ring] at hp
  exact hp

end
end PathPair.Price
