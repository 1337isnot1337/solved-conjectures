import Conjectures.FourierInfoContraction

/-! At time zero only the vertex is observed. Each additional step
appends a padded list to the observations of the remaining walk. -/

namespace FourierDim.Info
noncomputable section

def Obs (X Y : Type) (q : ℕ) : ℕ → Type
  | 0 => X
  | t+1 => Obs X Y q t × (Fin q → Y)

instance obs_fintype {X Y : Type} [Fintype X] [Fintype Y] {q : ℕ} :
    (t : ℕ) → Fintype (Obs X Y q t)
  | 0 => inferInstanceAs (Fintype X)
  | t+1 => by
    letI := obs_fintype (X:=X) (Y:=Y) (q:=q) t
    exact inferInstanceAs (Fintype (Obs X Y q t × (Fin q → Y)))

namespace Walk
variable {X E Y : Type} [Fintype X] [Fintype E] [Fintype Y] [DecidableEq Y]
    (T : Walk X E Y)

def observe (q : ℕ) : (t : ℕ) → X → Obs X Y q t → ℝ
  | 0 => start
  | t+1 => T.extend q (observe q t)

theorem observe_law {q : ℕ} (hq : 0 < q) (t : ℕ) (x : X) :
    Law (T.observe q t x) := by
  induction t generalizing x with
  | zero => exact start_law x
  | succ t ih => exact T.extend_law hq ih x

theorem observe_step {q : ℕ} (hq : 0 < q) (t : ℕ) (x : X) (o : Obs X Y q t)
    (w : Fin q → Y) :
    T.observe q (t+1) x (o,w) =
      ∑ e, T.edge x e * T.observe q t (T.dest x e) o * K q (T.label x e) w :=
  T.extend_eq q (T.observe_law hq t) x o w

end Walk
end
end FourierDim.Info
