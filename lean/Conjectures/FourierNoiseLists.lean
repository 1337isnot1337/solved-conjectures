import Conjectures.FourierNoiseProduct

/-! A direct induction on bounded test functions avoids constructing a
second copy of the whole walk. Only the sum of the letters is retained. -/

namespace FourierDim.Info.Walk
open Finset
open scoped Classical
noncomputable section

variable {X E Y G : Type} [Fintype X] [Fintype E] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    [AddCommGroup G] (T : Walk X E Y) {q : ℕ}

theorem sum_error (a : X → G) (e : Y → G) (other : X → E → Y)
    (rel : ∀ x i, a (T.dest x i) + e (T.label x i) = a x + e (other x i))
    (hq : 0 < q) {δ : ℝ}
    (err : ∀ x, ∀ f : (Fin q → Y) → ℝ, (∀ w, |f w| ≤ 1) →
      |av (T.edge x) (fun i => av (K q (other x i)) f) - av (flat (Fin q → Y)) f| ≤ δ)
    (t : ℕ) (x : X) (f : G → ℝ) (hf : ∀ g, |f g| ≤ 1) :
    |av (T.observe q t x) (fun o => f (oSum a e t o)) - refAvg e q t (a x) f| ≤ t*δ := by
  induction t generalizing x f with
  | zero =>
    change |av (start x) (fun i => f (a i)) -
      av (flat Unit) (fun _ => f (a x + 0))| ≤ (0:ℕ)*δ
    simp [av,flat,start,ite_mul]
  | succ t ih =>
    rw [T.sum_step a e hq,ref_step,Nat.cast_succ,add_mul,one_mul]
    let g (w : Fin q → Y) (b : G) := f (b + ∑ j, e (w j))
    let F (w : Fin q → Y) := refAvg e q t (a x) (g w)
    have one (w) : |F w| ≤ 1 := ref_bound e q t (a x) (fun _ => hf _)
    have final := err x F one
    apply (abs_sub_le _ (av (T.edge x) (fun i => av (K q (other x i)) F)) _).trans
    refine add_le_add (av_error (T.edge_law x) (fun i => ?_)) final
    unfold F
    rw [← ref_swap e t _ _ (rel x i) f]
    apply av_error (K_law hq _)
    intro w
    exact ih (T.dest x i) (g w) (fun _ => hf _)

end
end FourierDim.Info.Walk
