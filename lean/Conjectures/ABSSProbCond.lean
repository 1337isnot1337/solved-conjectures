import Conjectures.ABSSProbMean

namespace ABSS
open Finset Real
open scoped Classical
noncomputable section

variable {V S : Type}

/-- If two proposals differ only at z, the second proposal can reduce
the statistic by at most the amount charged to its choice at z. -/
def Envelope (D : V → S → ℝ) (f : (V → S) → ℝ) : Prop :=
  ∀ z x y, (∀ j, j ≠ z → x j = y j) → f x - f y ≤ D z (y z)

variable [DecidableEq V] [Fintype S] {p D : V → S → ℝ} {f : (V → S) → ℝ}

def smooth (p : V → S → ℝ) (a : V) (f : (V → S) → ℝ) (ω : V → S) :=
  avg (p a) fun s => f (Function.update ω a s)

theorem Envelope.smooth (h : Envelope D f) (hp : ∀ z s, 0 ≤ p z s) (hs : ∀ z, ∑ s, p z s = 1)
    (a : V) : Envelope D (ABSS.smooth p a f) := by
  intro z x y eq
  unfold ABSS.smooth
  rw [← avg_sub,← avg_const (hs a) (D z (y z))]
  refine avg_mono (hp a) fun s => ?_
  by_cases hz : z = a
  · have same : Function.update x a s = Function.update y a s := by
      ext j
      by_cases hj : j = a
      · simp [hj]
      simp [Function.update_of_ne hj,eq j (by rwa [hz])]
    rw [same,sub_self]
    simpa only [sub_self] using h z y y (fun _ _ => rfl)
  have hh := h z (Function.update x a s) (Function.update y a s) (fun j hj => by
    by_cases e : j = a
    · simp [e]
    simp [Function.update_of_ne e,eq j hj])
  rwa [Function.update_of_ne hz] at hh

variable [Fintype V]

theorem avg_smooth (hs : ∀ z, ∑ s, p z s = 1) (a : V) (f : (V → S) → ℝ) :
    avg (law p) (smooth p a f) = avg (law p) f := by
  let swap : (V → S) × S → (V → S) × S := fun z => (Function.update z.1 a z.2,z.1 a)
  have inv : Function.Involutive swap := fun z => by simp [swap]
  let g (z : (V → S) × S) := law p z.1 * (p a z.2 * f z.1)
  have e (ω : V → S) (s : S) :
      law p ω * (p a s * f (Function.update ω a s)) = g (swap (ω,s)) := by
    have prod : (∏ j ∈ univ.erase a, p j (Function.update ω a s j)) =
        ∏ j ∈ univ.erase a, p j (ω j) :=
      prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
    simp only [g,swap,law,← mul_prod_erase _ _ (mem_univ a),prod,Function.update_self]
    ring
  have total := Equiv.sum_comp (inv.toPerm) g
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at total
  change (∑ ω, ∑ s, g (swap (ω,s))) = ∑ ω, ∑ s, g (ω,s) at total
  simp only [← e] at total
  simpa only [g,avg,smooth,← mul_sum,← sum_mul,hs,one_mul] using total

end
end ABSS
