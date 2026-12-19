import Conjectures.JointWordHits

/-! A single switch rarely touches the short cycles of any fixed finite
list of powers. We count both the old and the new endpoints to exclude
creation of short cycles as well as destruction. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {X V : Type*} [Fintype X] [Fintype V]

def switchMean (f : X → V → V → ℝ) : ℝ :=
  uniformMean fun g => uniformMean fun u => uniformMean fun v => f g u v

theorem switch_mono {f g : X → V → V → ℝ} (h : ∀ a u v, f a u v ≤ g a u v) :
    switchMean f ≤ switchMean g :=
  mean_mono fun a => mean_mono fun u => mean_mono (h a u)

theorem switch_nonneg [Nonempty X] [Nonempty V] {f : X → V → V → ℝ}
    (h : ∀ a u v, 0 ≤ f a u v) : 0 ≤ switchMean f := by
  have he : switchMean (fun _ : X => fun _ _ : V => (0 : ℝ)) = 0 := by
    simp only [switchMean,mean_const]
  exact he.ge.trans (switch_mono h)

theorem switch_add (f g : X → V → V → ℝ) :
    switchMean (fun a u v => f a u v + g a u v) = switchMean f + switchMean g := by
  simp only [switchMean,mean_add]

theorem switch_sum {J : Type*} [Fintype J] (f : J → X → V → V → ℝ) :
    switchMean (fun a u v => ∑ j, f j a u v) = ∑ j, switchMean (f j) := by
  simp only [switchMean,mean_sum]

namespace Circuits

variable {I A J : Type*} [Fintype I] [Fintype A] [Fintype J] {c : Circuits I A}
    {target : A → Bool} {len : I → ℕ} {s : c.Starts}
    (ht : ∀ a, target (c.flip a) = !target a)
    (b : {z // target z = true}) {N : ℕ}
    (g : {z // target z = true} → Perm (Fin (N+1)))

theorem switch_reverse (f : ({z // target z = true} → Perm (Fin (N+1))) →
    Fin (N+1) → Fin (N+1) → ℝ) :
    switchMean (fun a u v => f (change a b u v) u v) = switchMean f := by
  have he (u v : Fin (N+1)) : uniformMean (fun a => f (change a b u v) u v) =
      uniformMean (fun a => f a u v) :=
    mean_equiv (Function.Involutive.toPerm _ (change_twice b u v)) (fun a => f a u v)
  unfold switchMean
  rw [mean_comm,mean_comm (f := fun a u => uniformMean fun v => f a u v)]
  apply congrArg uniformMean
  funext u
  rw [mean_comm,mean_comm (f := fun a v => f a u v)]
  simp only [he]

def exposure (s : c.Starts) (len : I → ℕ) (e : J → I) (d : J → ℕ) (D : ℕ)
    (u v : Fin (N+1)) :=
  ∑ j, twoHits ht b g s (e j) (len (e j)) (d j * D) u v

omit [Fintype A] in
theorem exposure_nonneg (s : c.Starts) (len : I → ℕ) (e : J → I) (d : J → ℕ)
    (D : ℕ) (u v : Fin (N+1)) : 0 ≤ exposure ht b g s len e d D u v :=
  sum_nonneg fun _ _ => add_nonneg (hitSum_nonneg ..) (hitSum_nonneg ..)

theorem Roots.exposure_limit (h : c.Roots len) (e : J → I) (hs : ∀ j, s.base (e j) = e j)
    (d : J → ℕ) (D : ℕ) :
    Tendsto (fun N => switchMean fun a u v => exposure ht b a s len e d D u v (N := N))
      atTop (𝓝 0) := by
  have hm (j : J) :
      Tendsto (fun N => switchMean fun a u v =>
        twoHits ht b a s (e j) (len (e j)) (d j * D) u v (N := N)) atTop (𝓝 0) := by
    let : NeZero (len (e j)) := ⟨(h.pos _).ne'⟩
    have he := (h.short_vanish ht (hs j) rfl (d j * D)).const_mul (len (e j) : ℝ)
    rw [mul_zero] at he
    simp only [switchMean,hits_mean]
    simpa only [add_zero] using he.add he
  simp only [exposure,switch_sum]
  simpa only [sum_const_zero] using tendsto_finsetSum univ (fun j _ => hm j)
end Circuits

end
end FerayNonpower.Joint
