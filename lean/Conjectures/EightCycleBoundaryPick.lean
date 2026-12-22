import Conjectures.EightCycleBoundaryPrivate
import Conjectures.EightCycleBoundaryDefs
import Conjectures.EightCycleBoundaryRandom
import Conjectures.PCFFirstLaw

namespace EightCycle.Boundary
open Finset Quad
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] {R S : A → B → Prop}
  {a x y z : A} {b c d : B} {h k n t C D : ℕ}

open PCF

omit [Fintype B] in
theorem pick_bound (deg : Degrees (flip R) t D) (U : Finset A) [Nonempty U]
    (size : t^68 ≤ U.card) (ht : 100*(D+1) ≤ t) (b : B) :
    prob (fun a : U => R a b) ≤ 1/(4*(t:ℝ)^3) := by
  have n : 0 < (U.card:ℝ) := by exact_mod_cast card_pos.mpr (by
    obtain ⟨x⟩ := ‹Nonempty U›; exact ⟨x,x.property⟩)
  have p : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have l : ((univ : Finset U).filter (fun a : U => R a b)).card ≤ D*t^64 := by
    refine le_trans ?_ (deg b)
    exact card_le_card_of_injOn (fun x : U => x.val)
      (fun _ h => link_iff.mpr (mem_filter.mp h).2) Subtype.val_injective.injOn
  rw [prob,avg_eq,Fintype.card_coe,← sum_filter,sum_const,nsmul_eq_mul,mul_one,inv_mul_eq_div]
  apply (div_le_div_iff₀ n (by positivity)).mpr
  rw [one_mul]
  have m : (D:ℝ)*4 ≤ t := by exact_mod_cast (by omega : D*4 ≤ t)
  have c := (Nat.cast_le (α:=ℝ)).mpr l
  rw [Nat.cast_mul,Nat.cast_pow] at c
  calc
    _ ≤ (D:ℝ)*t^64*(4*t^3) := mul_le_mul_of_nonneg_right c (by positivity)
    _ = D*4*(t:ℝ)^67 := by ring
    _ ≤ (t:ℝ)*t^67 := mul_le_mul_of_nonneg_right m (by positivity)
    _ = (t:ℝ)^68 := by ring
    _ ≤ _ := by exact_mod_cast size

omit [Fintype A] [Fintype B] in
theorem fresh_coord {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]
    (i : ι) (f : (ι → X) → B) (E : X → B → Prop)
    (same : ∀ u v, (∀ j, j ≠ i → u j = v j) → f u = f v)
    {p : ℝ} (hp : 0 ≤ p) (bound : ∀ b, prob (fun a => E a b) ≤ p) :
    prob (fun w => E (w i) (f w)) ≤ p := by
  have m := prob_split ({i} : Finset ι) (fun w => E (w i) (f w)) (fun _ => False) hp
  have z : prob (fun _ : ι → X => False) = 0 := by simp [prob,avg_const]
  rw [z,zero_add] at m
  apply m
  intro u _
  refine le_trans (prob_mono (F:=fun v : ι → X => E (v i) (f u)) ?_) ?_
  · intro v h
    have eq : f (fun j => if j ∈ ({i} : Finset ι) then v j else u j) = f u := by
      apply same
      intro j ne
      simp [ne]
    rw [eq] at h
    simpa using h
  exact (prob_coord i (fun x => E x (f u))).trans_le (bound (f u))

end
end EightCycle.Boundary
