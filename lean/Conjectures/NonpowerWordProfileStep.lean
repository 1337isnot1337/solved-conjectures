import Conjectures.NonpowerWordDistances

/-! One independent switch, tested on an arbitrary joint family of
additive cycle statistics. Conditional on a hit in the same cycle, each
directed offset occurs exactly once, including the unchanged offset zero.
Hits in two different cycles use their two original normalized sizes. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {N : ℕ} {I : Type*}

def profile (f : I → ℝ → ℝ) (W : Perm (Fin (N+1))) (i : I) := additiveTest (f i) W

def mergeProfile (f : I → ℝ → ℝ) (a b : ℝ) (p : I → ℝ) (i : I) :=
  p i + (f i (a+b) - f i a - f i b)

def splitProfile (f : I → ℝ → ℝ) (N k j : ℕ) (p : I → ℝ) (i : I) :=
  if j = 0 then p i else p i + (f i ((j : ℝ) / (N+1)) +
    f i (((k-j : ℕ) : ℝ) / (N+1)) - f i ((k : ℝ) / (N+1)))

theorem profile_merge (f : I → ℝ → ℝ) {W : Perm (Fin (N+1))} {x y : Fin (N+1)}
    (hd : ¬ W.SameCycle x y) :
    profile f (W * swap x y) =
      mergeProfile f (localMass W x) (localMass W y) (profile f W) := by
  funext i
  unfold profile mergeProfile
  linarith [additive_merge hd (f i)]

theorem profile_offset (f : I → ℝ → ℝ) (W : Perm (Fin (N+1))) (x : Fin (N+1))
    {j : ℕ} (hj : j < cycleLength W x) :
    profile f (W * swap x ((W ^ j) x)) =
      splitProfile f N (cycleLength W x) j (profile f W) := by
  funext i
  rcases Nat.eq_zero_or_pos j with e | hp
  · subst j
    rw [pow_zero,one_apply,show swap x x = (1 : Perm (Fin (N+1))) from swap_self x,
      mul_one,splitProfile,ite_eq_left rfl]
  have hn := offset_ne hp hj rfl
  have hs : W.SameCycle x ((W ^ j) x) := sameCycle_pow_right.mpr (SameCycle.refl _ _)
  obtain ⟨h1,h2⟩ := split_lengths hp hj rfl
  have he := additive_split hn hs (f i)
  unfold localMass at he
  rw [h1,h2] at he
  rw [splitProfile,ite_eq_right hp.ne']
  unfold profile
  linarith

theorem sum_same_offsets (f : I → ℝ → ℝ) (H : (I → ℝ) → ℝ)
    (W : Perm (Fin (N+1))) (x : Fin (N+1)) :
    (∑ y ∈ univ.filter (W.SameCycle x), H (profile f (W * swap x y))) =
      ∑ j ∈ range (cycleLength W x), H (splitProfile f N (cycleLength W x) j (profile f W)) := by
  rw [← exact_cycle_arc,arc,sum_image (arc_injective W x)]
  exact sum_congr rfl fun _ hj => congrArg H (profile_offset f W x (mem_range.mp hj))

def cutAt (f : I → ℝ → ℝ) (H : (I → ℝ) → ℝ)
    (W : Perm (Fin (N+1))) (x : Fin (N+1)) : ℝ :=
  ((∑ j ∈ range (cycleLength W x), H (splitProfile f N (cycleLength W x) j (profile f W))) +
   ∑ y ∈ univ.filter (fun y => ¬ W.SameCycle x y),
      H (mergeProfile f (localMass W x) (localMass W y) (profile f W))) / (N+1)

theorem cutAt_eq (f : I → ℝ → ℝ) (H : (I → ℝ) → ℝ)
    (W : Perm (Fin (N+1))) (x : Fin (N+1)) :
    uniformMean (fun y => H (profile f (W * swap x y))) = cutAt f H W x := by
  unfold uniformMean cutAt
  rw [Fintype.card_fin,Nat.cast_succ,← sum_same_offsets,
    ← sum_filter_add_sum_filter_not univ (W.SameCycle x)]
  congr 2
  exact sum_congr rfl fun y hy =>
    congrArg H (profile_merge f (mem_filter.mp hy).2)

theorem oneCut_profile (f : I → ℝ → ℝ) (H : (I → ℝ) → ℝ) (W : Perm (Fin (N+1))) :
    oneCut (fun P => H (profile f P)) W = uniformMean (cutAt f H W) :=
  congrArg uniformMean (funext (cutAt_eq f H W))

end
end FerayNonpower
