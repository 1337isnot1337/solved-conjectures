import Conjectures.NonpowerWordSubsequences

/-! Exact directed distances for splits. The old orbit is enumerated once
by the consecutive powers from zero to its length minus one. For a positive
offset the two lower bounds supplied by the short-path theorem add up to
the original length and hence must both be equalities. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {N : ℕ} {W : Perm (Fin (N+1))} {x y : Fin (N+1)}

theorem exact_cycle_arc (W : Perm (Fin (N+1))) (x : Fin (N+1)) :
    arc W x (cycleLength W x) = univ.filter (W.SameCycle x) := by
  ext y
  simp only [mem_filter,mem_univ,true_and]
  refine ⟨?_,cycle_arc⟩
  rintro h
  obtain ⟨i,_,rfl⟩ := mem_arc.mp h
  exact sameCycle_pow_right.mpr (SameCycle.refl _ _)

theorem arc_injective (W : Perm (Fin (N+1))) (x : Fin (N+1)) :
    Set.InjOn (fun i : ℕ => (W ^ i) x) (↑(range (cycleLength W x)) : Set ℕ) := by
  apply card_image_iff.mp
  rw [card_range]
  exact congrArg Finset.card (exact_cycle_arc W x)

theorem cycle_return (W : Perm (Fin (N+1))) (x : Fin (N+1)) :
    (W ^ cycleLength W x) x = x := by
  let k := cycleLength W x
  have he : W.SameCycle x ((W ^ k) x) := sameCycle_pow_right.mpr (SameCycle.refl _ _)
  obtain ⟨i,hi,hx⟩ := mem_arc.mp (cycle_arc he)
  change i < k at hi
  change (W ^ k) x = x
  cases i with
  | zero => simpa using hx.symm
  | succ i =>
    have h : (W ^ i) x = (W ^ (k-1)) x := by
      apply W.injective
      rw [← mul_apply, ← mul_apply, ← pow_succ', ← pow_succ',
        Nat.sub_add_cancel (show 1 ≤ k by omega)]
      exact hx
    have h' : i = k-1 := arc_injective W x
      (mem_range.mpr (show i < k by omega))
      (mem_range.mpr (show k-1 < k by omega)) h
    omega

theorem split_length_add (hn : x ≠ y) (hs : W.SameCycle x y) :
    cycleLength (W * swap x y) x + cycleLength (W * swap x y) y = cycleLength W x := by
  have h := merged_mass (split_separation hn hs)
  rw [mul_swap_mul_self,localMass,localMass,localMass,← add_div] at h
  have he := (div_left_inj' (by positivity : (N : ℝ)+1 ≠ 0)).mp h
  exact_mod_cast he.symm

theorem offset_ne {i : ℕ} (hi : 0 < i) (hk : i < cycleLength W x)
    (he : (W ^ i) x = y) : x ≠ y := by
  intro h
  have e : (W ^ (0 : ℕ)) x = (W ^ i) x := by rw [he,pow_zero,one_apply,h]
  exact hi.ne (arc_injective W x (mem_range.mpr (hi.trans hk)) (mem_range.mpr hk) e)

theorem split_length_lower {i : ℕ} (hi : 0 < i) (hk : i < cycleLength W x)
    (he : (W ^ i) x = y) : i ≤ cycleLength (W * swap x y) y := by
  have hn := offset_ne hi hk he
  have hs : W.SameCycle x y := by rw [← he,sameCycle_pow_right]
  have ha := split_length_add hn hs
  have hp : 0 < cycleLength (W * swap x y) x :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,SameCycle.refl _ _⟩⟩
  obtain ⟨j,hj,hj'⟩ := mem_arc.mp (split_short_path (split_separation hn hs))
  have hje : i = j := arc_injective W x (mem_range.mpr hk) (mem_range.mpr (by omega))
    (he.trans hj'.symm)
  omega

theorem split_lengths {i : ℕ} (hi : 0 < i) (hk : i < cycleLength W x)
    (he : (W ^ i) x = y) :
    cycleLength (W * swap x y) y = i ∧
    cycleLength (W * swap x y) x = cycleLength W x - i := by
  have hn := offset_ne hi hk he
  have hs : W.SameCycle x y := by rw [← he,sameCycle_pow_right]
  have hs' : cycleLength W y = cycleLength W x := by
    have hm := mass_within hs.symm
    unfold localMass at hm
    exact_mod_cast (div_left_inj' (by positivity : (N : ℝ)+1 ≠ 0)).mp hm
  have ht : (W ^ (cycleLength W x - i)) y = x := by
    rw [← he,← mul_apply,← pow_add,Nat.sub_add_cancel hk.le,cycle_return]
  have h1 := split_length_lower hi hk he
  have h2 := split_length_lower (W := W) (x := y) (by omega : 0 < cycleLength W x - i) (by omega) ht
  rw [swap_comm] at h2
  have ha := split_length_add hn hs
  omega

end
end FerayNonpower
