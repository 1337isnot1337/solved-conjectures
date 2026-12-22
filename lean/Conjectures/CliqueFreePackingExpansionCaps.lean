import Conjectures.CliqueFreePackingExpansion

/-!
# Size and locality of the expanded neighborhoods

A single induction bounds the weight and the count in each
part by the same exponential. This makes both cross tests
available at the last walk step.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

namespace Dual

variable {V B : Type} [Fintype V] {G : SimpleGraph V} {q : V → ℝ}
    {p : V → B} {l Λ : ℝ}

def growth (l : ℝ) (n : ℕ) := exp ((9*(n:ℝ)+1)*l)

private theorem grow (hl : 32 ≤ l) {n : ℕ} {x y : ℝ} (a : x ≤ growth l n)
    (b : y*threshold l ≤ growth l n*exp l) : x+y ≤ growth l (n+1) := by
  have hp : 0 < l := by linarith
  have early : l^6*exp l ≤ exp (7*l) := by
    have h := pow_le_pow_left₀ hp.le (show l ≤ exp l by linarith [add_one_le_exp l]) 6
    refine (mul_le_mul_of_nonneg_right h (exp_pos l).le).trans (le_of_eq ?_)
    rw [← exp_nat_mul,← exp_add]
    congr 1
    push_cast
    ring
  have next : y ≤ growth l n*exp (8*l) := by
    rw [threshold,mul_one_div] at b
    refine ((div_le_iff₀ (by positivity)).mp b).trans ?_
    refine (mul_le_mul_of_nonneg_left early (by unfold growth; positivity)).trans (le_of_eq ?_)
    rw [mul_assoc,← exp_add]
    congr 2
    ring
  have upper : 1+exp (8*l) ≤ exp (9*l) := by
    have h : 2 ≤ exp l := by linarith [add_one_le_exp l]
    rw [show 9*l = 8*l+l by ring,exp_add]
    linarith [mul_le_mul_of_nonneg_left h (exp_pos (8*l)).le,add_one_le_exp (8*l)]
  have e : growth l (n+1) = growth l n*exp (9*l) := by
    rw [growth,growth,← exp_add]
    congr 1
    push_cast
    ring
  rw [e]
  linarith only [a,next,mul_le_mul_of_nonneg_left upper (show 0 ≤ growth l n from (exp_pos _).le)]

theorem expansion_mass (hq : ∀ i, 0 < q i) (cap : ∀ i, load (neighbors G) q i ≤ exp l)
    (hl : 32 ≤ l) (i : V) (n : ℕ) : ∑ j ∈ expand G q l i n, q j ≤ growth l n := by
  induction n with
  | zero => simpa only [load,expand,growth,Nat.cast_zero,mul_zero,zero_add,one_mul] using cap i
  | succ n ih =>
    let D := expand G q l i n
    have step := (front_mass hq cap D).trans (mul_le_mul_of_nonneg_right ih (exp_pos _).le)
    rw [expand]
    refine le_trans ?_ (grow hl ih step)
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun j _ => (hq j).le)

theorem expansion_count (hq : ∀ i, 0 < q i) (cap : ∀ i, load (neighbors G) q i ≤ exp l)
    (hl : 32 ≤ l) (mat : PartMatching G p) (i : V) (b : B) (n : ℕ) :
    (((expand G q l i n).filter fun j => p j = b).card : ℝ) ≤ growth l n := by
  induction n with
  | zero =>
    simp only [expand,growth,Nat.cast_zero,mul_zero,zero_add,one_mul]
    refine le_trans ?_ (one_le_exp_iff.mpr (by linarith : 0 ≤ l))
    rw [Nat.cast_le_one]
    refine card_le_one.mpr fun j hj k hk => ?_
    obtain ⟨a,c⟩ := mem_filter.mp hj
    obtain ⟨d,e⟩ := mem_filter.mp hk
    exact mat i j k (adjacent.mp a) (adjacent.mp d) (c.trans e.symm)
  | succ n ih =>
    let D := expand G q l i n
    have e := (front_count hq mat D b l).trans (expansion_mass hq cap hl i n)
    have f := e.trans (le_mul_of_one_le_right (show 0 ≤ growth l n from (exp_pos _).le)
      (one_le_exp_iff.mpr (by linarith : 0 ≤ l)))
    rw [expand,filter_union]
    refine le_trans ?_ (grow hl ih f)
    exact_mod_cast card_union_le _ _

theorem growth_final (hl : 32 ≤ l) : growth l ⌈l⌉₊ ≤ exp (20*l^2) := by
  have hp : 0 < l := by linarith
  rw [growth,exp_le_exp]
  have e := Nat.ceil_lt_add_one hp.le
  nlinarith [mul_le_mul_of_nonneg_right e.le hp.le]

theorem expansion_includes (G : SimpleGraph V) (q : V → ℝ) (l : ℝ) (i : V) (n : ℕ) :
    neighbors G i ⊆ expand G q l i n := by
  induction n with
  | zero => exact Subset.refl _
  | succ n ih => exact ih.trans subset_union_left

theorem expansion_scope [DecidableEq V] (hq : ∀ i, 0 < q i)
    (cap : ∀ i, load (neighbors G) q i ≤ exp l) (hl : 32 ≤ l) (hl' : l ≤ log (8*Λ))
    (mat : PartMatching G p) (i : V) : Scope G p Λ (expand G q l i ⌈l⌉₊) where
  near := by
    have room : ⌈l⌉₊+1 ≤ radius Λ := by
      have hc := Nat.ceil_mono (show l ≤ 4*log (8*Λ) by linarith)
      unfold radius
      omega
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le room
    refine ⟨i,fun j hj => ?_⟩
    rw [hm]
    exact reach_join (expand_reach (by linarith : 0 < l) hj)
      (reach_self (fun _ => closed_adjacent.mpr (.inl rfl)) m i)
  count b := by
    refine (expansion_count hq cap hl mat i b _).trans ((growth_final hl).trans ?_)
    exact le_trans (exp_le_exp.mpr (by nlinarith)) (Nat.le_ceil _)

end Dual

end
end CliqueFreePacking.Drift
