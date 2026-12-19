import Conjectures.NonpowerWordShortArc

/-! The expected change of the mass above a cutoff vanishes for a fixed
stack of independent switches. In contrast to the number of cycles, this
observable is a continuous function of finitely many ranked entries. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {n N : ℕ} {t : ℝ}

def excess (t x : ℝ) := max 0 (x - t)

def surplus (t : ℝ) (W : Perm (Fin (N+1))) := additiveTest (excess t) W

theorem excess_zero {x : ℝ} (hx : x ≤ t) : excess t x = 0 :=
  max_eq_left (sub_nonpos.mpr hx)

theorem excess_full {x : ℝ} (hx : t ≤ x) : excess t x = x - t :=
  max_eq_right (sub_nonneg.mpr hx)

theorem excess_continuous (ht : 0 < t) :
    Continuous (fun x => excess t x / x) := by
  have h : (fun x => excess t x / x) = fun x => excess t x / max t x := by
    funext x
    rcases le_total x t with hx | hx
    · simp only [excess_zero hx,zero_div]
    · rw [max_eq_right hx]
  rw [h]
  exact (continuous_const.max (continuous_id.sub continuous_const)).div
    (continuous_const.max continuous_id) fun x => (ht.trans_le (le_max_left _ _)).ne'

theorem surplus_rank (ht : 0 < t) :
    ∃ F : (ℕ → ℝ) → ℝ, Continuous F ∧ ∀ N : ℕ,
      surplus (N := N) t = fun W => F (rankedCycles N W) := by
  obtain ⟨m,hm⟩ := cutoff_mark (f := fun x => excess t x / x) ht
    (fun x hx => by rw [excess_zero hx,zero_div])
  exact ⟨_,continuous_headMass m (excess_continuous ht),fun N => funext (hm N)⟩

theorem surplus_drift [NeZero n] {w : Fin n → Bool} (hw : NonPower w) (b : Bool)
    (ht : 0 < t) :
    Tendsto (fun N : ℕ => drift w b (surplus (N := N) t)) atTop (𝓝 0) := by
  obtain ⟨F,hF,h⟩ := surplus_rank ht
  refine (original_ranked_stationarity hw b hF).congr (fun N => ?_)
  rw [h,drift_iterate]

theorem excess_gain {x y : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    excess t (x+y) - excess t x - excess t y ∈ Set.Icc (0 : ℝ) (min t x) := by
  rw [Set.mem_Icc,le_min_iff]
  have cases' (a : ℝ) : (a ≤ t ∧ excess t a = 0) ∨ (t ≤ a ∧ excess t a = a - t) :=
    (le_total a t).imp (fun h => ⟨h,excess_zero h⟩) (fun h => ⟨h,excess_full h⟩)
  rcases cases' x with ⟨_,h1⟩|⟨_,h1⟩ <;>
    rcases cases' y with ⟨_,h2⟩|⟨_,h2⟩ <;>
    rcases cases' (x+y) with ⟨_,h3⟩|⟨_,h3⟩ <;>
    rw [h1,h2,h3] <;> exact ⟨by linarith,by linarith,by linarith⟩

def arcFlag (t : ℝ) (W : Perm (Fin (N+1))) (x y : Fin (N+1)) : ℝ :=
  if y ∈ arc W x (⌊t * (N+1)⌋₊ + 1) then 1 else 0

theorem arcFlag_nonneg (t : ℝ) (W : Perm (Fin (N+1))) (x y : Fin (N+1)) :
    0 ≤ arcFlag t W x y := by unfold arcFlag; split <;> norm_num

theorem arcFlag_of_split {W : Perm (Fin (N+1))} {x y : Fin (N+1)}
    (ht : 0 < t) (h : ¬ (W * swap x y).SameCycle x y)
    (hm : localMass (W * swap x y) y ≤ t) : arcFlag t W x y = 1 := by
  have hl : cycleLength (W * swap x y) y ≤ ⌊t * (N+1)⌋₊ :=
    (Nat.le_floor_iff (by positivity)).mpr ((div_le_iff₀ (by positivity)).mp hm)
  obtain ⟨i,hi,he⟩ := mem_arc.mp (split_short_path h)
  exact ite_eq_left (mem_arc.mpr ⟨i,by omega,he⟩)

theorem arcFlag_mean (ht : 0 < t) (W : Perm (Fin (N+1))) (x : Fin (N+1)) :
    uniformMean (arcFlag t W x) ≤ t + 1 / (N+1) := by
  let d := ⌊t * (N+1)⌋₊ + 1
  unfold uniformMean arcFlag
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Fintype.card_fin,Nat.cast_succ]
  simp only [filter_mem_eq_inter,univ_inter]
  have hl : ((arc W x d).card : ℝ) ≤ t * (N+1) + 1 := by
    refine (Nat.cast_le.mpr (arc_card_le _ _ _)).trans ?_
    rw [show d = _ + 1 from rfl,Nat.cast_succ]
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
  exact hl

end
end FerayNonpower
