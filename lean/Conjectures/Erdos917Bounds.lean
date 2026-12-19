import Conjectures.Erdos917Support
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Quantitative lower bound at every sufficiently large order -/

noncomputable section
namespace Erdos917
open SimpleGraph Filter
open scoped Topology

variable {t m n : ℕ}

theorem choose_side (ht : 3 ≤ t) (hn : order t 1 ≤ n) :
    ∃ m, 0 < m ∧ order t m ≤ n ∧ n < order t (m+1) := by
  let P := fun m => order t m ≤ n
  let m := Nat.findGreatest P n
  have h1 : 1 ≤ n := by unfold order at hn; omega
  have h2 : 1 ≤ m := Nat.le_findGreatest (P := P) h1 hn
  have h3 : order t m ≤ n := Nat.findGreatest_spec (P := P) h1 hn
  have h4 : m+1 ≤ n := by
    unfold order at h3
    nlinarith [Nat.mul_le_mul_right (m^2+2*m+3) ht]
  exact ⟨m,h2,h3,lt_of_not_ge (Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self m) h4)⟩

def coefficient (t : ℕ) : ℝ := ((t : ℝ)-1)/(2*t)
def errorConst (t : ℕ) : ℝ := 10*(t : ℝ)+5

theorem side_gap (ht : 3 ≤ t) (hm : 0 < m) (hn : order t m ≤ n)
    (hn' : n < order t (m+1)) :
    (t : ℝ)*m^2 ≤ n ∧ (n : ℝ)-t*m^2 ≤ errorConst t * Real.sqrt n := by
  have hlo : t*m^2 ≤ n := (Nat.mul_le_mul_left t
    (show m^2 ≤ m^2+2*m+3 by omega)).trans ((Nat.le_add_right _ 5).trans hn)
  have hsm : m^2 ≤ n := (Nat.le_mul_of_pos_left _ (by omega : 0 < t)).trans hlo
  have hms : (m : ℝ) ≤ Real.sqrt n := by
    have hsq : (m : ℝ)^2 ≤ n := by exact_mod_cast hsm
    exact Real.le_sqrt_of_sq_le hsq
  refine ⟨by exact_mod_cast hlo, ?_⟩
  have hhi : (n : ℝ) < t*((m+1:ℝ)^2+2*(m+1)+3)+5 := by
    unfold order at hn'
    exact_mod_cast hn'
  have hu : (1 : ℝ) ≤ m := by exact_mod_cast hm
  calc
    (n : ℝ)-t*m^2 ≤ (10*(t:ℝ)+5)*m := by
      nlinarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) t)]
    _ ≤ errorConst t * Real.sqrt n := mul_le_mul_of_nonneg_left hms (by positivity)

theorem quantitative (ht : 3 ≤ t) (hm : 0 < m) (hn : order t m ≤ n)
    (hn' : n < order t (m+1)) {e : ℕ} (he : t*(t-1)*m^4 ≤ 2*e) :
    coefficient t * n^2 - errorConst t * n * Real.sqrt n ≤ (e : ℝ) := by
  have ht' : (3 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := by linarith
  have hpos : 0 ≤ coefficient t := by
    unfold coefficient
    exact div_nonneg (by linarith) (by positivity)
  have hhalf : coefficient t ≤ 1/2 := by
    unfold coefficient
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2*t)]
    linarith
  let a := (t:ℝ)*m^2
  obtain ⟨ha,hb⟩ := side_gap ht hm hn hn'
  have hc : coefficient t * a^2 ≤ e := by
    have h : (t:ℝ)*(t-1)*m^4 ≤ 2*e := by
      have hu : 1 ≤ t := by omega
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hu, Nat.cast_one, Nat.cast_ofNat]
        using (Nat.cast_le (α := ℝ)).mpr he
    calc
      coefficient t * a^2 = ((t:ℝ)*(t-1)*m^4)/2 := by
        unfold a coefficient
        field_simp
      _ ≤ (e : ℝ) := by linarith
  have hd : coefficient t * ((n:ℝ)+a) ≤ n :=
    calc
      _ ≤ (1/2:ℝ)*(n+a) := mul_le_mul_of_nonneg_right hhalf (by unfold a; positivity)
      _ ≤ n := by unfold a; linarith
  have hprod := mul_le_mul hd hb (sub_nonneg.mpr ha) (Nat.cast_nonneg n)
  change coefficient t * ((n:ℝ)+a) * (n-a) ≤ _ at hprod
  linarith only [hc, hprod]

/-- The maximum in the edge-deletion convention, with zero for an empty family. -/
def maxEdges (k n : ℕ) : ℕ :=
  sSup ((fun G : SimpleGraph (Fin n) => G.edgeSet.ncard) '' {G | Critical G (k-1)})

theorem exists_dense (ht : 3 ≤ t) (hn : order t 1 ≤ n) :
    ∃ G : SimpleGraph (Fin n), Critical G (t+3) ∧
      coefficient t * n^2 - errorConst t * n * Real.sqrt n ≤ (G.edgeSet.ncard : ℝ) := by
  obtain ⟨m,hm,h,h'⟩ := choose_side ht hn
  obtain ⟨G,hG,he⟩ := padded_sample ht hm h
  exact ⟨G,hG,quantitative ht hm h h' he⟩

theorem lower_bound (ht : 3 ≤ t) :
    ∀ᶠ n : ℕ in atTop, coefficient t * n^2 - errorConst t * n * Real.sqrt n ≤
      (maxEdges (t+4) n : ℝ) := by
  filter_upwards [eventually_ge_atTop (order t 1)] with n hn
  obtain ⟨G,hG,he⟩ := exists_dense ht hn
  apply he.trans
  rw [Nat.cast_le]
  exact le_csSup ((Set.toFinite _).bddAbove) ⟨G,hG,rfl⟩

theorem nine_colors :
    ∀ᶠ n : ℕ in atTop, (2/5:ℝ)*n^2 - 55*n*Real.sqrt n ≤ (maxEdges 9 n : ℝ) := by
  have h := lower_bound (t := 5) (by decide)
  rw [show coefficient 5 = 2/5 by norm_num [coefficient],
    show errorConst 5 = 55 by norm_num [errorConst]] at h
  exact h

/-- The prediction on page 28 of Erdős (1969) fails already for nine colors. -/
theorem nine_disproof :
    ¬Tendsto (fun n : ℕ => (maxEdges 9 n : ℝ)/n^2) atTop (𝓝 (1/3:ℝ)) := by
  intro h
  have h₁ : ∀ᶠ n : ℕ in atTop, (maxEdges 9 n : ℝ)/n^2 < 11/30 :=
    h.eventually (gt_mem_nhds (by norm_num))
  have h₂ : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨n,hn,hi,hl,hg⟩ := ((eventually_gt_atTop 0).and
    (h₁.and (nine_colors.and (h₂.eventually (eventually_gt_atTop 1650))))).exists
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < n^2)] at hi
  have hr : 1650 * Real.sqrt n < n := by
    have hm := mul_lt_mul_of_pos_right hg (Real.sqrt_pos.mpr hp)
    nlinarith [Real.sq_sqrt hp.le]
  nlinarith [mul_lt_mul_of_pos_left hr hp]

end Erdos917
