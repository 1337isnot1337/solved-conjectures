import Conjectures.PartialCubeProfiles.Super
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.Asymptotics.Lemmas

/-! # Estimates for one piece of the walk

The maximal displacement, the smoothness of the expected occupation under shifts of the lattice, and the
expected trace of a finite pattern of visits in terms of the expected occupation. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PartialCubeProfiles

variable {d : ℕ} [NeZero d]

lemma integrable_pos (F : Site d → ℝ) (n : ℕ) : Integrable (fun ω => F (pos ω n)) (W d) :=
  ((dep_pos le_rfl).comp F).integrable

omit [NeZero d] in
lemma vec_apply (e : Dir d) (i : Fin d) : ((vec e i : ℤ) : ℝ) = if i = e.1 then sgn e else 0 := by
  unfold vec sgn
  by_cases h : i = e.1
  · subst h; simp only [Pi.single_eq_same, ite_true]; split_ifs <;> simp
  · simp [h]

/-! ### The maximal displacement -/

lemma coord_max (i : Fin d) {σ : ℝ} (hσ : σ ^ 2 = 1) {a : ℝ} {N : ℕ} (hN : 1 ≤ N) (ha : 0 ≤ a) :
    Pr {ω : Steps d | ∃ n ≤ N, a ≤ σ * (pos ω n i : ℝ)} ≤ Real.exp (-(a ^ 2 / (2 * N))) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set θ := a / N with hθ
  have hθ0 : 0 ≤ θ := by positivity
  let Z : ℕ → Steps d → ℝ := fun n ω =>
    Real.exp (θ * (σ * (pos ω n i : ℝ)) - θ ^ 2 / 2 * n - a ^ 2 / (2 * N))
  have hv := ville (d := d) (t := fun k => k) (ℓ := fun _ => 1) rfl (fun _ => rfl) (Z := Z)
    (c := Real.exp (-(a ^ 2 / (2 * N)))) ?_ ?_ ?_ ?_
  · refine (Pr_mono ?_).trans hv
    rintro ω ⟨n, hn, h⟩
    refine ⟨n, Real.one_le_exp ?_⟩
    have h1 : θ * a ≤ θ * (σ * (pos ω n i : ℝ)) := mul_le_mul_of_nonneg_left h hθ0
    have h2 : θ ^ 2 / 2 * n ≤ θ ^ 2 / 2 * N :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by positivity)
    have h3 : θ * a = a ^ 2 / N := by rw [hθ]; ring
    have h4 : θ ^ 2 / 2 * N = a ^ 2 / (2 * N) := by rw [hθ]; field_simp
    have h5 : a ^ 2 / N = 2 * (a ^ 2 / (2 * N)) := by field_simp
    linarith
  · intro n
    exact (dep_pos le_rfl).comp fun y => Real.exp (θ * (σ * (y i : ℝ)) - θ ^ 2 / 2 * n - a ^ 2 / (2 * N))
  · intro n ω; positivity
  · intro n ω
    have e : ∀ ω' : Steps d, Z (n + 1) (splice n ω ω') = Z n ω * (Real.exp (-(θ ^ 2 / 2)) *
        Real.exp (θ * σ * (vec (ω' 0) i : ℝ))) := fun ω' => by
      simp only [Z]
      rw [pos_splice_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      simp [pos]; ring
    simp only [e]
    rw [integral_const_mul, integral_const_mul,
      integral_first fun e => Real.exp (θ * σ * (vec e i : ℝ))]
    have h0 : 0 ≤ Z n ω := (Real.exp_pos _).le
    refine mul_le_of_le_one_right h0 ?_
    have h1 : avg (fun e : Dir d => Real.exp (θ * σ * (vec e i : ℝ))) ≤ Real.exp (θ ^ 2 / 2) := by
      have h2 : Real.cosh (θ * σ) ≤ Real.exp (θ ^ 2 / 2) := by
        refine (Real.cosh_le_exp_half_sq _).trans (le_of_eq ?_); rw [mul_pow, hσ, mul_one]
      have e1 : ∀ j : Fin d, ∑ b : Bool, Real.exp (θ * σ * (vec (j, b) i : ℝ)) =
          2 * (if i = j then Real.cosh (θ * σ) else 1) := fun j => by
        rw [Fintype.sum_bool, vec_apply, vec_apply]
        by_cases h : i = j
        · subst h; simp [sgn, Real.cosh_eq]; ring
        · simp [h]; norm_num
      have h3 : 1 ≤ Real.exp (θ ^ 2 / 2) := Real.one_le_exp (by positivity)
      have hd := d_pos (d := d)
      rw [avg, Fintype.sum_prod_type, div_le_iff₀ (by positivity)]
      simp only [e1]
      calc _ ≤ ∑ j : Fin d, 2 * Real.exp (θ ^ 2 / 2) := Finset.sum_le_sum fun j _ => by
            split_ifs <;> linarith
        _ = _ := by simp; ring
    calc _ ≤ Real.exp (-(θ ^ 2 / 2)) * Real.exp (θ ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  · intro ω; simp [Z]

/-- Gaussian bound for the largest displacement up to time `N`. -/
theorem max_disp {N : ℕ} (hN : 1 ≤ N) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Pr {ω : Steps d | ∃ n ≤ N, ρ ^ 2 ≤ sq (pos ω n)} ≤ 2 * d * Real.exp (-(ρ ^ 2 / (2 * d * N))) := by
  have hd := d_pos (d := d)
  set a := ρ / √d with ha
  have ha2 : a ^ 2 = ρ ^ 2 / d := by rw [ha, div_pow, Real.sq_sqrt hd.le]
  have ha0 : 0 ≤ a := by positivity
  let A : Fin d × Bool → Set (Steps d) := fun e => {ω | ∃ n ≤ N, a ≤ sgn e * (pos ω n e.1 : ℝ)}
  have hsub : {ω : Steps d | ∃ n ≤ N, ρ ^ 2 ≤ sq (pos ω n)} ⊆ ⋃ e ∈ (Finset.univ : Finset (Dir d)), A e := by
    rintro ω ⟨n, hn, h⟩
    obtain ⟨i, hi⟩ : ∃ i, a ^ 2 ≤ (pos ω n i : ℝ) ^ 2 := by
      by_contra hc
      push Not at hc
      have : sq (pos ω n) < ∑ _i : Fin d, a ^ 2 :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩, Finset.mem_univ _⟩
          fun i _ => hc i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ha2] at this
      have : (d : ℝ) * (ρ ^ 2 / d) = ρ ^ 2 := by field_simp
      linarith
    have h1 : a ≤ |(pos ω n i : ℝ)| := by
      rw [← abs_of_nonneg ha0]; exact sq_le_sq.1 hi
    simp only [Finset.mem_univ, iUnion_true, mem_iUnion]
    rcases le_abs.1 h1 with h2 | h2
    · exact ⟨(i, true), n, hn, by simpa [sgn] using h2⟩
    · exact ⟨(i, false), n, hn, by simpa [sgn] using h2⟩
  refine (Pr_mono hsub).trans ((Pr_biUnion _ _).trans ?_)
  calc _ ≤ ∑ _e : Dir d, Real.exp (-(a ^ 2 / (2 * N))) :=
        Finset.sum_le_sum fun e _ => coord_max e.1 (sgn_sq e) hN ha0
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, ha2, div_div]
        simp; ring_nf

/-! ### Shifts of the expected occupation -/

lemma swap_identity (u : Dir d) (n : ℕ) (ψ : Site d → ℝ) :
    ∫ ω, ψ (pos ω (n + 1)) * ∑ j ∈ Finset.range (n + 1), (if ω j = u then (1 : ℝ) else 0) ∂(W d) =
      (n + 1) / (2 * d) * ∫ ω, ψ (pos ω n + vec u) ∂(W d) := by
  have hcnt : ∀ m, Dep (d := d) m fun ω => ∑ j ∈ Finset.range m, (if ω j = u then (1 : ℝ) else 0) :=
    fun m => Dep.sum fun j hj ω ω' H => by rw [H j (Finset.mem_range.1 hj)]
  -- remove the last step
  have step : ∀ (m : ℕ) (ψ : Site d → ℝ),
      ∫ ω, ψ (pos ω (m + 1)) * ∑ j ∈ Finset.range (m + 1), (if ω j = u then (1 : ℝ) else 0) ∂(W d) =
      avg (fun e => ∫ ω, ψ (pos ω m + vec e) *
        ∑ j ∈ Finset.range m, (if ω j = u then (1 : ℝ) else 0) ∂(W d)) +
        1 / (2 * d) * ∫ ω, ψ (pos ω m + vec u) ∂(W d) := by
    intro m ψ
    rw [integral_splice (((dep_pos le_rfl).comp2 (hcnt (m + 1)) fun y c => ψ y * c).integrable) m]
    have e : ∀ ω ω' : Steps d, ψ (pos (splice m ω ω') (m + 1)) *
        ∑ j ∈ Finset.range (m + 1), (if splice m ω ω' j = u then (1 : ℝ) else 0) =
        ψ (pos ω m + vec (ω' 0)) * (∑ j ∈ Finset.range m, (if ω j = u then (1 : ℝ) else 0)) +
          (if ω' 0 = u then ψ (pos ω m + vec u) else 0) := fun ω ω' => by
      rw [Finset.sum_range_succ, (hcnt m).splice, pos_splice_add, mul_add]
      have : splice m ω ω' m = ω' 0 := by simp [splice]
      rw [this]; congr 1
      · simp [pos]
      · by_cases h : ω' 0 = u <;> simp [h, pos]
    simp only [e]
    have h1 : ∀ ω : Steps d, ∫ ω', (ψ (pos ω m + vec (ω' 0)) *
        (∑ j ∈ Finset.range m, (if ω j = u then (1 : ℝ) else 0)) +
          (if ω' 0 = u then ψ (pos ω m + vec u) else 0)) ∂(W d) =
        avg (fun e => ψ (pos ω m + vec e) * ∑ j ∈ Finset.range m, (if ω j = u then (1 : ℝ) else 0)) +
          1 / (2 * d) * ψ (pos ω m + vec u) := fun ω => by
      rw [integral_first fun e => ψ (pos ω m + vec e) *
        (∑ j ∈ Finset.range m, (if ω j = u then (1 : ℝ) else 0)) +
          (if e = u then ψ (pos ω m + vec u) else 0), avg_add]
      congr 1; simp [avg]; ring
    simp only [h1]
    have h2 : ∀ e : Dir d, Integrable (fun ω => ψ (pos ω m + vec e) *
        ∑ j ∈ Finset.range m, (if ω j = u then (1 : ℝ) else 0)) (W d) := fun e =>
      ((dep_pos le_rfl).comp2 (hcnt m) fun y c => ψ (y + vec e) * c).integrable
    rw [integral_add, integral_const_mul]
    · congr 1; simp only [avg]; rw [integral_div, integral_finsetSum _ fun e _ => h2 e]
    · exact (integrable_finsetSum _ fun e _ => h2 e).div_const _
    · exact (integrable_pos (fun y => ψ (y + vec u)) m).const_mul _
  induction n generalizing ψ with
  | zero => rw [step]; simp [avg]
  | succ n ih =>
    rw [step]
    have : ∀ e : Dir d, ∫ ω, ψ (pos ω (n + 1) + vec e) *
        ∑ j ∈ Finset.range (n + 1), (if ω j = u then (1 : ℝ) else 0) ∂(W d) =
        (n + 1) / (2 * d) * ∫ ω, ψ (pos ω n + vec u + vec e) ∂(W d) := fun e => ih fun y => ψ (y + vec e)
    simp only [this]
    rw [avg_mul_left, integral_pos_succ (fun y => ψ (y + vec u)) n]
    have h3 : avg (fun e : Dir d => ∫ ω, ψ (pos ω n + vec u + vec e) ∂(W d)) =
        ∫ ω, avg (fun e => ψ (pos ω n + vec e + vec u)) ∂(W d) := by
      simp only [avg]; rw [integral_div, integral_finsetSum]
      · simp only [add_right_comm]
      · exact fun e _ => integrable_pos (fun y => ψ (y + vec e + vec u)) n
    rw [h3]; push_cast; ring

lemma count_sq (u v : Dir d) (n : ℕ) :
    ∫ ω, (∑ j ∈ Finset.range n, ((if ω j = u then (1 : ℝ) else 0) - if ω j = v then 1 else 0)) ^ 2
      ∂(W d) ≤ n := by
  set c : Dir d → ℝ := fun e => (if e = u then (1 : ℝ) else 0) - if e = v then 1 else 0 with hc
  have hd := d_pos (d := d)
  have hdep : ∀ m, Dep (d := d) m fun ω => ∑ j ∈ Finset.range m, c (ω j) :=
    fun m => Dep.sum fun j hj ω ω' H => by rw [H j (Finset.mem_range.1 hj)]
  have h0 : avg c = 0 := by simp [avg, hc]
  have h1 : avg (fun e => c e ^ 2) ≤ 1 := by
    refine (avg_mono (h := fun _ => 1) fun e => ?_).trans (by simp)
    simp only [hc]; split_ifs <;> norm_num
  change ∫ ω, (∑ j ∈ Finset.range n, c (ω j)) ^ 2 ∂(W d) ≤ n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [integral_splice (((hdep (n + 1)).comp (· ^ 2)).integrable) n]
    have e : ∀ ω : Steps d, ∫ ω', (∑ j ∈ Finset.range (n + 1), c (splice n ω ω' j)) ^ 2 ∂(W d) =
        (∑ j ∈ Finset.range n, c (ω j)) ^ 2 + avg (fun e => c e ^ 2) := fun ω => by
      have e1 : ∀ ω' : Steps d, (∑ j ∈ Finset.range (n + 1), c (splice n ω ω' j)) ^ 2 =
          (∑ j ∈ Finset.range n, c (ω j)) ^ 2 + (2 * (∑ j ∈ Finset.range n, c (ω j)) * c (ω' 0) +
            c (ω' 0) ^ 2) := fun ω' => by
        rw [Finset.sum_range_succ, (hdep n).splice]
        have : splice n ω ω' n = ω' 0 := by simp [splice]
        rw [this]; ring
      simp only [e1]
      rw [integral_first fun e => (∑ j ∈ Finset.range n, c (ω j)) ^ 2 +
        (2 * (∑ j ∈ Finset.range n, c (ω j)) * c e + c e ^ 2), avg_add, avg_add, avg_mul_left, h0]
      simp
    simp only [e]
    rw [integral_add (((hdep n).comp (· ^ 2)).integrable) (integrable_const _)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    push_cast; linarith

/-- Replacing one step by another changes the law of the position by order `n^(-1/2)`. -/
lemma swap_step (u v : Dir d) (n : ℕ) {ψ : Site d → ℝ} {B : ℝ} (hψ : ∀ y, |ψ y| ≤ B) :
    |(∫ ω, ψ (pos ω n + vec u) ∂(W d)) - ∫ ω, ψ (pos ω n + vec v) ∂(W d)| ≤
      2 * d * B / √(n + 1) := by
  have hd := d_pos (d := d)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hψ 0)
  set m : ℝ := n + 1 with hm
  have hm0 : 0 < m := by positivity
  have hsm : 0 < √m := Real.sqrt_pos.2 hm0
  let c : Dir d → ℝ := fun e => (if e = u then (1 : ℝ) else 0) - if e = v then 1 else 0
  let D : Steps d → ℝ := fun ω => ∑ j ∈ Finset.range (n + 1), c (ω j)
  have hcnt : ∀ u, Dep (d := d) (n + 1) fun ω =>
      ∑ j ∈ Finset.range (n + 1), (if ω j = u then (1 : ℝ) else 0) :=
    fun u => Dep.sum fun j hj ω ω' H => by rw [H j (Finset.mem_range.1 hj)]
  have hD : Dep (n + 1) D := Dep.sum fun j hj ω ω' H => by
    rw [H j (Finset.mem_range.1 hj)]
  have key : m / (2 * d) * ((∫ ω, ψ (pos ω n + vec u) ∂(W d)) - ∫ ω, ψ (pos ω n + vec v) ∂(W d)) =
      ∫ ω, ψ (pos ω (n + 1)) * D ω ∂(W d) := by
    rw [mul_sub, ← swap_identity u n ψ, ← swap_identity v n ψ, ← integral_sub]
    · simp only [D, c, Finset.sum_sub_distrib, mul_sub]
    · exact ((dep_pos le_rfl).comp2 (hcnt u) fun y c => ψ y * c).integrable
    · exact ((dep_pos le_rfl).comp2 (hcnt v) fun y c => ψ y * c).integrable
  have hbd : |∫ ω, ψ (pos ω (n + 1)) * D ω ∂(W d)| ≤ B * √m := by
    have h1 : |∫ ω, ψ (pos ω (n + 1)) * D ω ∂(W d)| ≤
        ∫ ω, B * ((D ω ^ 2 / √m + √m) / 2) ∂(W d) := by
      refine (abs_integral_le_integral_abs).trans (integral_mono
        ((((dep_pos le_rfl).comp2 hD fun y c => ψ y * c).comp abs).integrable)
        ((hD.comp fun c => B * ((c ^ 2 / √m + √m) / 2)).integrable) fun ω => ?_)
      beta_reduce
      rw [abs_mul]
      refine mul_le_mul (hψ _) ?_ (abs_nonneg _) hB
      rw [le_div_iff₀ (by norm_num), ← sub_nonneg]
      have : D ω ^ 2 / √m + √m - |D ω| * 2 = (|D ω| - √m) ^ 2 / √m := by
        field_simp; rw [← sq_abs (D ω)]; ring
      rw [this]; positivity
    refine h1.trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hB
    rw [integral_div, integral_add ((hD.comp fun c => c ^ 2 / √m).integrable) (integrable_const _),
      integral_div]
    have h2 : ∫ ω, D ω ^ 2 ∂(W d) ≤ m := by
      have := count_sq u v (n + 1); push_cast at this; exact this
    have h3 : (∫ ω, D ω ^ 2 ∂(W d)) / √m ≤ √m := by
      rw [div_le_iff₀ hsm, Real.mul_self_sqrt hm0.le]; exact h2
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith
  rw [← key, abs_mul, abs_of_pos (by positivity)] at hbd
  rw [le_div_iff₀ hsm]
  have h4 : √m * √m = m := Real.mul_self_sqrt hm0.le
  have h5 := mul_le_mul_of_nonneg_left hbd (by positivity : 0 ≤ 2 * d / √m)
  have h6 : 2 * d / √m * (m / (2 * d) * |(∫ ω, ψ (pos ω n + vec u) ∂(W d)) -
      ∫ ω, ψ (pos ω n + vec v) ∂(W d)|) = |(∫ ω, ψ (pos ω n + vec u) ∂(W d)) -
      ∫ ω, ψ (pos ω n + vec v) ∂(W d)| * √m := by
    field_simp; rw [Real.sq_sqrt hm0.le]
  have h7 : 2 * d / √m * (B * √m) = 2 * d * B := by field_simp
  rw [h6, h7] at h5; exact h5

/-- The expected occupation functional of `ℓ` steps. -/
noncomputable def Oc (ℓ : ℕ) (ψ : Site d → ℝ) : ℝ :=
  ∑ i ∈ Finset.range ℓ, ∫ ω, ψ (pos ω i) ∂(W d)

lemma abs_Oc_le (ℓ : ℕ) {ψ : Site d → ℝ} {B : ℝ} (hψ : ∀ y, |ψ y| ≤ B) : |Oc ℓ ψ| ≤ ℓ * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ i ∈ Finset.range ℓ, B := Finset.sum_le_sum fun i _ => by
        refine (abs_integral_le_integral_abs).trans ?_
        refine (integral_mono (integrable_pos (fun y => |ψ y|) i) (integrable_const B)
          fun ω => hψ _).trans (by simp)
    _ = _ := by simp

lemma sum_inv_sqrt (ℓ : ℕ) : ∑ i ∈ Finset.range ℓ, 1 / √((i : ℝ) + 1) ≤ 2 * √ℓ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [Finset.sum_range_succ]
    have h1 : 0 < √((ℓ : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have h2 : √(ℓ : ℝ) ^ 2 = ℓ := Real.sq_sqrt (by positivity)
    have h3 : √((ℓ : ℝ) + 1) ^ 2 = ℓ + 1 := Real.sq_sqrt (by positivity)
    have h4 : 1 / √((ℓ : ℝ) + 1) ≤ 2 * √((ℓ : ℝ) + 1) - 2 * √ℓ := by
      rw [div_le_iff₀ h1]; nlinarith [_root_.sq_nonneg (√((ℓ : ℝ) + 1) - √ℓ)]
    push_cast; linarith

lemma Oc_shift_step (u : Dir d) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ψ : Site d → ℝ} {B : ℝ} (hψ : ∀ y, |ψ y| ≤ B) :
    |Oc ℓ (fun y => ψ (y + vec u)) - Oc ℓ ψ| ≤ 6 * d * B * √ℓ := by
  have hd := d_pos (d := d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hψ 0)
  have h1 : ∀ i : ℕ, |(∫ ω, ψ (pos ω i + vec u) ∂(W d)) - ∫ ω, ψ (pos ω (i + 1)) ∂(W d)| ≤
      2 * d * B * (1 / √((i : ℝ) + 1)) := fun i => by
    rw [integral_pos_succ ψ i]
    have e : ∫ ω, avg (fun e => ψ (pos ω i + vec e)) ∂(W d) =
        avg (fun e => ∫ ω, ψ (pos ω i + vec e) ∂(W d)) := by
      simp only [avg]; rw [integral_div, integral_finsetSum]
      exact fun e _ => integrable_pos (fun y => ψ (y + vec e)) i
    rw [e, ← avg_const (d := d) (∫ ω, ψ (pos ω i + vec u) ∂(W d)), ← avg_sub]
    have h2 := fun v => swap_step u v i hψ
    rw [abs_le]
    constructor
    · have := avg_mono fun v => (abs_le.1 (h2 v)).1
      rw [avg_const] at this; rw [mul_one_div]; exact this
    · have := avg_mono fun v => (abs_le.1 (h2 v)).2
      rw [avg_const] at this; rw [mul_one_div]; exact this
  have h3 : |(∑ i ∈ Finset.range ℓ, ∫ ω, ψ (pos ω (i + 1)) ∂(W d)) - Oc ℓ ψ| ≤ 2 * B := by
    have e : (∑ i ∈ Finset.range ℓ, ∫ ω, ψ (pos ω (i + 1)) ∂(W d)) - Oc ℓ ψ =
        (∫ ω, ψ (pos ω ℓ) ∂(W d)) - ∫ ω, ψ (pos ω 0) ∂(W d) := by
      rw [Oc, ← Finset.sum_sub_distrib]
      exact Finset.sum_range_sub (fun i => ∫ ω, ψ (pos ω i) ∂(W d)) ℓ
    have h4 : ∀ i, |∫ ω, ψ (pos ω i) ∂(W d)| ≤ B := fun i =>
      (abs_integral_le_integral_abs).trans ((integral_mono (integrable_pos (fun y => |ψ y|) i)
        (integrable_const B) fun ω => hψ _).trans (by simp))
    rw [e]; refine (abs_sub _ _).trans ?_; linarith [h4 ℓ, h4 0]
  have h5 : |Oc ℓ (fun y => ψ (y + vec u)) - ∑ i ∈ Finset.range ℓ, ∫ ω, ψ (pos ω (i + 1)) ∂(W d)| ≤
      2 * d * B * (2 * √ℓ) := by
    rw [Oc, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h1 i).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_inv_sqrt ℓ) (by positivity)
  have h6 : 1 ≤ √(ℓ : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hℓ)
  have h7 : 2 * B ≤ 2 * d * B * √ℓ := by
    have : 1 ≤ d * √(ℓ : ℝ) := by nlinarith
    nlinarith
  refine (abs_sub_le _ _ _).trans ((add_le_add h5 h3).trans ?_)
  linarith

/-- The sum of the absolute coordinates. -/
def n1 (w : Site d) : ℕ := ∑ i, (w i).natAbs

/-- The expected occupation changes by order `|w| √ℓ` under a shift by `w`. -/
theorem Oc_shift (w : Site d) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ψ : Site d → ℝ} {B : ℝ} (hψ : ∀ y, |ψ y| ≤ B) :
    |Oc ℓ (fun y => ψ (y + w)) - Oc ℓ ψ| ≤ n1 w * (6 * d * B * √ℓ) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hψ 0)
  have key : ∀ (n : ℕ) (w : Site d), n1 w = n → ∀ ψ : Site d → ℝ, (∀ y, |ψ y| ≤ B) →
      |Oc ℓ (fun y => ψ (y + w)) - Oc ℓ ψ| ≤ n * (6 * d * B * √ℓ) := by
    intro n
    induction n with
    | zero =>
      intro w hw ψ _
      have : w = 0 := by
        funext i
        have := (Finset.sum_eq_zero_iff.1 hw) i (Finset.mem_univ i)
        simpa using this
      subst this; simp
    | succ n ih =>
      intro w hw ψ hψ
      obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
        by_contra hc; push Not at hc
        have : w = 0 := funext hc
        subst this; simp [n1] at hw
      let u : Dir d := (i, decide (0 < w i))
      have hu : n1 (w - vec u) = n := by
        have h1 : ∀ w : Site d, n1 w = (w i).natAbs + ∑ j ∈ Finset.univ.erase i, (w j).natAbs :=
          fun w => (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
        have h2 : ∑ j ∈ Finset.univ.erase i, ((w - vec u) j).natAbs =
            ∑ j ∈ Finset.univ.erase i, (w j).natAbs := Finset.sum_congr rfl fun j hj => by
          simp [vec, u, (Finset.mem_erase.1 hj).1]
        have h3 : ((w - vec u) i).natAbs + 1 = (w i).natAbs := by
          by_cases h : 0 < w i
          · simp [vec, u, h]; omega
          · simp [vec, u, h]; omega
        rw [h1] at hw ⊢; rw [h2]; omega
      have h1 := ih (w - vec u) hu (fun y => ψ (y + vec u)) fun y => hψ _
      have h2 := Oc_shift_step u hℓ hψ
      have e : (fun y => ψ (y + (w - vec u) + vec u)) = fun y => ψ (y + w) := by
        funext y; congr 1; abel
      rw [e] at h1
      refine (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans ?_)
      push_cast; linarith
  exact key _ w rfl ψ hψ

end PartialCubeProfiles
