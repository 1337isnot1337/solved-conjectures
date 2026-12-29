import Conjectures.ContinuedFractionPatternsMultiples.Pairs
import Conjectures.ContinuedFractionPatternsMultiples.CFTail

/-!
# The open set of a missing word

Section 1 of the proof. For an open interval `I = (r₁, r₂) ⊂ (1, ∞)` of complete quotients
beginning with the word `w`, let `V` be the set of real matrices whose column lattice has a basis
`(X₁, Y₁), (X₂, Y₂)` with `0 < Y₁ < Y₂`, `X₂ ≠ 0` and `-X₁ / X₂ ∈ I`, the condition (2). If `w`
occurs only finitely often in the expansion of an irrational `β`, no pair for `β` has real matrix
in `V`. The set `V` contains `U (y + k)` for an interval of `y` and all integers `k`, and after
interchanging the axes it contains the corresponding lower unipotent matrices.
-/

namespace ContinuedFractionPatternsMultiples

open Set Filter Topology Matrix
open QueffelecContinuedFractionNormal

/-- The bases (2). -/
def V0 (r₁ r₂ : ℝ) : Set RM :=
  {h | 0 < h 1 0 ∧ h 1 0 < h 1 1 ∧ h 0 1 ≠ 0 ∧ -h 0 0 / h 0 1 ∈ Ioo r₁ r₂}

/-- The real matrices whose column lattice has a basis (2). -/
def Vset (r₁ r₂ : ℝ) : Set RM := {g | ∃ L ∈ Γ, g * toR L ∈ V0 r₁ r₂}

theorem isOpen_V0 (r₁ r₂ : ℝ) : IsOpen (V0 r₁ r₂) := by
  have c : ∀ i j : Fin 2, Continuous fun h : RM => h i j := fun i j =>
    (continuous_apply j).comp (continuous_apply i)
  have h1 : IsOpen {h : RM | 0 < h 1 0 ∧ h 1 0 < h 1 1} :=
    (isOpen_lt continuous_const (c 1 0)).inter (isOpen_lt (c 1 0) (c 1 1))
  have h2 : IsOpen ({h : RM | h 0 1 ≠ 0} ∩ (fun h : RM => -h 0 0 / h 0 1) ⁻¹' Ioo r₁ r₂) := by
    refine ContinuousOn.isOpen_inter_preimage ?_ (isOpen_ne_fun (c 0 1) continuous_const)
      isOpen_Ioo
    exact ((c 0 0).neg.continuousOn).div (c 0 1).continuousOn fun h hh => hh
  convert h1.inter h2 using 1
  ext h; simp only [V0, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]; tauto

theorem isOpen_Vset (r₁ r₂ : ℝ) : IsOpen (Vset r₁ r₂) := by
  have : Vset r₁ r₂ = ⋃ L ∈ Γ, (fun g : RM => g * toR L) ⁻¹' V0 r₁ r₂ := by
    ext g; simp [Vset]
  rw [this]
  exact isOpen_biUnion fun L _ =>
    (isOpen_V0 r₁ r₂).preimage (continuous_id.matrix_mul continuous_const)

theorem irrational_of_bad {c x : ℝ} (hc : 0 < c) (hb : Bad c x) : Irrational x := by
  rintro ⟨q, rfl⟩
  have := hb q.den q.den_pos q.num
  have e : (q.den : ℝ) * (q : ℝ) - (q.num : ℝ) = 0 := by
    rw [Rat.cast_def]; field_simp; ring
  rw [e, abs_zero, mul_zero] at this
  linarith

/-- The denominator `q_i(β)` of the convergent `[a₀; a₁, …, a_i]`. -/
noncomputable def convDen (β : ℝ) (i : ℕ) : ℕ := den (pre (Int.fract β) i)

/-- **The complete-quotient argument of Section 1.** If a matrix (3) has columns satisfying (2),
the word `w` occurs right after the convergent whose denominator is the second height. -/
theorem occurs_of_mem_V0 {β : ℝ} (hβ : Irrational β) {r₁ r₂ : ℝ} (h1 : 1 < r₁) {k : ℕ}
    {w : Fin k → ℕ} (hcyl : ∀ z ∈ Ioo r₁ r₂, Irrational z → z⁻¹ ∈ cyl (List.ofFn w))
    {t : ℝ} {M : ZM} (hMΓ : M ∈ Γ) (hx1 : a t * U (-β) * toR M ∈ V0 r₁ r₂) :
    ∃ m, Occurs β w m ∧ (convDen β m : ℤ) = M 1 1 := by
  obtain ⟨e00, e10⟩ := real_entries t β M 0
  obtain ⟨e01, e11⟩ := real_entries t β M 1
  obtain ⟨hy1, hy2, hx0, hζ⟩ := hx1
  rw [e10] at hy1 hy2
  rw [e11] at hy2
  rw [e01] at hx0 hζ
  rw [e00] at hζ
  have het := Real.exp_pos t
  have hent := Real.exp_pos (-t)
  have hq₁ : (0 : ℝ) < M 1 0 := pos_of_mul_pos_right hy1 hent.le
  have hq₁₂ : (M 1 0 : ℝ) < M 1 1 := lt_of_mul_lt_mul_left hy2 hent.le
  have hden : (M 0 1 : ℝ) - β * M 1 1 ≠ 0 := fun h => hx0 (by rw [h, mul_zero])
  set ζ := -(Real.exp t * ((M 0 0 : ℝ) - β * M 1 0)) / (Real.exp t * ((M 0 1 : ℝ) - β * M 1 1))
  have hζ' : ζ = -((M 0 0 : ℝ) - β * M 1 0) / ((M 0 1 : ℝ) - β * M 1 1) := by
    simp only [ζ]; rw [neg_div, neg_div, mul_div_mul_left _ _ het.ne']
  have hrel : ((M 1 0 : ℝ) + ζ * M 1 1) * β = M 0 0 + ζ * M 0 1 := by
    rw [hζ']; field_simp; ring
  have hζ1 : 1 < ζ := h1.trans hζ.1
  have hpos : (0 : ℝ) < M 1 0 + ζ * M 1 1 := by nlinarith
  have hζi : Irrational ζ := by
    rintro ⟨q, hq⟩
    apply hβ
    refine ⟨((M 0 0 : ℚ) + q * M 0 1) / ((M 1 0 : ℚ) + q * M 1 1), ?_⟩
    push_cast
    rw [hq, div_eq_iff hpos.ne']
    linarith [hrel]
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 ∨ M 0 0 * M 1 1 - M 0 1 * M 1 0 = -1 := by
    rw [← Matrix.det_fin_two]; exact hMΓ
  obtain ⟨W, hW, hWd, hfr⟩ := cf_tail (β := β) hdet (by exact_mod_cast hq₁)
    (by exact_mod_cast hq₁₂) hζ1 hζi hrel
  have hζinv : ζ⁻¹ ∈ Irr := ⟨inv_pos.2 (by linarith), inv_lt_one_of_one_lt₀ hζ1, hζi.inv⟩
  have hpre : pre (Int.fract β) W.length = W := by rw [hfr]; exact (ev_irr hW hζinv).2.1
  refine ⟨W.length, occurs_of_tail hW hζinv hfr (hcyl ζ hζ hζi), ?_⟩
  rw [convDen, hpre, hWd]

/-- **No pair lies in `V`.** If the word `w` occurs only at bounded indices in the expansion of an
irrational `β`, then no pair for `β` has real matrix in `V`. -/
theorem Pset_avoid {β : ℝ} (hβ : Irrational β) {r₁ r₂ : ℝ} (h1 : 1 < r₁) {k : ℕ}
    {w : Fin k → ℕ} (hcyl : ∀ z ∈ Ioo r₁ r₂, Irrational z → z⁻¹ ∈ cyl (List.ofFn w))
    {N₀ : ℕ} (hfin : ∀ i, Occurs β w i → i < N₀) {z : Pair} (hz : z ∈ Pset β) :
    z.1 ∉ Vset r₁ r₂ := by
  rintro ⟨L₀, hL₀, hV⟩
  set D₀ : ℝ := ∑ m ∈ Finset.range N₀, (den (pre (Int.fract β) m) : ℝ)
  set h₀ := (z.1 * toR L₀) 1 1
  have hh₀ : 0 < h₀ := hV.1.trans hV.2.1
  have hD₀ : 0 ≤ D₀ := Finset.sum_nonneg fun _ _ => by positivity
  obtain ⟨T, hT⟩ := exists_nat_gt (2 * D₀ / h₀)
  have hcont : Continuous fun x : Pair => x.1 * toR L₀ := continuous_fst.matrix_mul continuous_const
  have hc11 : Continuous fun x : Pair => (x.1 * toR L₀) 1 1 :=
    (continuous_apply 1).comp ((continuous_apply 1).comp hcont)
  have hO : {x : Pair | x.1 * toR L₀ ∈ V0 r₁ r₂ ∧ h₀ / 2 < (x.1 * toR L₀) 1 1} ∈ 𝓝 z :=
    (((isOpen_V0 r₁ r₂).preimage hcont).inter (isOpen_lt continuous_const hc11)).mem_nhds
      ⟨hV, show h₀ / 2 < h₀ by linarith⟩
  obtain ⟨x, ⟨hx1, hx2⟩, t, ht, L, hL, rfl⟩ := mem_closure_iff_nhds.1 (Pset_sub T hz) _ hO
  set M := L * L₀
  have hM : (a t * U (-β) * toR L) * toR L₀ = a t * U (-β) * toR M := by
    rw [toR_mul, Matrix.mul_assoc]
  simp only [hM] at hx1 hx2
  obtain ⟨m, hocc, hmd⟩ := occurs_of_mem_V0 hβ h1 hcyl (mul_mem_Γ hL hL₀) hx1
  have hle : (convDen β m : ℝ) ≤ D₀ :=
    Finset.single_le_sum (f := fun m => (den (pre (Int.fract β) m) : ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.2 (hfin _ hocc))
  have hmd' : (convDen β m : ℝ) = M 1 1 := by exact_mod_cast hmd
  rw [(real_entries t β M 1).2] at hx2
  have het := Real.exp_pos t
  -- the denominator is large
  have hbig : D₀ < M 1 1 := by
    have hTt : (T : ℝ) ≤ t := ht
    have h3 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
    have h4 : h₀ / 2 * Real.exp t < M 1 1 := by
      have := mul_lt_mul_of_pos_left hx2 het
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
        mul_comm] at this
    have h5 : 2 * D₀ / h₀ < Real.exp t := by linarith
    rw [div_lt_iff₀ hh₀] at h5
    nlinarith
  linarith

/-- Upper unipotent matrices in `V`. -/
theorem U_mem_Vset {r₁ r₂ : ℝ} (h1 : 1 < r₁) (h12 : r₁ < r₂) {y : ℝ}
    (hy : y ∈ Ioo (-r₂ / (1 + 2 * r₂)) (-r₁ / (1 + 2 * r₁))) (k : ℤ) :
    U (y + k) ∈ Vset r₁ r₂ := by
  refine ⟨UZ (-k) * !![0, 1; 1, 2], mul_mem_Γ (UZ_mem _) (Or.inr (by simp [det_fin_two_of])), ?_⟩
  have e : U (y + k) * toR (UZ (-k) * !![0, 1; 1, 2]) = !![y, 1 + 2 * y; 1, 2] := by
    rw [toR_mul, toR_UZ, ← Matrix.mul_assoc, U_add]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, toR, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [e]
  have hr₁ : 0 < 1 + 2 * r₁ := by linarith
  have hr₂ : 0 < 1 + 2 * r₂ := by linarith
  have a1 := (div_lt_iff₀ hr₂).1 hy.1
  have a2 := (lt_div_iff₀ hr₁).1 hy.2
  have hy2 : 0 < 1 + 2 * y := by nlinarith
  simp only [V0, Set.mem_ofPred_eq, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Set.mem_Ioo]
  refine ⟨by norm_num, by norm_num, hy2.ne', ?_, ?_⟩
  · rw [lt_div_iff₀ hy2]; nlinarith
  · rw [div_lt_iff₀ hy2]; nlinarith

/-- Lower unipotent matrices in `V`, for the interchange of axes. -/
theorem exists_lower_interval {r₁ r₂ : ℝ} (h1 : 1 < r₁) (h12 : r₁ < r₂) :
    ∃ c d : ℝ, c < d ∧ ∀ y ∈ Ioo c d, ∀ k : ℤ, WR * U (y + k) * WR ∈ Vset r₁ r₂ := by
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h12
  have hq0 : (0 : ℝ) < q := by linarith
  set a : ℤ := q.num
  set b : ℤ := (q.den : ℤ)
  have ha : 0 < a := Rat.num_pos.2 (by exact_mod_cast hq0)
  have hb : 0 < b := by simp [b, q.den_pos]
  have hqab : (q : ℝ) = a / b := by rw [Rat.cast_def]; simp [a, b]
  have hcop : IsCoprime a b := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have := q.reduced
    simpa [Int.gcd, b] using this
  obtain ⟨v, u, huv⟩ := hcop
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have huv' : (v : ℝ) * a + u * b = 1 := by exact_mod_cast huv
  refine ⟨-u / a, (v - u) / (a + b), ?_, fun y hy k => ?_⟩
  · rw [div_lt_div_iff₀ ha' (by positivity)]; nlinarith
  refine ⟨!![1, 0; -k, 1] * !![a, -b; u, v], mul_mem_Γ (Or.inl (by simp [det_fin_two_of]))
    (Or.inl (by simp [det_fin_two_of]; linarith)), ?_⟩
  have e : WR * U (y + k) * WR * toR (!![1, 0; -k, 1] * !![a, -b; u, v]) =
      !![(a : ℝ), -b; y * a + u, -y * b + v] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [WR, U, toR, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [e]
  have a1 := (div_lt_iff₀ ha').1 hy.1
  have a2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < a + b)).1 hy.2
  simp only [V0, Set.mem_ofPred_eq, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Set.mem_Ioo]
  refine ⟨by nlinarith, by nlinarith, by linarith, ?_⟩
  rw [neg_div_neg_eq, ← hqab]
  exact ⟨hq1, hq2⟩

theorem pos_ofFn {k : ℕ} {w : Fin k → ℕ} (hw : ∀ i, 0 < w i) : Pos (List.ofFn w) := by
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  exact hw i

/-- **The open set.** If the real matrices of a family of pairs avoid `V`, the family and its
image under the interchange of axes avoid open sets as required in Sections 4 and 6. -/
theorem avoid_of_Vset {Q : ℕ → Set Pair} {r₁ r₂ : ℝ} (h1 : 1 < r₁) (h12 : r₁ < r₂)
    (hz : ∀ n z, 0 < n → z ∈ Q n → z.1 ∉ Vset r₁ r₂) : Avoid Q ∧ Avoid (swapQ Q) := by
  constructor
  · refine ⟨Vset r₁ r₂, isOpen_Vset r₁ r₂, hz, -r₂ / (1 + 2 * r₂), -r₁ / (1 + 2 * r₁), ?_,
      fun y hy k => U_mem_Vset h1 h12 hy k⟩
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · obtain ⟨c', d', hcd, hN⟩ := exists_lower_interval h1 h12
    refine ⟨{h | WR * h * WR ∈ Vset r₁ r₂}, (isOpen_Vset r₁ r₂).preimage
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const), ?_, c', d', hcd,
      fun y hy k => hN y hy k⟩
    rintro n _ hn ⟨z, hz', rfl⟩ hmem
    apply hz n z hn hz'
    have e : WR * (WR * z.1 * WR) * WR = z.1 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, WR_mul_WR, Matrix.one_mul, Matrix.mul_assoc,
        WR_mul_WR, Matrix.mul_one]
    simpa [swap, e] using hmem

/-- **Section 1, the open set.** If a word `w` of positive integers occurs only finitely often in
every positive multiple of a badly approximable `α`, the pairs for the multipliers, and their
images under the interchange of axes, avoid an open set as required in Sections 4 and 6. -/
theorem avoid_Qα {c α : ℝ} (hc : 0 < c) (hb : Bad c α) {k : ℕ} {w : Fin k → ℕ}
    (hw : ∀ i, 0 < w i) (hfin : ∀ n : ℕ, 0 < n → ∃ N₀, ∀ i, Occurs (n * α) w i → i < N₀) :
    Avoid (Qα α) ∧ Avoid (swapQ (Qα α)) := by
  obtain ⟨r₁, r₂, h1, h12, hcyl⟩ := exists_interval (pos_ofFn hw)
  refine avoid_of_Vset h1 h12 fun n z hn hz => ?_
  obtain ⟨N₀, hN₀⟩ := hfin n hn
  have hirr : Irrational (n * α) :=
    irrational_of_bad (div_pos hc (by exact_mod_cast hn)) (bad_mul hb hn)
  exact Pset_avoid hirr h1 hcyl hN₀ hz

end ContinuedFractionPatternsMultiples
