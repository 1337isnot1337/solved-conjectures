import Conjectures.ErdosMoserBilevelSubgraphs.Descent
import Conjectures.ErdosMoserBilevelSubgraphs.Main

/-!
# Theorem 3: a prescribed number of vertices

Graphs with exactly `n` vertices and `m` edges, where `n → ∞` and `2m/n² → p ∈ (0, 1)`.
All three extremal quantities are `(F p + o(1)) n log n`.
-/

namespace ErdosMoserBilevelSubgraphs

open Finset Real Filter
open scoped Classical Topology

/-- The function `F` of Theorem 3. -/
noncomputable def Fdens (p : ℝ) : ℝ :=
  if p ≤ exp (-2) then exp 1 * √p / 2 else 1 / log (1 / p)

/-- The limit `n → ∞`, `2m/n² → p` on pairs `(n, m)`. -/
noncomputable def densityFilter (p : ℝ) : Filter (ℕ × ℕ) :=
  comap Prod.fst atTop ⊓ comap (fun x : ℕ × ℕ => 2 * (x.2 : ℝ) / (x.1 : ℝ) ^ 2) (𝓝 p)

theorem tendsto_densityFilter_fst (p : ℝ) : Tendsto Prod.fst (densityFilter p) atTop :=
  tendsto_comap.mono_left inf_le_left

theorem tendsto_densityFilter_dens (p : ℝ) :
    Tendsto (fun x : ℕ × ℕ => 2 * (x.2 : ℝ) / (x.1 : ℝ) ^ 2) (densityFilter p) (𝓝 p) :=
  tendsto_comap.mono_left inf_le_right

/-- The filter is nontrivial for `p ≥ 0`, so the statements below are not vacuous. -/
theorem densityFilter_neBot {p : ℝ} (hp : 0 ≤ p) : (densityFilter p).NeBot := by
  have : Tendsto (fun n : ℕ => (n, ⌊p * (n : ℝ) ^ 2 / 2⌋₊)) atTop (densityFilter p) := by
    refine tendsto_inf.2 ⟨tendsto_comap_iff.2 tendsto_id, tendsto_comap_iff.2 ?_⟩
    have h1 : Tendsto (fun n : ℕ => p - 2 * ((n : ℝ)⁻¹ ^ 2)) atTop (𝓝 p) := by
      have := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
      simpa using tendsto_const_nhds.sub ((this.pow 2).const_mul 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have h2 := Nat.sub_one_lt_floor (p * (n : ℝ) ^ 2 / 2)
      simp only [Function.comp]
      rw [le_div_iff₀ (by positivity)]
      have e : (p - 2 * (n : ℝ)⁻¹ ^ 2) * (n : ℝ) ^ 2 = p * (n : ℝ) ^ 2 - 2 := by
        field_simp
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have h2 := Nat.floor_le (show 0 ≤ p * (n : ℝ) ^ 2 / 2 by positivity)
      simp only [Function.comp]
      rw [div_le_iff₀ (by positivity)]
      linarith
  exact this.neBot

/-! ### The upper bound -/

theorem upper_density {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℕ × ℕ in densityFilter p,
      ∃ G : SimpleGraph (Fin x.1), Nat.card G.edgeSet = x.2 ∧
        ∀ k : ℕ, HasBilevelSize G k → (k : ℝ) ≤ (Fdens p + ε) * x.1 * log x.1 := by
  set l := densityFilter p with hl
  have hfst := tendsto_densityFilter_fst p
  have hdens := tendsto_densityFilter_dens p
  set N : ℕ × ℕ → ℕ := fun x => min x.1 (⌈exp 1 * √(2 * x.2)⌉₊ + 1) with hN
  set κ := min 1 (exp 1 * √p) with hκ
  have hκ0 : 0 < κ := lt_min one_pos (mul_pos (exp_pos 1) (sqrt_pos.2 hp0))
  have hn : Tendsto (fun x : ℕ × ℕ => (x.1 : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp hfst
  have hninv : Tendsto (fun x : ℕ × ℕ => ((x.1 : ℝ))⁻¹) l (𝓝 0) := hn.inv_tendsto_atTop
  have hsq : Tendsto (fun x : ℕ × ℕ => exp 1 * √(2 * (x.2 : ℝ) / (x.1 : ℝ) ^ 2)) l
      (𝓝 (exp 1 * √p)) := (hdens.sqrt).const_mul _
  have hceil : Tendsto (fun x : ℕ × ℕ => ((⌈exp 1 * √(2 * x.2)⌉₊ + 1 : ℕ) : ℝ) / x.1) l
      (𝓝 (exp 1 * √p)) := by
    have h1 : Tendsto (fun x : ℕ × ℕ => exp 1 * √(2 * (x.2 : ℝ) / (x.1 : ℝ) ^ 2)
        + (x.1 : ℝ)⁻¹) l (𝓝 (exp 1 * √p)) := by simpa using hsq.add hninv
    have h2 : Tendsto (fun x : ℕ × ℕ => exp 1 * √(2 * (x.2 : ℝ) / (x.1 : ℝ) ^ 2)
        + 2 * (x.1 : ℝ)⁻¹) l (𝓝 (exp 1 * √p)) := by simpa using hsq.add (hninv.const_mul 2)
    have key : ∀ᶠ x : ℕ × ℕ in l,
        exp 1 * √(2 * (x.2 : ℝ) / (x.1 : ℝ) ^ 2) = exp 1 * √(2 * x.2) / x.1 := by
      filter_upwards [hn.eventually_gt_atTop 0] with x hx
      rw [sqrt_div (by positivity), sqrt_sq hx.le, mul_div_assoc]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
    · filter_upwards [key, hn.eventually_gt_atTop 0] with x hx hx0
      rw [hx, inv_eq_one_div, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hx0.le
      push_cast
      linarith [Nat.le_ceil (exp 1 * √(2 * x.2))]
    · filter_upwards [key, hn.eventually_gt_atTop 0] with x hx hx0
      have e : exp 1 * √(2 * x.2) / x.1 + 2 * (x.1 : ℝ)⁻¹
          = (exp 1 * √(2 * x.2) + 2) / x.1 := by rw [add_div, div_eq_mul_inv (2 : ℝ)]
      rw [hx, e]
      refine div_le_div_of_nonneg_right ?_ hx0.le
      push_cast
      have := Nat.ceil_lt_add_one (a := exp 1 * √(2 * x.2)) (by positivity)
      linarith
  have hNn : Tendsto (fun x => (N x : ℝ) / x.1) l (𝓝 κ) := by
    have h1 : Tendsto (fun x : ℕ × ℕ => min 1
        (((⌈exp 1 * √(2 * x.2)⌉₊ + 1 : ℕ) : ℝ) / x.1)) l (𝓝 κ) :=
      tendsto_const_nhds.min hceil
    refine h1.congr' ?_
    filter_upwards [hn.eventually_gt_atTop 0] with x hx
    simp only [N, Nat.cast_min]
    rw [← min_div_div_right hx.le, div_self hx.ne']
  have hNtop : Tendsto (fun x => (N x : ℝ)) l atTop := by
    refine (hNn.pos_mul_atTop hκ0 hn).congr' ?_
    filter_upwards [hn.eventually_gt_atTop 0] with x hx
    field_simp
  set q : ℕ × ℕ → ℝ := fun x => (x.2 : ℝ) / (N x).choose 2 with hq
  set qlim := max p (exp (-2)) with hqlim
  have hqlim0 : 0 < qlim := lt_of_lt_of_le hp0 (le_max_left _ _)
  have hqlim1 : qlim < 1 := max_lt hp1 (exp_lt_one_iff.2 (by norm_num))
  have hlim : p / (κ * κ) = qlim := by
    have he : exp (-2) * exp 1 ^ 2 = 1 := by
      rw [← exp_nat_mul, ← exp_add]; norm_num
    have hs : √p ^ 2 = p := sq_sqrt hp0.le
    have hes : (exp 1 * √p) ^ 2 = exp 1 ^ 2 * p := by rw [mul_pow, hs]
    have hes0 : 0 ≤ exp 1 * √p := by positivity
    rcases le_total (exp 1 * √p) 1 with h | h
    · have h1 : p ≤ exp (-2) := by
        have h2 := pow_le_pow_left₀ hes0 h 2
        rw [hes, one_pow] at h2
        have := mul_le_mul_of_nonneg_left h2 (exp_pos (-2)).le
        rw [← mul_assoc, he, one_mul, mul_one] at this
        exact this
      rw [hκ, hqlim, min_eq_right h, max_eq_right h1, ← sq, hes,
        div_eq_iff (mul_pos (pow_pos (exp_pos 1) 2) hp0).ne', ← mul_assoc, he, one_mul]
    · have h1 : exp (-2) ≤ p := by
        have h2 := pow_le_pow_left₀ zero_le_one h 2
        rw [hes, one_pow] at h2
        have := mul_le_mul_of_nonneg_left h2 (exp_pos (-2)).le
        rw [← mul_assoc, he, one_mul, mul_one] at this
        exact this
      rw [hκ, hqlim, min_eq_left h, max_eq_left h1, mul_one, div_one]
  have hqt : Tendsto q l (𝓝 qlim) := by
    have h1 : Tendsto (fun x => (N x : ℝ) / x.1 - (x.1 : ℝ)⁻¹) l (𝓝 κ) := by
      simpa using hNn.sub hninv
    have h2 := hdens.div (hNn.mul h1) (mul_pos hκ0 hκ0).ne'
    rw [hlim] at h2
    refine h2.congr' ?_
    filter_upwards [hn.eventually_gt_atTop 0, hNtop.eventually_gt_atTop 1] with x hx hx1
    have h3 : (N x : ℝ) - 1 ≠ 0 := by linarith
    have h4 : (N x : ℝ) ≠ 0 := by linarith
    simp only [q, Pi.div_apply, Nat.cast_choose_two]
    field_simp
  have hlogn : Tendsto (fun x : ℕ × ℕ => log (x.1 : ℝ)) l atTop := tendsto_log_atTop.comp hn
  have hlogN : Tendsto (fun x => log (4 * (N x : ℝ)) / log (x.1 : ℝ)) l (𝓝 1) := by
    have h1 : Tendsto (fun x => log (4 * ((N x : ℝ) / x.1))) l (𝓝 (log (4 * κ))) :=
      (hNn.const_mul 4).log (by positivity)
    have h2 : Tendsto (fun x => log (4 * ((N x : ℝ) / x.1)) / log (x.1 : ℝ) + 1) l
        (𝓝 (0 + 1)) := (h1.div_atTop hlogn).add_const 1
    rw [zero_add] at h2
    refine h2.congr' ?_
    filter_upwards [hn.eventually_gt_atTop 0, hNtop.eventually_gt_atTop 0,
      hlogn.eventually_gt_atTop 0] with x hx hx1 hx2
    have e : 4 * (N x : ℝ) = 4 * ((N x : ℝ) / x.1) * x.1 := by field_simp
    conv_rhs => rw [e, log_mul (by positivity) hx.ne']
    rw [add_div, div_self hx2.ne']
  set θ : ℕ × ℕ → ℝ := fun x => log (4 * (N x : ℝ)) / log (1 / q x) with hθ
  have hF : κ * 1 / log (1 / qlim) = Fdens p := by
    unfold Fdens
    split_ifs with h
    · have h1 : qlim = exp (-2) := max_eq_right h
      have h2 : κ = exp 1 * √p := by
        refine min_eq_right ?_
        have h3 : √p ≤ exp (-1) := by
          rw [sqrt_le_left (exp_pos _).le, ← exp_nat_mul]
          norm_num
          exact h
        have := mul_le_mul_of_nonneg_left h3 (exp_pos 1).le
        rwa [← exp_add, add_neg_cancel, exp_zero] at this
      rw [h1, h2, one_div, ← Real.exp_neg, log_exp]
      ring
    · push Not at h
      have h1 : qlim = p := max_eq_left h.le
      have h2 : κ = 1 := by
        refine min_eq_left ?_
        have h3 : exp (-1) ≤ √p := by
          rw [le_sqrt (exp_pos _).le hp0.le, ← exp_nat_mul]
          norm_num
          exact h.le
        have := mul_le_mul_of_nonneg_left h3 (exp_pos 1).le
        rwa [← exp_add, add_neg_cancel, exp_zero] at this
      rw [h1, h2, mul_one]
  have hloginv : Tendsto (fun x => log (1 / q x)) l (𝓝 (log (1 / qlim))) :=
    (tendsto_const_nhds.div hqt hqlim0.ne').log (one_div_pos.2 hqlim0).ne'
  have hloglim : 0 < log (1 / qlim) := log_pos (by rw [lt_one_div one_pos hqlim0]; simpa)
  have hmain : Tendsto (fun x => θ x * (N x : ℝ) / (x.1 * log x.1)) l (𝓝 (Fdens p)) := by
    have h1 := (hNn.mul hlogN).div hloginv hloglim.ne'
    rw [hF] at h1
    refine h1.congr' ?_
    filter_upwards [hn.eventually_gt_atTop 0, hlogn.eventually_gt_atTop 0,
      hloginv.eventually_const_lt hloglim] with x hx hx1 hx2
    have h3 := hx.ne'
    have h4 := hx1.ne'
    have h5 := hx2.ne'
    simp only [θ, Pi.div_apply]
    field_simp
  filter_upwards [hmain.eventually_le_const (lt_add_of_pos_right (Fdens p) hε),
    hNtop.eventually_ge_atTop 2, hqt.eventually_const_lt hqlim0,
    hqt.eventually_lt_const hqlim1, hn.eventually_gt_atTop 0,
    hlogn.eventually_gt_atTop 0] with x hx hN2 hq0 hq1 hx0 hx1
  have hN2' : 2 ≤ N x := by exact_mod_cast hN2
  have hC : (0 : ℝ) < (N x).choose 2 := by exact_mod_cast Nat.choose_pos hN2'
  have hmC : x.2 ≤ (N x).choose 2 := by
    have : (x.2 : ℝ) ≤ (N x).choose 2 := by
      have := (div_le_one hC).1 hq1.le
      exact this
    exact_mod_cast this
  have hN0 : (0 : ℝ) < N x := by linarith
  have hlq : 0 < log (1 / q x) := log_pos (by rw [lt_one_div one_pos hq0]; simpa)
  have h4N : 0 ≤ log (4 * (N x : ℝ)) := log_nonneg (by linarith)
  have hθ0 : 0 ≤ θ x := div_nonneg h4N hlq.le
  obtain ⟨G, hG, hbal⟩ := exists_balanced_graph (N x) x.2 (θ x) hN2' hmC (by
    intro a b _ _ _ hbad
    have h1 : (q x) ^ (a * b) ≤ ((4 * (N x : ℝ))⁻¹) ^ (a + b) := by
      rw [← log_le_log_iff (pow_pos hq0 _) (by positivity), log_pow, log_pow, log_inv]
      have h2 : log (4 * (N x : ℝ)) * (a + b) < (a : ℝ) * b * log (1 / q x) := by
        have := mul_lt_mul_of_pos_right hbad hlq
        have e : θ x * (a + b) * log (1 / q x) = log (4 * (N x : ℝ)) * (a + b) := by
          have := hlq.ne'
          simp only [θ]
          field_simp
        linarith
      have h3 : log (1 / q x) = -log (q x) := by rw [one_div, log_inv]
      rw [h3] at h2
      push_cast
      linarith
    have h2 : ((N x).choose (a + b) : ℝ) ≤ (N x : ℝ) ^ (a + b) := by
      exact_mod_cast Nat.choose_le_pow (N x) (a + b)
    refine (mul_le_mul h2 h1 (pow_nonneg hq0.le _) (by positivity)).trans_eq ?_
    rw [← mul_pow]
    congr 1
    field_simp)
  have hNx : N x ≤ x.1 := min_le_left _ _
  set f := Fin.castLEEmb hNx with hf
  refine ⟨G.map f, ?_, fun k hk => ?_⟩
  · rw [SimpleGraph.edgeSet_map,
      Nat.card_image_of_injective (Function.Embedding.injective _), hG]
  have h1 := le_of_balanced (G.map f) (univ.map f) hθ0 (by
    intro u v huv
    obtain ⟨u', v', -, rfl, -⟩ := (SimpleGraph.map_adj f G u v).1 huv
    exact Finset.mem_map_of_mem f (mem_univ u')) (by
    intro A B hAB hA hB hadj
    have hsub : ∀ A B : Finset (Fin x.1), B.Nonempty → (∀ u ∈ A, ∀ v ∈ B, (G.map f).Adj u v) →
        (A.preimage f f.injective.injOn).map f = A := by
      intro A B hB hadj
      ext u
      simp only [Finset.mem_map, Finset.mem_preimage]
      constructor
      · rintro ⟨u', hu', rfl⟩
        exact hu'
      · intro hu
        obtain ⟨v, hv⟩ := hB
        obtain ⟨u', v', -, rfl, -⟩ := (SimpleGraph.map_adj f G u v).1 (hadj u hu v hv)
        exact ⟨u', hu, rfl⟩
    have hA' := hsub A B hB hadj
    have hB' := hsub B A hA (fun u hu v hv => (hadj v hv u hu).symm)
    set A0 := A.preimage f f.injective.injOn
    set B0 := B.preimage f f.injective.injOn
    rw [← hA', ← hB', card_map, card_map]
    refine hbal A0 B0 ?_ ?_ ?_ ?_
    · rw [← disjoint_map f, hA', hB']; exact hAB
    · rw [← map_nonempty (f := f), hA']; exact hA
    · rw [← map_nonempty (f := f), hB']; exact hB
    · intro u hu v hv
      have h2 := hadj (f u) (Finset.mem_preimage.1 hu) (f v) (Finset.mem_preimage.1 hv)
      exact SimpleGraph.map_adj_apply.1 h2) hk
  rw [card_map, card_univ, Fintype.card_fin] at h1
  rw [div_le_iff₀ (mul_pos hx0 hx1)] at hx
  rw [mul_assoc]
  exact h1.trans hx

/-! ### The lower bound -/

/-- The concave majorant of `exp (-1/√x)` enters only through one tangent line. -/
theorem exists_tangent {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ x0 s : ℝ, 0 < x0 ∧ 0 < s ∧ s * x0 ≤ p ∧ Fdens p = √x0 ∧
      ∀ x, 0 < x → exp (-1 / √x) ≤ p + s * (x - x0) := by
  have hα := alpha_pos
  have hsmall : ∀ x, 0 < x → exp (-1 / √x) ≤ alpha * x := by
    intro x hx
    have hz : 0 < 1 / √x := one_div_pos.2 (sqrt_pos.2 hx)
    have h1 := exp_neg_le_alpha_div hz
    rw [neg_div]
    refine h1.trans_eq ?_
    rw [div_pow, one_pow, sq_sqrt hx.le, div_div_eq_mul_div, div_one]
  unfold Fdens
  split_ifs with h
  · refine ⟨p / alpha, alpha, div_pos hp0 hα, hα, (mul_div_cancel₀ p hα.ne').le, ?_,
      fun x hx => ?_⟩
    · have he : exp (-2) * exp 1 ^ 2 = 1 := by
        rw [← exp_nat_mul, ← exp_add]; norm_num
      have h1 : p / alpha = (exp 1 * √p / 2) ^ 2 := by
        rw [div_pow, mul_pow, sq_sqrt hp0.le, div_eq_iff hα.ne']
        unfold alpha
        linear_combination (-p) * he
      rw [h1, sqrt_sq (by positivity)]
    · have e : p + alpha * (x - p / alpha) = alpha * x := by
        rw [mul_sub, mul_div_cancel₀ p hα.ne']; ring
      rw [e]
      exact hsmall x hx
  · push Not at h
    set z0 := log (1 / p) with hz0
    have hz00 : 0 < z0 := log_pos (by rw [lt_one_div one_pos hp0]; simpa)
    have hpz : p = exp (-z0) := by
      rw [hz0, one_div, log_inv, neg_neg, exp_log hp0]
    have hz02 : z0 < 2 := by
      have := log_lt_log (exp_pos _) h
      rw [log_exp] at this
      rw [hz0, one_div, log_inv]
      linarith
    set s := p * z0 ^ 3 / 2 with hs
    have hs0 : 0 < s := by positivity
    have hx0 : (0 : ℝ) < 1 / z0 ^ 2 := by positivity
    have hsx : s * (1 / z0 ^ 2) = p * z0 / 2 := by
      rw [hs]; field_simp
    have hsxp : s * (1 / z0 ^ 2) ≤ p := by
      rw [hsx]
      have := mul_le_mul_of_nonneg_left hz02.le hp0.le
      linarith
    refine ⟨1 / z0 ^ 2, s, hx0, hs0, hsxp, ?_, ?_⟩
    · rw [sqrt_div zero_le_one, sqrt_one, sqrt_sq hz00.le]
    -- the tangent inequality in the variable `z = 1/√x`
    have htan : ∀ z ∈ Set.Ioc (0 : ℝ) 2,
        exp (-z) ≤ p + s * (1 / z ^ 2 - 1 / z0 ^ 2) := by
      let φ : ℝ → ℝ := fun z => p + s * ((z ^ 2)⁻¹ - (z0 ^ 2)⁻¹) - exp (-z)
      have hder : ∀ z, 0 < z →
          HasDerivAt φ ((z ^ 3)⁻¹ * (z ^ 3 * exp (-z) - z0 ^ 3 * exp (-z0))) z := by
        intro z hz
        have h1 : HasDerivAt (fun z : ℝ => (z ^ 2)⁻¹) (-(2 * z) / (z ^ 2) ^ 2) z := by
          have := (hasDerivAt_pow 2 z).fun_inv (pow_pos hz 2).ne'
          simpa using this
        have h2 := (((h1.sub_const ((z0 ^ 2)⁻¹)).const_mul s).const_add p).sub
          (hasDerivAt_neg z).exp
        refine h2.congr_deriv ?_
        rw [hs, hpz]
        have := hz.ne'
        field_simp
        ring
      have hmono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 3 → a ^ 3 * exp (-a) ≤ b ^ 3 * exp (-b) := by
        intro a b ha hab hb3
        rcases eq_or_lt_of_le (ha.trans hab) with hb | hb
        · have : a = 0 := le_antisymm (hb ▸ hab) ha
          rw [this, ← hb]
        have h1 : a / b ≤ exp ((a - b) / 3) := by
          have h2 := add_one_le_exp ((a - b) / 3)
          refine le_trans ?_ h2
          rw [div_le_iff₀ hb]
          nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hb3)]
        have h3 := pow_le_pow_left₀ (div_nonneg ha hb.le) h1 3
        rw [← exp_nat_mul, div_pow, div_le_iff₀ (pow_pos hb 3)] at h3
        have e : ((3 : ℕ) : ℝ) * ((a - b) / 3) = a - b := by push_cast; ring
        rw [e] at h3
        have h4 := mul_le_mul_of_nonneg_right h3 (exp_pos (-a)).le
        refine h4.trans_eq ?_
        rw [mul_right_comm, ← exp_add, mul_comm]
        congr 2
        ring
      have h0 : φ z0 = 0 := by simp [φ, ← hpz]
      intro z hz
      have key : 0 ≤ φ z := by
        rw [← h0]
        rcases le_total z z0 with hzz | hzz
        · have : AntitoneOn φ (Set.Icc z z0) := by
            refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
              (fun y hy => (hder y (lt_of_lt_of_le hz.1 hy.1)).continuousAt.continuousWithinAt)
              (fun y hy => ?_) (fun y hy => ?_)
            · rw [interior_Icc] at hy
              exact (hder y (hz.1.trans hy.1)).differentiableAt.differentiableWithinAt
            · rw [interior_Icc] at hy
              have hy0 := hz.1.trans hy.1
              rw [(hder y hy0).deriv]
              refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 ?_)
              exact hmono y z0 hy0.le hy.2.le (by linarith)
          exact this (Set.left_mem_Icc.2 hzz) (Set.right_mem_Icc.2 hzz) hzz
        · have : MonotoneOn φ (Set.Icc z0 z) := by
            refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
              (fun y hy => (hder y (lt_of_lt_of_le hz00 hy.1)).continuousAt.continuousWithinAt)
              (fun y hy => ?_) (fun y hy => ?_)
            · rw [interior_Icc] at hy
              exact (hder y (hz00.trans hy.1)).differentiableAt.differentiableWithinAt
            · rw [interior_Icc] at hy
              have hy0 := hz00.trans hy.1
              rw [(hder y hy0).deriv]
              refine mul_nonneg (by positivity) (sub_nonneg.2 ?_)
              exact hmono z0 y hz00.le hy.1.le (by linarith [hy.2, hz.2])
          exact this (Set.left_mem_Icc.2 hzz) (Set.right_mem_Icc.2 hzz) hzz
      simp only [φ] at key
      simp only [one_div]
      linarith
    have hlarge : ∀ x : ℝ, 1 / 4 ≤ x → exp (-1 / √x) ≤ p + s * (x - 1 / z0 ^ 2) := by
      intro x hx
      have hx' : 0 < x := lt_of_lt_of_le (by norm_num) hx
      have hz : 1 / √x ∈ Set.Ioc (0 : ℝ) 2 := by
        refine ⟨one_div_pos.2 (sqrt_pos.2 hx'), ?_⟩
        rw [div_le_iff₀ (sqrt_pos.2 hx')]
        have : 1 / 2 ≤ √x := by
          rw [le_sqrt (by norm_num) hx'.le]; norm_num; linarith
        linarith
      have := htan _ hz
      rw [neg_div]
      have e : 1 / (1 / √x) ^ 2 = x := by
        rw [div_pow, one_pow, sq_sqrt hx'.le, one_div_one_div]
      rwa [e] at this
    intro x hx
    rcases le_total (1 / 4) x with h4 | h4
    · exact hlarge x h4
    refine (hsmall x hx).trans ?_
    have h1 : alpha * (1 / 4) ≤ p + s * (1 / 4 - 1 / z0 ^ 2) := by
      have h2 := hlarge (1 / 4) le_rfl
      have e : √(1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num)]
      rw [e] at h2
      have e2 : alpha * (1 / 4) = exp (-1 / (1 / 2)) := by
        unfold alpha; norm_num; ring
      rw [e2]; exact h2
    have h3 : 0 ≤ (p - s * (1 / z0 ^ 2)) * (1 / 4 - x) :=
      mul_nonneg (sub_nonneg.2 hsxp) (by linarith)
    have h5 := mul_le_mul_of_nonneg_right h1 hx.le
    nlinarith

noncomputable def L5 (h : ℝ) : ℕ := ⌈h ^ 5⌉₊
noncomputable def D5 (h : ℝ) : ℝ := h - 12 * log h
noncomputable def T2 (h : ℝ) : ℕ := ⌈h ^ 2⌉₊

/-- The summation of Section 7: a lower bound for the total number of edges of the packing. -/
theorem density_core {V : Type*} [Fintype V] {G : SimpleGraph V} {h p x0 s : ℝ}
    (hl : Large h) (hn : (Fintype.card V : ℝ) = exp h) (hs : 0 < s)
    (hsx : s * x0 ≤ p) (htan : ∀ x, 0 < x → exp (-1 / √x) ≤ p + s * (x - x0))
    {T L : ℕ} (hT : h ^ 2 ≤ T ∧ (T : ℝ) ≤ 2 * h ^ 2) (hL : (L : ℝ) ≤ h ^ 7)
    {Res : Finset V} (hRes : (Res.card : ℝ) ≤ T * L + 1)
    {β : Blocks V} (hv : Packing G Res L T 1 β)
    (hR : ((roots β).card : ℝ) ≤ 8 * exp h / h ^ 2)
    (hbd : ∀ i j, i ≤ j → i < T → (cls Res β i).Nonempty → i + 1 ≤ (cls Res β j).card →
      (adjCount G (cls Res β i) (cls Res β j) : ℝ) ≤
        (((L : ℝ) / (cls Res β i).card) ^ (((i : ℝ) + 1)⁻¹) + (i : ℝ) / (cls Res β j).card)
          * ((cls Res β i).card * (cls Res β j).card)) :
    2 * (G.edgeFinset.card : ℝ) / exp h ^ 2
      ≤ p - s * x0 + s * (((total β : ℝ) + exp h) / (exp h * D5 h)) ^ 2 + 3 / h := by
  set n := exp h with hndef
  set D := D5 h with hDdef
  have h0 := hl.pos
  have hbig := hl.big
  have h1h : (1 : ℝ) ≤ h := le_trans (by norm_num) hbig
  have hlog := hl.log_le
  have hlog1 := hl.one_le_log
  have hn0 : 0 < n := exp_pos h
  have hD : 0.98 * h ≤ D ∧ D ≤ h := by
    unfold D D5
    constructor <;> linarith
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD.1
  have hTb := hT
  have hXpow : ∀ (k : ℕ) (C : ℝ), k ≤ 12 → C ≤ 10 ^ 12 → C * h ^ k ≤ n :=
    fun k C hk hC => hl.pow_le hk hC
  set B := total β with hBdef
  set R := roots β with hRdef
  let v : ℕ → ℝ := fun i => ((cls Res β i).card : ℝ)
  set I := (range (T + 1)).filter (fun i => n / h ^ 5 ≤ v i) with hIdef
  have hIr : ∀ i ∈ I, i ≤ T ∧ n / h ^ 5 ≤ v i := by
    intro i hi
    rw [hIdef, mem_filter, mem_range] at hi
    exact ⟨by omega, hi.2⟩
  have hv0 : ∀ i ∈ I, 0 < v i := fun i hi =>
    lt_of_lt_of_le (by positivity) (hIr i hi).2
  set S := (range (T + 1)).filter (fun i => i ∉ I) with hSdef
  set Z := Res ∪ R ∪ S.biUnion (cls Res β) with hZdef
  set W := I.biUnion (cls Res β) with hWdef
  have hcover : (univ : Finset V) ⊆ Z ∪ W := by
    intro y _
    by_cases h1 : y ∈ Res
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ h1))
    by_cases h2 : y ∈ R
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h2))
    have h3 : y ∈ elig Res β := by
      rw [elig, Finset.mem_sdiff, mem_union]
      exact ⟨mem_univ _, not_or.2 ⟨h1, h2⟩⟩
    rw [← biUnion_cls hv le_rfl, mem_biUnion] at h3
    obtain ⟨i, hi, hyi⟩ := h3
    by_cases hiI : i ∈ I
    · exact mem_union_right _ (mem_biUnion.2 ⟨i, hiI, hyi⟩)
    exact mem_union_left _ (mem_union_right _ (mem_biUnion.2
      ⟨i, mem_filter.2 ⟨hi, hiI⟩, hyi⟩))
  have hdec : adjCount G univ univ
      ≤ 2 * (Z.card * Fintype.card V) + adjCount G W W := by
    have h1 := adjCount_mono G hcover hcover
    have h2 := adjCount_union_le G Z W (Z ∪ W)
    have h4 : adjCount G Z (Z ∪ W) ≤ Z.card * Fintype.card V :=
      (adjCount_le G _ _).trans (Nat.mul_le_mul_left _ (card_le_univ _))
    have h5 := adjCount_union_le' G Z W W
    have h6 : adjCount G W Z ≤ Z.card * Fintype.card V := by
      rw [adjCount_comm]
      exact (adjCount_le G _ _).trans (Nat.mul_le_mul_left _ (card_le_univ _))
    omega
  have hRc : (R.card : ℝ) ≤ 8 * n / h ^ 2 := hR
  have hZc : (Z.card : ℝ) ≤ 12 * n / h ^ 2 := by
    have h1 : Z.card ≤ Res.card + R.card + ∑ i ∈ S, (cls Res β i).card :=
      (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) card_biUnion_le)
    have h3 : ∀ i ∈ S, v i ≤ n / h ^ 5 := by
      intro i hi
      rw [hSdef, mem_filter] at hi
      by_contra hcon
      exact hi.2 (mem_filter.2 ⟨hi.1, (not_le.1 hcon).le⟩)
    have h4 : ∑ i ∈ S, v i ≤ 3 * n / h ^ 3 := by
      refine (sum_le_card_nsmul _ _ _ h3).trans ?_
      rw [nsmul_eq_mul]
      have h5 : (S.card : ℝ) ≤ 3 * h ^ 2 := by
        have : S.card ≤ T + 1 := (card_filter_le _ _).trans (card_range _).le
        have : (S.card : ℝ) ≤ T + 1 := by exact_mod_cast this
        have : (1 : ℝ) ≤ h ^ 2 := one_le_pow₀ h1h
        linarith [hTb.2]
      refine (mul_le_mul_of_nonneg_right h5 (by positivity)).trans_eq ?_
      field_simp
    have h6 : (T : ℝ) * L + 1 ≤ n / h ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      have h7 : (T : ℝ) * L ≤ 2 * h ^ 2 * h ^ 7 :=
        mul_le_mul hTb.2 hL (Nat.cast_nonneg _) (by positivity)
      have h8 : (1 : ℝ) ≤ h ^ 9 := one_le_pow₀ h1h
      have h9 : (T : ℝ) * L + 1 ≤ 3 * h ^ 9 := by
        have e : 2 * h ^ 2 * h ^ 7 = 2 * h ^ 9 := by ring
        linarith
      refine (mul_le_mul_of_nonneg_right h9 (by positivity)).trans ?_
      refine le_trans (le_of_eq ?_) (hXpow 12 3 le_rfl (by norm_num))
      ring
    have h10 : (Z.card : ℝ) ≤ Res.card + R.card + ∑ i ∈ S, v i := by
      simp only [v]; exact_mod_cast h1
    have h11 : n / h ^ 3 ≤ n / h ^ 2 :=
      div_le_div_of_nonneg_left hn0.le (by positivity) (pow_le_pow_right₀ h1h (by norm_num))
    have h12 : 3 * n / h ^ 3 = 3 * (n / h ^ 3) := by ring
    have e : 12 * n / h ^ 2 = n / h ^ 2 + 8 * n / h ^ 2 + 3 * (n / h ^ 2) := by ring
    linarith
  let u : ℕ → ℝ := fun i => ((i : ℝ) + 1) / D
  have hu0 : ∀ i, 0 < u i := fun i => div_pos (by positivity) hD0
  set err := 2 * h ^ 7 / n with herr
  have herr0 : 0 ≤ err := by positivity
  -- density between two retained classes
  have hpair : ∀ i ∈ I, ∀ j ∈ I, i ≤ j → (adjCount G (cls Res β i) (cls Res β j) : ℝ)
      ≤ (exp (-1 / √(u i * u j)) + 1 / h + err) * (v i * v j) := by
    intro i hi j hj hij
    obtain ⟨hiT, hvi⟩ := hIr i hi
    obtain ⟨hjT, hvj⟩ := hIr j hj
    have hvv : 0 ≤ v i * v j := mul_nonneg (hv0 i hi).le (hv0 j hj).le
    have hui := hu0 i
    have huj := hu0 j
    have huij : u i ≤ u j := by
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      exact div_le_div_of_nonneg_right (by linarith) hD0.le
    have hsq : u i ≤ √(u i * u j) := by
      rw [le_sqrt hui.le (mul_pos hui huj).le, sq]
      exact mul_le_mul_of_nonneg_left huij hui.le
    have hfge : exp (-1 / u i) ≤ exp (-1 / √(u i * u j)) := by
      refine exp_le_exp.2 ?_
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact one_div_le_one_div_of_le hui hsq
    rcases lt_or_ge i T with hlt | hge
    swap
    · have hi' : i = T := le_antisymm hiT hge
      have hj' : j = T := le_antisymm hjT (hi' ▸ hij)
      have h1 : (adjCount G (cls Res β i) (cls Res β j) : ℝ) ≤ v i * v j := by
        simp only [v]; exact_mod_cast adjCount_le G _ _
      refine h1.trans (le_mul_of_one_le_left hvv ?_)
      have h2 : 1 / u i ≤ 1 / h := by
        refine one_div_le_one_div_of_le h0 ?_
        rw [le_div_iff₀ hD0, hi']
        have h3 : h * D ≤ h ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_left hD.2 h0.le
        linarith [hTb.1]
      have h4 := add_one_le_exp (-1 / u i)
      rw [neg_div] at h4 hfge
      linarith
    have hTvj : (T : ℝ) + 1 ≤ v j := by
      refine le_trans ?_ hvj
      rw [le_div_iff₀ (by positivity)]
      have : (T : ℝ) + 1 ≤ 3 * h ^ 2 := by
        have : (1 : ℝ) ≤ h ^ 2 := one_le_pow₀ h1h
        linarith [hTb.2]
      refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
      refine le_trans (le_of_eq ?_) (hXpow 7 3 (by norm_num) (by norm_num))
      ring
    have hcard : i + 1 ≤ (cls Res β j).card := by
      have h1 : T + 1 ≤ (cls Res β j).card := by
        simp only [v] at hTvj; exact_mod_cast hTvj
      omega
    have hsp' := hbd i j hij hlt (card_pos.1 (Nat.cast_pos.1 (hv0 i hi))) hcard
    refine hsp'.trans (mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) hvv)
    swap
    · change (i : ℝ) / v j ≤ err
      rw [herr, div_le_div_iff₀ (hv0 j hj) hn0]
      have h1 : (i : ℝ) ≤ 2 * h ^ 2 := le_trans (by exact_mod_cast hiT) hTb.2
      have h2 : n ≤ v j * h ^ 5 := by rwa [div_le_iff₀ (by positivity)] at hvj
      refine (mul_le_mul h1 h2 hn0.le (by positivity)).trans_eq ?_
      ring
    change ((L : ℝ) / v i) ^ (((i : ℝ) + 1)⁻¹) ≤ _ + 1 / h
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    have h1 : (L : ℝ) / v i ≤ exp (-D) := by
      have e : exp (-D) = h ^ 12 / n := by
        have e1 : -D = ((12 : ℕ) : ℝ) * log h - h := by
          unfold D D5; push_cast; ring
        rw [e1, exp_sub, exp_nat_mul, exp_log h0]
      rw [e, div_le_div_iff₀ (hv0 i hi) hn0]
      have h2 : n ≤ v i * h ^ 5 := by rwa [div_le_iff₀ (by positivity)] at hvi
      refine (mul_le_mul hL h2 hn0.le (by positivity)).trans_eq ?_
      ring
    refine (rpow_le_rpow (div_nonneg hL0 (hv0 i hi).le) h1 (by positivity)).trans ?_
    rw [← exp_mul]
    have e : -D * ((i : ℝ) + 1)⁻¹ = -1 / u i := by
      have := hD0.ne'
      simp only [u]
      field_simp
    rw [e]
    have : 0 ≤ 1 / h := by positivity
    linarith
  have hpair' : ∀ i ∈ I, ∀ j ∈ I, (adjCount G (cls Res β i) (cls Res β j) : ℝ)
      ≤ (p - s * x0 + 1 / h + err) * (v i * v j) + s * ((v i * u i) * (v j * u j)) := by
    intro i hi j hj
    have hvv : 0 ≤ v i * v j := mul_nonneg (hv0 i hi).le (hv0 j hj).le
    have key : (adjCount G (cls Res β i) (cls Res β j) : ℝ)
        ≤ (exp (-1 / √(u i * u j)) + 1 / h + err) * (v i * v j) := by
      rcases le_total i j with hij | hij
      · exact hpair i hi j hj hij
      · rw [adjCount_comm, mul_comm (u i), mul_comm (v i)]
        exact hpair j hj i hi hij
    refine key.trans ?_
    have h1 := htan _ (mul_pos (hu0 i) (hu0 j))
    refine (mul_le_mul_of_nonneg_right (add_le_add (add_le_add h1 le_rfl) le_rfl) hvv).trans_eq ?_
    ring
  have hsumv : ∑ i ∈ I, v i ≤ n := by
    have h1 : (∑ i ∈ I, (cls Res β i).card) = W.card := by
      rw [hWdef, card_biUnion]
      exact fun i _ j _ hij => disjoint_cls hv hij
    have h2 : W.card ≤ Fintype.card V := card_le_univ W
    rw [← hn]
    simp only [v]
    exact_mod_cast h1 ▸ h2
  have hsumv0 : 0 ≤ ∑ i ∈ I, v i := sum_nonneg fun i hi => (hv0 i hi).le
  have hsumu : ∑ i ∈ I, v i * u i ≤ ((B : ℝ) + n) / D := by
    have h1 : ∑ i ∈ I, v i * u i = (∑ i ∈ I, ((i : ℝ) * v i + v i)) / D := by
      rw [sum_div]
      refine sum_congr rfl fun i _ => ?_
      simp only [u]; ring
    have h2 : ∑ i ∈ I, (i : ℝ) * v i ≤ B := by
      have h3 : B = ∑ i ∈ range (T + 1), i * (cls Res β i).card := total_eq_sum_cls hv le_rfl
      rw [h3]
      push_cast
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [h1, sum_add_distrib]
    exact div_le_div_of_nonneg_right (add_le_add h2 hsumv) hD0.le
  have hsumu0 : 0 ≤ ∑ i ∈ I, v i * u i :=
    sum_nonneg fun i hi => mul_nonneg (hv0 i hi).le (hu0 i).le
  have hWW : (adjCount G W W : ℝ)
      ≤ (p - s * x0 + 1 / h + err) * n ^ 2 + s * (((B : ℝ) + n) / D) ^ 2 := by
    have h1 : adjCount G W W
        = ∑ i ∈ I, ∑ j ∈ I, adjCount G (cls Res β i) (cls Res β j) := by
      have hd : (I : Set ℕ).PairwiseDisjoint (cls Res β) :=
        fun i _ j _ hij => disjoint_cls hv hij
      rw [hWdef, adjCount_biUnion_left G _ _ _ hd]
      exact sum_congr rfl fun i _ => adjCount_biUnion_right G _ _ _ hd
    have h2 : (adjCount G W W : ℝ) ≤ ∑ i ∈ I, ∑ j ∈ I,
        ((p - s * x0 + 1 / h + err) * (v i * v j) + s * ((v i * u i) * (v j * u j))) := by
      rw [h1]
      push_cast
      exact sum_le_sum fun i hi => sum_le_sum fun j hj => hpair' i hi j hj
    have h3 : ∑ i ∈ I, ∑ j ∈ I,
        ((p - s * x0 + 1 / h + err) * (v i * v j) + s * ((v i * u i) * (v j * u j)))
        = (p - s * x0 + 1 / h + err) * (∑ i ∈ I, v i) ^ 2
          + s * (∑ i ∈ I, v i * u i) ^ 2 := by
      simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sq]
    have hco : 0 ≤ p - s * x0 + 1 / h + err := by
      have : 0 ≤ 1 / h := by positivity
      linarith
    exact h2.trans (h3.le.trans (add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsumv0 hsumv 2) hco)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsumu0 hsumu 2) hs.le)))
  have hall : 2 * (G.edgeFinset.card : ℝ)
      ≤ 2 * ((Z.card : ℝ) * n) + adjCount G W W := by
    have : (adjCount G univ univ : ℝ)
        ≤ 2 * ((Z.card : ℝ) * Fintype.card V) + adjCount G W W := by exact_mod_cast hdec
    rw [adjCount_univ, hn] at this
    exact_mod_cast this
  have hjunk : 2 * ((Z.card : ℝ) * n) ≤ 1 / h * n ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hZc hn0.le
    have h2 : 12 * n / h ^ 2 * n = 12 / h * (1 / h * n ^ 2) := by field_simp
    have h3 : 12 / h ≤ 1 / 2 := by
      rw [div_le_iff₀ h0]; linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 1 / h * n ^ 2)
    linarith
  have herrh : err ≤ 1 / h := by
    rw [herr, div_le_div_iff₀ hn0 h0, one_mul]
    refine le_trans (le_of_eq ?_) (hXpow 8 2 (by norm_num) (by norm_num))
    ring
  rw [div_le_iff₀ (by positivity)]
  have e : (p - s * x0 + s * (((B : ℝ) + n) / (n * D)) ^ 2 + 3 / h) * n ^ 2
      = (p - s * x0) * n ^ 2 + s * (((B : ℝ) + n) / D) ^ 2 + 3 * (1 / h * n ^ 2) := by
    have := hD0.ne'
    have := hn0.ne'
    field_simp
  rw [e]
  have h5 := mul_le_mul_of_nonneg_right herrh (sq_nonneg n)
  linarith

/-- The asymptotic form of the summation: on the limit of Theorem 3, every packing satisfying
the hypotheses of `density_core` with `h = log n` has at least `(F p - ε) n log n` edges. -/
theorem density_total {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℕ × ℕ in densityFilter p, Large (log x.1) ∧
      ∀ G : SimpleGraph (Fin x.1), Nat.card G.edgeSet = x.2 →
      ∀ T L : ℕ, log x.1 ^ 2 ≤ T ∧ (T : ℝ) ≤ 2 * log x.1 ^ 2 → (L : ℝ) ≤ log x.1 ^ 7 →
      ∀ (Res : Finset (Fin x.1)) (β : Blocks (Fin x.1)), (Res.card : ℝ) ≤ T * L + 1 →
        Packing G Res L T 1 β → ((roots β).card : ℝ) ≤ 8 * x.1 / log x.1 ^ 2 →
        (∀ i j, i ≤ j → i < T → (cls Res β i).Nonempty → i + 1 ≤ (cls Res β j).card →
          (adjCount G (cls Res β i) (cls Res β j) : ℝ) ≤
            (((L : ℝ) / (cls Res β i).card) ^ (((i : ℝ) + 1)⁻¹) + (i : ℝ) / (cls Res β j).card)
              * ((cls Res β i).card * (cls Res β j).card)) →
        (Fdens p - ε) * x.1 * log x.1 ≤ total β := by
  set l := densityFilter p with hldef
  obtain ⟨x0, s, hx0, hs, hsx, hF, htan⟩ := exists_tangent hp0 hp1
  have hn : Tendsto (fun x : ℕ × ℕ => (x.1 : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_densityFilter_fst p)
  have hh : Tendsto (fun x : ℕ × ℕ => log (x.1 : ℝ)) l atTop := tendsto_log_atTop.comp hn
  have hhinv : Tendsto (fun x : ℕ × ℕ => (log (x.1 : ℝ))⁻¹) l (𝓝 0) := hh.inv_tendsto_atTop
  have hdens := tendsto_densityFilter_dens p
  set R : ℕ × ℕ → ℝ := fun x => x0 - (p - 2 * (x.2 : ℝ) / (x.1 : ℝ) ^ 2
    + 3 * (log (x.1 : ℝ))⁻¹) / s with hR
  have hRt : Tendsto R l (𝓝 x0) := by
    have := (((tendsto_const_nhds (x := p)).sub hdens).add (hhinv.const_mul 3)).div_const s
    have := (tendsto_const_nhds (x := x0)).sub this
    simpa using this
  have hDh : Tendsto (fun x : ℕ × ℕ => D5 (log (x.1 : ℝ)) / log (x.1 : ℝ)) l (𝓝 1) := by
    have h1 : Tendsto (fun h : ℝ => log h / h) atTop (𝓝 0) := by
      simpa using isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have h2 : Tendsto (fun x : ℕ × ℕ => 1 - 12 * (log (log (x.1 : ℝ)) / log (x.1 : ℝ))) l
        (𝓝 (1 - 12 * 0)) := tendsto_const_nhds.sub ((h1.comp hh).const_mul 12)
    rw [mul_zero, sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hh.eventually_gt_atTop 0] with x hx
    unfold D5
    field_simp
  have hz : Tendsto (fun x => √(R x) * (D5 (log (x.1 : ℝ)) / log (x.1 : ℝ))
      - (log (x.1 : ℝ))⁻¹) l (𝓝 (Fdens p)) := by
    have := (hRt.sqrt.mul hDh).sub hhinv
    rwa [mul_one, sub_zero, ← hF] at this
  filter_upwards [hz.eventually_const_le (sub_lt_self (Fdens p) hε), hh.eventually eventually_large,
    hn.eventually_gt_atTop 0, hRt.eventually_const_le (half_lt_self hx0)] with x hxz hl hx1 hxR
  refine ⟨hl, ?_⟩
  set h := log (x.1 : ℝ) with hhdef
  set n := x.1 with hndef
  intro G hG T L hT hL Res β hRes hv hR hbd
  have h0 := hl.pos
  have h1h : (1 : ℝ) ≤ h := le_trans (by norm_num) hl.big
  have hexp : exp h = (n : ℝ) := exp_log hx1
  have hE : G.edgeFinset.card = x.2 := by
    rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card, hG]
  have hn0 : 0 < n := by exact_mod_cast hx1
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hcore := density_core hl (V := Fin n) (by rw [Fintype.card_fin, hexp]) hs hsx htan
    hT hL hRes hv (by rw [hexp]; exact hR) hbd
  rw [hE, hexp] at hcore
  set B := total β with hB
  set D := D5 h with hD
  have hD0 : 0 < D := by
    have := hl.log_le
    have := hl.big
    unfold D D5; linarith
  set z := ((B : ℝ) + n) / (n * D) with hzdef
  have hz0 : 0 ≤ z := div_nonneg (by positivity) (mul_nonneg hx1.le hD0.le)
  have hRz : R x ≤ z ^ 2 := by
    have e : R x = x0 - (p - 2 * (x.2 : ℝ) / (n : ℝ) ^ 2 + 3 / h) / s := by
      simp only [R, ← hndef, ← hhdef, div_eq_mul_inv (3 : ℝ)]
    rw [e, sub_le_comm, le_div_iff₀ hs]
    linarith
  have hsqz : √(R x) ≤ z := by
    rw [sqrt_le_left hz0]; exact hRz
  have hBz : z * (n * D) = B + n := by
    rw [hzdef, div_mul_cancel₀]
    exact (mul_pos hx1 hD0).ne'
  have h1 : √(R x) * (n * D) ≤ B + n := hBz ▸ mul_le_mul_of_nonneg_right hsqz
    (mul_nonneg hx1.le hD0.le)
  have h2 : (Fdens p - ε) * (n * h) ≤ (√(R x) * (D / h) - h⁻¹) * (n * h) :=
    mul_le_mul_of_nonneg_right hxz (mul_nonneg hx1.le h0.le)
  have e : (√(R x) * (D / h) - h⁻¹) * (n * h) = √(R x) * (n * D) - n := by
    have := h0.ne'
    field_simp
  rw [mul_assoc]
  linarith

theorem lower_density {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℕ × ℕ in densityFilter p,
      ∀ G : SimpleGraph (Fin x.1), Nat.card G.edgeSet = x.2 →
        ∀ k : ℕ, (k : ℝ) ≤ (Fdens p - ε) * x.1 * log x.1 → HasBilevelSize G k := by
  have hn : Tendsto (fun x : ℕ × ℕ => (x.1 : ℝ)) (densityFilter p) atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_densityFilter_fst p)
  have hh : Tendsto (fun x : ℕ × ℕ => log (x.1 : ℝ)) (densityFilter p) atTop :=
    tendsto_log_atTop.comp hn
  have hstar : ∀ᶠ h : ℝ in atTop, 8 / p * h ^ 7 ≤ exp h := eventually_pow_le_exp _ _
  filter_upwards [density_total hp0 hp1 hε, hh.eventually hstar, hn.eventually_gt_atTop 0,
    (tendsto_densityFilter_dens p).eventually_const_le (half_lt_self hp0)]
    with x htot hpn hx1 hxd
  obtain ⟨hl, htot⟩ := htot
  set h := log (x.1 : ℝ) with hhdef
  set n := x.1 with hndef
  intro G hG k hk
  have h0 := hl.pos
  have h1h : (1 : ℝ) ≤ h := le_trans (by norm_num) hl.big
  have hexp : exp h = (n : ℝ) := exp_log hx1
  have hE : G.edgeFinset.card = x.2 := by
    rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card, hG]
  have hn0 : 0 < n := by exact_mod_cast hx1
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hTb : (T2 h : ℝ) ≤ 2 * h ^ 2 := by
    have := Nat.ceil_lt_add_one (a := h ^ 2) (by positivity)
    have : (1 : ℝ) ≤ h ^ 2 := one_le_pow₀ h1h
    unfold T2; linarith
  have hLb : h ^ 5 ≤ L5 h ∧ (L5 h : ℝ) ≤ 2 * h ^ 5 := by
    refine ⟨Nat.le_ceil _, ?_⟩
    have := Nat.ceil_lt_add_one (a := h ^ 5) (by positivity)
    have : (1 : ℝ) ≤ h ^ 5 := one_le_pow₀ h1h
    unfold L5; linarith
  have hstar' : Fintype.card (Fin n) * (T2 h * L5 h) ≤ 2 * G.edgeFinset.card := by
    rw [Fintype.card_fin, hE]
    have h1 : (n : ℝ) * (T2 h * L5 h) ≤ 2 * x.2 := by
      have h2 : (T2 h : ℝ) * L5 h ≤ 2 * h ^ 2 * (2 * h ^ 5) :=
        mul_le_mul hTb hLb.2 (Nat.cast_nonneg _) (by positivity)
      have h3 : 4 * h ^ 7 ≤ p / 2 * n := by
        rw [← hexp]
        have := mul_le_mul_of_nonneg_left hpn (by positivity : 0 ≤ p / 2)
        have e : p / 2 * (8 / p * h ^ 7) = 4 * h ^ 7 := by
          have := hp0.ne'
          field_simp
          ring
        linarith
      have h4 : p / 2 * (n : ℝ) ^ 2 ≤ 2 * x.2 := by
        rwa [le_div_iff₀ (by positivity)] at hxd
      have h5 : (T2 h : ℝ) * L5 h ≤ p / 2 * n := by
        have e : 2 * h ^ 2 * (2 * h ^ 5) = 4 * h ^ 7 := by ring
        linarith
      refine (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg n)).trans (le_trans ?_ h4)
      exact le_of_eq (by ring)
    exact_mod_cast h1
  obtain ⟨y, Y, hY, hyY⟩ := exists_star G hstar'
  have hT1 : 1 ≤ T2 h := by
    have : (1 : ℝ) ≤ T2 h := le_trans (one_le_pow₀ h1h) (Nat.le_ceil _)
    exact_mod_cast this
  have hTL : T2 h < L5 h := by
    have : (T2 h : ℝ) < L5 h := by
      have h1 : 4 * h ^ 2 ≤ h ^ 5 := by
        have e : h ^ 5 = h ^ 3 * h ^ 2 := by ring
        rw [e]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact le_trans (by linarith [hl.big]) (le_self_pow₀ h1h (by norm_num))
      have : 0 < h ^ 2 := by positivity
      linarith [hLb.1]
    exact_mod_cast this
  obtain ⟨Res, hRes⟩ : ∃ R : Finset (Fin n), R = insert y Y := ⟨_, rfl⟩
  obtain ⟨β, hv, hsp⟩ := exists_descent G Res (L5 h) (T2 h) 1 le_rfl hT1 hTL
  refine hasBilevelSize_of_le_total hv.toPacking (by convert hRes) hY.ge hyY ?_
  have hResc : (Res.card : ℝ) ≤ T2 h * L5 h + 1 := by
    have h1 : Res.card ≤ Y.card + 1 := by rw [hRes]; convert card_insert_le y Y
    rw [hY] at h1
    exact_mod_cast h1
  have hTb' : h ^ 2 ≤ T2 h ∧ (T2 h : ℝ) ≤ 2 * h ^ 2 := ⟨Nat.le_ceil _, hTb⟩
  have hL7 : (L5 h : ℝ) ≤ h ^ 7 := by
    refine hLb.2.trans ?_
    have e : h ^ 7 = h ^ 2 * h ^ 5 := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact le_trans (by linarith [hl.big]) (le_self_pow₀ h1h two_ne_zero)
  have hR : ((roots β).card : ℝ) ≤ 8 * n / h ^ 2 := by
    have h8 : 4 * (n : ℝ) / h ^ 3 ≤ 8 * n / h ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h9 : 4 * h ^ 2 ≤ 8 * h ^ 3 := by
        have := pow_le_pow_right₀ h1h (show 2 ≤ 3 by norm_num)
        linarith [sq_nonneg h]
      have := mul_le_mul_of_nonneg_left h9 (Nat.cast_nonneg (α := ℝ) n)
      linarith
    refine le_trans ?_ h8
    have h1 : ((L5 h : ℝ) - T2 h) * (roots β).card ≤ total β := by
      have := hv.count
      rw [← Nat.cast_sub hTL.le]
      exact_mod_cast this
    have h2 : total β ≤ T2 h * n := by
      have h4 : ∑ i ∈ range (T2 h + 1), (cls Res β i).card ≤ n := by
        rw [← card_biUnion (fun i _ j _ hij => disjoint_cls hv.toPacking hij)]
        exact (card_le_univ _).trans_eq (Fintype.card_fin n)
      rw [total_eq_sum_cls hv.toPacking le_rfl]
      refine le_trans (sum_le_sum fun i hi => Nat.mul_le_mul_right _
        (Nat.lt_succ_iff.1 (mem_range.1 hi))) ?_
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ h4
    have h5 : (total β : ℝ) ≤ T2 h * n := by exact_mod_cast h2
    have hLT : h ^ 5 / 2 ≤ (L5 h : ℝ) - T2 h := by
      have h6 : 4 * h ^ 2 ≤ h ^ 5 := by
        have e : h ^ 5 = h ^ 3 * h ^ 2 := by ring
        rw [e]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact le_trans (by linarith [hl.big]) (le_self_pow₀ h1h (by norm_num))
      linarith [hLb.1]
    have h6 : h ^ 5 / 2 * (roots β).card ≤ 2 * h ^ 2 * n :=
      (mul_le_mul_of_nonneg_right hLT (Nat.cast_nonneg _)).trans
        (h1.trans (h5.trans (mul_le_mul_of_nonneg_right hTb (Nat.cast_nonneg _))))
    rw [le_div_iff₀ (by positivity)]
    have h7 : ((roots β).card : ℝ) * h ^ 3 * h ^ 2 ≤ 4 * n * h ^ 2 := by
      have e : ((roots β).card : ℝ) * h ^ 3 * h ^ 2 = 2 * (h ^ 5 / 2 * (roots β).card) := by ring
      linarith
    exact le_of_mul_le_mul_right h7 (by positivity)
  have hfin := htot G hG (T2 h) (L5 h) hTb' hL7 Res β hResc hv.toPacking hR
    (fun i j _ hiT hne hcard => adjCount_le_of_sparse (hsp i (by omega) hiT)
      (cls_subset_below le_rfl) (cls_subset_elig hv.toPacking j) hne hcard)
  exact_mod_cast hk.trans hfin

/-! ### The three quantities -/

/-- `s₋(n, m)`. -/
noncomputable def sMinusOn (x : ℕ × ℕ) : ℕ :=
  sInf {a | ∃ G : SimpleGraph (Fin x.1), Nat.card G.edgeSet = x.2 ∧ initialInterval G = a}

/-- `s(n, m)`. -/
noncomputable def sCommonOn (x : ℕ × ℕ) : ℕ :=
  sSup {k | ∀ G : SimpleGraph (Fin x.1), Nat.card G.edgeSet = x.2 → HasBilevelSize G k}

/-- `s₊(n, m)`. -/
noncomputable def sPlusOn (x : ℕ × ℕ) : ℕ :=
  sInf {b | ∃ G : SimpleGraph (Fin x.1), Nat.card G.edgeSet = x.2 ∧ maxSize G = b}

theorem sOn_le {x : ℕ × ℕ} (h : ∃ G : SimpleGraph (Fin x.1), Nat.card G.edgeSet = x.2) :
    sMinusOn x ≤ sCommonOn x ∧ sCommonOn x ≤ sPlusOn x := by
  obtain ⟨G, hG⟩ := h
  have hb : BddAbove {k | ∀ G : SimpleGraph (Fin x.1), Nat.card G.edgeSet = x.2 →
      HasBilevelSize G k} := ⟨x.2, fun k hk => hG ▸ (hk G hG).le_card_edges⟩
  constructor
  · refine le_csSup hb fun G' hG' => ?_
    exact hasBilevelSize_of_le_initialInterval G' (Nat.sInf_le ⟨G', hG', rfl⟩)
  · have hne : {b | ∃ G : SimpleGraph (Fin x.1), Nat.card G.edgeSet = x.2 ∧ maxSize G = b}.Nonempty :=
      ⟨_, G, hG, rfl⟩
    obtain ⟨G', hG', hb'⟩ := Nat.sInf_mem hne
    refine csSup_le ⟨0, fun G _ => hasBilevelSize_zero G⟩ fun k hk => ?_
    unfold sPlusOn
    rw [← hb']
    exact le_maxSize G' (hk G' hG')

/-- **Theorem 3.** For `0 < p < 1`, as `n → ∞` with `2m/n² → p`, each of `s₋(n, m)`,
`s(n, m)` and `s₊(n, m)` is `(F p + o(1)) n log n`. -/
theorem theorem_three {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun x => (sMinusOn x : ℝ) / (x.1 * log x.1)) (densityFilter p) (𝓝 (Fdens p)) ∧
    Tendsto (fun x => (sCommonOn x : ℝ) / (x.1 * log x.1)) (densityFilter p) (𝓝 (Fdens p)) ∧
    Tendsto (fun x => (sPlusOn x : ℝ) / (x.1 * log x.1)) (densityFilter p) (𝓝 (Fdens p)) := by
  have hn : Tendsto (fun x : ℕ × ℕ => (x.1 : ℝ)) (densityFilter p) atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_densityFilter_fst p)
  have hpos : ∀ᶠ x : ℕ × ℕ in densityFilter p, 1 ≤ (x.1 : ℝ) * log x.1 := by
    filter_upwards [hn.eventually_ge_atTop 1,
      (tendsto_log_atTop.comp hn).eventually_ge_atTop 1] with x h1 h2
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hinv : Tendsto (fun x : ℕ × ℕ => ((x.1 : ℝ) * log x.1)⁻¹) (densityFilter p) (𝓝 0) :=
    (hn.atTop_mul_atTop₀ (tendsto_log_atTop.comp hn)).inv_tendsto_atTop
  have key : ∀ δ > 0, ∀ᶠ x : ℕ × ℕ in densityFilter p,
      (Fdens p - δ) - ((x.1 : ℝ) * log x.1)⁻¹ ≤ (sMinusOn x : ℝ) / (x.1 * log x.1) ∧
      (sMinusOn x : ℝ) / (x.1 * log x.1) ≤ (sCommonOn x : ℝ) / (x.1 * log x.1) ∧
      (sCommonOn x : ℝ) / (x.1 * log x.1) ≤ (sPlusOn x : ℝ) / (x.1 * log x.1) ∧
      (sPlusOn x : ℝ) / (x.1 * log x.1) ≤ Fdens p + δ := by
    intro δ hδ
    filter_upwards [lower_density hp0 hp1 hδ, upper_density hp0 hp1 hδ, hpos] with x hlo hup h1
    obtain ⟨G, hG, hb⟩ := hup
    have h0 : (0 : ℝ) < x.1 * log x.1 := by linarith
    have hle := sOn_le ⟨G, hG⟩
    refine ⟨?_, div_le_div_of_nonneg_right (by exact_mod_cast hle.1) h0.le,
      div_le_div_of_nonneg_right (by exact_mod_cast hle.2) h0.le, ?_⟩
    · set w := (Fdens p - δ) * x.1 * log x.1 with hw
      have hfl : ⌊w⌋₊ ≤ sMinusOn x := by
        have hne : {a | ∃ G : SimpleGraph (Fin x.1),
            Nat.card G.edgeSet = x.2 ∧ initialInterval G = a}.Nonempty := ⟨_, G, hG, rfl⟩
        obtain ⟨G', hG', ha⟩ := Nat.sInf_mem hne
        unfold sMinusOn
        rw [← ha]
        refine le_initialInterval G' fun j hj => ?_
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · exact hasBilevelSize_zero G'
        exact hlo G' hG' j ((Nat.le_floor_iff' hj0.ne').1 hj)
      have h4 : (⌊w⌋₊ : ℝ) ≤ sMinusOn x := by exact_mod_cast hfl
      have h5 := Nat.lt_floor_add_one w
      rw [le_div_iff₀ h0]
      have e : (Fdens p - δ - ((x.1 : ℝ) * log x.1)⁻¹) * (x.1 * log x.1) = w - 1 := by
        rw [sub_mul, inv_mul_cancel₀ h0.ne', hw, mul_assoc]
      linarith
    · have h4 : sPlusOn x ≤ maxSize G := Nat.sInf_le ⟨G, hG, rfl⟩
      rw [div_le_iff₀ h0, ← mul_assoc]
      exact le_trans (by exact_mod_cast h4) (hb _ (hasBilevelSize_maxSize G))
  have sandwich : ∀ f : ℕ × ℕ → ℝ,
      (∀ᶠ x in densityFilter p, (sMinusOn x : ℝ) / (x.1 * log x.1) ≤ f x ∧
        f x ≤ (sPlusOn x : ℝ) / (x.1 * log x.1)) →
      Tendsto f (densityFilter p) (𝓝 (Fdens p)) := by
    intro f hf
    refine Metric.tendsto_nhds.2 fun δ hδ => ?_
    filter_upwards [key (δ / 3) (by positivity), hf,
      hinv.eventually_lt_const (show (0 : ℝ) < δ / 3 by positivity)] with x h1 h2 h3
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [h1.1, h1.2.2.2, h2.1, h2.2]
  refine ⟨sandwich _ ?_, sandwich _ ?_, sandwich _ ?_⟩
  all_goals
    filter_upwards [key 1 one_pos] with x h
    exact ⟨by linarith [h.2.1, h.2.2.1], by linarith [h.2.1, h.2.2.1]⟩

end ErdosMoserBilevelSubgraphs
