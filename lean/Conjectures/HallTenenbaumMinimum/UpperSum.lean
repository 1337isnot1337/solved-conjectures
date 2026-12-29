import Conjectures.HallTenenbaumMinimum.UpperBlock

/-!
# Hall–Tenenbaum minimum: the bound for one cutoff in terms of the Poisson expectation

`block_bound` turns `block_abstract` into a multiple of `(v - u) V ^ k E F(b ^ Z)` using the
Mertens estimates and the comparison of Poisson expectations of nearby means (`Growth.shift`).
`sum_exp_cutoffs_le` sums the saving over the cutoffs.
-/

namespace HallTenenbaumMinimum

open Finset

variable {ι : Type*} [Fintype ι]

/-- **One cutoff, final form.** -/
theorem block_bound {E : ℕ} (hE : SieveBound (Fintype.card ι) E) {h : ι → ℕ}
    (hh : Function.Injective h) {P : ℕ} (hP16 : 16 ≤ P) (hPk : 2 * Fintype.card ι ≤ P)
    (hPh : ∀ i, h i < P) {c₁ : ℝ}
    (hmert : ∀ Y : ℝ, 4 ≤ Y → Real.log (Real.log Y) - c₁ ≤ ∑ p ∈ pool P Y, 1 / (p : ℝ) ∧
      ∑ p ∈ pool P Y, 1 / (p : ℝ) ≤ Real.log (Real.log Y) + c₁)
    {H : ℝ} (hH : 0 ≤ H) (hPH : 4 * H ≤ Real.log P) {κ : ℕ} {Cw Z : ℝ}
    (hCw : ∀ S : Finset ℕ, ∑ e ∈ S, wfun κ e * (1 / 2) ^ e ≤ Cw)
    (hZ : ∀ S : Finset ℕ, (∀ n ∈ S, 1 ≤ n) → ∑ n ∈ S, √(n : ℝ) / (n : ℝ) ^ 2 ≤ Z)
    {G : (ι → ℕ) → ℝ} {A₀ C₀ : ℝ} (hG : Growth G A₀ C₀) {Ksh : ℝ}
    (hKsh : ∀ L : ℝ, 1 ≤ L → ∀ μ : ℝ, 0 ≤ μ →
      μ ≤ L + (c₁ + (2 * H * Real.exp H + 2 * Fintype.card ι * (1 + H * Real.exp H))) →
      Real.exp (-(Fintype.card ι * L)) * ∑' m : ι → ℕ, (∏ i, μ ^ m i / (m i).factorial) * G m ≤
        Ksh * poissonMean (fun _ => L) G)
    {x V : ℝ} (hx : 4 ≤ x) (hL : 1 ≤ Real.log (Real.log x)) (hV : 1 ≤ V)
    (hYP : (P : ℝ) ≤ Real.exp (Real.log x / V)) (Emax : ℕ) {u v : ℕ} (huv : u ≤ v)
    (N : Finset ℕ) (Fn : ℕ → ℝ) (rec : ℕ → ℕ → Option (ι × ℕ)) {X₅ c₀ S₀ : ℝ}
    (hX₅ : Real.exp (Real.log x / V) ^ E * X₅ ≤
      ((v : ℝ) - u) * ∏ p ∈ pool P (Real.exp (Real.log x / V)), (1 - (Fintype.card ι : ℝ) / p))
    (hc₀ : 0 ≤ c₀) (hS₀ : 0 ≤ S₀)
    (hrec : ∀ n ∈ N, (∀ p ∉ Nat.primesLE ⌊Real.exp (Real.log x / V) ^ 2⌋₊, rec n p = none) ∧
      (∀ p ∈ Nat.primesLE ⌊Real.exp (Real.log x / V) ^ 2⌋₊, rec n p ∈ states Emax) ∧
      n ∈ recordSet h (Nat.primesLE ⌊Real.exp (Real.log x / V) ^ 2⌋₊)
        (pool P (Real.exp (Real.log x / V))) (rec n) u v ∧
      (∏ p ∈ Nat.primesLE ⌊Real.exp (Real.log x / V) ^ 2⌋₊, (modOf p (rec n p) : ℝ)) ≤ X₅ ∧
      Fn n ≤ c₀ * (∏ p ∈ Nat.primesLE ⌊Real.exp (Real.log x / V) ^ 2⌋₊,
        wt P (Real.exp (Real.log x / V)) κ p (rec n p)) *
        G (marks (markOf P (Real.exp (Real.log x / V)))
          (Nat.primesLE ⌊Real.exp (Real.log x / V) ^ 2⌋₊) (rec n)) ∧
      1 ≤ S₀ * ∏ p ∈ Nat.primesLE ⌊Real.exp (Real.log x / V) ^ 2⌋₊,
        sv P (H / Real.log (Real.exp (Real.log x / V))) p (rec n p)) :
    ∑ n ∈ N, Fn n ≤ 3 * Real.exp (Fintype.card ι * c₁) *
      ((1 + Fintype.card ι * Cw) ^ (P + 1) *
        Real.exp (8 * Fintype.card ι * Cw * Z + 8 * Fintype.card ι * Real.exp (2 * H))) * Ksh *
      (c₀ * S₀) * (((v : ℝ) - u) * V ^ Fintype.card ι *
        poissonMean (fun _ => Real.log (Real.log x)) G) := by
  set k := Fintype.card ι with hk
  set Y := Real.exp (Real.log x / V) with hY
  set L := Real.log (Real.log x) with hLdef
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlY : Real.log Y = Real.log x / V := Real.log_exp _
  have hY4 : 4 ≤ Y := le_trans (by exact_mod_cast (show 4 ≤ P by omega)) hYP
  have hlY0 : 0 < Real.log Y := Real.log_pos (by linarith)
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hlogPY : Real.log P ≤ Real.log Y := Real.log_le_log hP0 hYP
  set ρ := H / Real.log Y with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg hH hlY0.le
  have hρ4 : ρ ≤ 1 / 4 := by rw [hρ, div_le_iff₀ hlY0]; linarith
  have hρH : ρ * Real.log Y ≤ H := by rw [hρ, div_mul_cancel₀ _ hlY0.ne']
  have hmain := block_abstract hE hh hP16 hPk hPh hYP hρ0 hρ4 hρH hCw hZ hG Emax huv N Fn rec
    hX₅ hc₀ hS₀ hrec
  refine hmain.trans ?_
  -- the avoidance product
  have hYx : Y ≤ x := by
    rw [hY]
    calc Real.exp (Real.log x / V) ≤ Real.exp (Real.log x) := Real.exp_le_exp.2
          (div_le_self hlx.le hV)
      _ = x := Real.exp_log (by linarith)
  obtain ⟨hm1, hm2⟩ := hmert Y hY4
  have hW : ∏ p ∈ pool P Y, (1 - (k : ℝ) / p) ≤
      Real.exp (k * c₁) * (V ^ k * Real.exp (-(k * L))) := by
    have h1 := (avoid_bounds (k := k) (P := P) (by omega) hPk (pool P Y)
      (fun p hp => (mem_filter.1 hp).2)).2
    have h2 : Real.exp (-(k * Real.log (Real.log Y))) = V ^ k * Real.exp (-(k * L)) := by
      rw [hlY, Real.log_div hlx.ne' (by linarith : V ≠ 0)]
      rw [show -((k : ℝ) * (Real.log (Real.log x) - Real.log V)) = k * Real.log V + -(k * L) by
        rw [hLdef]; ring]
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by linarith)]
    refine h1.trans ?_
    calc Real.exp (-(k * ∑ p ∈ pool P Y, 1 / (p : ℝ)))
        ≤ Real.exp (k * c₁ + -(k * Real.log (Real.log Y))) := by
          apply Real.exp_le_exp.2
          have : (k : ℝ) * (Real.log (Real.log Y) - c₁) ≤ k * ∑ p ∈ pool P Y, 1 / (p : ℝ) := by
            gcongr
          linarith
      _ = _ := by rw [Real.exp_add, h2]
  -- the mean of the marked weights
  set μ := ∑ p ∈ Nat.primesLE ⌊Y ^ 2⌋₊, αfun k P Y ρ p with hμ
  have hμ0 : 0 ≤ μ := sum_nonneg fun p _ => αfun_nonneg hPk p
  have hμL : μ ≤ L + (c₁ + (2 * H * Real.exp H + 2 * k * (1 + H * Real.exp H))) := by
    have h1 := sum_αfun_le (k := k) (P := P) (by omega) hPk (by linarith : (1 : ℝ) ≤ Y) hρ0 hH
      hρH (Nat.primesLE ⌊Y ^ 2⌋₊) (fun p hp => (Nat.mem_primesLE.1 hp).2)
    have h2 : Real.log (Real.log Y) ≤ L :=
      Real.log_le_log hlY0 (Real.log_le_log (by linarith) hYx)
    linarith
  have hsh := hKsh L hL μ hμ0 hμL
  set T := ∑' m : ι → ℕ, (∏ i, μ ^ m i / (m i).factorial) * G m with hT
  have hT0 : 0 ≤ T := tsum_nonneg fun m => mul_nonneg (prod_nonneg fun i _ =>
    div_nonneg (pow_nonneg hμ0 _) (by positivity)) (hG.nonneg m)
  have hvu : 0 ≤ (v : ℝ) - u := by
    have : (u : ℝ) ≤ v := by exact_mod_cast huv
    linarith
  set Kc := (1 + (k : ℝ) * Cw) ^ (P + 1) * Real.exp (8 * k * Cw * Z + 8 * k * Real.exp (2 * H))
  have hKc : 0 ≤ Kc := by
    have hCw0 : 0 ≤ Cw := le_trans (by simp) (hCw ∅)
    positivity
  calc 3 * (((v : ℝ) - u) * ∏ p ∈ pool P Y, (1 - (k : ℝ) / p)) * c₀ * S₀ * Kc * T
      = 3 * c₀ * S₀ * Kc * ((v : ℝ) - u) * ((∏ p ∈ pool P Y, (1 - (k : ℝ) / p)) * T) := by ring
    _ ≤ 3 * c₀ * S₀ * Kc * ((v : ℝ) - u) *
          ((Real.exp (k * c₁) * (V ^ k * Real.exp (-(k * L)))) * T) := by gcongr
    _ = 3 * c₀ * S₀ * Kc * ((v : ℝ) - u) * (Real.exp (k * c₁) * V ^ k) *
          (Real.exp (-(k * L)) * T) := by ring
    _ ≤ 3 * c₀ * S₀ * Kc * ((v : ℝ) - u) * (Real.exp (k * c₁) * V ^ k) *
          (Ksh * poissonMean (fun _ => L) G) := by gcongr
    _ = _ := by ring

/-- The savings of the cutoffs `V = 2 ^ j U` add up to at most `1`. -/
theorem sum_exp_cutoffs_le {U : ℝ} (hU : 1 ≤ U) (J : ℕ) :
    ∑ j ∈ range J, Real.exp (-(2 ^ j * U)) ≤ 1 := by
  have h1 : ∀ j : ℕ, Real.exp (-(2 ^ j * U)) ≤ (1 / 2) ^ (j + 1) := by
    intro j
    have h2 : (j : ℝ) + 1 ≤ 2 ^ j * U := by
      have h3 : (j : ℝ) + 1 ≤ 2 ^ j := by
        have := Nat.lt_two_pow_self (n := j)
        have h4 : ((j + 1 : ℕ) : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at h4; exact h4
      nlinarith [show (1 : ℝ) ≤ 2 ^ j from one_le_pow₀ (by norm_num)]
    have h5 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      have := Real.exp_one_gt_d9; norm_num; linarith
    calc Real.exp (-(2 ^ j * U)) ≤ Real.exp (-((j : ℝ) + 1)) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp (-1) ^ (j + 1) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
      _ ≤ (1 / 2) ^ (j + 1) := pow_le_pow_left₀ (Real.exp_pos _).le h5 _
  calc _ ≤ ∑ j ∈ range J, (1 / 2 : ℝ) ^ (j + 1) := sum_le_sum fun j _ => h1 j
    _ ≤ 1 := by
        have := sum_half_pow_le J
        calc ∑ j ∈ range J, (1 / 2 : ℝ) ^ (j + 1) = ∑ e ∈ Icc 1 J, (1 / 2 : ℝ) ^ e := by
              have e : Icc 1 J = (range J).image (· + 1) := by
                ext e
                simp only [mem_Icc, mem_image, mem_range]
                constructor
                · intro h; exact ⟨e - 1, by omega, by omega⟩
                · rintro ⟨j, hj, rfl⟩; omega
              rw [e, sum_image (fun a _ b _ hab => by simpa using hab)]
          _ ≤ 1 := this

end HallTenenbaumMinimum
