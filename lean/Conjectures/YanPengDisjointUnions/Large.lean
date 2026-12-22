import Conjectures.YanPengDisjointUnions.Estimates

/-!
# The expected gain is large
-/

open Finset

set_option linter.unusedSectionVars false

namespace YanPengDisjointUnions

theorem MM_le_N {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} {N P : ℝ} {w : V → ℝ}
    {E : Finset (Finset V)} (h : Cfg r N P w E) : MM univ w ≤ N := by
  rw [← h.sum]
  refine sum_le_sum fun i _ => ?_
  unfold mm; nlinarith [h.w0 i, mul_nonneg (h.w0 i) (h.w0 i)]

set_option maxHeartbeats 1000000 in
/-- One side: masses and missing weights close to the fractional ones give a dense part. -/
theorem side_large {r : ℕ} (hr : 3 ≤ r) {c₀ : ℝ} (hc₀ : 1 ≤ c₀) : ∃ K : ℝ,
    ∀ {V : Type} [Fintype V] [DecidableEq V] (N P : ℝ)
      (w : V → ℝ) (E : Finset (Finset V)) (X : Finset V) (p α u : ℝ),
      Cfg r N P w E → Est c₀ r N P w E → 0 < p → p ≤ 2 * α → α ≤ 1 → p / 3 ≤ α * (1 - α) →
      K ≤ p * MM univ w → |u - α * N| ≤ 1 → |ss X w - α * N| ≤ CC r →
      α * MM univ w - p * MM univ w / 12 ≤ MM X w →
      QQ r N w E X ≤ α ^ (r - 2) * (α ^ 2 * QQ r N w E univ + p * MM univ w / 12) →
      Dense r E X u := by
  obtain ⟨c, hc, hd⟩ := dense_of_gain hr
  have hC := CC_ge hr
  set D : ℝ := CC r + 1 with hD
  have hD0 : 1 ≤ D := by linarith
  set c6 : ℝ := 2 * D * r * 2 ^ r with hc6
  have hc60 : 0 ≤ c6 := by positivity
  set c7 : ℝ := 2 * D + 3 * c * D + c * (1 + CC r) + 3 * c6 + c₀ with hc7
  have hc70 : 0 ≤ c7 := by positivity
  refine ⟨6 * c7 + 1 + 8 * D + 8, ?_⟩
  intro V _ _ N P w E X p α u h hE hp hpα hα1 hgap hK hu hs hM hQ
  set M := MM univ w with hMdef
  have hM0 := hE.M0
  have hMN := MM_le_N h
  rw [← hMdef] at hM0 hMN
  have hN0 : 0 < N := by linarith
  have hα0 : 0 < α := by linarith
  have hαN : p * M ≤ 2 * α * N := by gcongr
  have hαN4 : 4 * D + 4 ≤ α * N := by linarith
  have hαN0 : 0 < α * N := by positivity
  set s := ss X w with hsdef
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  have hsu : |s - u| ≤ D := by rw [abs_le]; constructor <;> linarith
  have hsα : α * N / 2 ≤ s := by linarith
  have huD : D ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hs0 : 0 < s := by linarith
  apply hd N w E X u hN0 h.w0 h.wW (by linarith) (by linarith)
  rw [← hsdef]
  obtain ⟨hsu1, hsu2⟩ := abs_le.1 hsu
  have hsu3 : s / u ≤ 2 := by rw [div_le_iff₀ hu0]; linarith
  have hsu0 : 0 ≤ s / u := by positivity
  have h1 : -(2 * D) ≤ s / u * (s - u) := by
    have : s / u * -D ≤ s / u * (s - u) := mul_le_mul_of_nonneg_left hsu1 hsu0
    nlinarith
  have h2 : c * |s - u| * (1 / u + s / u ^ 2) ≤ 3 * c * D := by
    have e1 : 1 / u ≤ 1 := by rw [div_le_one hu0]; linarith
    have e2 : s / u ^ 2 = s / u * (1 / u) := by field_simp
    have e3 : 1 / u + s / u ^ 2 ≤ 1 + 2 * 1 := by rw [e2]; gcongr
    calc c * |s - u| * (1 / u + s / u ^ 2) ≤ c * D * (1 + 2 * 1) := by gcongr
      _ = _ := by ring
  have h3 : c * (UU X w / s) ≤ c * (1 + CC r) := by
    gcongr
    rw [div_le_iff₀ hs0]; exact UU_le (fun i _ => h.w0 i) (fun i _ => h.wW i)
  set Y := α ^ 2 * QQ r N w E univ + p * M / 12 with hY
  have hQ0 := QQ_nonneg hr hN0 h.w0 E univ
  have hpM : 0 ≤ p * M := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have hY1 : Y ≤ 3 * (α * M) := by
    have e1 : α ^ 2 * QQ r N w E univ ≤ α * (2 * M) := by
      have : α ^ 2 ≤ α := by nlinarith
      exact mul_le_mul this hE.q hQ0 hα0.le
    have e2 : p * M ≤ 2 * α * M := by gcongr
    have : 0 ≤ α * M := by positivity
    rw [hY]; linarith
  have hY2 : Y ≤ α ^ 2 * M + c₀ + p * M / 12 := by
    have e1 : QQ r N w E univ ≤ M + c₀ := by
      have := hE.g; have := hE.g0; have := (abs_le.1 hE.ex).2
      have e3 : c₀ * M / N ≤ c₀ := by rw [div_le_iff₀ hN0]; gcongr
      linarith
    have e2 : α ^ 2 * QQ r N w E univ ≤ α ^ 2 * (M + c₀) := by gcongr
    have e3 : α ^ 2 * c₀ ≤ 1 * c₀ := by gcongr; exact pow_le_one₀ hα0.le hα1
    rw [hY]; linarith
  have h4 : (N / s) ^ (r - 2) * QQ r N w E X ≤ Y + 3 * c6 := by
    have e1 : (N / s) ^ (r - 2) * QQ r N w E X ≤ (α * N / s) ^ (r - 2) * Y := by
      calc _ ≤ (N / s) ^ (r - 2) * (α ^ (r - 2) * Y) := by gcongr
        _ = (α * N / s) ^ (r - 2) * Y := by rw [mul_div_assoc, mul_pow]; ring
    have e2 : (α * N / s) ^ (r - 2) - 1 ≤ c6 / (α * N) := by
      have f1 : |α * N / s - 1| ≤ 2 * D / (α * N) := by
        have : α * N / s - 1 = (α * N - s) * (1 / s) := by field_simp
        rw [this, abs_mul, abs_sub_comm, abs_of_pos (by positivity : 0 < 1 / s)]
        have f2 : 1 / s ≤ 2 / (α * N) := by rw [div_le_div_iff₀ hs0 hαN0]; linarith
        calc _ ≤ D * (2 / (α * N)) := by gcongr; linarith
          _ = _ := by ring
      have f3 : max |α * N / s| |1| ≤ 2 := by
        refine max_le ?_ (by norm_num)
        rw [abs_of_pos (by positivity), div_le_iff₀ hs0]; linarith
      have f4 := abs_pow_sub_pow_le (α * N / s) 1 (r - 2)
      rw [one_pow] at f4
      have hr2 : ((r - 2 : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le r 2
      calc _ ≤ _ := le_abs_self _
        _ ≤ _ := f4
        _ ≤ 2 * D / (α * N) * r * 2 ^ (r - 2 - 1) := by gcongr
        _ ≤ 2 * D / (α * N) * r * 2 ^ r := by gcongr <;> first | exact one_le_two | omega
        _ = _ := by rw [hc6]; ring
    have e3 : c6 / (α * N) * Y ≤ 3 * c6 := by
      calc c6 / (α * N) * Y ≤ c6 / (α * N) * (3 * (α * M)) := by gcongr
        _ = 3 * c6 * (M / N) := by field_simp
        _ ≤ 3 * c6 * 1 := by gcongr; rw [div_le_one hN0]; exact hMN
        _ = _ := by ring
    have e4 := mul_le_mul_of_nonneg_right e2 hY0
    linarith
  have h5 := mul_le_mul_of_nonneg_right hgap hM0.le
  linarith

theorem varT_const {V : Type} [Fintype V] [DecidableEq V] (b : V → ℝ) (p : ℝ) :
    varT b (fun _ => p) = 2 * (p * (1 - p)) * ∑ l, b l ^ 2 := by
  unfold varT; rw [← sum_mul]; ring

theorem ind_compl {V : Type} [Fintype V] [DecidableEq V] (A : Finset V) :
    (fun l => 1 - ind A l) = ind Aᶜ := by
  funext l; unfold ind; by_cases h : l ∈ A <;> simp [h]

theorem cube_const {V : Type} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : Cube (fun _ : V => p) :=
  fun _ => ⟨h0, h1⟩

theorem pol_const' {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} {N P : ℝ} {w : V → ℝ}
    {E : Finset (Finset V)} (h : Cfg r N P w E) (α : ℝ) :
    pol E id (ell r N w) (fun _ => α) = α ^ r * QQ r N w E univ := by
  unfold QQ; rw [pol_ind, filter_true_of_mem (fun e _ => subset_univ _)]
  unfold pol; rw [mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [prod_const, id, h.card e he, mul_comm]

set_option maxHeartbeats 1000000 in
/-- Concentrated sampling with constant fractions. -/
theorem sample_large {r : ℕ} (hr : 3 ≤ r) {c₀ : ℝ} (hc₀ : 1 ≤ c₀) : ∃ K : ℝ, 0 < K ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (N P : ℝ)
      (w : V → ℝ) (E : Finset (Finset V)) (p : ℝ),
      Cfg r N P w E → Est c₀ r N P w E → 0 < p → p ≤ 2 / 3 → K ≤ p * MM univ w →
      ∃ A : Finset V, |ss A w - p * N| ≤ CC r ∧
        |MM A w - p * MM univ w| ≤ p * MM univ w / 12 ∧
        QQ r N w E A ≤ p ^ (r - 2) * (p ^ 2 * QQ r N w E univ + p * MM univ w / 12) ∧
        QQ r N w E Aᶜ ≤
          (1 - p) ^ (r - 2) * ((1 - p) ^ 2 * QQ r N w E univ + p * MM univ w / 12) := by
  have hC := CC_ge hr
  set C := CC r
  set p1 : ℝ := 1 / 100 with hp1
  set η : ℝ := p1 ^ (r - 2) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := pow_le_one₀ (by positivity) (by rw [hp1]; norm_num)
  set c4 : ℝ := (1 + C) * C * c₀ + 2 * r * c₀ * C with hc4
  have hc40 : 0 < c4 := by positivity
  set K : ℝ := 4 * (2 * c4 * 144 / η ^ 2) + 1 with hK
  refine ⟨K, by positivity, ?_⟩
  intro V _ _ N P w E p h hE hp hp3 hKp
  set M := MM univ w with hM
  have hM0 : 0 < M := hE.M0
  have hMN : M ≤ N := MM_le_N h
  have hN0 : 0 < N := by linarith
  set Q := QQ r N w E univ with hQdef
  have hQ0 : 0 ≤ Q := QQ_nonneg hr hN0 h.w0 E univ
  have hell : ∀ e ∈ E, 0 ≤ ell r N w e := fun e _ => ell_nonneg hr hN0 h.w0 e
  have hpM : 0 < p * M := by positivity
  have hq1 : 1 / 3 ≤ 1 - p := by linarith
  -- second moments
  have hmm2 : ∑ l, mm w l ^ 2 ≤ c4 * M := by
    have e1 : ∑ l, mm w l ^ 2 ≤ (1 + C) * C * UU univ w := by
      unfold UU; rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      have h1 : |mm w i| ≤ (1 + C) * C :=
        (abs_mm_le (h.w0 i) (h.wW i)).trans (by gcongr; exact h.wW i)
      rw [← sq_abs, sq]; gcongr
    calc _ ≤ _ := e1
      _ ≤ (1 + C) * C * (c₀ * M) := by gcongr; exact hE.U
      _ ≤ c4 * M := by
        have : 0 ≤ 2 * r * c₀ * C * M := by positivity
        rw [hc4]; linarith
  have hDD2 : ∑ l, DD r N w E l ^ 2 ≤ c4 * M := by
    have e1 : ∑ l, DD r N w E l ^ 2 ≤ c₀ * C * ∑ l, DD r N w E l := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      have h0 := DD_nonneg hr hN0 h.w0 E i
      have h1 : DD r N w E i ≤ c₀ * C := (hE.d1 i).trans (by gcongr; exact h.wW i)
      rw [sq]; gcongr
    calc _ ≤ _ := e1
      _ ≤ c₀ * C * (r * (2 * M)) := by rw [sum_DD h]; gcongr; exact hE.q
      _ ≤ c4 * M := by
        have : 0 ≤ (1 + C) * C * c₀ * M := by positivity
        rw [hc4]; linarith
  have hvar : ∀ (b : V → ℝ) (α : ℝ), 0 ≤ α * (1 - α) → α * (1 - α) ≤ p →
      ∑ l, b l ^ 2 ≤ c4 * M → varT b (fun _ => α) ≤ 2 * c4 * (p * M) := by
    intro b α h0 h1 h2
    rw [varT_const]
    calc 2 * (α * (1 - α)) * ∑ l, b l ^ 2 ≤ 2 * p * (c4 * M) := by gcongr
      _ = _ := by ring
  have hpp : p * (1 - p) ≤ p := by nlinarith
  have hpp0 : 0 ≤ p * (1 - p) := mul_nonneg hp.le (by linarith)
  have hηM : ∀ t, η * (p * M) / 12 ≤ t → 2 * c4 * (p * M) / t ^ 2 ≤ 1 / 4 := by
    intro t ht
    have ht0 : 0 < η * (p * M) / 12 := by positivity
    have h1 : 2 * c4 * (p * M) / t ^ 2 ≤ 2 * c4 * (p * M) / (η * (p * M) / 12) ^ 2 := by gcongr
    refine h1.trans ?_
    have h2 : 2 * c4 * (p * M) / (η * (p * M) / 12) ^ 2 = (2 * c4 * 144 / η ^ 2) / (p * M) := by
      field_simp; norm_num
    rw [h2, div_le_iff₀ hpM]; linarith
  -- thresholds
  set t1 := p * M / 12 with ht1
  have ht10 : 0 < t1 := by positivity
  have ht11 : η * (p * M) / 12 ≤ t1 := by
    have := mul_le_mul_of_nonneg_right hη1 hpM.le
    rw [ht1]; linarith
  set t2 := (1 - p) ^ (r - 2) * (p * M / 12) with ht2
  have ht20 : 0 < t2 := by
    have : 0 < 1 - p := by linarith
    positivity
  have ht21 : η * (p * M) / 12 ≤ t2 := by
    have : η ≤ (1 - p) ^ (r - 2) := by
      rw [hη]; exact pow_le_pow_left₀ (by positivity) (by rw [hp1]; linarith) _
    rw [ht2, mul_div_assoc]; gcongr
  set t3 := p ^ (r - 2) * (p * M / 12) with ht3
  have ht30 : 0 < t3 := by positivity
  have hpr : ∀ α : ℝ, α ^ r = α ^ (r - 2) * α ^ 2 := fun α => by rw [← pow_add]; congr 1; omega
  -- the functional for the first side
  obtain ⟨Φ3, hΦ3, hΦ3s, hΦ30, hΦ3e⟩ : ∃ Φ3 : (V → ℝ) → ℝ, Super Φ3 ∧
      Φ3 (fun _ => p) ≤ 1 / 4 ∧ (∀ A, 0 ≤ Φ3 (ind A)) ∧
      ∀ A, Φ3 (ind A) < 1 → QQ r N w E A ≤ p ^ r * Q + t3 := by
    rcases lt_or_ge p p1 with hpc | hpc
    · refine ⟨fun z => 1 / t3 * pol E id (ell r N w) z, (Super.pol hell).smul (by positivity),
        ?_, ?_, ?_⟩
      · beta_reduce
        rw [pol_const' h, hpr, ← hQdef]
        calc 1 / t3 * (p ^ (r - 2) * p ^ 2 * Q) ≤ 1 / t3 * (p ^ (r - 2) * p ^ 2 * (2 * M)) := by
              gcongr; exact hE.q
          _ = 24 * p := by rw [ht3]; field_simp; norm_num
          _ ≤ 1 / 4 := by rw [hp1] at hpc; linarith
      · intro A; exact mul_nonneg (by positivity) (QQ_nonneg hr hN0 h.w0 E A)
      · intro A hA
        change 1 / t3 * QQ r N w E A < 1 at hA
        rw [one_div_mul_eq_div, div_lt_one ht30] at hA
        have : 0 ≤ p ^ r * Q := by positivity
        linarith
    · refine ⟨fun z => 1 / t3 ^ 2 * (max (pol E id (ell r N w) z - p ^ r * Q) 0 ^ 2 +
        varT (coefAt E id (ell r N w)) z), (Super.sqExcess hell _).smul (by positivity), ?_, ?_, ?_⟩
      · beta_reduce
        rw [pol_const' h, ← hQdef, sub_self, max_self, zero_pow two_ne_zero, zero_add]
        have ht31 : η * (p * M) / 12 ≤ t3 := by
          have : η ≤ p ^ (r - 2) := pow_le_pow_left₀ (by positivity) hpc _
          rw [ht3, mul_div_assoc]; gcongr
        calc _ ≤ 1 / t3 ^ 2 * (2 * c4 * (p * M)) := by gcongr; exact hvar _ p hpp0 hpp hDD2
          _ = 2 * c4 * (p * M) / t3 ^ 2 := by ring
          _ ≤ _ := hηM t3 ht31
      · intro A
        beta_reduce
        rw [varT_ind]; positivity
      · intro A hA
        beta_reduce at hA
        rw [varT_ind, add_zero, one_div_mul_eq_div, div_lt_one (by positivity)] at hA
        have h1 := lt_of_pow_lt_pow_left₀ 2 ht30.le hA
        have h2 := le_max_left (pol E id (ell r N w) (ind A) - p ^ r * Q) 0
        change QQ r N w E A ≤ _
        change QQ r N w E A - _ ≤ _ at h2
        linarith
  set Φ1 : (V → ℝ) → ℝ := fun z => 1 / t1 ^ 2 * ((∑ l, mm w l * z l - p * M) ^ 2 + varT (mm w) z)
    with hΦ1d
  set Φ2 : (V → ℝ) → ℝ := fun z => 1 / t2 ^ 2 *
    (max (pol E id (ell r N w) (fun l => 1 - z l) - (1 - p) ^ r * Q) 0 ^ 2 +
      varT (coefAt E id (ell r N w)) (fun l => 1 - z l)) with hΦ2d
  have hΦ1 : Super Φ1 := (Super.sqDev _ _).smul (by positivity)
  have hΦ2 : Super Φ2 := ((Super.sqExcess hell _).compl).smul (by positivity)
  obtain ⟨A, hA, hAs⟩ := round_exists ((hΦ1.add hΦ2).add hΦ3) h.w0 (by linarith : 0 < C) h.wW _
    (fun _ => p) rfl (cube_const hp.le (by linarith))
  have s1 : Φ1 (fun _ => p) ≤ 1 / 4 := by
    simp only [hΦ1d]
    have : ∑ l, mm w l * p - p * M = 0 := by rw [← sum_mul, hM]; unfold MM; ring
    rw [this, zero_pow two_ne_zero, zero_add]
    calc _ ≤ 1 / t1 ^ 2 * (2 * c4 * (p * M)) := by gcongr; exact hvar _ p hpp0 hpp hmm2
      _ = 2 * c4 * (p * M) / t1 ^ 2 := by ring
      _ ≤ _ := hηM t1 ht11
  have s2 : Φ2 (fun _ => p) ≤ 1 / 4 := by
    simp only [hΦ2d]
    rw [pol_const' h, ← hQdef, sub_self, max_self, zero_pow two_ne_zero, zero_add]
    calc _ ≤ 1 / t2 ^ 2 * (2 * c4 * (p * M)) := by
          gcongr
          exact hvar _ (1 - p) (by nlinarith) (by nlinarith) hDD2
      _ = 2 * c4 * (p * M) / t2 ^ 2 := by ring
      _ ≤ _ := hηM t2 ht21
  have e1 : Φ1 (ind A) = (MM A w - p * M) ^ 2 / t1 ^ 2 := by
    simp only [hΦ1d]; rw [varT_ind, sum_ind, add_zero, one_div_mul_eq_div]; rfl
  have e2 : Φ2 (ind A) = max (QQ r N w E Aᶜ - (1 - p) ^ r * Q) 0 ^ 2 / t2 ^ 2 := by
    simp only [hΦ2d]; rw [ind_compl, varT_ind, add_zero, one_div_mul_eq_div]; rfl
  have n1 : 0 ≤ Φ1 (ind A) := by rw [e1]; positivity
  have n2 : 0 ≤ Φ2 (ind A) := by rw [e2]; positivity
  have n3 := hΦ30 A
  have l1 : Φ1 (ind A) < 1 := by linarith
  have l2 : Φ2 (ind A) < 1 := by linarith
  have l3 : Φ3 (ind A) < 1 := by linarith
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · have : ∑ i, w i * p = p * N := by rw [← sum_mul, ← h.sum]; unfold ss; ring
    rw [this] at hAs; exact hAs.le
  · rw [e1, div_lt_one (by positivity)] at l1
    exact (abs_lt_of_sq_lt_sq l1 ht10.le).le
  · refine (hΦ3e A l3).trans (le_of_eq ?_)
    rw [hpr, ht3]; ring
  · rw [e2, div_lt_one (by positivity)] at l2
    have h1 := lt_of_pow_lt_pow_left₀ 2 ht20.le l2
    have h2 := le_max_left (QQ r N w E Aᶜ - (1 - p) ^ r * Q) 0
    have h3 : QQ r N w E Aᶜ ≤ (1 - p) ^ r * Q + t2 := by linarith
    refine h3.trans (le_of_eq ?_)
    rw [hpr, ht2]; ring

theorem sum_compl' {V : Type} [Fintype V] [DecidableEq V] (f : V → ℝ) (A : Finset V) :
    ∑ i ∈ Aᶜ, f i = ∑ i, f i - ∑ i ∈ A, f i := by
  rw [← sum_add_sum_compl A f]; ring

/-- Splitting when the expected gain is large. -/
theorem split_large {r : ℕ} (hr : 3 ≤ r) {c₀ : ℝ} (hc₀ : 1 ≤ c₀) : ∃ K : ℝ, 0 < K ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (N P : ℝ)
      (w : V → ℝ) (E : Finset (Finset V)) (p : ℝ),
      Cfg r N P w E → Est c₀ r N P w E → 0 < p → p ≤ 2 / 3 → K ≤ p * MM univ w →
      ∃ A B : Finset V, Disjoint A B ∧ Dense r E A (p * N - 1) ∧ Dense r E B ((1 - p) * N) := by
  obtain ⟨K1, hK1, h1⟩ := sample_large hr hc₀
  obtain ⟨K2, h2⟩ := side_large hr hc₀
  refine ⟨max K1 K2, lt_max_of_lt_left hK1, ?_⟩
  intro V _ _ N P w E p h hE hp hp3 hK
  obtain ⟨A, a1, a2, a3, a4⟩ := h1 N P w E p h hE hp hp3 ((le_max_left _ _).trans hK)
  have hK2 := (le_max_right _ _).trans hK
  have hM0 := hE.M0
  obtain ⟨b1, b2⟩ := abs_le.1 a2
  have hAc : ss Aᶜ w = N - ss A w := by rw [← h.sum]; exact sum_compl' w A
  have hMc : MM Aᶜ w = MM univ w - MM A w := sum_compl' (mm w) A
  refine ⟨A, Aᶜ, disjoint_compl_right, ?_, ?_⟩
  · refine h2 N P w E A p p _ h hE hp (by linarith) (by linarith) (by nlinarith) hK2 (by simp) a1
      (by linarith) a3
  · refine h2 N P w E Aᶜ p (1 - p) _ h hE hp (by linarith) (by linarith) (by nlinarith) hK2
      (by simp) ?_ ?_ a4
    · rw [hAc, show N - ss A w - (1 - p) * N = -(ss A w - p * N) by ring, abs_neg]; exact a1
    · rw [hMc]; linarith

end YanPengDisjointUnions
