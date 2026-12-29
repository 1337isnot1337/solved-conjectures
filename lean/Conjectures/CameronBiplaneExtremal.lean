import Conjectures.CameronBiplaneExtremal.Primes
import Conjectures.CameronBiplaneExtremal.Bounds
import Conjectures.CameronBiplaneExtremal.Equality
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Cameron's extremal problem related to biplanes

For `lam ≥ 2` let `minBlocks lam n` be the least number of distinct subsets (blocks) of an `n`-set
such that (a) any two blocks meet in at most `lam` points and (b) any two points lie together in at
least `lam` blocks. This file proves that `minBlocks lam n / n → 1` for every fixed `lam ≥ 2`
(`tendsto_minBlocks_div`). The case `lam = 2` is Problem BCC17.4 of the British Combinatorial
Conference, asked by Gutin and studied by Cameron.

* `le_minBlocks` is Cameron's lower bound, `minBlocks_eq_iff` his theorem on the case of equality.
* `minBlocks_le_of_prime` is the bound `N + C N^(39/40)` for `N = (r⁴ - 1) / lam` points.
* `eventually_attained` says that the least number is attained for all large `n`.
* `exists_system` gives systems with at most `(1 + ε) n` blocks for all large `n`.
* `tendsto_minBlocksMulti_div`, `le_minBlocksMulti` and `minBlocksMulti_eq_iff` are the same
  statements for families in which equal blocks may occur and are counted separately.

There is no unproved hypothesis. The primes `r ≡ 1 (mod lam)` with ratio tending to 1 come from
`exists_prime_in_short_interval` in `CameronBiplaneExtremal.Primes`.
-/

namespace CameronBiplaneExtremal

open Filter Topology Real

/-! ### The lower bound and the case of equality -/

/-- A system on `n ≥ 2` points has at least `n` blocks. -/
theorem IsSystem.le_card {lam n : ℕ} (hlam : 2 ≤ lam) (hn : 2 ≤ n)
    {𝓑 : Finset (Finset (Fin n))} (h : IsSystem lam 𝓑) : n ≤ 𝓑.card := by
  have := (isFamily_coe_iff.2 h).card_le hlam (by rwa [Fintype.card_fin])
  rwa [Fintype.card_fin, Fintype.card_coe] at this

/-- **Cameron's lower bound** `n ≤ m_lam(n)`, whenever a system on `n ≥ 2` points exists. -/
theorem le_minBlocks {lam n : ℕ} (hlam : 2 ≤ lam) (hn : 2 ≤ n)
    (hex : ∃ 𝓑 : Finset (Finset (Fin n)), IsSystem lam 𝓑) : n ≤ minBlocks lam n := by
  obtain ⟨𝓑₀, h₀⟩ := hex
  obtain ⟨𝓑, hc, h⟩ := Nat.sInf_mem
    (s := {m | ∃ 𝓑 : Finset (Finset (Fin n)), 𝓑.card = m ∧ IsSystem lam 𝓑}) ⟨_, 𝓑₀, rfl, h₀⟩
  exact (h.le_card hlam hn).trans_eq hc

lemma minBlocks_le {lam n : ℕ} {𝓑 : Finset (Finset (Fin n))} (h : IsSystem lam 𝓑) :
    minBlocks lam n ≤ 𝓑.card := Nat.sInf_le ⟨𝓑, rfl, h⟩

lemma minBlocksMulti_le {lam n m : ℕ} {B : Fin m → Finset (Fin n)} (h : IsFamily lam B) :
    minBlocksMulti lam n ≤ m := Nat.sInf_le ⟨B, h⟩

lemma IsSystem.exists_fin {lam n : ℕ} {𝓑 : Finset (Finset (Fin n))} (h : IsSystem lam 𝓑) :
    ∃ B : Fin 𝓑.card → Finset (Fin n), IsFamily lam B :=
  ⟨_, (isFamily_coe_iff.2 h).comp_equiv 𝓑.equivFin.symm⟩

/-- Cameron's lower bound if repeated blocks are allowed. -/
theorem le_minBlocksMulti {lam n : ℕ} (hlam : 2 ≤ lam) (hn : 2 ≤ n)
    (hex : ∃ (m : ℕ) (B : Fin m → Finset (Fin n)), IsFamily lam B) :
    n ≤ minBlocksMulti lam n := by
  obtain ⟨B, h⟩ := Nat.sInf_mem
    (s := {m | ∃ B : Fin m → Finset (Fin n), IsFamily lam B}) hex
  have := h.card_le hlam (by rwa [Fintype.card_fin])
  rwa [Fintype.card_fin, Fintype.card_fin] at this

/-- **Cameron's theorem on equality.** For `n ≥ 2` points, `m_lam(n) = n` if and only if there is a
symmetric design with parameter `lam` and `n` distinct blocks; for `lam = 2`, a biplane. -/
theorem minBlocks_eq_iff {lam n : ℕ} (hlam : 2 ≤ lam) (hn : 2 ≤ n) :
    minBlocks lam n = n ↔ ∃ 𝓑 : Finset (Finset (Fin n)),
      IsSymmetricDesign lam (fun B : 𝓑 => (B : Finset (Fin n))) := by
  constructor
  · intro h
    obtain ⟨𝓑, hc, hB⟩ := Nat.sInf_mem (Nat.nonempty_of_pos_sInf
      (s := {m | ∃ 𝓑 : Finset (Finset (Fin n)), 𝓑.card = m ∧ IsSystem lam 𝓑})
      (by change 0 < minBlocks lam n; omega))
    refine ⟨𝓑, (isFamily_coe_iff.2 hB).isSymmetricDesign hlam ?_⟩
    rw [Fintype.card_coe, Fintype.card_fin, hc]; exact h
  · rintro ⟨𝓑, h⟩
    have hB : IsSystem lam 𝓑 :=
      isFamily_coe_iff.1 (h.isFamily (by omega) (by rwa [Fintype.card_fin]))
    have hc := h.card_eq
    rw [Fintype.card_coe, Fintype.card_fin] at hc
    exact le_antisymm ((minBlocks_le hB).trans_eq hc) (le_minBlocks hlam hn ⟨𝓑, hB⟩)

/-- The theorem on equality if repeated blocks are allowed. -/
theorem minBlocksMulti_eq_iff {lam n : ℕ} (hlam : 2 ≤ lam) (hn : 2 ≤ n) :
    minBlocksMulti lam n = n ↔ ∃ B : Fin n → Finset (Fin n), IsSymmetricDesign lam B := by
  constructor
  · intro h
    have hm := Nat.sInf_mem (Nat.nonempty_of_pos_sInf
      (s := {m | ∃ B : Fin m → Finset (Fin n), IsFamily lam B})
      (by change 0 < minBlocksMulti lam n; omega))
    change minBlocksMulti lam n ∈ _ at hm
    rw [h] at hm
    obtain ⟨B, hB⟩ := hm
    exact ⟨B, hB.isSymmetricDesign hlam rfl⟩
  · rintro ⟨B, h⟩
    have hB : IsFamily lam B := h.isFamily (by omega) (by rwa [Fintype.card_fin])
    exact le_antisymm (minBlocksMulti_le hB) (le_minBlocksMulti hlam hn ⟨n, B, hB⟩)

/-! ### The number of points `N = (r⁴ - 1) / lam` -/

/-- For `r ≡ 1 (mod lam)` the numbers `N = (r⁴ - 1) / lam` and `g = (r² - 1) / lam` are integers,
and `N = g (r² + 1)`. -/
lemma exists_params {lam r : ℕ} (hr : 1 ≤ r) (h : lam ∣ r - 1) :
    ∃ g N : ℕ, g * lam = r ^ 2 - 1 ∧ N * lam = r ^ 4 - 1 ∧ N = g * (r ^ 2 + 1) := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨r, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel] at ht
  have h1 : t * (r + 2) * lam = (r + 1) ^ 2 - 1 := by
    refine (Nat.sub_eq_of_eq_add ?_).symm
    calc (r + 1) ^ 2 = r * (r + 2) + 1 := by ring
      _ = lam * t * (r + 2) + 1 := by rw [← ht]
      _ = _ := by ring
  refine ⟨t * (r + 2), _, h1, (Nat.sub_eq_of_eq_add ?_).symm, rfl⟩
  calc (r + 1) ^ 4 = r * (r + 2) * ((r + 1) ^ 2 + 1) + 1 := by ring
    _ = lam * t * (r + 2) * ((r + 1) ^ 2 + 1) + 1 := by rw [← ht]
    _ = _ := by ring

/-- **The case `n = N`.** For every `lam ≥ 2` there is a constant `C` such that for all large primes
`r ≡ 1 (mod lam)` and `N = (r⁴ - 1) / lam` we have `N ≤ m_lam(N) ≤ N + C N^(39/40)`. -/
theorem minBlocks_le_of_prime {lam : ℕ} (hlam : 2 ≤ lam) :
    ∃ (C : ℝ) (r₀ : ℕ), ∀ r : ℕ, r₀ ≤ r → r.Prime → lam ∣ r - 1 →
      (r ^ 4 - 1) / lam ≤ minBlocks lam ((r ^ 4 - 1) / lam) ∧
      (minBlocks lam ((r ^ 4 - 1) / lam) : ℝ) ≤ ((r ^ 4 - 1) / lam : ℕ)
        + C * (((r ^ 4 - 1) / lam : ℕ) : ℝ) ^ (39 / 40 : ℝ) := by
  obtain ⟨C, r₀, hC, H⟩ := upper_bound hlam
  refine ⟨C * (2 * lam) ^ (39 / 40 : ℝ), max r₀ (lam + 2), ?_⟩
  intro r hr₀ hr hdvd
  obtain ⟨g, N, hg, hN, hNg⟩ := exists_params hr.one_lt.le hdvd
  have hlam0 : 0 < lam := by omega
  have hNe : (r ^ 4 - 1) / lam = N := by rw [← hN]; exact Nat.mul_div_cancel _ hlam0
  rw [hNe]
  have hrl : lam + 2 ≤ r := (le_max_right _ _).trans hr₀
  have hr2 : r ≤ r ^ 2 := Nat.le_self_pow (by norm_num) r
  have hg0 : 0 < g := Nat.pos_of_ne_zero fun h => by rw [h] at hg; omega
  have hN2 : 2 ≤ N := by
    rw [hNg]
    calc 2 ≤ 1 * (r ^ 2 + 1) := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ hg0
  obtain ⟨𝓑, hB, hBc⟩ := H r ((le_max_left _ _).trans hr₀) hr hdvd g N hg hN N 0 0 (by simp)
    (by omega) (by omega)
  refine ⟨le_minBlocks hlam hN2 ⟨𝓑, hB⟩, ?_⟩
  have h1 : (minBlocks lam N : ℝ) ≤ 𝓑.card := by exact_mod_cast minBlocks_le hB
  refine h1.trans (hBc.trans ?_)
  have h2 : (r : ℝ) ^ 4 ≤ 2 * lam * N := by
    have h3 : r ^ 4 ≤ 2 * lam * N := by
      have h4 : 1 ≤ N * lam := Nat.mul_pos (by omega) hlam0
      calc r ^ 4 ≤ N * lam + 1 := by omega
        _ ≤ N * lam + N * lam := by omega
        _ = _ := by ring
    exact_mod_cast h3
  have h3 : (r : ℝ) ^ (39 / 10 : ℝ) = ((r : ℝ) ^ 4) ^ (39 / 40 : ℝ) := by
    rw [← rpow_natCast, ← rpow_mul (Nat.cast_nonneg _)]; norm_num
  rw [mul_assoc, ← mul_rpow (by positivity) (by positivity), h3]
  gcongr

/-! ### General `n` -/

/-- `C r^{3.9} ≤ ε r⁴` for large `r`. -/
lemma eventually_pow_le (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, C * (r : ℝ) ^ (39 / 10 : ℝ) ≤ ε * (r : ℝ) ^ 4 := by
  have h := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_ge_atTop (C / ε), eventually_gt_atTop 0] with r hr hr0
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  have h1 : (r : ℝ) ^ 4 = (r : ℝ) ^ (1 / 10 : ℝ) * (r : ℝ) ^ (39 / 10 : ℝ) := by
    rw [← rpow_add hr0', ← rpow_natCast]; norm_num
  rw [h1, ← mul_assoc]
  gcongr
  rw [mul_comm]; exact (div_le_iff₀ hε).1 hr

/-- **The choice of the prime.** For large `n` there is a prime `r ≡ 1 (mod lam)` with
`n ≤ N ≤ (1 + η) n` for `N = (r⁴ - 1) / lam`. -/
lemma exists_prime_near {lam : ℕ} (hlam : 0 < lam) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ r : ℕ, r.Prime ∧ lam ∣ r - 1 ∧ lam * n < r ^ 4 ∧
      (r : ℝ) ^ 4 ≤ (1 + η) * n * lam := by
  have : NeZero lam := ⟨hlam.ne'⟩
  set δ : ℝ := min 1 (η / 30)
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδη : 30 * δ ≤ η := by
    have : δ ≤ η / 30 := min_le_right _ _
    linarith
  have h4 : (1 + δ) ^ 4 ≤ 1 + η / 2 := by
    have h2 : δ ^ 2 ≤ δ := by nlinarith
    have h3 : δ ^ 3 ≤ δ := by nlinarith
    have h5 : δ ^ 4 ≤ δ := by nlinarith
    nlinarith
  have hlamR : (0 : ℝ) < lam := by exact_mod_cast hlam
  have hf : Tendsto (fun n : ℕ => ((lam : ℝ) * n) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hlamR)
  filter_upwards [hf.eventually (exists_prime_in_short_interval (q := lam) (a := 1) isUnit_one hδ)]
    with n hn
  obtain ⟨r, hr, hr1, hlt, hle⟩ := hn
  have hx4 : (((lam : ℝ) * n) ^ (1 / 4 : ℝ)) ^ 4 = lam * n := by
    rw [← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
  have hx0 : 0 ≤ ((lam : ℝ) * n) ^ (1 / 4 : ℝ) := by positivity
  refine ⟨r, hr, ?_, ?_, ?_⟩
  · refine (Nat.modEq_iff_dvd' hr.one_lt.le).1 ?_
    exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (by rw [hr1, Nat.cast_one])
  · have : (lam : ℝ) * n < (r : ℝ) ^ 4 := by rw [← hx4]; gcongr
    exact_mod_cast this
  · calc (r : ℝ) ^ 4 ≤ ((1 + δ) * ((lam : ℝ) * n) ^ (1 / 4 : ℝ)) ^ 4 := by gcongr
      _ = (1 + δ) ^ 4 * (lam * n) := by rw [mul_pow, hx4]
      _ ≤ (1 + η) * (lam * n) := by gcongr; linarith
      _ = _ := by ring

/-- **The upper bound for all large `n`:** for every `ε > 0` there are systems of distinct blocks on
`n` points with at most `(1 + ε) n` blocks. -/
theorem exists_system {lam : ℕ} (hlam : 2 ≤ lam) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ 𝓑 : Finset (Finset (Fin n)), IsSystem lam 𝓑 ∧
      (𝓑.card : ℝ) ≤ (1 + ε) * n := by
  obtain ⟨C, r₀, hC, H⟩ := upper_bound hlam
  have hlam0 : 0 < lam := by omega
  have hlamR : (0 : ℝ) < lam := by exact_mod_cast hlam0
  set η : ℝ := min (ε / 2) (1 / 8)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη1 : η ≤ ε / 2 := min_le_left _ _
  have hη2 : η ≤ 1 / 8 := min_le_right _ _
  obtain ⟨r₁, hr₁⟩ := eventually_atTop.1 (eventually_pow_le C (ε := ε / (4 * lam)) (by positivity))
  set R := max (max r₀ r₁) (4 * lam + 4)
  filter_upwards [exists_prime_near hlam0 hη, eventually_ge_atTop (R ^ 4)] with n hn hnR
  obtain ⟨r, hr, hdvd, hlt, hle⟩ := hn
  have hRr : R ≤ r := by
    refine (Nat.pow_lt_pow_iff_left (n := 4) (by norm_num)).1 ?_ |>.le
    exact lt_of_le_of_lt (hnR.trans (Nat.le_mul_of_pos_left _ hlam0)) hlt
  have h0 : r₀ ≤ r := ((le_max_left _ _).trans (le_max_left _ _)).trans hRr
  have h1 : r₁ ≤ r := ((le_max_right _ _).trans (le_max_left _ _)).trans hRr
  have h2 : 4 * lam + 4 ≤ r := (le_max_right _ _).trans hRr
  obtain ⟨g, N, hg, hN, hNg⟩ := exists_params hr.one_lt.le hdvd
  have hr2 : r ≤ r ^ 2 := Nat.le_self_pow (by norm_num) r
  have hg0 : 0 < g := Nat.pos_of_ne_zero fun h => by rw [h] at hg; omega
  have hr4 : N * lam + 1 = r ^ 4 := by
    have := Nat.one_le_pow 4 r hr.one_lt.le
    omega
  have hnN : n ≤ N := by
    refine Nat.le_of_mul_le_mul_right (c := lam) ?_ hlam0
    rw [mul_comm n]; omega
  have hNn : (N : ℝ) ≤ (1 + η) * n := by
    refine le_of_mul_le_mul_right (a := (lam : ℝ)) ?_ hlamR
    have : (N : ℝ) * lam + 1 = (r : ℝ) ^ 4 := by exact_mod_cast hr4
    linarith
  -- the numbers of deleted classes and points
  have hdiv : N - n = (N - n) / g * g + (N - n) % g := by
    rw [mul_comm]; exact (Nat.div_add_mod _ _).symm
  have hf : (N - n) % g < g := Nat.mod_lt _ hg0
  have hN8 : 8 * (N - n) ≤ N := by
    have h3 : (8 : ℝ) * (N - n : ℕ) ≤ N := by
      rw [Nat.cast_sub hnN]
      have h4 : (n : ℝ) ≤ N := by exact_mod_cast hnN
      have h5 : η * n ≤ 1 / 8 * n := by gcongr
      linarith
    exact_mod_cast h3
  have he : 8 * ((N - n) / g) ≤ r ^ 2 + 1 := by
    refine Nat.le_of_mul_le_mul_left (c := g) ?_ hg0
    rw [← hNg]
    calc g * (8 * ((N - n) / g)) = 8 * ((N - n) / g * g) := by ring
      _ ≤ 8 * (N - n) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ ≤ N := hN8
  have hg2 : 2 * g ≤ r ^ 2 := by
    calc 2 * g ≤ lam * g := Nat.mul_le_mul_right _ hlam
      _ = g * lam := mul_comm _ _
      _ ≤ _ := by omega
  obtain ⟨𝓑, hB, hBc⟩ := H r h0 hr hdvd g N hg hN n ((N - n) / g) ((N - n) % g)
    (by omega) (by omega) (by omega)
  refine ⟨𝓑, hB, hBc.trans ?_⟩
  have h3 := hr₁ r h1
  have h4 : ε / (4 * lam) * (r : ℝ) ^ 4 ≤ ε / 2 * n := by
    calc ε / (4 * lam) * (r : ℝ) ^ 4 ≤ ε / (4 * lam) * ((1 + 1) * n * lam) := by
          gcongr
          refine hle.trans ?_
          gcongr
          linarith
      _ = ε / 2 * n := by field_simp; ring
  have h5 : (1 + η) * n ≤ (1 + ε / 2) * (n : ℝ) := by gcongr
  linarith

/-! ### The theorem -/

/-- For all large `n` the minimum is attained: there is a system with `m_lam(n)` distinct blocks,
and `n ≤ m_lam(n)`. -/
theorem eventually_attained {lam : ℕ} (hlam : 2 ≤ lam) :
    ∀ᶠ n : ℕ in atTop, n ≤ minBlocks lam n ∧
      ∃ 𝓑 : Finset (Finset (Fin n)), 𝓑.card = minBlocks lam n ∧ IsSystem lam 𝓑 := by
  filter_upwards [exists_system hlam one_pos, eventually_ge_atTop 2] with n ⟨𝓑, hB, _⟩ hn
  exact ⟨le_minBlocks hlam hn ⟨𝓑, hB⟩, Nat.sInf_mem
    (s := {m | ∃ 𝓑 : Finset (Finset (Fin n)), 𝓑.card = m ∧ IsSystem lam 𝓑}) ⟨_, 𝓑, rfl, hB⟩⟩

/-- A function between `n` and `(1 + ε) n` for all large `n` is asymptotic to `n`. -/
lemma tendsto_div_of_bounds {f : ℕ → ℕ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, n ≤ f n ∧ (f n : ℝ) ≤ (1 + ε) * n) :
    Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨n₀, h₀⟩ := eventually_atTop.1 (h (ε / 2) (by positivity))
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := h₀ n hn.le
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le n₀).trans_lt hn
  have h1' : (n : ℝ) ≤ f n := by exact_mod_cast h1
  have h3 : 1 ≤ (f n : ℝ) / n := (one_le_div hn0).2 h1'
  have h4 : (f n : ℝ) / n ≤ 1 + ε / 2 := (div_le_iff₀ hn0).2 h2
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith

/-- **Main theorem.** For every fixed integer `lam ≥ 2` the least number of blocks on `n` points
with pairwise intersections of size at most `lam` and every pair of points in at least `lam` blocks
is `(1 + o(1)) n`. The blocks are distinct. -/
theorem tendsto_minBlocks_div {lam : ℕ} (hlam : 2 ≤ lam) :
    Tendsto (fun n : ℕ => (minBlocks lam n : ℝ) / n) atTop (𝓝 1) := by
  refine tendsto_div_of_bounds fun ε hε => ?_
  filter_upwards [exists_system hlam hε, eventually_attained hlam] with n ⟨𝓑, hB, hc⟩ h
  refine ⟨h.1, le_trans ?_ hc⟩
  exact_mod_cast minBlocks_le hB

/-- The main theorem if repeated blocks are allowed and counted separately. -/
theorem tendsto_minBlocksMulti_div {lam : ℕ} (hlam : 2 ≤ lam) :
    Tendsto (fun n : ℕ => (minBlocksMulti lam n : ℝ) / n) atTop (𝓝 1) := by
  refine tendsto_div_of_bounds fun ε hε => ?_
  filter_upwards [exists_system hlam hε, eventually_ge_atTop 2] with n ⟨𝓑, hB, hc⟩ hn
  obtain ⟨B, h⟩ := hB.exists_fin
  refine ⟨le_minBlocksMulti hlam hn ⟨_, B, h⟩, le_trans ?_ hc⟩
  exact_mod_cast minBlocksMulti_le h

/-- **The problem of Gutin and Cameron** (BCC17.4): the least number of subsets of an `n`-set such
that any two meet in at most two points and any two points lie in at least two of them is
`(1 + o(1)) n`. -/
theorem tendsto_minBlocks_two_div :
    Tendsto (fun n : ℕ => (minBlocks 2 n : ℝ) / n) atTop (𝓝 1) :=
  tendsto_minBlocks_div le_rfl

/-! ### Small values and Lemma 4 (iii) in terms of the `q`-classes -/

/-- No system of distinct blocks exists on two points for `lam = 2`; the value `0` is the infimum of
the empty set. -/
theorem minBlocks_two_two : minBlocks 2 2 = 0 := by
  rw [minBlocks, Nat.sInf_eq_zero, Set.eq_empty_iff_forall_notMem]
  right
  rintro m ⟨B, -, h⟩
  have h2 : ∀ B : Finset (Finset (Fin 2)), ¬ 2 ≤ (B.filter fun b => 0 ∈ b ∧ 1 ∈ b).card := by
    decide
  exact h2 B (h.le_cover 0 1 (by decide))

/-- The four triples on four points form a biplane, so `m_2(4) = 4`. -/
theorem minBlocks_two_four : minBlocks 2 4 = 4 :=
  (minBlocks_eq_iff le_rfl (by norm_num)).2
    ⟨Finset.univ.filter fun s => s.card = 3, by decide, ⟨3, by decide⟩, by decide⟩

/-- **Lemma 4 (iii)** as in the text: for `c ≠ c'` at most two `q`-classes contain nonzero vectors of
both `W_c` and `W_{c'}`. -/
theorem Twist.lemma4_common_classes {K F : Type} [Field K] [Field F] [Algebra K F] [Fintype F]
    [DecidableEq F] (D : Twist K F) {c c' : F} (hc : c ≠ 0) (hc' : c' ≠ 0) (hne : c ≠ c') :
    {s : Option F | (∃ v ∈ D.W c, v ≠ 0 ∧ slope v = s) ∧
      ∃ v ∈ D.W c', v ≠ 0 ∧ slope v = s}.ncard ≤ 2 := by
  have key : ∀ {b : F} {v : F × F}, v ∈ D.W b → v ≠ 0 →
      ∃ u ∈ D.dirs, slope v = some (b * (u + D.δ)) := by
    intro b v hv h0
    have h1 : v.1 ≠ 0 := fun h1 => h0 (Prod.ext h1 (by rw [D.mem_W.1 hv, h1]; simp))
    exact ⟨_, D.dir_mem h1, by rw [D.slope_eq h1, ← (D.mem_W_iff h1).1 hv]⟩
  refine le_trans ?_ (D.lemma4_common hc hc' hne)
  rw [← Finset.card_image_of_injective _ (Option.some_injective F), ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
  rintro s ⟨⟨v, hv, h0, rfl⟩, w, hw, h0', hs⟩
  obtain ⟨u, hu, e⟩ := key hv h0
  obtain ⟨u', hu', e'⟩ := key hw h0'
  rw [hs, e, Option.some.injEq] at e'
  rw [Finset.mem_coe, e]
  exact Finset.mem_image_of_mem _
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨u, hu, rfl⟩, u', hu', e'⟩)

end CameronBiplaneExtremal
