import Conjectures.Erdos467TwoPrimeCovers.Middle
import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# The prime cutoff under the middle restriction

* `middle_cutoff_upper`: for all large `X`, the primes up to `100 X U` cover `[1,X]` in both
  colours by a system obeying the middle restriction (conditional on `SmoothNumberBound`; the
  primes above `X` repair the misses of `middle_upper` one by one).
* `middle_cutoff_lower`: if the lower bound `MiddleLowerBound B` holds, every cutoff `N` that
  works for a restricted system satisfies `N ≥ κ' X U` (each prime above `X` hits at most one
  point of `[1,X]`, and Chebyshev's bound counts those primes).
* `one_subgroup_eq_top`: a group is not the union of two proper subgroups (used in the written
  proof to pick the colour with the first residue option).
-/

namespace Erdos467TwoPrimeCovers

open Real Filter Finset

/-- The restriction only concerns primes up to `X`. -/
theorem MiddleRestricted.congr {B X : ℕ} {δ c : ℝ} {S S' : System}
    (h : MiddleRestricted B X δ c S)
    (hagree : ∀ p : ℕ, p ≤ X → S'.colour p = S.colour p ∧ S'.res p = S.res p) :
    MiddleRestricted B X δ c S' := by
  intro col
  obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := h col
  refine ⟨a, b, h1, h2, h3, h4, fun p hp hpZ hpH hcol => ?_⟩
  have hpX : p ≤ X := by
    have h6 : (X : ℝ) / Real.exp (Real.exp (c * Ufun X)) ≤ X := by
      apply div_le_self (Nat.cast_nonneg X)
      exact Real.one_le_exp (Real.exp_pos _).le
    exact_mod_cast hpH.trans h6
  obtain ⟨hc, hr⟩ := hagree p hpX
  rw [hr]
  exact h5 p hp hpZ hpH (hc ▸ hcol)

/-- Two integers of `[1,X]` in the same class modulo a prime `p > X` are equal. -/
theorem eq_of_modEq_of_lt {p X m n : ℕ} (hpX : X < p) (hm : 1 ≤ m ∧ m ≤ X)
    (hn : 1 ≤ n ∧ n ≤ X) {a : ℤ} (ha : (m : ℤ) ≡ a [ZMOD p]) (hb : (n : ℤ) ≡ a [ZMOD p]) :
    m = n := by
  classical
  have h := card_hits_le_one hpX a
  rw [card_le_one] at h
  exact h m (by simp [mem_filter, mem_Icc, hm, ha]) n (by simp [mem_filter, mem_Icc, hn, hb])

/-- **One-point capacity.** If the primes up to `N ≥ X` cover `[1,X]` twice, the misses of the
primes up to `X` number at most the primes in `(X, N]`. -/
theorem missIn_le_card_of_cover (S : System) {X N : ℕ}
    (hcov : DoubleCoverIn S (Nat.primesLE N) X) :
    missIn S (Nat.primesLE X) X ≤ (Nat.primesLE N \ Nat.primesLE X).card := by
  set R := Nat.primesLE N \ Nat.primesLE X
  rw [← card_missPairs]
  have hex : ∀ d ∈ missPairs S (Nat.primesLE X) X,
      ∃ p ∈ R, S.colour p = d.2 ∧ (d.1 : ℤ) ≡ S.res p [ZMOD p] := by
    rintro ⟨n, c⟩ hd
    rw [mem_missPairs, mem_missSet] at hd
    obtain ⟨p, hp, hc, hr⟩ := hcov n hd.1.1 hd.1.2 c
    refine ⟨p, mem_sdiff.2 ⟨hp, fun hpX => hd.2 ⟨p, hpX, hc, hr⟩⟩, hc, hr⟩
  let f : ℕ × Bool → ℕ := fun d => by
    classical exact
      if h : ∃ p ∈ R, S.colour p = d.2 ∧ (d.1 : ℤ) ≡ S.res p [ZMOD p] then Classical.choose h
      else 0
  have hf : ∀ d ∈ missPairs S (Nat.primesLE X) X,
      f d ∈ R ∧ S.colour (f d) = d.2 ∧ (d.1 : ℤ) ≡ S.res (f d) [ZMOD (f d)] := by
    intro d hd
    have h := hex d hd
    simp only [f, h, ↓reduceDIte]
    obtain ⟨h1, h2⟩ := Classical.choose_spec h
    exact ⟨h1, h2⟩
  refine card_le_card_of_injOn f (fun d hd => (hf d hd).1) ?_
  rintro ⟨n, c⟩ hd ⟨n', c'⟩ hd' heq
  obtain ⟨h1, h2, h3⟩ := hf _ hd
  obtain ⟨h1', h2', h3'⟩ := hf _ hd'
  simp only at heq h2 h3 h2' h3'
  have hpX : X < f (n, c) := by
    have h1x : f (n, c) ∈ Nat.primesLE N \ Nat.primesLE X := h1
    rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE] at h1x
    by_contra hle
    exact h1x.2 ⟨not_lt.1 hle, h1x.1.2⟩
  have hm := (mem_missSet.1 (mem_missPairs.1 (Finset.mem_coe.1 hd))).1
  have hm' := (mem_missSet.1 (mem_missPairs.1 (Finset.mem_coe.1 hd'))).1
  rw [← heq] at h3'
  have hnn := eq_of_modEq_of_lt hpX hm hm' h3 h3'
  rw [← heq] at h2'
  rw [hnn, ← h2, h2']

/-- A group is not the union of two proper subgroups. -/
theorem one_subgroup_eq_top {G : Type*} [Group G] (H K : Subgroup G)
    (h : ∀ g : G, g ∈ H ∨ g ∈ K) : H = ⊤ ∨ K = ⊤ := by
  by_contra hne
  push Not at hne
  obtain ⟨hH, hK⟩ := hne
  obtain ⟨a, haH⟩ : ∃ a, a ∉ H := by
    by_contra h'; push Not at h'; exact hH (eq_top_iff.2 fun g _ => h' g)
  obtain ⟨b, hbK⟩ : ∃ b, b ∉ K := by
    by_contra h'; push Not at h'; exact hK (eq_top_iff.2 fun g _ => h' g)
  have haK : a ∈ K := (h a).resolve_left haH
  have hbH : b ∈ H := (h b).resolve_right hbK
  rcases h (a * b) with hab | hab
  · exact haH (by simpa using H.mul_mem hab (H.inv_mem hbH))
  · exact hbK (by simpa using K.mul_mem (K.inv_mem haK) hab)

/-- Eventually `1 ≤ U(X) ≤ log X`. -/
theorem eventually_U_bounds : ∀ᶠ X : ℕ in atTop, 1 ≤ Ufun X ∧ Ufun X ≤ Real.log X := by
  filter_upwards [tendsto_L3.eventually (eventually_ge_atTop (1 : ℝ)),
    tendsto_L1.eventually (eventually_gt_atTop (0 : ℝ)),
    tendsto_L2.eventually (eventually_gt_atTop (0 : ℝ))] with X h1 h2 hL2p
  have h32 : Real.log (Real.log (Real.log X)) ≤ Real.log (Real.log X) := by
    have := Real.log_le_sub_one_of_pos hL2p; linarith
  have h21 : Real.log (Real.log X) ≤ Real.log X := by
    have := Real.log_le_sub_one_of_pos h2; linarith
  unfold Ufun
  constructor
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_iff₀ (by linarith)]; nlinarith

/-- **Upper bound for the cutoff**, conditional on `SmoothNumberBound`: for all large `X` the
primes up to `100 X U` cover `[1,X]` in both colours by a system obeying the middle
restriction. -/
theorem middle_cutoff_upper (hΨ : SmoothNumberBound) {B : ℕ} (hB : 1 ≤ B) {δ : ℝ}
    (hδ : 0 < δ) (c : ℝ) : ∀ᶠ X : ℕ in atTop, ∃ S : System, MiddleRestricted B X δ c S ∧
      DoubleCoverIn S (Nat.primesLE ⌊100 * X * Ufun X⌋₊) X := by
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 ev_chebyshev_lower
  have hX := (tendsto_natCast_atTop_atTop : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop)
  filter_upwards [middle_upper hΨ hB hδ c, eventually_U_bounds,
    hX.eventually (ev_log_le_sqrt (show (0 : ℝ) < 1 / 1000 by norm_num)),
    hX.eventually (eventually_ge_atTop (max t₀ 4)),
    tendsto_L1.eventually (eventually_gt_atTop (0 : ℝ))] with X hS hU hT hX4 hT0
  obtain ⟨S, hSr, hmiss⟩ := hS
  set T := Real.log X with hTd
  set U := Ufun X
  set N := ⌊100 * (X : ℝ) * U⌋₊ with hNd
  have hX4' : (4 : ℝ) ≤ X := (le_max_right _ _).trans hX4
  have hXp : (0 : ℝ) < X := by linarith
  have hsq2 : (2 : ℝ) ≤ √(X : ℝ) := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hX4'
  have hss := Real.sq_sqrt hXp.le
  have hTX : T ≤ (X : ℝ) / 1000 := by nlinarith
  have hN1 : 100 * (X : ℝ) * U - 1 < N := Nat.sub_one_lt_floor _
  have hN2 : (N : ℝ) ≤ 100 * X * U := Nat.floor_le (by nlinarith)
  have hXN : (X : ℝ) ≤ N := by nlinarith
  have hNX2 : (N : ℝ) ≤ (X : ℝ) ^ 2 := by nlinarith
  have hN2' : 2 ≤ N := by
    have : (2 : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hX2 : 2 ≤ X := by
    have : (2 : ℝ) ≤ X := by linarith
    exact_mod_cast this
  have hlogN : Real.log N ≤ 2 * T := by
    have := Real.log_le_log (by linarith) hNX2
    rwa [Real.log_pow] at this
  have hlogN0 : 0 < Real.log N := Real.log_pos (by linarith)
  -- primes up to `N`
  have hpiN : 0.3 * N / T ≤ Nat.primeCounting N := by
    have h1 := pi_nat_ge hN2'
    have h2 := ht₀ N (by linarith [le_max_left t₀ 4])
    refine le_trans ?_ h1
    rw [div_le_div_iff₀ hT0 hlogN0]
    nlinarith
  have hpiX : (Nat.primeCounting X : ℝ) ≤ 2.78 * X / T + √(X : ℝ) := by
    have h1 := pi_nat_le hX2
    have hl4 : Real.log 4 < 1.39 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_lt_d9; linarith
    have : 2 * Real.log 4 * X / T ≤ 2.78 * X / T := by
      apply div_le_div_of_nonneg_right _ hT0.le
      nlinarith
    linarith
  -- the pool
  have hNX : X ≤ N := by exact_mod_cast hXN
  have hsub : Nat.primesLE X ⊆ Nat.primesLE N := by
    intro p hp; rw [Nat.mem_primesLE] at hp ⊢; exact ⟨hp.1.trans hNX, hp.2⟩
  set R := Nat.primesLE N \ Nat.primesLE X with hRd
  have hRcard : (R.card : ℝ) = Nat.primeCounting N - Nat.primeCounting X := by
    rw [hRd, card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting, Nat.cast_sub (by
        rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
        exact card_le_card hsub)]
  have hrep : missIn S (Nat.primesLE X) X ≤ R.card := by
    have h : (missIn S (Nat.primesLE X) X : ℝ) ≤ R.card := by
      rw [hRcard]
      have hm : (missIn S (Nat.primesLE X) X : ℝ) ≤ 18 * X * U / T := hmiss
      have key : 18 * X * U / T ≤ 0.3 * N / T - (2.78 * X / T + √(X : ℝ)) := by
        have e : 0.3 * N / T - (2.78 * X / T + √(X : ℝ)) =
            (0.3 * N - 2.78 * X - √(X : ℝ) * T) / T := by field_simp; ring
        rw [e]
        apply div_le_div_of_nonneg_right _ hT0.le
        have : √(X : ℝ) * T ≤ X / 1000 := by nlinarith
        nlinarith
      linarith
    exact_mod_cast h
  obtain ⟨S', hS', hagree⟩ := repair S (Nat.primesLE X) R X disjoint_sdiff hrep
  rw [hRd, union_sdiff_of_subset hsub] at hS'
  refine ⟨S', hSr.congr fun p hp => hagree p ?_, hS'⟩
  intro hpR
  have : p ∈ Nat.primesLE N \ Nat.primesLE X := hpR
  rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE] at this
  exact this.2 ⟨hp, this.1.2⟩

/-- **Lower bound for the cutoff, from the lower bound for misses.**  If `MiddleLowerBound B`
holds then for some `δ, c, κ > 0` and all large `X`, every cutoff `N` and every restricted system
covering `[1,X]` twice with the primes up to `N` satisfy `N ≥ κ X U`. -/
theorem middle_cutoff_lower {B : ℕ} (h : MiddleLowerBound B) :
    ∃ δ c κ : ℝ, 0 < δ ∧ 0 < c ∧ 0 < κ ∧ ∀ᶠ X : ℕ in atTop, ∀ (N : ℕ) (S : System),
      MiddleRestricted B X δ c S → DoubleCoverIn S (Nat.primesLE N) X →
        κ * X * Ufun X ≤ N := by
  obtain ⟨δ, c, κ, hδ, hc, hκ, hlow⟩ := h
  refine ⟨δ, c, κ / 6, hδ, hc, by positivity, ?_⟩
  have hX := (tendsto_natCast_atTop_atTop : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop)
  set a := min 1 κ / 2 with ha
  have ha0 : 0 < a := by positivity
  have ha2 : a ^ 2 ≤ κ / 4 := by
    have h1 : min 1 κ ≤ 1 := min_le_left _ _
    have h2 : min 1 κ ≤ κ := min_le_right _ _
    have h3 : 0 < min 1 κ := lt_min one_pos hκ
    rw [ha]; nlinarith
  filter_upwards [hlow, eventually_U_bounds, hX.eventually (ev_log_le_sqrt ha0),
    hX.eventually (eventually_ge_atTop (4 : ℝ)),
    tendsto_L1.eventually (eventually_gt_atTop (0 : ℝ))] with X hl hU hT hX4 hT0 N S hS hcov
  set T := Real.log X
  set U := Ufun X
  have hm := hl S hS
  have hXp : (0 : ℝ) < X := by linarith
  have hpos : 0 < κ * X * U / T := by have := hU.1; positivity
  by_contra hN
  push Not at hN
  rcases le_or_gt N X with hNX | hNX
  · -- the primes up to `N` are among those up to `X`
    have hcov' : DoubleCoverIn S (Nat.primesLE X) X := by
      intro n h1 h2 col
      exact (hcov n h1 h2 col).mono (fun p hp => by
        rw [Nat.mem_primesLE] at hp ⊢; exact ⟨hp.1.trans hNX, hp.2⟩)
    have h0 : missCount S X X = 0 := by
      unfold missCount missIn
      have : ∀ col, missSet S (Nat.primesLE X) col X = ∅ := by
        intro col
        apply eq_empty_of_forall_notMem
        intro n hn
        rw [mem_missSet] at hn
        exact hn.2 (hcov' n hn.1.1 hn.1.2 col)
      rw [this true, this false]; rfl
    rw [h0] at hm; push_cast at hm; linarith
  · have h1 := missIn_le_card_of_cover S hcov
    have h2 : (Nat.primesLE N \ Nat.primesLE X).card ≤ Nat.primeCounting N := by
      rw [← Nat.primesLE_card_eq_primeCounting]; exact card_le_card sdiff_subset
    have hN2 : 2 ≤ N := by
      have : (4 : ℝ) ≤ N := by
        have : (X : ℝ) < N := by exact_mod_cast hNX
        linarith
      exact_mod_cast (by linarith : (2 : ℝ) ≤ N)
    have h3 := pi_nat_le hN2
    have hlogN : T ≤ Real.log N := Real.log_le_log hXp (by exact_mod_cast hNX.le)
    have hl4 : Real.log 4 < 1.39 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_lt_d9; linarith
    have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h4 : 2 * Real.log 4 * N / Real.log N ≤ 2.78 * N / T := by
      rw [div_le_div_iff₀ (by linarith) hT0]
      have : 2 * Real.log 4 * N * T ≤ 2.78 * N * T := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by linarith : 2 * Real.log 4 ≤ 2.78) hNr) hT0.le
        linarith
      nlinarith
    have hsqN : √(N : ℝ) ≤ 0.5 * κ * X * U / T := by
      have hb : 0 ≤ 0.5 * κ * X * U / T := by have := hU.1; positivity
      rw [Real.sqrt_le_left hb]
      have hT2 : T ^ 2 ≤ κ / 4 * X := by
        have : T ^ 2 ≤ (a * √(X : ℝ)) ^ 2 := by
          have : 0 ≤ T := hT0.le
          nlinarith
        rw [mul_pow, Real.sq_sqrt hXp.le] at this
        nlinarith
      rw [div_pow, le_div_iff₀ (by positivity)]
      have hU1 := hU.1
      have : (N : ℝ) * T ^ 2 ≤ κ / 6 * X * U * (κ / 4 * X) := by
        have h5 : (N : ℝ) * T ^ 2 ≤ κ / 6 * X * U * T ^ 2 :=
          mul_le_mul_of_nonneg_right hN.le (sq_nonneg T)
        have h6 : κ / 6 * X * U * T ^ 2 ≤ κ / 6 * X * U * (κ / 4 * X) :=
          mul_le_mul_of_nonneg_left hT2 (by positivity)
        linarith
      nlinarith
    have h5 : 2.78 * (N : ℝ) / T < 0.4634 * (κ * X * U / T) := by
      rw [div_lt_iff₀ hT0]
      have : 0.4634 * (κ * X * U / T) * T = 0.4634 * κ * X * U := by field_simp
      rw [this]; nlinarith
    have h6 : (missCount S X X : ℝ) ≤ Nat.primeCounting N := by
      unfold missCount; exact_mod_cast h1.trans h2
    have e : 0.5 * κ * X * U / T = 0.5 * (κ * X * U / T) := by ring
    have e2 : κ * X * U / T = κ * (X : ℝ) * U / T := rfl
    linarith

end Erdos467TwoPrimeCovers
