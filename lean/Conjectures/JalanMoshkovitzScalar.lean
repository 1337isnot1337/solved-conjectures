import Conjectures.JalanMoshkovitzCore
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.NormNum

/-!
# Jalan–Moshkovitz: Deterministic Scalar Rational and Integer Multiplier Tests

Formalizes §"Scalar tests" of `results/jalan-moshkovitz-abelian-bias/construction.md`:
1. Given `Q ≥ 2`, a list of `O(log Q)` rationals `u ∈ [-1/2, 1/2]` such that for every
   nonzero integer `K` with `|K| ≤ Q / 2`, `phaseDist (K * u) ≥ 3 / 8` on at least `1 / 64`
   of the list.
2. Given `0 < β < 1 / 16`, a list of `O(log (1 / β))` integers `s` such that for every real
   `θ` with `phaseDist θ ≥ β`, `phaseDist (s * θ) ≥ 1 / 16` on at least `1 / 128` of the list.
-/

namespace JalanMoshkovitz

open scoped BigOperators

/-! ## 1. Per-prime residue count and greedy shift list -/

/-- Boolean predicate for `3p ≤ 8 ((j * t) % p) ≤ 5p`. -/
def primeGoodResidue (p j t : ℕ) : Bool :=
  decide (3 * p ≤ 8 * ((j * t) % p) ∧ 8 * ((j * t) % p) ≤ 5 * p)

theorem phaseDist_ge_three_eighths_of_primeGoodResidue {p j t : ℕ} (hp : 0 < p)
    (h : primeGoodResidue p j t = true) :
    (3 / 8 : ℝ) ≤ phaseDist (((j * t : ℕ) : ℝ) / (p : ℝ)) := by
  simp only [primeGoodResidue, decide_eq_true_eq] at h
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  set r := (j * t) % p
  set q := (j * t) / p
  have hdiv : j * t = r + p * q := by
    dsimp [r, q]; have := Nat.div_add_mod (j * t) p; omega
  have hrew : ((j * t : ℕ) : ℝ) / (p : ℝ) = (r : ℝ) / (p : ℝ) + ((q : ℤ) : ℝ) := by
    have hcast : ((j * t : ℕ) : ℝ) = (r : ℝ) + (p : ℝ) * (q : ℝ) := by exact_mod_cast hdiv
    rw [hcast, add_div, mul_div_cancel_left₀ _ (ne_of_gt hpR)]
    simp
  rw [hrew, phaseDist_add_int]
  have hr_lt : r < p := Nat.mod_lt _ hp
  have hr0 : (0 : ℝ) ≤ (r : ℝ) / (p : ℝ) := by positivity
  have hr1 : (r : ℝ) / (p : ℝ) ≤ 1 := by
    rw [div_le_one hpR]; exact_mod_cast le_of_lt hr_lt
  rw [phaseDist_eq_min_of_mem_Icc hr0 hr1, le_min_iff]
  have h1 : (3 : ℝ) * (p : ℝ) ≤ 8 * (r : ℝ) := by exact_mod_cast h.1
  have h2 : 8 * (r : ℝ) ≤ 5 * (p : ℝ) := by exact_mod_cast h.2
  constructor
  · rw [div_le_div_iff₀ (by norm_num) hpR]; linarith
  · rw [le_sub_iff_add_le]
    have : (3 / 8 : ℝ) + (r : ℝ) / (p : ℝ) = (3 * (p : ℝ) + 8 * (r : ℝ)) / (8 * (p : ℝ)) := by
      field_simp
    rw [this, div_le_one (by positivity)]
    linarith

/-- For prime `p ≥ 5` and `1 ≤ j < p`, at least `1/8` of `t ∈ {1, ..., p - 1}` satisfy
    `3p ≤ 8((j*t) % p) ≤ 5p`. -/
theorem prime_good_residue_count {p j : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (hj1 : 1 ≤ j) (hjp : j < p) :
    ((Finset.Ico 1 p).card : ℝ) ≤
      8 * (((Finset.Ico 1 p).filter (fun t => primeGoodResidue p j t)).card : ℝ) := by
  have hp0 : 0 < p := by omega
  have hcop : Nat.Coprime j p := ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hj1 hjp)).symm
  let f : ℕ → ℕ := fun t => (j * t) % p
  have hf_maps : ∀ t ∈ Finset.Ico 1 p, f t ∈ Finset.Ico 1 p := by
    intro t ht
    rw [Finset.mem_Ico] at ht ⊢
    refine ⟨?_, Nat.mod_lt _ hp0⟩
    by_contra h0
    dsimp [f] at h0
    have hmod0 : (j * t) % p = 0 := by omega
    have hdvd : p ∣ j * t := Nat.dvd_of_mod_eq_zero hmod0
    have hpt : p ∣ t := hcop.symm.dvd_of_dvd_mul_left hdvd
    exact Nat.not_dvd_of_pos_of_lt ht.1 ht.2 hpt
  have hf_inj : Set.InjOn f (Finset.Ico 1 p : Set ℕ) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_Ico] at ha hb
    have hmodeq : j * a ≡ j * b [MOD p] := hab
    have hab_mod : a ≡ b [MOD p] := hmodeq.cancel_left_of_coprime hcop.symm
    change a % p = b % p at hab_mod
    rwa [Nat.mod_eq_of_lt ha.2, Nat.mod_eq_of_lt hb.2] at hab_mod
  have himg_eq : (Finset.Ico 1 p).image f = Finset.Ico 1 p := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      rcases Finset.mem_image.mp hr with ⟨t, ht, rfl⟩
      exact hf_maps t ht
    · rw [Finset.card_image_of_injOn hf_inj]
  let goodR : Finset ℕ := (Finset.Ico 1 p).filter (fun r => 3 * p ≤ 8 * r ∧ 8 * r ≤ 5 * p)
  have hcard_eq : ((Finset.Ico 1 p).filter (fun t => primeGoodResidue p j t)).card = goodR.card := by
    have himg_filt : ((Finset.Ico 1 p).filter (fun t => primeGoodResidue p j t)).image f = goodR := by
      ext r
      simp only [Finset.mem_image, Finset.mem_filter, primeGoodResidue, decide_eq_true_eq, goodR]
      constructor
      · rintro ⟨t, ⟨ht, hgt⟩, rfl⟩
        exact ⟨hf_maps t ht, hgt⟩
      · rintro ⟨hr, hgr⟩
        have hr' : r ∈ (Finset.Ico 1 p).image f := by rwa [himg_eq]
        rcases Finset.mem_image.mp hr' with ⟨t, ht, rfl⟩
        exact ⟨t, ⟨ht, hgr⟩, rfl⟩
    rw [← himg_filt, Finset.card_image_of_injOn (hf_inj.mono (by
      intro x hx
      exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1))]
  have hsub : Finset.Icc ((3 * p + 7) / 8) ((5 * p) / 8) ⊆ goodR := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    simp only [goodR, Finset.mem_filter, Finset.mem_Ico]
    omega
  have hcard_sub : ((5 * p) / 8 + 1 - (3 * p + 7) / 8) ≤ goodR.card := by
    have h1 := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h1
    exact h1
  have hnat : (Finset.Ico 1 p).card ≤ 8 * ((Finset.Ico 1 p).filter (fun t => primeGoodResidue p j t)).card := by
    rw [hcard_eq, Nat.card_Ico]
    omega
  exact_mod_cast hnat

/-- Centered rational representative of `t / p` in `[-1/2, 1/2]`. -/
def centeredFrac (p t : ℕ) : ℚ :=
  if 2 * t ≤ p then (t : ℚ) / (p : ℚ) else ((t : ℤ) - (p : ℤ) : ℚ) / (p : ℚ)

theorem abs_centeredFrac_le_half {p t : ℕ} (hp : 0 < p) (ht : t < p) :
    |(centeredFrac p t : ℝ)| ≤ 1 / 2 := by
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  unfold centeredFrac
  split_ifs with h
  · push_cast
    rw [abs_of_nonneg (by positivity), div_le_iff₀ hpR]
    have : (2 : ℝ) * (t : ℝ) ≤ (p : ℝ) := by exact_mod_cast h
    linarith
  · push_cast
    have htR : (t : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_of_lt ht
    have h2t : (p : ℝ) < 2 * (t : ℝ) := by exact_mod_cast (not_le.mp h)
    rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hpR)),
      ← neg_div, div_le_iff₀ hpR]
    linarith

theorem phaseDist_int_mul_centeredFrac {p t : ℕ} (hp : 0 < p) (K : ℤ) :
    phaseDist ((K : ℝ) * (centeredFrac p t : ℝ)) =
      phaseDist (((K.natAbs * t : ℕ) : ℝ) / (p : ℝ)) := by
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  have hstep : phaseDist ((K : ℝ) * (centeredFrac p t : ℝ)) =
      phaseDist ((K : ℝ) * (t : ℝ) / (p : ℝ)) := by
    unfold centeredFrac
    split_ifs
    · push_cast; ring_nf
    · push_cast
      have hrew : (K : ℝ) * (((t : ℝ) - (p : ℝ)) / (p : ℝ)) =
          (K : ℝ) * (t : ℝ) / (p : ℝ) + ((-K : ℤ) : ℝ) := by
        push_cast; field_simp; ring
      rw [hrew, phaseDist_add_int]
  rw [hstep]
  rcases Int.natAbs_eq K with hK | hK
  · have hKR : (K : ℝ) = (K.natAbs : ℝ) := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hK
      simpa only [Int.cast_natCast] using this
    rw [hKR]; push_cast; rfl
  · have hKR : (K : ℝ) = -(K.natAbs : ℝ) := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hK
      simpa only [Int.cast_neg, Int.cast_natCast] using this
    rw [hKR]
    have hrew : -((K.natAbs : ℝ)) * (t : ℝ) / (p : ℝ) = -(((K.natAbs * t : ℕ) : ℝ) / (p : ℝ)) := by
      push_cast; ring
    rw [hrew, phaseDist_neg]

/-- Per-prime list of `32 * ⌈log₂ p⌉` centered rationals in `[-1/2, 1/2]` succeeding
    (`phaseDist (K * u) ≥ 3/8`) on at least `1/32` of its entries for every integer `K`
    not divisible by `p`. -/
theorem exists_prime_shift_list {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    ∃ L : List ℚ,
      L.length = 32 * Nat.clog 2 p ∧
      (∀ u ∈ L, |(u : ℝ)| ≤ 1 / 2) ∧
      ∀ K : ℤ, ¬ ((p : ℤ) ∣ K) →
        Nat.clog 2 p ≤ L.countP (fun (u : ℚ) => decide ((3 / 8 : ℝ) ≤ phaseDist ((K : ℝ) * (u : ℝ)))) := by
  have hp0 : 0 < p := by omega
  set k := Nat.clog 2 p
  set X : Finset ℕ := Finset.Ico 1 p
  have hX : X.Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have hgood : ∀ j ∈ X, (X.card : ℝ) ≤ 8 * ((X.filter (fun t => primeGoodResidue p j t)).card : ℝ) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    exact prime_good_residue_count hp hp5 hj.1 hj.2
  obtain ⟨Lt, hLt_len, hLt_mem, hLt_pot⟩ :=
    exists_greedy_potential_list X hX X (fun t j => primeGoodResidue p j t)
      (by norm_num : (1 : ℝ) ≤ 8) hgood (32 * k)
  refine ⟨Lt.map (centeredFrac p), by simp [hLt_len], ?_, ?_⟩
  · intro u hu
    rcases List.mem_map.mp hu with ⟨t, ht, rfl⟩
    have htX := Finset.mem_Ico.mp (hLt_mem t ht)
    exact abs_centeredFrac_le_half hp0 htX.2
  · intro K hndvd
    have hndvd_nat : ¬ (p ∣ K.natAbs) := by
      intro hdvd
      exact hndvd (Int.natCast_dvd.mpr hdvd)
    set j := K.natAbs % p
    have hj_pos : 1 ≤ j := by
      have hne : K.natAbs % p ≠ 0 := fun h => hndvd_nat (Nat.dvd_of_mod_eq_zero h)
      omega
    have hj_lt : j < p := Nat.mod_lt _ hp0
    have hjX : j ∈ X := Finset.mem_Ico.mpr ⟨hj_pos, hj_lt⟩
    set g := Lt.countP (fun t => primeGoodResidue p j t)
    have hsingle : (1 / 2 : ℝ) ^ g ≤
        ∑ y ∈ X, (1 / 2 : ℝ) ^ (Lt.countP (fun t => primeGoodResidue p y t)) :=
      Finset.single_le_sum (f := fun y => (1 / 2 : ℝ) ^ (Lt.countP (fun t => primeGoodResidue p y t)))
        (fun _ _ => by positivity) hjX
    have hXcard : (X.card : ℝ) < (2 : ℝ) ^ k := by
      have hp_le : p ≤ 2 ^ k := Nat.le_pow_clog one_lt_two p
      have hcard_lt : X.card < p := by simp [X]; omega
      exact_mod_cast lt_of_lt_of_le hcard_lt hp_le
    have hbase : ((15 / 16 : ℝ) ^ 32) < (1 / 4 : ℝ) := by norm_num
    have hk_pos : 0 < k := by
      dsimp [k]
      have : 1 < p := by omega
      exact Nat.clog_pos one_lt_two this
    have hpow_lt : ((15 / 16 : ℝ) ^ (32 * k)) < (1 / 4 : ℝ) ^ k := by
      rw [pow_mul]
      exact pow_lt_pow_left₀ hbase (by positivity) (Nat.ne_of_gt hk_pos)
    have hbound : (1 / 2 : ℝ) ^ g < (1 / 2 : ℝ) ^ k := by
      have h1 : (1 - 1 / (2 * (8 : ℝ))) = (15 / 16 : ℝ) := by norm_num
      rw [h1] at hLt_pot
      have hle1 : (1 / 2 : ℝ) ^ g ≤ (X.card : ℝ) * (15 / 16 : ℝ) ^ (32 * k) := hsingle.trans hLt_pot
      have hlt2 : (X.card : ℝ) * (15 / 16 : ℝ) ^ (32 * k) < (2 : ℝ) ^ k * (1 / 4 : ℝ) ^ k := by
        have hpos1 : 0 < (15 / 16 : ℝ) ^ (32 * k) := by positivity
        have hpos2 : 0 ≤ (X.card : ℝ) := Nat.cast_nonneg _
        calc
          (X.card : ℝ) * (15 / 16 : ℝ) ^ (32 * k) < (2 : ℝ) ^ k * (15 / 16 : ℝ) ^ (32 * k) :=
            mul_lt_mul_of_pos_right hXcard hpos1
          _ < (2 : ℝ) ^ k * (1 / 4 : ℝ) ^ k :=
            mul_lt_mul_of_pos_left hpow_lt (by positivity)
      have hhalf : (2 : ℝ) ^ k * (1 / 4 : ℝ) ^ k = (1 / 2 : ℝ) ^ k := by
        rw [← mul_pow]; norm_num
      linarith
    have hg_ge : k ≤ g := by
      by_contra hlt
      push Not at hlt
      have hle : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ g :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (le_of_lt hlt)
      linarith
    have hcount_le : g ≤ (Lt.map (centeredFrac p)).countP
        (fun (u : ℚ) => decide ((3 / 8 : ℝ) ≤ phaseDist ((K : ℝ) * (u : ℝ)))) := by
      rw [List.countP_map]
      apply List.countP_mono_left
      intro t _ hgoodt
      simp only [Function.comp_apply, decide_eq_true_eq]
      rw [phaseDist_int_mul_centeredFrac hp0 K]
      have hmod_eq : phaseDist (((K.natAbs * t : ℕ) : ℝ) / (p : ℝ)) =
          phaseDist (((j * t : ℕ) : ℝ) / (p : ℝ)) := by
        have hdiv : K.natAbs = j + p * (K.natAbs / p) := by
          have := Nat.div_add_mod K.natAbs p; omega
        have hcast : ((K.natAbs * t : ℕ) : ℝ) / (p : ℝ) =
            ((j * t : ℕ) : ℝ) / (p : ℝ) + (((K.natAbs / p * t : ℕ) : ℤ) : ℝ) := by
          have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp0)
          have hmul : K.natAbs * t = j * t + p * ((K.natAbs / p) * t) := by
            calc
              K.natAbs * t = (j + p * (K.natAbs / p)) * t := by rw [← hdiv]
              _ = j * t + p * ((K.natAbs / p) * t) := by ring
          have hmulR : ((K.natAbs * t : ℕ) : ℝ) =
              ((j * t : ℕ) : ℝ) + (p : ℝ) * (((K.natAbs / p * t : ℕ) : ℝ)) := by
            have := congrArg (fun n : ℕ => (n : ℝ)) hmul
            simpa only [Nat.cast_add, Nat.cast_mul] using this
          rw [hmulR, add_div, mul_div_cancel_left₀ _ hpR, Int.cast_natCast]
        rw [hcast, phaseDist_add_int]
      rw [hmod_eq]
      exact phaseDist_ge_three_eighths_of_primeGoodResidue hp0 hgoodt
    exact hg_ge.trans hcount_le

/-! ## 2. Prime product list and rational scalar test -/

private theorem two_pow_clog_le_sq {p : ℕ} (hp : 2 ≤ p) : 2 ^ Nat.clog 2 p ≤ p ^ 2 := by
  have h1 : 1 < p := by omega
  have hpos : 0 < Nat.clog 2 p := Nat.clog_pos one_lt_two h1
  have hlt : 2 ^ (Nat.clog 2 p - 1) < p :=
    (Nat.lt_clog_iff_pow_lt one_lt_two).mp (by omega)
  have hpow : 2 ^ Nat.clog 2 p = 2 * 2 ^ (Nat.clog 2 p - 1) := by
    conv_lhs => rw [show Nat.clog 2 p = (Nat.clog 2 p - 1) + 1 by omega, pow_succ]
    ring
  rw [hpow]
  nlinarith

private theorem exists_prime_list_aux (T : ℕ) :
    ∀ (P : List ℕ),
      (∀ p ∈ P, Nat.Prime p ∧ 5 ≤ p) →
      P.Pairwise (· < ·) →
      (∃ m, m ∈ P ∧ ∀ p ∈ P, p ≤ m) →
      P.prod < T →
      ∃ Q : List ℕ,
        (∀ p ∈ Q, Nat.Prime p ∧ 5 ≤ p) ∧
        Q.Pairwise (· < ·) ∧
        T ≤ Q.prod ∧
        Q.prod < 2 * T * T := by
  intro P
  induction hrem : T - P.prod using Nat.strong_induction_on generalizing P with
  | _ d ih =>
    intro hP hPair ⟨m, hm_mem, hm_max⟩ hlt
    have hm5 : 5 ≤ m := (hP m hm_mem).2
    have hm_le_prod : m ≤ P.prod := by
      have hdvd : m ∣ P.prod := List.dvd_prod hm_mem
      have hpos : 0 < P.prod := List.prod_pos (fun p hp => by have := (hP p hp).2; omega)
      exact Nat.le_of_dvd hpos hdvd
    obtain ⟨q, hq_prime, hmq, hq2m⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
    let P' := P ++ [q]
    have hP'_all : ∀ p ∈ P', Nat.Prime p ∧ 5 ≤ p := by
      intro p hp
      simp only [P', List.mem_append, List.mem_singleton] at hp
      rcases hp with h | rfl
      · exact hP p h
      · exact ⟨hq_prime, by omega⟩
    have hP'_pair : P'.Pairwise (· < ·) := by
      rw [List.pairwise_append]
      refine ⟨hPair, List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      exact lt_of_le_of_lt (hm_max a ha) hmq
    have hP'_prod : P'.prod = P.prod * q := by simp [P']
    by_cases hge : T ≤ P'.prod
    · refine ⟨P', hP'_all, hP'_pair, hge, ?_⟩
      rw [hP'_prod]
      have hq_lt : q < 2 * T := by omega
      have hprod_lt : P.prod < T := hlt
      calc
        P.prod * q < T * (2 * T) := Nat.mul_lt_mul_of_lt_of_lt hprod_lt hq_lt
        _ = 2 * T * T := by ring
    · push Not at hge
      have hpos : 0 < P.prod := List.prod_pos (fun p hp => by have := (hP p hp).2; omega)
      have hinc : P.prod < P'.prod := by
        rw [hP'_prod]
        nlinarith
      have hrem' : T - P'.prod < d := by omega
      have hmax' : ∃ m', m' ∈ P' ∧ ∀ p ∈ P', p ≤ m' := by
        refine ⟨q, by simp [P'], ?_⟩
        intro p hp
        simp only [P', List.mem_append, List.mem_singleton] at hp
        rcases hp with h | rfl
        · exact le_of_lt (lt_of_le_of_lt (hm_max p h) hmq)
        · exact le_rfl
      exact ih (T - P'.prod) hrem' P' rfl hP'_all hP'_pair hmax' hge

/-- For every `B ≥ 1`, there exists a nodup list `P` of primes `p ≥ 5` with
    `2 ^ (4 * B) ≤ P.prod < 2 ^ (8 * B + 1)`. -/
theorem exists_prime_product_list {B : ℕ} (hB : 1 ≤ B) :
    ∃ P : List ℕ,
      (∀ p ∈ P, Nat.Prime p ∧ 5 ≤ p) ∧
      P.Nodup ∧
      2 ^ (4 * B) ≤ P.prod ∧
      P.prod < 2 ^ (8 * B + 1) := by
  have h5_lt : 5 < 2 ^ (4 * B) := by
    have : 16 ≤ 2 ^ (4 * B) := by
      have h4 : 4 ≤ 4 * B := by omega
      calc
        16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (4 * B) := Nat.pow_le_pow_right (by norm_num) h4
    omega
  obtain ⟨P, hP, hPair, hge, hlt⟩ :=
    exists_prime_list_aux (2 ^ (4 * B)) [5]
      (by intro p hp; simp at hp; subst hp; exact ⟨by decide, le_rfl⟩)
      (List.pairwise_singleton _ _)
      ⟨5, by simp, by intro p hp; simp at hp; omega⟩
      (by simpa using h5_lt)
  refine ⟨P, hP, hPair.imp (fun {a b} h => ne_of_lt h), hge, ?_⟩
  have hpow : 2 * 2 ^ (4 * B) * 2 ^ (4 * B) = 2 ^ (8 * B + 1) := by
    rw [show 8 * B + 1 = 1 + (4 * B + 4 * B) by omega, pow_add, pow_add, pow_one]
    ring
  rwa [hpow] at hlt

private theorem list_prod_dvd_of_nodup_primes {P : List ℕ} {n : ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p) (hnd : P.Nodup) (hdvd : ∀ p ∈ P, p ∣ n) :
    P.prod ∣ n := by
  induction P with
  | nil => simp
  | cons p ps ih =>
    rw [List.nodup_cons] at hnd
    have hps_dvd : ps.prod ∣ n :=
      ih (fun q hq => hP q (List.mem_cons_of_mem _ hq)) hnd.2
        (fun q hq => hdvd q (List.mem_cons_of_mem _ hq))
    have hp_prime : Nat.Prime p := hP p (List.mem_cons_self)
    have hcop : Nat.Coprime p ps.prod := by
      have haux : ∀ (l : List ℕ), (∀ q ∈ l, Nat.Coprime p q) → Nat.Coprime p l.prod := by
        intro l hl
        induction l with
        | nil => simp
        | cons q qs ihq =>
          rw [List.prod_cons]
          exact Nat.Coprime.mul_right (hl q List.mem_cons_self)
            (ihq (fun r hr => hl r (List.mem_cons_of_mem _ hr)))
      apply haux ps
      intro q hq
      have hq_prime : Nat.Prime q := hP q (List.mem_cons_of_mem _ hq)
      have hne : p ≠ q := fun h => hnd.1 (h ▸ hq)
      exact (Nat.coprime_primes hp_prime hq_prime).mpr hne
    rw [List.prod_cons]
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p List.mem_cons_self) hps_dvd

private theorem two_pow_sum_clog_le_prod_sq {P : List ℕ} (hP : ∀ p ∈ P, 2 ≤ p) :
    2 ^ (P.map (fun p => Nat.clog 2 p)).sum ≤ P.prod ^ 2 := by
  induction P with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons, pow_add, mul_pow]
    have h1 := two_pow_clog_le_sq (hP p List.mem_cons_self)
    have h2 := ih (fun q hq => hP q (List.mem_cons_of_mem _ hq))
    exact Nat.mul_le_mul h1 h2

private theorem prod_le_two_pow_sum_clog (P : List ℕ) :
    P.prod ≤ 2 ^ (P.map (fun p => Nat.clog 2 p)).sum := by
  induction P with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons, pow_add]
    exact Nat.mul_le_mul (Nat.le_pow_clog one_lt_two p) ih

/-- **Rational scalar test** (`construction.md`): for every `Q ≥ 2`, there exists a nonempty
    list `L` of rationals in `[-1/2, 1/2]` of length at most `544 * ⌈log₂ Q⌉` such that for
    every nonzero integer `K` with `2 * |K| ≤ Q`, `phaseDist (K * u) ≥ 3/8` on at least `1/64`
    of the entries. -/
theorem exists_scalar_rational_test {Q : ℕ} (hQ : 2 ≤ Q) :
    ∃ L : List ℚ,
      0 < L.length ∧
      L.length ≤ 544 * Nat.clog 2 Q ∧
      (∀ u ∈ L, |(u : ℝ)| ≤ 1 / 2) ∧
      ∀ K : ℤ, K ≠ 0 → 2 * K.natAbs ≤ Q →
        L.length ≤ 64 * L.countP (fun (u : ℚ) => decide ((3 / 8 : ℝ) ≤ phaseDist ((K : ℝ) * (u : ℝ)))) := by
  set B := Nat.clog 2 Q
  have hB : 1 ≤ B := Nat.clog_pos one_lt_two (by omega)
  obtain ⟨P, hP, hnd, hprod_ge, hprod_lt⟩ := exists_prime_product_list hB
  have hchoice : ∀ p : {p // p ∈ P},
      ∃ L : List ℚ,
        L.length = 32 * Nat.clog 2 p.1 ∧
        (∀ u ∈ L, |(u : ℝ)| ≤ 1 / 2) ∧
        ∀ K : ℤ, ¬ ((p.1 : ℤ) ∣ K) →
          Nat.clog 2 p.1 ≤ L.countP (fun (u : ℚ) => decide ((3 / 8 : ℝ) ≤ phaseDist ((K : ℝ) * (u : ℝ)))) :=
    fun p => exists_prime_shift_list (hP p.1 p.2).1 (hP p.1 p.2).2
  choose f hf_len hf_abs hf_good using hchoice
  let L : List ℚ := (P.attach.map f).flatten
  have hsum_ge : 4 * B ≤ (P.map (fun p => Nat.clog 2 p)).sum := by
    have h1 := hprod_ge.trans (prod_le_two_pow_sum_clog P)
    exact (Nat.pow_le_pow_iff_right one_lt_two).mp h1
  have hsum_le : (P.map (fun p => Nat.clog 2 p)).sum ≤ 16 * B + 1 := by
    have h1 : 2 ^ (P.map (fun p => Nat.clog 2 p)).sum < 2 ^ (16 * B + 2) := by
      have hsq := two_pow_sum_clog_le_prod_sq (fun p hp => by have := (hP p hp).2; omega)
      have hlt2 : P.prod ^ 2 < 2 ^ (16 * B + 2) := by
        have hpow : (2 ^ (8 * B + 1)) ^ 2 = 2 ^ (16 * B + 2) := by
          rw [← pow_mul]; congr 1; omega
        rw [← hpow]
        exact Nat.pow_lt_pow_left hprod_lt (by norm_num)
      exact lt_of_le_of_lt hsq hlt2
    have hlt := (Nat.pow_lt_pow_iff_right one_lt_two).mp h1
    omega
  have hL_len : L.length = 32 * (P.map (fun p => Nat.clog 2 p)).sum := by
    have haux : ∀ (xs : List {p // p ∈ P}),
        (xs.map f).flatten.length = 32 * (xs.map (fun x => Nat.clog 2 x.1)).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.flatten_cons, List.length_append, List.sum_cons,
          hf_len x, ih]
        ring
    have hmap : (P.attach.map (fun x => Nat.clog 2 x.1)) = P.map (fun p => Nat.clog 2 p) := by
      change (P.attach.map ((fun p => Nat.clog 2 p) ∘ Subtype.val)) = P.map (fun p => Nat.clog 2 p)
      rw [← List.map_map]
      simp
    rw [haux P.attach, hmap]
  refine ⟨L, by omega, by omega, ?_, ?_⟩
  · intro u hu
    rw [List.mem_flatten] at hu
    rcases hu with ⟨Lu, hLu, huLu⟩
    rcases List.mem_map.mp hLu with ⟨p, _, rfl⟩
    exact hf_abs p u huLu
  · intro K hKne hKbound
    let pred : ℚ → Bool := fun u => decide ((3 / 8 : ℝ) ≤ phaseDist ((K : ℝ) * (u : ℝ)))
    have hK_lt : K.natAbs < 2 ^ B := by
      have hQle : Q ≤ 2 ^ B := Nat.le_pow_clog one_lt_two Q
      have hKpos : 0 < K.natAbs := Int.natAbs_pos.mpr hKne
      omega
    have hbad_sum : ((P.filter (fun p => decide (p ∣ K.natAbs))).map (fun p => Nat.clog 2 p)).sum < 2 * B := by
      set Pbad := P.filter (fun p => decide (p ∣ K.natAbs))
      have hPbad_prime : ∀ p ∈ Pbad, Nat.Prime p := fun p hp => (hP p (List.mem_of_mem_filter hp)).1
      have hPbad_nd : Pbad.Nodup := hnd.filter _
      have hPbad_dvd : ∀ p ∈ Pbad, p ∣ K.natAbs := fun p hp =>
        of_decide_eq_true (List.mem_filter.mp hp).2
      have hprod_dvd : Pbad.prod ∣ K.natAbs := list_prod_dvd_of_nodup_primes hPbad_prime hPbad_nd hPbad_dvd
      have hKpos : 0 < K.natAbs := Int.natAbs_pos.mpr hKne
      have hprod_le : Pbad.prod ≤ K.natAbs := Nat.le_of_dvd hKpos hprod_dvd
      have hsq := two_pow_sum_clog_le_prod_sq (fun p hp => (hPbad_prime p hp).two_le)
      have hlt : 2 ^ (Pbad.map (fun p => Nat.clog 2 p)).sum < 2 ^ (2 * B) := by
        have h1 : Pbad.prod ^ 2 < (2 ^ B) ^ 2 :=
          Nat.pow_lt_pow_left (lt_of_le_of_lt hprod_le hK_lt) (by norm_num)
        have h2 : (2 ^ B) ^ 2 = 2 ^ (2 * B) := by rw [← pow_mul]; congr 1; omega
        exact lt_of_le_of_lt hsq (h2 ▸ h1)
      exact (Nat.pow_lt_pow_iff_right one_lt_two).mp hlt
    have hsplit_sum :
        ((P.filter (fun p => decide (p ∣ K.natAbs))).map (fun p => Nat.clog 2 p)).sum +
        ((P.filter (fun p => !decide (p ∣ K.natAbs))).map (fun p => Nat.clog 2 p)).sum =
        (P.map (fun p => Nat.clog 2 p)).sum := by
      clear hbad_sum hprod_ge hprod_lt hsum_ge hsum_le hL_len L hf_len hf_abs hf_good f hnd hP
      induction P with
      | nil => simp
      | cons p ps ih =>
        by_cases h : p ∣ K.natAbs
        · simp only [List.filter_cons, h, decide_true, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, List.map_cons, List.sum_cons]
          omega
        · simp only [List.filter_cons, h, decide_false, Bool.not_false, Bool.false_eq_true,
            ↓reduceIte, List.map_cons, List.sum_cons]
          omega
    have hcount_ge :
        ((P.filter (fun p => !decide (p ∣ K.natAbs))).map (fun p => Nat.clog 2 p)).sum ≤ L.countP pred := by
      have haux : ∀ (xs : List {p // p ∈ P}),
          ((xs.filter (fun x => !decide (x.1 ∣ K.natAbs))).map (fun x => Nat.clog 2 x.1)).sum ≤
            (xs.map f).flatten.countP pred := by
        intro xs
        induction xs with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.flatten_cons, List.countP_append, List.filter_cons]
          by_cases hd : x.1 ∣ K.natAbs
          · simp only [hd, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            omega
          · simp only [hd, decide_false, Bool.not_false, ↓reduceIte, List.map_cons, List.sum_cons]
            have hndvdZ : ¬ ((x.1 : ℤ) ∣ K) := fun h => hd (Int.natCast_dvd.mp h)
            have hg : Nat.clog 2 x.1 ≤ (f x).countP pred := hf_good x K hndvdZ
            omega
      have hfilt_map :
          ((P.attach.filter (fun x => !decide (x.1 ∣ K.natAbs))).map (fun x => Nat.clog 2 x.1)) =
          ((P.filter (fun p => !decide (p ∣ K.natAbs))).map (fun p => Nat.clog 2 p)) := by
        have h1 : (P.attach.filter (fun x => !decide (x.1 ∣ K.natAbs))).map Subtype.val =
            P.filter (fun p => !decide (p ∣ K.natAbs)) := by
          change (P.attach.filter ((fun p => !decide (p ∣ K.natAbs)) ∘ Subtype.val)).map Subtype.val = _
          rw [← List.filter_map]
          simp
        rw [← h1, List.map_map]
        rfl
      rw [← hfilt_map]
      exact haux P.attach
    change L.length ≤ 64 * L.countP pred
    rw [hL_len]
    omega

/-! ## 3. Integer multiplier test -/

/-- **Integer multiplier test** (`construction.md`): for every `0 < β < 1 / 16`, there exists
    a nonempty list `L` of integers of length at most `1088 * ⌈log₂ ⌈2 / β⌉⌉` such that for
    every real `θ` with `phaseDist θ ≥ β`, `phaseDist (s * θ) ≥ 1 / 16` on at least `1 / 128`
    of the entries. -/
theorem exists_scalar_int_test {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 16) :
    ∃ L : List ℤ,
      0 < L.length ∧
      L.length ≤ 1088 * Nat.clog 2 (Nat.ceil (2 / β)) ∧
      ∀ θ : ℝ, β ≤ phaseDist θ →
        L.length ≤ 128 * L.countP (fun (s : ℤ) => decide ((1 / 16 : ℝ) ≤ phaseDist ((s : ℝ) * θ))) := by
  set Q := Nat.ceil (2 / β)
  have hQ_ge32 : 32 ≤ Q := by
    have hgt : (32 : ℝ) < 2 / β := by
      rw [lt_div_iff₀ hβ0]; linarith
    have hle : (2 / β) ≤ (Q : ℝ) := Nat.le_ceil _
    have h32 : (32 : ℝ) < (Q : ℝ) := lt_of_lt_of_le hgt hle
    exact_mod_cast le_of_lt h32
  have hQ2 : 2 ≤ Q := by omega
  obtain ⟨Lu, hLu_pos, hLu_le, hLu_abs, hLu_good⟩ := exists_scalar_rational_test hQ2
  let roundQ : ℚ → ℤ := fun u => ⌊(Q : ℝ) * (u : ℝ) + 1 / 2⌋
  let L1 : List ℤ := Lu.map roundQ
  let L : List ℤ := L1 ++ List.replicate Lu.length (1 : ℤ)
  have hL_len : L.length = 2 * Lu.length := by
    simp [L, L1]; ring
  refine ⟨L, by omega, by omega, ?_⟩
  intro θ hθβ
  let pred : ℤ → Bool := fun s => decide ((1 / 16 : ℝ) ≤ phaseDist ((s : ℝ) * θ))
  change L.length ≤ 128 * L.countP pred
  by_cases hbig : (1 / 16 : ℝ) ≤ phaseDist θ
  · have hrep : (List.replicate Lu.length (1 : ℤ)).countP pred = Lu.length := by
      rw [List.countP_replicate]
      have hp1 : pred 1 = true := by
        simp only [pred, Int.cast_one, one_mul, decide_eq_true_eq]
        exact hbig
      simp [hp1]
    have hge : Lu.length ≤ L.countP pred := by
      simp only [L, List.countP_append, hrep]
      omega
    omega
  · push Not at hbig
    set mθ : ℤ := ⌊θ + 1 / 2⌋
    set θ₀ : ℝ := θ - (mθ : ℝ)
    have hθ₀_abs : |θ₀| = phaseDist θ := rfl
    have hθ₀_ge : β ≤ |θ₀| := by rwa [hθ₀_abs]
    have hθ₀_lt : |θ₀| < 1 / 16 := by rwa [hθ₀_abs]
    set K : ℤ := ⌊(Q : ℝ) * θ₀ + 1 / 2⌋
    have hK_err : |(K : ℝ) - (Q : ℝ) * θ₀| ≤ 1 / 2 := by
      have h1 : (K : ℝ) ≤ (Q : ℝ) * θ₀ + 1 / 2 := Int.floor_le _
      have h2 : (Q : ℝ) * θ₀ + 1 / 2 < (K : ℝ) + 1 := Int.lt_floor_add_one _
      rw [abs_le]; constructor <;> linarith
    have hQθ_ge : 2 ≤ |(Q : ℝ) * θ₀| := by
      have hQge : 2 / β ≤ (Q : ℝ) := Nat.le_ceil _
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg Q)]
      have h1 : (2 / β) * β ≤ (Q : ℝ) * |θ₀| :=
        mul_le_mul hQge hθ₀_ge (le_of_lt hβ0) (Nat.cast_nonneg Q)
      have h2 : (2 / β) * β = 2 := div_mul_cancel₀ 2 (ne_of_gt hβ0)
      linarith
    have hK_ne : K ≠ 0 := by
      intro h0
      rw [h0, Int.cast_zero, zero_sub, abs_neg] at hK_err
      linarith
    have hK_bound : 2 * K.natAbs ≤ Q := by
      have hQθ_le : |(Q : ℝ) * θ₀| ≤ (Q : ℝ) / 16 := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg Q)]
        have hQnn : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
        nlinarith
      have hKR : |(K : ℝ)| ≤ (Q : ℝ) / 16 + 1 / 2 := by
        have := abs_sub_abs_le_abs_sub (K : ℝ) ((Q : ℝ) * θ₀)
        linarith
      have hnatR : (K.natAbs : ℝ) = |(K : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have hQ32R : (32 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge32
      have h2KR : (2 : ℝ) * (K.natAbs : ℝ) ≤ (Q : ℝ) := by linarith
      exact_mod_cast h2KR
    have hgood_u := hLu_good K hK_ne hK_bound
    have hcount_L1 : Lu.countP (fun (u : ℚ) => decide ((3 / 8 : ℝ) ≤ phaseDist ((K : ℝ) * (u : ℝ)))) ≤
        L1.countP pred := by
      rw [show L1 = Lu.map roundQ from rfl, List.countP_map]
      apply List.countP_mono_left
      intro u hu hKu
      simp only [Function.comp_apply, pred, decide_eq_true_eq] at hKu ⊢
      have hu_abs : |(u : ℝ)| ≤ 1 / 2 := hLu_abs u hu
      set s : ℤ := roundQ u
      have hs_err : |(s : ℝ) - (Q : ℝ) * (u : ℝ)| ≤ 1 / 2 := by
        have h1 : (s : ℝ) ≤ (Q : ℝ) * (u : ℝ) + 1 / 2 := Int.floor_le _
        have h2 : (Q : ℝ) * (u : ℝ) + 1 / 2 < (s : ℝ) + 1 := Int.lt_floor_add_one _
        rw [abs_le]; constructor <;> linarith
      have hdiff_id : (s : ℝ) * θ₀ - (K : ℝ) * (u : ℝ) =
          ((s : ℝ) - (Q : ℝ) * (u : ℝ)) * θ₀ - ((K : ℝ) - (Q : ℝ) * θ₀) * (u : ℝ) := by ring
      have hdiff_bound : |(s : ℝ) * θ₀ - (K : ℝ) * (u : ℝ)| ≤ 9 / 32 := by
        rw [hdiff_id]
        calc
          |((s : ℝ) - (Q : ℝ) * (u : ℝ)) * θ₀ - ((K : ℝ) - (Q : ℝ) * θ₀) * (u : ℝ)|
              ≤ |((s : ℝ) - (Q : ℝ) * (u : ℝ)) * θ₀| + |((K : ℝ) - (Q : ℝ) * θ₀) * (u : ℝ)| :=
            abs_sub _ _
          _ = |(s : ℝ) - (Q : ℝ) * (u : ℝ)| * |θ₀| + |(K : ℝ) - (Q : ℝ) * θ₀| * |(u : ℝ)| := by
            rw [abs_mul, abs_mul]
          _ ≤ (1 / 2) * (1 / 16) + (1 / 2) * (1 / 2) := by
            have h1 : |(s : ℝ) - (Q : ℝ) * (u : ℝ)| * |θ₀| ≤ (1 / 2) * (1 / 16) :=
              mul_le_mul hs_err (le_of_lt hθ₀_lt) (abs_nonneg _) (by norm_num)
            have h2 : |(K : ℝ) - (Q : ℝ) * θ₀| * |(u : ℝ)| ≤ (1 / 2) * (1 / 2) :=
              mul_le_mul hK_err hu_abs (abs_nonneg _) (by norm_num)
            linarith
          _ = 9 / 32 := by norm_num
      have hpd_shift : phaseDist ((s : ℝ) * θ) = phaseDist ((s : ℝ) * θ₀) := by
        have hrew : (s : ℝ) * θ = (s : ℝ) * θ₀ + ((s * mθ : ℤ) : ℝ) := by
          dsimp [θ₀]; push_cast; ring
        rw [hrew, phaseDist_add_int]
      rw [hpd_shift]
      have htri : phaseDist ((K : ℝ) * (u : ℝ)) ≤
          phaseDist ((s : ℝ) * θ₀) + phaseDist ((K : ℝ) * (u : ℝ) - (s : ℝ) * θ₀) := by
        have := phaseDist_add_le ((s : ℝ) * θ₀) ((K : ℝ) * (u : ℝ) - (s : ℝ) * θ₀)
        simpa [add_sub_cancel] using this
      have hpd_diff : phaseDist ((K : ℝ) * (u : ℝ) - (s : ℝ) * θ₀) ≤ 9 / 32 := by
        have h1 := phaseDist_le_abs_sub_int ((K : ℝ) * (u : ℝ) - (s : ℝ) * θ₀) 0
        simp only [Int.cast_zero, sub_zero] at h1
        rw [abs_sub_comm] at h1
        exact h1.trans hdiff_bound
      linarith
    have hL_ge : L1.countP pred ≤ L.countP pred := by
      simp only [L, List.countP_append]; omega
    omega

end JalanMoshkovitz
