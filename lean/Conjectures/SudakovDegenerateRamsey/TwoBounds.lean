import Conjectures.SudakovDegenerateRamsey.ManyGroups
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FieldSimp

/-!
# The bounds in terms of the order and of the maximum degree

The estimates (A) and (B) for the Ramsey number, with real exponents and absolute constants.
-/

namespace SudakovDegenerateRamsey

open Finset SimpleGraph
open EvenPathPackings (DegenerateLE)

open scoped Classical

noncomputable section

/-- Integer parameters for the bound (A). -/
lemma exists_paramsA {d h n ℓ t : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h) (hdh : d + 1 ≤ 2 ^ h) (hn : 1 ≤ n)
    (hℓ : n ≤ 2 ^ ℓ) (h1 : 100 * (d * h) ≤ t) (h2 : 100 ^ 3 * (d * ℓ ^ 2) ≤ t ^ 3) :
    ∃ J b G Y, ParamsA d h n ℓ t J b G Y := by
  have hdh1 : d ≤ d * h := Nat.le_mul_of_pos_right _ hh
  have hhd1 : h ≤ d * h := Nat.le_mul_of_pos_left _ hd
  have ht : 0 < t := by nlinarith
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have e1 := Nat.div_add_mod (ℓ + 2) t
  have e2 := Nat.mod_lt (ℓ + 2) ht
  have e3 := Nat.div_add_mod (4 * d * ℓ) t
  have e4 := Nat.mod_lt (4 * d * ℓ) ht
  refine ⟨(ℓ + 2) / t + 1, 4 * d * ℓ / t + 52 * d, ℓ + 6 * t + 2,
    4 * d * (ℓ + 6 * t + 2) + 1, ?_⟩
  have hdt : t ≤ d * t := Nat.le_mul_of_pos_left _ hd
  refine ⟨hd, hdh, hn, hℓ, ht, ?_, by nlinarith, by nlinarith,
    (by omega : 1 ≤ 52 * d).trans (Nat.le_add_left _ _), ?_, le_rfl, le_rfl, ?_⟩
  · have : 2 ^ (h + 5) ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_add] at this; omega
  · have a1 : (((ℓ + 2) / t : ℕ) : ℝ) ≤ (ℓ + 2) / t := by exact_mod_cast Nat.cast_div_le
    have a2 : ((4 * d * ℓ / t : ℕ) : ℝ) ≤ 4 * d * ℓ / t := by exact_mod_cast Nat.cast_div_le
    have h1' : 100 * (d : ℝ) ≤ t := by exact_mod_cast (by omega : 100 * d ≤ t)
    have h2' : 100 ^ 3 * ((d : ℝ) * ℓ ^ 2) ≤ t ^ 3 := by exact_mod_cast h2
    have h100 : (100 : ℝ) ≤ t := by exact_mod_cast (by omega : 100 ≤ t)
    set u : ℝ := d * ℓ / t with hu
    have hu0 : 0 ≤ u := by positivity
    have hut : u * t = d * ℓ := by rw [hu]; field_simp
    have hu1 : 100 ^ 2 * u ≤ t := by
      refine le_of_mul_le_mul_right (a := (t : ℝ)) ?_ htR
      refine le_of_sq_le_sq ?_ (by positivity)
      calc (100 ^ 2 * u * t) ^ 2 = 100 ^ 4 * (u * t) ^ 2 := by ring
        _ = (100 * (d : ℝ)) * (100 ^ 3 * (d * ℓ ^ 2)) := by rw [hut]; ring
        _ ≤ t * t ^ 3 := by gcongr
        _ = (t * t) ^ 2 := by ring
    have hv : u * ℓ / t ≤ t / 100 ^ 3 := by
      rw [div_le_div_iff₀ htR (by norm_num)]
      refine le_of_mul_le_mul_right (a := (t : ℝ)) ?_ htR
      calc u * ℓ * 100 ^ 3 * t = 100 ^ 3 * (u * t * ℓ) := by ring
        _ = 100 ^ 3 * ((d : ℝ) * ℓ ^ 2) := by rw [hut]; ring
        _ ≤ _ := h2'.trans (le_of_eq (by ring))
    have key : (((ℓ + 2) / t : ℕ) + 1 : ℝ) * (((4 * d * ℓ / t : ℕ) : ℝ) + 52 * d + 2) ≤ t := by
      calc _ ≤ ((ℓ + 2) / t + 1 : ℝ) * (4 * d * ℓ / t + 52 * d + 2) := by gcongr
        _ = 4 * (u * ℓ / t) + 8 * (u / t) + 52 * u + 2 * (ℓ / t) + (104 * d + 4) / t + 4 * u +
            52 * d + 2 := by rw [hu]; field_simp; ring
        _ ≤ _ := by
          have b1 : u / t ≤ 1 := (div_le_one htR).mpr (by linarith)
          have b2 : (ℓ : ℝ) / t ≤ u := by
            rw [hu]; gcongr
            exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hd)
          have b3 : (104 * (d : ℝ) + 4) / t ≤ 2 := by rw [div_le_iff₀ htR]; linarith
          linarith
    have : ((ℓ + 2) / t + 1) * (4 * d * ℓ / t + 52 * d + 2) ≤ t := by exact_mod_cast key
    rw [mul_assoc]; omega
  · have f1 : t * (4 * d * ℓ / t + 52 * d) = t * (4 * d * ℓ / t) + 52 * (d * t) := by ring
    have f2 : 4 * d * (ℓ + 6 * t + 2) = 4 * d * ℓ + 24 * (d * t) + 8 * d := by ring
    have f3 : 4 * d * ℓ / t + 52 * d ≤ t * (4 * d * ℓ / t + 52 * d) := Nat.le_mul_of_pos_left _ ht
    rw [mul_assoc 2 t, f2]
    have f4 : 4 * d * ℓ / t ≤ t * (4 * d * ℓ / t) := Nat.le_mul_of_pos_left _ ht
    omega

/-- Integer parameters for the bound (B). -/
lemma exists_paramsB {d h n ℓ X t : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h) (hdh : d + 1 ≤ 2 ^ h)
    (hn : 1 ≤ n) (hℓ : n ≤ 2 ^ ℓ) (hℓ' : 2 ^ ℓ ≤ 2 * n) (h1 : 10 ^ 6 * (d * h ^ 3) ≤ t)
    (h2 : 10 ^ 12 * (h ^ 2 * (d * X)) ≤ t ^ 2) :
    ∃ g b G Y K k, ParamsB d h n ℓ X t g b G Y K k := by
  have hh3 : h ≤ h ^ 3 := Nat.le_self_pow (by norm_num) _
  have hdh3 : d * h ≤ d * h ^ 3 := Nat.mul_le_mul_left _ hh3
  have hdh1 : d ≤ d * h := Nat.le_mul_of_pos_right _ hh
  have hhd1 : h ≤ d * h := Nat.le_mul_of_pos_left _ hd
  have ht : 0 < t := by omega
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  set g := 92 * h with hg
  have hgt : 0 < g * t := by positivity
  have hL := groupLoss_le ht hh
  set L := groupLoss t h
  set K := (X + 3) / t + 1 with hK
  set k := (ℓ + 2) / (g * t) + 1 with hk
  set b := 8 * d * X / t + 430 * (d * h) with hb
  have e1 := Nat.div_add_mod (X + 3) t
  have e2 := Nat.mod_lt (X + 3) ht
  have e3 := Nat.div_add_mod (ℓ + 2) (g * t)
  have e4 := Nat.mod_lt (ℓ + 2) hgt
  have e5 := Nat.div_add_mod (8 * d * X) t
  have e6 := Nat.mod_lt (8 * d * X) ht
  have hth : t ≤ t * h := Nat.le_mul_of_pos_right _ hh
  have hdth : t * h ≤ d * (t * h) := Nat.le_mul_of_pos_left _ hd
  have hKt : K * t = t * ((X + 3) / t) + t := by rw [hK]; ring
  have hkt : k * g * t = g * t * ((ℓ + 2) / (g * t)) + g * t := by rw [hk]; ring
  have hLg : 2 * L ≤ g * t := by rw [hg]; linarith [hL]
  have hG : L * (K / g + 2) ≤ X + 2 + 93 * (t * h) := by
    have a1 : g * (K / g) ≤ K := Nat.mul_div_le _ _
    have a2 : 2 * (L * (K / g)) ≤ X + 3 + t := by
      calc 2 * (L * (K / g)) = 2 * L * (K / g) := by ring
        _ ≤ g * t * (K / g) := Nat.mul_le_mul_right _ hLg
        _ = g * (K / g) * t := by ring
        _ ≤ K * t := Nat.mul_le_mul_right _ a1
        _ ≤ _ := by rw [hKt]; omega
    rw [mul_add]; omega
  have hG' : X + L * (K / g + 2) + 6 * t + 2 ≤ 2 * X + 99 * (t * h) + 4 := by omega
  refine ⟨g, b, 2 * X + 99 * (t * h) + 4, 4 * d * (2 * X + 99 * (t * h) + 4) + 1, K, k,
    ⟨hd, hdh, ht, by omega, (by nlinarith : 1 ≤ 430 * (d * h)).trans (Nat.le_add_left _ _), ?_, ?_⟩, hh, hn, hℓ, ?_, by nlinarith,
    by rw [hKt]; omega, hLg, by rw [hkt]; linarith, ?_, hG', le_rfl⟩
  · have a2 : ((8 * d * X / t : ℕ) : ℝ) ≤ 8 * d * X / t := by exact_mod_cast Nat.cast_div_le
    have h1' : 10 ^ 6 * ((d : ℝ) * h ^ 3) ≤ t := by exact_mod_cast h1
    have h2' : 10 ^ 12 * ((h : ℝ) ^ 2 * (d * X)) ≤ t ^ 2 := by exact_mod_cast h2
    have key : (92 * h : ℝ) * (15 * h * ((8 * d * X / t : ℕ) + 430 * (d * h)) + 2) ≤ t := by
      have b1 : (h : ℝ) ^ 2 * (d * X) / t ≤ t / 10 ^ 12 := by
        rw [div_le_div_iff₀ htR (by norm_num)]; linarith
      have b2 : (h : ℝ) ≤ d * h ^ 3 := by exact_mod_cast hhd1.trans hdh3
      calc _ ≤ (92 * h : ℝ) * (15 * h * (8 * d * X / t + 430 * (d * h)) + 2) := by gcongr
        _ = 11040 * ((h : ℝ) ^ 2 * (d * X) / t) + 593400 * (d * h ^ 3) + 184 * h := by ring
        _ ≤ 11040 * (t / 10 ^ 12) + 593584 * (d * h ^ 3) := by linarith
        _ ≤ _ := by linarith
    rw [hg, hb]; exact_mod_cast key
  · have f1 : t * b = t * (8 * d * X / t) + 430 * (d * (t * h)) := by rw [hb]; ring
    have f2 : 4 * d * (2 * X + 99 * (t * h) + 4) = 8 * d * X + 396 * (d * (t * h)) + 16 * d := by
      ring
    have f3 : 15 * h * b ≤ t * b := Nat.mul_le_mul_right _ (by omega)
    have f4 : d * t ≤ d * (t * h) := Nat.mul_le_mul_left _ hth
    have f5 : d ≤ d * t := Nat.le_mul_of_pos_right _ ht
    rw [mul_assoc 2 t, f2]; omega
  · have : 2 ^ (h + 5) ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_add] at this; omega
  · have a1 : 2 * (L * k) ≤ ℓ + 2 + g * t := by
      calc 2 * (L * k) = 2 * L * k := by ring
        _ ≤ g * t * k := Nat.mul_le_mul_right _ hLg
        _ = k * g * t := by ring
        _ ≤ _ := by rw [hkt]; omega
    have a2 : g * t = 92 * (t * h) := by rw [hg]; ring
    have a3 : L * k + L + 20 * t + 1 + 1 ≤ ℓ + 200 * t * h := by
      rw [mul_assoc 200 t]; omega
    have a4 := Nat.pow_le_pow_right (n := 2) (by norm_num) a3
    rw [pow_succ, pow_add 2 ℓ] at a4
    have a5 := Nat.mul_le_mul_right (2 ^ (200 * t * h)) hℓ'
    rw [mul_assoc 2 n] at a5
    rw [Nat.mul_comm (2 ^ _) 2] at a4
    exact Nat.le_of_mul_le_mul_left (a4.trans a5) (by decide)

lemma clog_le_logb {n : ℕ} (hn : 1 ≤ n) : (Nat.clog 2 n : ℝ) ≤ Real.logb 2 (2 * n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
  have h : 2 ^ Nat.clog 2 n ≤ 2 * n := by
    rcases Nat.lt_or_ge 1 n with h | h
    · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
      have h2 := Nat.clog_pos (b := 2) (by norm_num) h
      obtain ⟨x, hx⟩ : ∃ x, Nat.clog 2 n = x + 1 := ⟨Nat.clog 2 n - 1, by omega⟩
      rw [hx] at h1 ⊢
      rw [Nat.pred_succ] at h1
      rw [pow_succ]; omega
    · obtain rfl : n = 1 := by omega
      simp
  exact_mod_cast h

variable {W : Type*} [Fintype W]

/-- The bound (B) for an integer exponent. -/
theorem ramsey_le_of_degree {H : SimpleGraph W} {d h X t : ℕ} (hH : DegenerateLE H d)
    (hX : ∀ v, #(nb H v univ) ≤ 2 ^ X) (hd : 1 ≤ d) (hh : 1 ≤ h) (hdh : d + 1 ≤ 2 ^ h)
    (hn : 1 ≤ Fintype.card W) (h1 : 10 ^ 6 * (d * h ^ 3) ≤ t)
    (h2 : 10 ^ 12 * (h ^ 2 * (d * X)) ≤ t ^ 2) :
    ramsey H ≤ Fintype.card W * 2 ^ (200 * t * h) := by
  have hℓ : 2 ^ Nat.clog 2 (Fintype.card W) ≤ 2 * Fintype.card W := by
    have h3 := clog_le_logb hn
    have hn' : (0 : ℝ) < Fintype.card W := by exact_mod_cast hn
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast] at h3
    exact_mod_cast h3
  obtain ⟨g, b, G, Y, K, k, hp⟩ := exists_paramsB hd hh hdh hn
    (Nat.le_pow_clog (by norm_num) _) hℓ h1 h2
  exact ramsey_le_manyGroups hH hX hp

lemma clog_pos_of_pos {d : ℕ} (hd : 1 ≤ d) : 1 ≤ Nat.clog 2 (d + 1) :=
  Nat.clog_pos (by norm_num) (by omega)

/-- A bound with a natural exponent, in real form. -/
lemma cast_le_rpow {r n e : ℕ} {x : ℝ} (h : r ≤ n * 2 ^ e) (hx : (e : ℝ) ≤ x) :
    (r : ℝ) ≤ n * 2 ^ x := by
  calc (r : ℝ) ≤ n * 2 ^ e := by exact_mod_cast h
    _ = n * (2 : ℝ) ^ (e : ℝ) := by rw [Real.rpow_natCast]
    _ ≤ _ := by gcongr; norm_num

/-- **The bound (A).** For a nonempty `d`-degenerate graph on `n` vertices, `d ≥ 1`, with
`h = ⌈log₂ (d + 1)⌉` and `L = log₂ (2n)`, the Ramsey number is at most
`n 2^(20200 (d h² + h (d L²)^(1/3)))`. -/
theorem ramsey_le_order [Nonempty W] {H : SimpleGraph W} {d : ℕ} (hd : 1 ≤ d)
    (hH : DegenerateLE H d) :
    (ramsey H : ℝ) ≤ Fintype.card W * (2 : ℝ) ^ (20200 * ((d : ℝ) * (Nat.clog 2 (d + 1) : ℝ) ^ 2 +
      Nat.clog 2 (d + 1) *
        ((d : ℝ) * Real.logb 2 (2 * Fintype.card W) ^ 2) ^ (1 / 3 : ℝ))) := by
  have hn : 1 ≤ Fintype.card W := Fintype.card_pos
  set n := Fintype.card W
  set h := Nat.clog 2 (d + 1)
  set ℓ := Nat.clog 2 n
  set L := Real.logb 2 (2 * n)
  have hh : 1 ≤ h := clog_pos_of_pos hd
  have hℓL : (ℓ : ℝ) ≤ L := clog_le_logb hn
  set y : ℝ := ((d : ℝ) * L ^ 2) ^ (1 / 3 : ℝ)
  have hy : 0 ≤ y := by positivity
  have hy3 : y ^ 3 = d * L ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  set t := ⌈100 * (d * h + y)⌉₊
  have ht1 : 100 * (d * h + y) ≤ t := Nat.le_ceil _
  have ht2 : (t : ℝ) < 100 * (d * h + y) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hdh : (1 : ℝ) ≤ d * h := by exact_mod_cast Nat.mul_pos hd hh
  obtain ⟨J, b, G, Y, hp⟩ := exists_paramsA (t := t) hd hh (Nat.le_pow_clog (by norm_num) _) hn
    (Nat.le_pow_clog (b := 2) (by norm_num) n) (by
      have : 100 * ((d : ℝ) * h) ≤ t := by linarith
      exact_mod_cast this) (by
      have h1 : 100 * y ≤ t := by nlinarith
      have h2 : 100 ^ 3 * ((d : ℝ) * ℓ ^ 2) ≤ t ^ 3 := by
        calc 100 ^ 3 * ((d : ℝ) * ℓ ^ 2) ≤ 100 ^ 3 * (d * L ^ 2) := by gcongr
          _ = (100 * y) ^ 3 := by rw [← hy3]; ring
          _ ≤ _ := by gcongr
      exact_mod_cast h2)
  refine cast_le_rpow (ramsey_le_oneGroup hH hp) ?_
  push_cast
  calc 200 * (t : ℝ) * h ≤ 200 * (101 * (d * h + y)) * h := by gcongr; linarith
    _ = _ := by ring

/-- **The bound (B).** For a nonempty `d`-degenerate graph on `n` vertices with maximum degree `Δ`,
`d ≥ 1`, with `h = ⌈log₂ (d + 1)⌉` and `X = log₂ (2Δ + 2)`, the Ramsey number is at most
`n 2^(201000000 (d h⁴ + h² √(d X)))`. -/
theorem ramsey_le_maxDegree [Nonempty W] {H : SimpleGraph W} {d : ℕ} (hd : 1 ≤ d)
    (hH : DegenerateLE H d) :
    (ramsey H : ℝ) ≤ Fintype.card W * (2 : ℝ) ^ (201000000 *
      ((d : ℝ) * (Nat.clog 2 (d + 1) : ℝ) ^ 4 + (Nat.clog 2 (d + 1) : ℝ) ^ 2 *
        √((d : ℝ) * Real.logb 2 (2 * H.maxDegree + 2)))) := by
  have hn : 1 ≤ Fintype.card W := Fintype.card_pos
  set Δ := H.maxDegree
  set h := Nat.clog 2 (d + 1)
  set ℓ := Nat.clog 2 (Δ + 1)
  have hh : 1 ≤ h := clog_pos_of_pos hd
  have hℓL : (ℓ : ℝ) ≤ Real.logb 2 (2 * Δ + 2) := by
    have := clog_le_logb (Nat.succ_pos Δ)
    push_cast at this; rwa [show 2 * ((Δ : ℝ) + 1) = 2 * Δ + 2 by ring] at this
  set L := Real.logb 2 (2 * Δ + 2)
  have hL0 : 0 ≤ L := (Nat.cast_nonneg _).trans hℓL
  set y : ℝ := √((d : ℝ) * L)
  have hy : 0 ≤ y := by positivity
  have hy2 : y ^ 2 = d * L := Real.sq_sqrt (by positivity)
  set t := ⌈10 ^ 6 * ((d : ℝ) * h ^ 3 + h * y)⌉₊
  have ht1 : 10 ^ 6 * ((d : ℝ) * h ^ 3 + h * y) ≤ t := Nat.le_ceil _
  have ht2 : (t : ℝ) < 10 ^ 6 * ((d : ℝ) * h ^ 3 + h * y) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hdh : (1 : ℝ) ≤ d * h ^ 3 := by exact_mod_cast Nat.mul_pos hd (Nat.pow_pos hh)
  have hhy : 0 ≤ (h : ℝ) * y := by positivity
  refine cast_le_rpow (ramsey_le_of_degree (X := ℓ) (t := t) hH (fun v => ?_) hd hh
    (Nat.le_pow_clog (by norm_num) _) hn ?_ ?_) ?_
  · refine le_trans ?_ (Nat.le_pow_clog (b := 2) (by norm_num) (Δ + 1))
    refine le_trans (le_of_eq ?_) ((H.degree_le_maxDegree v).trans (Nat.le_succ _))
    rw [← card_neighborFinset_eq_degree]
    congr 1; ext w; simp [mem_nb]
  · have : 10 ^ 6 * ((d : ℝ) * h ^ 3) ≤ t := by linarith
    exact_mod_cast this
  · have h1 : 10 ^ 6 * (h * y) ≤ t := by linarith
    have h2 : 10 ^ 12 * ((h : ℝ) ^ 2 * (d * ℓ)) ≤ t ^ 2 := by
      calc 10 ^ 12 * ((h : ℝ) ^ 2 * (d * ℓ)) ≤ 10 ^ 12 * ((h : ℝ) ^ 2 * (d * L)) := by gcongr
        _ = (10 ^ 6 * (h * y)) ^ 2 := by rw [← hy2]; ring
        _ ≤ _ := by gcongr
    exact_mod_cast h2
  · push_cast
    calc 200 * (t : ℝ) * h ≤ 200 * (1005000 * (d * h ^ 3 + h * y)) * h := by gcongr; linarith
      _ = _ := by ring

end

end SudakovDegenerateRamsey
