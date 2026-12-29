import Conjectures.CameronBiplaneExtremal.Construction
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Bertrand

/-!
# The number of blocks

The parameters of `construction` are chosen as in the written proof: `k = ⌊r^{1/4}⌋`, `M = k³`
labels for the blocks of type 2, `J = ⌈r^{3.9}⌉` labels for the blocks of type 3 and a prime `l`
between `√r` and `4 √r`. All estimates are written in the variable `x = r^{1/20}`.
-/

namespace CameronBiplaneExtremal

open Real

/-- For large `r` there are `O(r^{3.75})` blocks of type 2, in the variable `x = r^{1/20}`. -/
lemma bound_two {x r k c₂ : ℝ} (hx : 1 ≤ x) (hr : r = x ^ 20) (hk : x ^ 5 / 2 ≤ k)
    (hk' : k ≤ x ^ 5)
    (h : (k ^ 3) ^ 2 * k * c₂ ≤ r * ((k ^ 3) ^ 2 * (r ^ 2 * (r + 1) + k * (r ^ 2 * k ^ 3))
      + k * (4 * (r ^ 2) ^ 2)) + (k ^ 3) ^ 2 * k * (2 * r ^ 2)) : c₂ ≤ 263 * x ^ 75 := by
  have hx0 : 0 < x := by linarith
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hk7 : 0 < (k ^ 3) ^ 2 * k := by positivity
  have e : r * ((k ^ 3) ^ 2 * (r ^ 2 * (r + 1) + k * (r ^ 2 * k ^ 3)) + k * (4 * (r ^ 2) ^ 2))
      + (k ^ 3) ^ 2 * k * (2 * r ^ 2)
      = (k ^ 3) ^ 2 * k * (r ^ 3 * (r + 1) / k + r ^ 3 * k ^ 3 + 4 * r ^ 5 / k ^ 6 + 2 * r ^ 2) := by
    field_simp
  rw [e] at h
  have h1 := le_of_mul_le_mul_left h hk7
  refine h1.trans ?_
  have hp : ∀ a b : ℕ, a ≤ b → x ^ a ≤ x ^ b := fun a b hab => pow_le_pow_right₀ hx hab
  have t1 : r ^ 3 * (r + 1) / k ≤ 4 * x ^ 75 := by
    rw [div_le_iff₀ hk0]
    have : (1 : ℝ) ≤ x ^ 20 := one_le_pow₀ hx
    calc r ^ 3 * (r + 1) ≤ (x ^ 20) ^ 3 * (x ^ 20 + x ^ 20) := by rw [hr]; gcongr
      _ = 4 * x ^ 75 * (x ^ 5 / 2) := by ring
      _ ≤ _ := by gcongr
  have t2 : r ^ 3 * k ^ 3 ≤ x ^ 75 := by
    calc r ^ 3 * k ^ 3 ≤ (x ^ 20) ^ 3 * (x ^ 5) ^ 3 := by rw [hr]; gcongr
      _ = _ := by ring
  have t3 : 4 * r ^ 5 / k ^ 6 ≤ 256 * x ^ 75 := by
    rw [div_le_iff₀ (by positivity)]
    calc 4 * r ^ 5 = 256 * x ^ 70 * (x ^ 5 / 2) ^ 6 := by rw [hr]; ring
      _ ≤ 256 * x ^ 75 * k ^ 6 := by gcongr; norm_num
  have t4 : 2 * r ^ 2 ≤ 2 * x ^ 75 := by
    have := hp 40 75 (by norm_num)
    calc 2 * r ^ 2 = 2 * x ^ 40 := by rw [hr]; ring
      _ ≤ _ := by gcongr
  linarith

/-- For large `r` there are `O(r^{3.9})` blocks of type 3, in the variable `x = r^{1/20}`. -/
lemma bound_three {x r J l L g N c₂ c₃ : ℝ} (hx : 1 ≤ x) (hr : r = x ^ 20) (hJ : x ^ 78 ≤ J)
    (hJ' : J ≤ 2 * x ^ 78) (hl0 : 0 ≤ l) (hl : l ≤ L * x ^ 10) (hL : 0 ≤ L) (hg0 : 0 ≤ g)
    (hg : g ≤ r ^ 2) (hN0 : 0 ≤ N) (hN : N ≤ r ^ 4) (hc₂ : c₂ ≤ 263 * x ^ 75)
    (h : J ^ 2 * c₃ ≤ J ^ 3 + J * ((r ^ 2 + 1) * (g * l) ^ 2)
      + ((N + c₂) * (r ^ 2 * l) ^ 3 + (N * l ^ 2) ^ 2)) :
    c₃ ≤ (2 + 2 * L ^ 2 + 264 * L ^ 3 + L ^ 4) * x ^ 78 := by
  have hx0 : 0 < x := by linarith
  have hJ0 : 0 < J := lt_of_lt_of_le (by positivity) hJ
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hp : ∀ a b : ℕ, a ≤ b → x ^ a ≤ x ^ b := fun a b hab => pow_le_pow_right₀ hx hab
  have hJ2 : (x ^ 78) ^ 2 ≤ J ^ 2 := by gcongr
  refine le_of_mul_le_mul_left (h.trans ?_) (show 0 < J ^ 2 by positivity)
  have t1 : J ^ 3 ≤ J ^ 2 * (2 * x ^ 78) := by
    calc J ^ 3 = J ^ 2 * J := by ring
      _ ≤ _ := by gcongr
  have t2 : J * ((r ^ 2 + 1) * (g * l) ^ 2) ≤ J ^ 2 * (2 * L ^ 2 * x ^ 78) := by
    have h1 : (r ^ 2 + 1) * (g * l) ^ 2 ≤ J * (2 * L ^ 2 * x ^ 78) := by
      have : (1 : ℝ) ≤ x ^ 40 := one_le_pow₀ hx
      calc (r ^ 2 + 1) * (g * l) ^ 2
          ≤ (x ^ 40 + x ^ 40) * (x ^ 40 * (L * x ^ 10)) ^ 2 := by
            have hr2 : r ^ 2 = x ^ 40 := by rw [hr]; ring
            rw [hr2] at hg ⊢
            gcongr
        _ = 2 * L ^ 2 * x ^ 140 := by ring
        _ ≤ 2 * L ^ 2 * x ^ 156 := by gcongr; norm_num
        _ = x ^ 78 * (2 * L ^ 2 * x ^ 78) := by ring
        _ ≤ _ := by gcongr
    calc _ ≤ J * (J * (2 * L ^ 2 * x ^ 78)) := by gcongr
      _ = _ := by ring
  have t3 : (N + c₂) * (r ^ 2 * l) ^ 3 ≤ J ^ 2 * (264 * L ^ 3 * x ^ 78) := by
    have h1 : N + c₂ ≤ 264 * x ^ 80 := by
      have := hp 75 80 (by norm_num)
      have h2 : r ^ 4 = x ^ 80 := by rw [hr]; ring
      linarith
    calc _ ≤ (264 * x ^ 80) * ((x ^ 20) ^ 2 * (L * x ^ 10)) ^ 3 := by rw [← hr]; gcongr
      _ = 264 * L ^ 3 * x ^ 230 := by ring
      _ ≤ 264 * L ^ 3 * x ^ 234 := by gcongr; norm_num
      _ = (x ^ 78) ^ 2 * (264 * L ^ 3 * x ^ 78) := by ring
      _ ≤ _ := by gcongr
  have t4 : (N * l ^ 2) ^ 2 ≤ J ^ 2 * (L ^ 4 * x ^ 78) := by
    calc _ ≤ ((x ^ 20) ^ 4 * (L * x ^ 10) ^ 2) ^ 2 := by rw [← hr]; gcongr
      _ = L ^ 4 * x ^ 200 := by ring
      _ ≤ L ^ 4 * x ^ 234 := by gcongr; norm_num
      _ = (x ^ 78) ^ 2 * (L ^ 4 * x ^ 78) := by ring
      _ ≤ _ := by gcongr
  calc _ ≤ J ^ 2 * (2 * x ^ 78) + J ^ 2 * (2 * L ^ 2 * x ^ 78)
        + (J ^ 2 * (264 * L ^ 3 * x ^ 78) + J ^ 2 * (L ^ 4 * x ^ 78)) := by gcongr
    _ = _ := by ring

/-- **The upper bound before the choice of `r`.** For every `lam ≥ 2` there is a constant `C` such
that for all large primes `r ≡ 1 (mod lam)`, with `N = (r⁴ - 1) / lam` points and `q`-classes of
`g = (r² - 1) / lam` points, there is a system on `n` points with at most `N + C r^{3.9}` blocks,
where `n ≥ N / 2` and `N - n = e g + f` with `e + f + lam < r²`. -/
theorem upper_bound {lam : ℕ} (hlam : 2 ≤ lam) :
    ∃ (C : ℝ) (r₀ : ℕ), 0 ≤ C ∧ ∀ r : ℕ, r₀ ≤ r → r.Prime → lam ∣ r - 1 →
      ∀ g N : ℕ, g * lam = r ^ 2 - 1 → N * lam = r ^ 4 - 1 →
      ∀ n e f : ℕ, N = n + (e * g + f) → e + f + lam < r ^ 2 → N ≤ 2 * n →
        ∃ 𝓑 : Finset (Finset (Fin n)), IsSystem lam 𝓑 ∧
          (𝓑.card : ℝ) ≤ N + C * (r : ℝ) ^ (39 / 10 : ℝ) := by
  set L : ℝ := 8 * lam
  set C₃ : ℝ := 2 + 2 * L ^ 2 + 264 * L ^ 3 + L ^ 4
  have hlamR : (2 : ℝ) ≤ lam := by exact_mod_cast hlam
  have hL : 0 ≤ L := by positivity
  have hC₃ : 0 ≤ C₃ := by positivity
  set X : ℝ := 4 * lam * (C₃ + lam + 2) + lam ^ 3 + 2
  have hX2 : 2 ≤ X := by
    have : 0 ≤ 4 * lam * (C₃ + lam + 2) + (lam : ℝ) ^ 3 := by positivity
    simp only [X]; linarith
  refine ⟨263 + C₃, ⌈X ^ 20⌉₊, by positivity, ?_⟩
  intro r hr₀ hr hdvd g N hg hN n e f hn hef hN2
  set x : ℝ := (r : ℝ) ^ (1 / 20 : ℝ)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hxr : (r : ℝ) = x ^ 20 := by
    rw [← rpow_natCast, ← rpow_mul hr0]; norm_num
  have hXx : X ≤ x := by
    have h1 : X ^ 20 ≤ x ^ 20 := by rw [← hxr]; exact (Nat.le_ceil _).trans (by exact_mod_cast hr₀)
    exact le_of_pow_le_pow_left₀ (by norm_num) (rpow_nonneg hr0 _) h1
  have hx2 : 2 ≤ x := hX2.trans hXx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hp : ∀ a b : ℕ, a ≤ b → x ^ a ≤ x ^ b := fun a b hab => pow_le_pow_right₀ hx1 hab
  have hself : ∀ a : ℕ, a ≠ 0 → x ≤ x ^ a := fun a ha => le_self_pow₀ hx1 ha
  have hx3 : (lam : ℝ) ^ 3 + 2 ≤ x := by
    refine le_trans ?_ hXx
    have : 0 ≤ 4 * lam * (C₃ + lam + 2) := by positivity
    simp only [X]; linarith
  have hlam3 : (lam : ℝ) ≤ (lam : ℝ) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  -- the part size
  set k : ℕ := ⌊x ^ 5⌋₊
  have hx5 : 2 ≤ x ^ 5 := hx2.trans (hself 5 (by norm_num))
  have hk' : (k : ℝ) ≤ x ^ 5 := Nat.floor_le (by positivity)
  have hk : x ^ 5 / 2 ≤ k := by
    have := Nat.lt_floor_add_one (x ^ 5)
    linarith
  have hk0 : 0 < k := by
    have : (0 : ℝ) < k := by linarith
    exact_mod_cast this
  -- the prime for the traces
  set m : ℕ := Nat.sqrt r + 1
  obtain ⟨l, hl, hml, hl2⟩ := Nat.exists_prime_lt_and_le_two_mul m (Nat.succ_ne_zero _)
  have hsq : ((Nat.sqrt r : ℕ) : ℝ) ≤ x ^ 10 := by
    have h1 : ((Nat.sqrt r : ℕ) : ℝ) ^ 2 ≤ r := by exact_mod_cast Nat.sqrt_le' r
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) (h1.trans_eq ?_)
    rw [hxr]; ring
  have hx10 : 1 ≤ x ^ 10 := one_le_pow₀ hx1
  have hlx : (l : ℝ) ≤ 4 * x ^ 10 := by
    have h1 : (l : ℝ) ≤ 2 * ((Nat.sqrt r : ℕ) + 1) := by exact_mod_cast hl2
    linarith
  have hrl2 : r ≤ l ^ 2 := by
    have h1 : r < m ^ 2 := Nat.lt_succ_sqrt' r
    exact h1.le.trans (Nat.pow_le_pow_left hml.le 2)
  have hlaml : lam < l := by
    have h1 : ((lam : ℕ) : ℝ) ^ 2 < (l : ℝ) ^ 2 := by
      have h2 : (r : ℝ) ≤ (l : ℝ) ^ 2 := by exact_mod_cast hrl2
      refine lt_of_lt_of_le ?_ h2
      rw [hxr]
      have h3 : (lam : ℝ) < x := by linarith
      calc (lam : ℝ) ^ 2 < x ^ 2 := by gcongr
        _ ≤ x ^ 20 := hp 2 20 (by norm_num)
    exact_mod_cast lt_of_pow_lt_pow_left₀ 2 (by positivity) h1
  -- the labels for type 3
  set J : ℕ := ⌈x ^ 78⌉₊
  have hJ : x ^ 78 ≤ J := Nat.le_ceil _
  have hx78 : 1 ≤ x ^ 78 := one_le_pow₀ hx1
  have hJ' : (J : ℝ) ≤ 2 * x ^ 78 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ x ^ 78 by positivity)
    linarith
  have hJ0 : 0 < J := Nat.ceil_pos.2 (by positivity)
  have hr1 : 1 ≤ r := hr.one_lt.le
  have hrx : x ≤ r := by rw [hxr]; exact hself 20 (by norm_num)
  have hrl : lam + 1 < r := by
    have : (lam : ℝ) + 1 < r := by linarith
    exact_mod_cast this
  have hr3 : 3 < r := by omega
  have hkr : k ≤ r := by
    have : (k : ℝ) ≤ r := by rw [hxr]; exact hk'.trans (hp 5 20 (by norm_num))
    exact_mod_cast this
  have hk5 : lam ^ 3 * k ^ 2 < r - 1 := by
    have h1 : (lam : ℝ) ^ 3 * (k : ℝ) ^ 2 + 1 < r := by
      calc (lam : ℝ) ^ 3 * (k : ℝ) ^ 2 + 1 ≤ (lam : ℝ) ^ 3 * (x ^ 5) ^ 2 + x ^ 10 := by gcongr
        _ = ((lam : ℝ) ^ 3 + 1) * x ^ 10 := by ring
        _ < x ^ 10 * x ^ 10 := by
            have := hself 10 (by norm_num)
            gcongr
            linarith
        _ = r := by rw [hxr]; ring
    have h2 : lam ^ 3 * k ^ 2 + 1 < r := by exact_mod_cast h1
    omega
  obtain ⟨c₂, c₃, h₂, h₃, hsys⟩ := construction (J := J) hr hlam hdvd hg hN hk0 hkr
    (M := k ^ 3) (by positivity) hJ0 hk5 hr3 hrl hl hlaml hrl2
  have b₂ : (c₂ : ℝ) ≤ 263 * x ^ 75 :=
    bound_two (r := r) (k := k) hx1 hxr hk hk' (by exact_mod_cast h₂)
  have hgr : g ≤ r ^ 2 := by
    calc g ≤ g * lam := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ _ := by omega
  have hNr : N ≤ r ^ 4 := by
    calc N ≤ N * lam := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ _ := by omega
  have b₃ : (c₃ : ℝ) ≤ C₃ * x ^ 78 :=
    bound_three (r := r) (J := J) (l := 2 * lam * l) (L := L) (g := g) (N := N) (c₂ := c₂) hx1 hxr
      hJ hJ' (by positivity) (by
        calc 2 * (lam : ℝ) * l ≤ 2 * lam * (4 * x ^ 10) := by gcongr
          _ = L * x ^ 10 := by simp only [L]; ring) hL (by positivity) (by exact_mod_cast hgr)
      (by positivity) (by exact_mod_cast hNr) b₂ (by exact_mod_cast h₃)
  -- there are more points than blocks of type 3
  have hs : c₃ + lam + 2 ≤ n := by
    have h1 : (r : ℝ) ^ 4 = N * lam + 1 := by
      have : N * lam + 1 = r ^ 4 := by
        have := Nat.one_le_pow 4 r hr1
        omega
      exact_mod_cast this.symm
    have h2 : (N : ℝ) ≤ 2 * n := by exact_mod_cast hN2
    have h3 : x ^ 80 ≤ 4 * lam * n := by
      have h4 : x ^ 80 = N * lam + 1 := by rw [← h1, hxr]; ring
      have h5 : 2 ≤ x ^ 80 := hx2.trans (hself 80 (by norm_num))
      nlinarith
    have h4 : 4 * lam * (C₃ * x ^ 78 + lam + 2) ≤ x ^ 80 := by
      calc 4 * lam * (C₃ * x ^ 78 + lam + 2)
          ≤ 4 * lam * (C₃ * x ^ 78 + lam * x ^ 78 + 2 * x ^ 78) := by
            gcongr
            · exact le_mul_of_one_le_right (by positivity) hx78
            · linarith
        _ = 4 * lam * (C₃ + lam + 2) * x ^ 78 := by ring
        _ ≤ x * x ^ 78 := by
            gcongr
            refine le_trans ?_ hXx
            have : 0 ≤ (lam : ℝ) ^ 3 := by positivity
            simp only [X]; linarith
        _ = x ^ 79 := by ring
        _ ≤ x ^ 80 := hp 79 80 (by norm_num)
    have h5 := le_of_mul_le_mul_left (h4.trans h3) (by positivity)
    have h6 : (c₃ : ℝ) + lam + 2 ≤ n := by linarith
    exact_mod_cast h6
  obtain ⟨𝓑, hB, hBc⟩ := hsys n e f hn hef hs
  refine ⟨𝓑, hB, ?_⟩
  have h1 : (𝓑.card : ℝ) ≤ N + (c₂ + c₃) := by exact_mod_cast hBc
  have h2 : (r : ℝ) ^ (39 / 10 : ℝ) = x ^ 78 := by
    rw [← rpow_natCast, ← rpow_mul hr0]; norm_num
  rw [h2]
  have := hp 75 78 (by norm_num)
  linarith

end CameronBiplaneExtremal
