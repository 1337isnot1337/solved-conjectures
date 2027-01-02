import Conjectures.Erdos84CycleSets.Count
import Conjectures.Erdos84CycleSets.DepthSum
import Conjectures.Erdos84CycleSets.LowerBound
import Conjectures.Erdos84CycleSets.Scales
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Hamilton cycles with extra edges

The theorem of `WEIGHT.md` and its sharpness.
-/

set_option linter.style.header false

open Finset Filter SimpleGraph

namespace Erdos84CycleSets

/-! ### Chords of a Hamilton cycle -/

/-- A Hamiltonian graph with at least `n + p` edges has `p` chords on a rim of length `n`. -/
lemma exists_chords {n p : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} (hG : G.IsHamiltonian)
    (hp : n + p ≤ G.edgeSet.ncard) : ∃ (c : ℕ → Fin n) (F : Finset (ℕ × ℕ)),
      #F = p ∧ Links G c n 1 (fun _ => c 1) F := by
  classical
  obtain ⟨v, r, hr⟩ := hG (by rw [Fintype.card_fin]; omega)
  have hlen : r.length = n := by rw [hr.length_eq, Fintype.card_fin]
  have hrim := exists_rim hr.isCycle
  rw [hlen] at hrim
  set c := r.getVert with hc
  have h3 := hrim.three_le
  set F := ((Icc 1 n) ×ˢ (Icc 1 n)).filter fun p =>
    p.1 + 1 < p.2 ∧ p.2 + 2 ≤ p.1 + n ∧ G.Adj (c p.1) (c p.2) with hF
  have hsurj : ∀ x, ∃ i, 1 ≤ i ∧ i ≤ n ∧ c i = x := by
    intro x
    have h1 := surjOn_of_injOn_of_card_le (s := Icc 1 n) (t := univ) c (fun _ _ => mem_univ _)
      (by simpa using hrim.inj) (by simp)
    obtain ⟨i, hi, h2⟩ := h1 (mem_coe.2 (mem_univ x))
    rw [coe_Icc, Set.mem_Icc] at hi
    exact ⟨i, hi.1, hi.2, h2⟩
  have hedge : G.edgeSet ⊆ (((Icc 1 (n - 1)).image fun i => s(c i, c (i + 1))) ∪ {s(c n, c 1)} ∪
      F.image fun p => s(c p.1, c p.2) : Finset (Sym2 (Fin n))) := by
    have key : ∀ i j, 1 ≤ i → j ≤ n → i < j → G.Adj (c i) (c j) → s(c i, c j) ∈
        ((Icc 1 (n - 1)).image fun i => s(c i, c (i + 1))) ∪ {s(c n, c 1)} ∪
          F.image fun p => s(c p.1, c p.2) := by
      intro i j h1 h2 h4 h5
      simp only [mem_union, mem_singleton, mem_image]
      by_cases h6 : j = i + 1
      · subst h6
        exact .inl (.inl ⟨i, by rw [mem_Icc]; omega, rfl⟩)
      by_cases h7 : i = 1 ∧ j = n
      · rw [h7.1, h7.2]; exact .inl (.inr Sym2.eq_swap)
      · exact .inr ⟨(i, j), mem_filter.2 ⟨mem_product.2 ⟨mem_Icc.2 ⟨h1, by omega⟩,
          mem_Icc.2 ⟨by omega, h2⟩⟩, by simp only; omega, by simp only; omega, h5⟩, rfl⟩
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeSet] at he
      obtain ⟨i, h1, h2, rfl⟩ := hsurj x
      obtain ⟨j, h4, h5, rfl⟩ := hsurj y
      rw [mem_coe]
      rcases lt_trichotomy i j with h | rfl | h
      · exact key i j h1 h5 h he
      · exact absurd rfl he.ne
      · rw [Sym2.eq_swap (a := c i)]; exact key j i h4 h2 h he.symm
  have hcard : p ≤ #F := by
    have h1 := Set.ncard_le_ncard hedge (finite_toSet _)
    rw [Set.ncard_coe_finset] at h1
    have h2 := h1.trans ((card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans
      (add_le_add card_image_le le_rfl)) card_image_le))
    rw [Nat.card_Icc, card_singleton] at h2
    omega
  obtain ⟨F', hF', hF'c⟩ := exists_subset_card_eq hcard
  have hm : ∀ p ∈ F', (1 ≤ p.1 ∧ p.2 ≤ n) ∧ p.1 + 1 < p.2 ∧ p.2 + 2 ≤ p.1 + n ∧
      G.Adj (c p.1) (c p.2) := fun p hp => by
    obtain ⟨h1, h2⟩ := mem_filter.1 (hF' hp)
    rw [mem_product, mem_Icc, mem_Icc] at h1
    exact ⟨⟨h1.1.1, h1.2.2⟩, h2⟩
  exact ⟨c, F', hF'c, ⟨hrim, .inl rfl, fun p hp => (hm p hp).1.1, fun p hp => (hm p hp).2.1,
    fun p hp => (hm p hp).1.2, fun p hp => by have := (hm p hp).2.2.1; omega,
    fun _ p hp => (hm p hp).2.2.2, fun h => absurd h (by norm_num),
    fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩⟩

/-! ### Estimates -/

/-- Few sets have a short description. -/
private lemma description_bits {n q L : ℕ} (hL : 100 ≤ L) (hq : 2000 * L ^ 4 ≤ q)
    (hn : n + 1 ≤ 2 ^ (2 * L)) :
    ((n + 1 : ℝ) ^ (3 * (q / (100 * L)) + 1) + (n + 1 : ℝ) ^ (2 * ⌈3 * √(q : ℝ)⌉₊ + 1)) ≤
      2 ^ ((q : ℝ) / 2) := by
  have hL' : (100 : ℝ) ≤ L := by exact_mod_cast hL
  have hq' : 2000 * (L : ℝ) ^ 4 ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hL2 : 100 * (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  have hL4 : (L : ℝ) ≤ (L : ℝ) ^ 4 := by
    calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hbits : ∀ e : ℕ, 2 * L * e + 1 ≤ (q : ℝ) / 2 →
      ((n + 1) ^ e : ℝ) ≤ 2 ^ ((q : ℝ) / 2) / 2 := by
    intro e he
    rw [le_div_iff₀ (by norm_num)]
    have h5 : (n + 1) ^ e * 2 ≤ 2 ^ (2 * L * e + 1) := by
      rw [pow_succ, pow_mul]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn _)
    calc ((n + 1) ^ e * 2 : ℝ) ≤ (2 : ℝ) ^ (2 * L * e + 1 : ℕ) := by exact_mod_cast h5
      _ = 2 ^ ((2 * L * e + 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; exact he)
  have e1 := hbits (3 * (q / (100 * L)) + 1) (by
    have h6 : ((q / (100 * L) : ℕ) : ℝ) ≤ q / (100 * L) := by exact_mod_cast Nat.cast_div_le
    have h7 : (L : ℝ) * (q / (100 * L)) = q / 100 := by field_simp
    have h9 := mul_le_mul_of_nonneg_left h6 (by linarith : (0 : ℝ) ≤ L)
    push_cast
    nlinarith)
  have e2 := hbits (2 * ⌈3 * √(q : ℝ)⌉₊ + 1) (by
    set y := √(q : ℝ) with hy
    have hy2 : y ^ 2 = q := Real.sq_sqrt hq0
    have hy0 : 0 ≤ y := Real.sqrt_nonneg _
    have hc : (⌈3 * y⌉₊ : ℝ) ≤ 3 * y + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hyl : 44 * (L : ℝ) ^ 2 ≤ y := by
      refine Real.le_sqrt_of_sq_le (le_trans ?_ hq')
      have h7 : 0 ≤ (L : ℝ) ^ 4 := by positivity
      nlinarith
    have hyl' : 100 * (L : ℝ) ≤ y := by nlinarith
    have h8 := mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ L)
    have h9 := mul_le_mul_of_nonneg_right hyl' hy0
    push_cast
    nlinarith)
  linarith

/-- Powers of logarithms up to the fourth are small compared with `√p` if `p ≥ x ^ 9`. -/
private lemma eventually_log_le (C : ℝ) : ∀ᶠ p : ℕ in atTop, ∀ x : ℝ, 0 ≤ x → x ^ 9 ≤ p →
    (Nat.log 2 p + 1 : ℕ) * (C * x ^ 4) ≤ √(p : ℝ) := by
  wlog hC : 0 < C generalizing C
  · filter_upwards [this 1 one_pos] with p hp x hx hxp
    refine le_trans ?_ (hp x hx hxp)
    have h1 : 0 ≤ x ^ 4 := by positivity
    gcongr
    linarith
  have h1 := ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 18 by norm_num)).comp_tendsto
    tendsto_natCast_atTop_atTop).def (show 0 < 1 / (4 * C) by positivity)
  filter_upwards [h1, eventually_ge_atTop 2] with p h1 hp2 x hx hxp
  have hp0 : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hlog2 : 1 / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at this ⊢; exact this
  have hlogp : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp0
  have h2 : ((Nat.log 2 p + 1 : ℕ) : ℝ) ≤ 4 * Real.log p := by
    have h3 : ((Nat.log 2 p : ℕ) : ℝ) ≤ Real.log p / Real.log 2 := by
      rw [le_div_iff₀ (by linarith), ← Real.log_pow]
      refine Real.log_le_log (by positivity) ?_
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h4 : Real.log p / Real.log 2 ≤ 2 * Real.log p := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    push_cast; linarith
  simp only [Function.comp_apply, Real.norm_eq_abs] at h1
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by positivity)] at h1
  have h5 : x ^ 4 ≤ (p : ℝ) ^ (4 / 9 : ℝ) := by
    calc x ^ 4 = (x ^ 9) ^ (4 / 9 : ℝ) := by
          rw [← Real.rpow_natCast x 9, ← Real.rpow_mul hx, ← Real.rpow_natCast x 4]; norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hxp (by norm_num)
  calc (Nat.log 2 p + 1 : ℕ) * (C * x ^ 4)
      ≤ 4 * (1 / (4 * C) * (p : ℝ) ^ (1 / 18 : ℝ)) * (C * (p : ℝ) ^ (4 / 9 : ℝ)) := by
        gcongr; linarith
    _ = (p : ℝ) ^ (1 / 18 : ℝ) * (p : ℝ) ^ (4 / 9 : ℝ) := by field_simp
    _ = √(p : ℝ) := by
        rw [← Real.rpow_add (by linarith), Real.sqrt_eq_rpow]; norm_num

/-- **The weighted covering theorem** (`WEIGHT.md`). There is an absolute constant `η > 0` such that
for all sufficiently large `n` and all integers `p ≥ (log₂ n) ^ 9` there is a family `𝓕` of subsets
of `{3, …, n}` with `∑ 2 ^ (-|S|) ≤ 2 ^ (-η √p)` such that the set of cycle lengths of every
Hamiltonian graph on `n` vertices with at least `n + p` edges contains a member of `𝓕`. -/
theorem weighted_cover : ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, Real.logb 2 n ^ 9 ≤ p →
    ∃ 𝓕 : Finset (Finset ℕ), (∀ S ∈ 𝓕, S ⊆ Icc 3 n) ∧
      ∑ S ∈ 𝓕, (1 / 2 : ℝ) ^ #S ≤ 2 ^ (-(η * √(p : ℝ))) ∧
      ∀ G : SimpleGraph (Fin n), G.IsHamiltonian → n + p ≤ G.edgeSet.ncard →
        ∃ S ∈ 𝓕, (S : Set ℕ) ⊆ cycleLengths G := by
  classical
  obtain ⟨A, hA, hlinks⟩ := exists_links_bound
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 1 / (4 * A + 1) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hκA : κ * (4 * A + 1) = 1 := by rw [hκ]; field_simp
  have hκ1 : κ ≤ 1 := by nlinarith
  refine ⟨κ / 4, by linarith, ?_⟩
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.1 (eventually_log_le (10 ^ 18 / κ))
  filter_upwards [tendsto_clog.eventually_ge_atTop 100, eventually_ge_atTop 2,
    (tendsto_pow_atTop (α := ℝ) (show 9 ≠ 0 by norm_num)).comp
      ((Real.tendsto_logb_atTop (b := 2) (by norm_num)).comp tendsto_natCast_atTop_atTop)
      |>.eventually_ge_atTop (p₀ : ℝ)] with n hL hn2 hnp
  intro p hp
  simp only [Function.comp_apply] at hnp
  have hpp₀ : p₀ ≤ p := by exact_mod_cast hnp.trans hp
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.logb 2 n := ⟨_, rfl⟩
  rw [← hx] at hp
  set L := Nat.clog 2 n with hLdef
  have hL' : (100 : ℝ) ≤ L := by exact_mod_cast hL
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hLx : (L : ℝ) ≤ 2 * x := by
    have h1 : 2 ^ (L - 1) < n := Nat.pow_pred_clog_lt_self (by norm_num) hn2
    have h2 : ((L - 1 : ℕ) : ℝ) ≤ x := by
      rw [hx, Real.le_logb_iff_rpow_le (by norm_num) hn0, Real.rpow_natCast]
      exact_mod_cast h1.le
    rw [Nat.cast_sub (by omega)] at h2
    push_cast at h2
    linarith
  have hx0 : 0 ≤ x := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √(p : ℝ) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have hs2 : s ^ 2 = p := by rw [hs]; exact Real.sq_sqrt (Nat.cast_nonneg p)
  have hlog := hp₀ p hpp₀ x hx0 hp
  rw [← hs] at hlog ⊢
  have hL4 : (L : ℝ) ^ 4 ≤ 16 * x ^ 4 := by
    calc (L : ℝ) ^ 4 ≤ (2 * x) ^ 4 := by gcongr
      _ = _ := by ring
  -- the logarithmic factors are negligible
  have hlog' : ((Nat.log 2 p + 1 : ℕ) : ℝ) * (10 ^ 16 * (L : ℝ) ^ 4) ≤ κ * s := by
    have h1 := mul_le_mul_of_nonneg_left hlog hκ0.le
    have h2 : κ * ((Nat.log 2 p + 1 : ℕ) * (10 ^ 18 / κ * x ^ 4)) =
        (Nat.log 2 p + 1 : ℕ) * (10 ^ 18 * x ^ 4) := by field_simp
    rw [h2] at h1
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) h1
    have h3 : 0 ≤ x ^ 4 := by positivity
    linarith
  have hlog1 : 10 ^ 16 * (L : ℝ) ^ 4 ≤ κ * s := by
    refine le_trans (le_mul_of_one_le_left (by positivity) ?_) hlog'
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 p)]
  have hL41 : (1 : ℝ) ≤ (L : ℝ) ^ 4 := one_le_pow₀ (by linarith)
  set q := ⌊κ * s⌋₊ with hq
  have hq1 : (q : ℝ) ≤ κ * s := Nat.floor_le (by positivity)
  have hq2 : κ * s / 2 ≤ q := by
    have := Nat.lt_floor_add_one (κ * s)
    linarith
  have hqL : 2000 * L ^ 4 ≤ q := by
    have : (2000 * (L : ℝ) ^ 4) ≤ q := by linarith
    exact_mod_cast this
  have hqD : 6400 * (100 * L) ^ 2 ≤ q := by
    have h1 : (6400 * (100 * (L : ℝ)) ^ 2) ≤ q := by
      have h2 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    exact_mod_cast h1
  have hnL : n + 1 ≤ 2 ^ (2 * L) := by
    have h5 : n ≤ 2 ^ L := le_two_pow_clog n
    have h6 : 2 ^ (2 * L) = 2 ^ L * 2 ^ L := by rw [← pow_add]; congr 1; ring
    have h7 : 2 ≤ 2 ^ L := by omega
    nlinarith
  obtain ⟨𝒞, hC, hCc⟩ := exists_descriptions n q (100 * L) (by omega)
  let φ : Set ℕ → Finset ℕ := fun C => (Icc 3 n).filter (· ∈ C)
  refine ⟨(𝒞.image φ).filter fun S => q ≤ #S, fun S hS => ?_, ?_, fun G hG hGp => ?_⟩
  · obtain ⟨C, -, rfl⟩ := mem_image.1 (mem_filter.1 hS).1
    exact filter_subset _ _
  · have h1 : (#((𝒞.image φ).filter fun S => q ≤ #S) : ℝ) ≤ 2 ^ ((q : ℝ) / 2) := by
      refine le_trans ?_ (description_bits hL hqL hnL)
      exact_mod_cast (card_filter_le _ _).trans (card_image_le.trans hCc)
    calc _ ≤ ∑ _S ∈ (𝒞.image φ).filter fun S => q ≤ #S, (1 / 2 : ℝ) ^ q :=
          sum_le_sum fun S hS => pow_le_pow_of_le_one (by norm_num) (by norm_num)
            (mem_filter.1 hS).2
      _ = #((𝒞.image φ).filter fun S => q ≤ #S) * (1 / 2 : ℝ) ^ q := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 ^ ((q : ℝ) / 2) * (1 / 2 : ℝ) ^ q := by gcongr
      _ = 2 ^ (-((q : ℝ) / 2)) := by
          rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num),
            ← Real.rpow_add (by norm_num)]
          congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · by_contra hcon
    push Not at hcon
    have hD : NoDescribed n q (100 * L) (cycleLengths G) := by
      intro C hCG hCd
      have h1 : (φ C : Set ℕ) = C := by
        ext y
        simp only [φ, coe_filter, Set.mem_ofPred_eq]
        refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
        have := cycleLengths_subset_Icc G (hCG h)
        rw [Set.mem_Icc] at this
        rwa [mem_Icc]
      by_contra! h2
      refine hcon (φ C) (mem_filter.2 ⟨mem_image_of_mem _ (hC C hCd), ?_⟩) (by rwa [h1])
      rwa [← Set.ncard_coe_finset, h1]
    have hN : NoCertificate n q L (cycleLengths G) := by
      intro C hCG hCd
      refine hD C hCG ?_
      rcases hCd with ⟨c, h, P, h1, h2, h3, h4, h5⟩ | h1
      · refine .inl ⟨c, h, P, h1, h2, h3, le_trans (Nat.mul_le_mul_left _ ?_) h4, h5⟩
        rw [sq]; exact Nat.mul_le_mul_right _ hL
      · exact .inr h1
    obtain ⟨c, F, hF, hLk⟩ := exists_chords hn2 hG hGp
    have h1 := hlinks hN hD hLk (by omega) (by omega) hqL hqD
    rw [hF, ← hs, ← hs2] at h1
    have h2 : ((6400 * (100 * L) ^ 2 + 1 : ℕ) : ℝ) ^ 2 ≤ 10 ^ 16 * (L : ℝ) ^ 4 := by
      have h3 : ((6400 * (100 * L) ^ 2 + 1 : ℕ) : ℝ) ≤ 10 ^ 8 * (L : ℝ) ^ 2 := by
        push_cast
        nlinarith
      calc _ ≤ (10 ^ 8 * (L : ℝ) ^ 2) ^ 2 := by gcongr
        _ = _ := by ring
    have hκs : κ * s ≤ s := by nlinarith
    have h4 : ((Nat.log 2 p + 1 : ℕ) : ℝ) * q * ((6400 * (100 * L) ^ 2 + 1 : ℕ) : ℝ) ^ 2 ≤
        q * s := by
      calc _ = q * (((Nat.log 2 p + 1 : ℕ) : ℝ) * ((6400 * (100 * L) ^ 2 + 1 : ℕ) : ℝ) ^ 2) := by
            ring
        _ ≤ q * (((Nat.log 2 p + 1 : ℕ) : ℝ) * (10 ^ 16 * (L : ℝ) ^ 4)) := by gcongr
        _ ≤ q * s := by gcongr; linarith
    have hspos : 0 < s := by nlinarith
    have h5 : s ^ 2 ≤ (q + A * q) * s := by linarith
    have h6 : s ≤ q + A * q := by
      rw [sq] at h5; exact le_of_mul_le_mul_right h5 hspos
    have h7 : (1 + A) * q ≤ (1 + A) * (κ * s) := by gcongr
    have h8 : (1 + A) * κ < 1 := by nlinarith
    nlinarith

end Erdos84CycleSets
