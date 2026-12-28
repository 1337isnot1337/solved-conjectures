import Conjectures.InterleavingConvexCurves.Curves
import Conjectures.InterleavingConvexCurves.Ackermann
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Weak nets for points on convex curves

Corollary 4 of the written proof: for every fixed `d` each finite set of points on a convex curve
in `ℝ^d` has a weak `1/r`-net with at most `r · 2 ^ (C α(r)^s log₂ α(r))` points, where
`s = ⌊(J - 2)/2⌋` and `J = 13d + 1`. The combinatorial input is `stab_bound`, so the statement does
not depend on a cited theorem.
-/

open Set

namespace InterleavingConvexCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A weak net from a stabbing family. If `F` splits every set of at least `K` of the `ℓ = 2RK`
blocks, every sequence of order at most `q` has a net of size at most `max ℓ M`. -/
lemma net_of_stab {q K R M n : ℕ} (hq : 1 ≤ q) (hK : 0 < K) (hR : 0 < R)
    (hstab : Stab (13 * q - 1) K (2 * R * K) M) (hn : 0 < n) (x : Fin n → E)
    (hx : OrderAtMost q x) :
    ∃ Net : Finset E, Net.card ≤ 2 * R * K + M ∧
      ∀ I : Finset (Fin n), n ≤ R * I.card → ∃ z ∈ Net, z ∈ convexHull ℝ (x '' I) := by
  classical
  set l := 2 * R * K with hl
  have hl0 : 0 < l := by positivity
  rcases Nat.lt_or_ge l n with hln | hln
  swap
  · refine ⟨Finset.univ.image x, ?_, fun I hI => ?_⟩
    · have := Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := x)
      rw [Finset.card_fin] at this
      omega
    · have hI0 : 0 < I.card := by
        rcases Nat.eq_zero_or_pos I.card with h | h
        · rw [h] at hI; omega
        · exact h
      obtain ⟨i, hi⟩ := Finset.card_pos.1 hI0
      exact ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i),
        subset_convexHull ℝ _ ⟨i, hi, rfl⟩⟩
  -- `b` is the length of a block
  set b := (n + l - 1) / l with hb
  have hnb : n ≤ b * l := by
    have h1 : n + l - 1 < l * (b + 1) := Nat.lt_mul_div_succ _ hl0
    have h2 : l * (b + 1) = b * l + l := by ring
    omega
  have hbn : b * l < 2 * n := by
    have h1 : b * l ≤ n + l - 1 := Nat.div_mul_le_self _ _
    omega
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h] at hnb; omega
    · exact h
  obtain ⟨F, hF, hFS⟩ := hstab
  have hpt : ∀ P : Finset ℕ, P.card = 13 * q - 1 → ∃ z : E, ∀ I : Finset (Fin n),
      Splits P (I.image fun i : Fin n => (i : ℕ) / b) → z ∈ convexHull ℝ (x '' I) := by
    intro P hP
    have hlt : ∀ e, cnt P e < 13 * q := fun e => by
      have := cnt_le_card P e; omega
    obtain ⟨z, hz⟩ := blocks_common_point hq x hx
      (fun i => (⟨cnt P ((i : ℕ) / b), hlt _⟩ : Fin (13 * q)))
      (fun i j hij => cnt_mono P (Nat.div_le_div_right hij)) le_rfl
    refine ⟨z, fun I hI => hz _ fun k => ?_⟩
    obtain ⟨e, he, hek⟩ := hI k (by have := k.2; omega)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he
    exact ⟨i, hi, Fin.ext hek⟩
  choose! z hz using hpt
  refine ⟨F.image z, (Finset.card_image_le.trans hF).trans (by omega), fun I hI => ?_⟩
  set Q := I.image fun i : Fin n => (i : ℕ) / b with hQ
  have hQl : Q ⊆ Finset.range l := by
    intro c hc
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
    rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hb0, mul_comm]
    exact i.2.trans_le hnb
  have hIQ : I.card ≤ b * Q.card := by
    refine Finset.card_le_mul_card_image I b fun c _ => ?_
    have h1 : ((I.filter fun i : Fin n => (i : ℕ) / b = c).image fun i : Fin n => (i : ℕ))
        ⊆ Finset.Ico (c * b) (c * b + b) := by
      intro m hm
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hm
      obtain ⟨-, h2⟩ := Finset.mem_filter.1 hi
      have h3 := Nat.div_add_mod' (i : ℕ) b
      have h4 := Nat.mod_lt (i : ℕ) hb0
      rw [h2] at h3
      rw [Finset.mem_Ico]
      omega
    have h2 := Finset.card_le_card h1
    rwa [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico,
      Nat.add_sub_cancel_left] at h2
  have hKQ : K ≤ Q.card := by
    by_contra hcon
    have h1 : Q.card + 1 ≤ K := by omega
    have h2 : n * l ≤ R * Q.card * (b * l) := by
      calc n * l ≤ R * I.card * l := Nat.mul_le_mul_right _ hI
        _ ≤ R * (b * Q.card) * l := by gcongr
        _ = _ := by ring
    have h3 : R * Q.card * (b * l) ≤ R * Q.card * (2 * n) := Nat.mul_le_mul_left _ hbn.le
    have h4 : n * l ≤ n * (2 * R * Q.card) := by
      calc _ ≤ _ := h2.trans h3
        _ = _ := by ring
    have h5 : l ≤ 2 * R * Q.card := Nat.le_of_mul_le_mul_left h4 hn
    have h6 : 2 * R * (Q.card + 1) ≤ l := Nat.mul_le_mul_left _ h1
    have h7 : 2 * R * (Q.card + 1) = 2 * R * Q.card + 2 * R := by ring
    omega
  obtain ⟨P, hP, hPj, hPS⟩ := hFS Q hQl hKQ
  exact ⟨z P, Finset.mem_image_of_mem z hP, hz P hPj I hPS⟩

/-- The arithmetic of Corollary 4: for each `j ≥ 2` a constant `C` such that for all `R ≥ 1` there
are `K` and a stabbing family with `2RK + M ≤ R · 2 ^ (C α(R)^⌊j/2⌋)`. -/
lemma stab_size (j : ℕ) (hj : 2 ≤ j) : ∃ C : ℕ, ∀ R : ℕ, 0 < R →
    ∃ K M : ℕ, 0 < K ∧ Stab j K (2 * R * K) M ∧
      2 * R * K + M ≤ R * 2 ^ (C * invAckermann R ^ (j / 2)) := by
  refine ⟨2 ^ j + (j + 3) * (j + 1) + (5 + 2 * j) * j + (2 * j + 2), fun R hR => ?_⟩
  obtain ⟨ha2, ha3⟩ := invAckermann_spec R
  set a := invAckermann R with ha
  obtain ⟨m, hm⟩ : ∃ m, a = m + 2 := ⟨a - 2, by omega⟩
  rw [hm, Nat.add_sub_cancel] at ha3
  have hRt : R ≤ tow (m + 1) 3 := (le_tow_alpha m R).trans (tow_mono _ ha3)
  set s := j / 2 with hs
  have hs1 : 1 ≤ s := by omega
  set T := a ^ s with hT
  have hT1 : 1 ≤ T := Nat.one_le_pow _ _ (by omega)
  have haT : a ≤ T := Nat.le_self_pow (by omega) a
  set K := thr (m + 1) j with hKdef
  have hK : K ≤ 2 ^ (2 * j * T) := by
    have := thr_le (m + 1) j
    rwa [show m + 1 + 1 = a by omega] at this
  set X := 2 * j * T + 1 with hX
  have h2K : 2 * K ≤ 2 ^ X := by rw [hX, pow_succ]; omega
  have hl : 2 * R * K ≤ tow (m + 1) (3 + X) := by
    calc 2 * R * K = R * (2 * K) := by ring
      _ ≤ tow (m + 1) 3 * 2 ^ X := Nat.mul_le_mul hRt h2K
      _ ≤ _ := tow_mul_two_pow m 3 X
  have hl' : 2 * R * K ≤ tow (m + 1) (3 + X) ^ j := hl.trans (Nat.le_self_pow (by omega) _)
  refine ⟨K, _, thr_pos _ _, stab_bound j (m + 1) j le_rfl (3 + X) _ hl', ?_⟩
  set W := 2 ^ 2 ^ j * baseD j ^ (j + (m + 1)) * (3 + X + 1) ^ j with hW
  have hD : baseD j ≤ 2 ^ (j + 3) := by
    unfold baseD
    have h1 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    have h2 : 2 ^ (j + 3) = 8 * 2 ^ j := by ring
    have h3 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    omega
  have h4X : 3 + X + 1 ≤ 2 ^ (3 + X + 1) := Nat.lt_two_pow_self.le
  have hWle : W ≤ 2 ^ (2 ^ j + (j + 3) * (j + (m + 1)) + (3 + X + 1) * j) := by
    calc W ≤ 2 ^ 2 ^ j * (2 ^ (j + 3)) ^ (j + (m + 1)) * (2 ^ (3 + X + 1)) ^ j := by
          rw [hW]; gcongr
      _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  set Y := 2 ^ j + (j + 3) * (j + (m + 1)) + (3 + X + 1) * j with hY
  have hW1 : 1 + W ≤ 2 ^ (Y + 1) := by
    have : 1 ≤ 2 ^ Y := Nat.one_le_two_pow
    rw [pow_succ]; omega
  have hexp : X + (Y + 1) ≤
      (2 ^ j + (j + 3) * (j + 1) + (5 + 2 * j) * j + (2 * j + 2)) * T := by
    have e1 : 2 ^ j ≤ 2 ^ j * T := Nat.le_mul_of_pos_right _ hT1
    have e2 : j + (m + 1) ≤ (j + 1) * T := by nlinarith
    have e3 : (j + 3) * (j + (m + 1)) ≤ (j + 3) * ((j + 1) * T) := Nat.mul_le_mul_left _ e2
    have e4 : 3 + X + 1 ≤ (5 + 2 * j) * T := by rw [hX]; nlinarith
    have e5 : (3 + X + 1) * j ≤ (5 + 2 * j) * T * j := Nat.mul_le_mul_right _ e4
    have e6 : X + 1 ≤ (2 * j + 2) * T := by rw [hX]; nlinarith
    have e7 : (2 ^ j + (j + 3) * (j + 1) + (5 + 2 * j) * j + (2 * j + 2)) * T
        = 2 ^ j * T + (j + 3) * ((j + 1) * T) + (5 + 2 * j) * T * j + (2 * j + 2) * T := by ring
    rw [e7, hY]
    omega
  calc 2 * R * K + W * (2 * R * K) = R * (2 * K * (1 + W)) := by ring
    _ ≤ R * (2 ^ X * 2 ^ (Y + 1)) := by gcongr
    _ = R * 2 ^ (X + (Y + 1)) := by rw [← pow_add]
    _ ≤ _ := by gcongr

/-- `N` is a weak `1/r`-net for the finite set `S`: it meets the convex hull of every subset of `S`
with at least `|S|/r` points. -/
def IsWeakNet (r : ℝ) (S N : Finset E) : Prop :=
  ∀ S' ⊆ S, (S.card : ℝ) / r ≤ S'.card → ∃ z ∈ N, z ∈ convexHull ℝ (S' : Set E)

/-- Weak nets on curves that meet every hyperplane in at most `q ≥ 1` points. The constant `C`
depends only on `q`. -/
theorem weak_net_of_order (q : ℕ) (hq : 1 ≤ q) : ∃ C : ℝ, 0 < C ∧
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (T : Set ℝ) (γ : ℝ → E), CurveOfOrder q T γ →
      ∀ S : Finset E, S.Nonempty → (S : Set E) ⊆ γ '' T → ∀ r : ℝ, 1 ≤ r →
        ∃ N : Finset E, IsWeakNet r S N ∧
          (N.card : ℝ) ≤ r * 2 ^ (C * (invAckermann ⌈r⌉₊ : ℝ) ^ ((13 * q + 1 - 2) / 2) *
            Real.logb 2 (invAckermann ⌈r⌉₊)) := by
  classical
  obtain ⟨C, hC⟩ := stab_size (13 * q - 1) (by omega)
  refine ⟨C + 1, by positivity, fun E _ _ _ T γ hγ S hS hST r hr => ?_⟩
  set R := ⌈r⌉₊ with hR
  have hR0 : 0 < R := Nat.ceil_pos.2 (by linarith)
  have hrR : r ≤ R := Nat.le_ceil r
  have hR2 : (R : ℝ) ≤ 2 * r := by
    have := Nat.ceil_lt_add_one (show 0 ≤ r by linarith)
    linarith
  obtain ⟨K, M, hK, hstab, hsize⟩ := hC R hR0
  -- the points of `S` in order along the curve
  have hST' : ∀ z ∈ S, ∃ t, t ∈ T ∧ γ t = z := fun z hz => hST hz
  choose! p hpT hp using hST'
  set U : Finset ℝ := S.image p
  let t : Fin U.card → ℝ := U.orderEmbOfFin rfl
  have htU : ∀ i, t i ∈ U := U.orderEmbOfFin_mem rfl
  have htT : ∀ i, t i ∈ T := by
    intro i
    obtain ⟨z, hz, hzi⟩ := Finset.mem_image.1 (htU i)
    rw [← hzi]; exact hpT z hz
  have hsurj : ∀ z ∈ S, ∃ i, γ (t i) = z := by
    intro z hz
    have : p z ∈ range t := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem p hz
    obtain ⟨i, hi⟩ := this
    exact ⟨i, by rw [hi, hp z hz]⟩
  have hUS : U.card = S.card :=
    Finset.card_image_of_injOn fun a ha b hb hab => by rw [← hp a ha, ← hp b hb, hab]
  obtain ⟨N, hN, hnet⟩ := net_of_stab hq hK hR0 hstab (by rw [hUS]; exact hS.card_pos)
    (fun i => γ (t i)) (hγ.orderAtMost (U.orderEmbOfFin rfl).monotone htT)
  refine ⟨N, fun S' hS' hcard => ?_, ?_⟩
  · set I := Finset.univ.filter fun i => γ (t i) ∈ S' with hI
    have h1 : S'.card ≤ I.card := by
      refine (Finset.card_le_card (t := I.image fun i => γ (t i)) fun z hz => ?_).trans
        Finset.card_image_le
      obtain ⟨i, hi⟩ := hsurj z (hS' hz)
      exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hi]; exact hz⟩, hi⟩
    have h2 : S.card ≤ R * I.card := by
      rw [div_le_iff₀ (by linarith)] at hcard
      have h3 : (S.card : ℝ) ≤ R * I.card := by
        calc (S.card : ℝ) ≤ S'.card * r := hcard
          _ ≤ I.card * R := by gcongr
          _ = _ := mul_comm _ _
      exact_mod_cast h3
    obtain ⟨z, hz, hz'⟩ := hnet I (hUS.le.trans h2)
    refine ⟨z, hz, convexHull_mono ?_ hz'⟩
    rintro _ ⟨i, hi, rfl⟩
    exact (Finset.mem_filter.1 hi).2
  · set a := invAckermann R with ha
    have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast (invAckermann_spec R).1
    have hs : (13 * q - 1) / 2 = (13 * q + 1 - 2) / 2 := by omega
    rw [hs] at hsize
    set s := (13 * q + 1 - 2) / 2
    have hpow1 : (1 : ℝ) ≤ (a : ℝ) ^ s := one_le_pow₀ (by linarith)
    have hlog : (1 : ℝ) ≤ Real.logb 2 a := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
      simpa using ha2
    have h1 : (N.card : ℝ) ≤ R * 2 ^ ((C : ℝ) * (a : ℝ) ^ s) := by
      have h2 : (N.card : ℝ) ≤ ((R * 2 ^ (C * a ^ s) : ℕ) : ℝ) := by
        exact_mod_cast hN.trans hsize
      refine h2.trans (le_of_eq ?_)
      push_cast
      rw [← Real.rpow_natCast]
      push_cast
      rfl
    calc (N.card : ℝ) ≤ R * 2 ^ ((C : ℝ) * (a : ℝ) ^ s) := h1
      _ ≤ (2 * r) * 2 ^ ((C : ℝ) * (a : ℝ) ^ s) := by gcongr
      _ = r * 2 ^ ((C : ℝ) * (a : ℝ) ^ s + 1) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
      _ ≤ r * 2 ^ (((C : ℝ) + 1) * (a : ℝ) ^ s * Real.logb 2 a) := by
          gcongr
          · norm_num
          · have h3 : (0 : ℝ) ≤ ((C : ℝ) + 1) * (a : ℝ) ^ s := by positivity
            nlinarith [mul_le_mul_of_nonneg_left hlog h3]

/-- **Corollary 4.** Let `d ≥ 1`, `J = 13d + 1` and `s = ⌊(J - 2)/2⌋`. There is a constant `C > 0`,
depending only on `d`, such that every finite nonempty set of points on a convex curve in `ℝ^d`
has, for every real `r ≥ 1`, a weak `1/r`-net with at most `r · 2 ^ (C α(r)^s log₂ α(r))` points. -/
theorem convex_curve_weak_net (d : ℕ) (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (T : Set ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin d)), IsConvexCurve d T γ →
      ∀ S : Finset (EuclideanSpace ℝ (Fin d)), S.Nonempty →
        (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ γ '' T → ∀ r : ℝ, 1 ≤ r →
        ∃ N : Finset (EuclideanSpace ℝ (Fin d)), IsWeakNet r S N ∧
          (N.card : ℝ) ≤ r * 2 ^ (C * (invAckermann ⌈r⌉₊ : ℝ) ^ ((13 * d + 1 - 2) / 2) *
            Real.logb 2 (invAckermann ⌈r⌉₊)) := by
  obtain ⟨C, hC, h⟩ := weak_net_of_order d hd
  exact ⟨C, hC, fun T γ hγ => h (EuclideanSpace ℝ (Fin d)) T γ hγ⟩

end InterleavingConvexCurves
