import Conjectures.ErdosPurdyIsoscelesTriangles.Leading
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Rat

/-!
# The minimum losses are eventually quasipolynomial
-/

namespace ErdosPurdyIsoscelesTriangles

open Finset Polynomial
open scoped Classical

set_option linter.unusedSectionVars false

/-- Two polynomials are eventually ordered. -/
lemma poly_total (P Q : ℚ[X]) :
    (∃ N : ℕ, ∀ t : ℕ, N ≤ t → P.eval (t : ℚ) ≤ Q.eval (t : ℚ)) ∨
      ∃ N : ℕ, ∀ t : ℕ, N ≤ t → Q.eval (t : ℚ) ≤ P.eval (t : ℚ) := by
  have key : ∀ R : ℚ[X], 0 ≤ R.leadingCoeff → ∃ N : ℕ, ∀ t : ℕ, N ≤ t → 0 ≤ R.eval (t : ℚ) := by
    intro R hR
    by_cases hd : 0 < R.degree
    · have h1 := (R.tendsto_atTop_of_leadingCoeff_nonneg hd hR).comp
        (tendsto_natCast_atTop_atTop (R := ℚ))
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h1.eventually_ge_atTop 0)
      exact ⟨N, hN⟩
    · have h2 := eq_C_of_degree_le_zero (not_lt.1 hd)
      refine ⟨0, fun t _ => ?_⟩
      rw [h2, eval_C]
      rw [h2, leadingCoeff_C] at hR
      exact hR
  rcases le_total 0 (Q - P).leadingCoeff with h | h
  · obtain ⟨N, hN⟩ := key _ h
    exact Or.inl ⟨N, fun t ht => by have := hN t ht; rw [eval_sub] at this; linarith⟩
  · obtain ⟨N, hN⟩ := key (P - Q) (by rw [← neg_sub, leadingCoeff_neg]; linarith)
    exact Or.inr ⟨N, fun t ht => by have := hN t ht; rw [eval_sub] at this; linarith⟩

/-- A finite nonempty family of polynomials has an eventual minimum. -/
lemma poly_min {ι : Type*} (F : ι → ℚ[X]) (s : Finset ι) (hs : s.Nonempty) :
    ∃ i ∈ s, ∃ N : ℕ, ∀ t : ℕ, N ≤ t → ∀ j ∈ s, (F i).eval (t : ℚ) ≤ (F j).eval (t : ℚ) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    exact ⟨a, by simp, 0, fun t _ j hj => by rw [mem_singleton.1 hj]⟩
  | cons a s ha _ ih =>
    obtain ⟨i, hi, N, hN⟩ := ih
    rcases poly_total (F i) (F a) with ⟨N', hN'⟩ | ⟨N', hN'⟩
    · refine ⟨i, mem_cons.2 (Or.inr hi), max N N', fun t ht j hj => ?_⟩
      rcases mem_cons.1 hj with rfl | hj
      · exact hN' t (le_of_max_le_right ht)
      · exact hN t (le_of_max_le_left ht) j hj
    · refine ⟨a, mem_cons.2 (Or.inl rfl), max N N', fun t ht j hj => ?_⟩
      rcases mem_cons.1 hj with rfl | hj
      · exact le_rfl
      · exact (hN' t (le_of_max_le_right ht)).trans (hN t (le_of_max_le_left ht) j hj)

/-- Minima over boundedly many translated candidates are eventually quasipolynomial. -/
lemma quasi_of_candidates {ι : Type*} {M : ℕ} (hM : 0 < M) (losses : ℕ → Set ℤ)
    (hex : ∃ N, ∀ n ≥ N, ∃ L, IsLeast (losses n) L) (cand : ℕ → Finset ι) (F : ι → ℚ[X])
    (h1 : ∀ r < M, ∃ N : ℕ, ∀ t ≥ N, ∀ x ∈ cand r, ∃ L ∈ losses (M * t + r),
      (L : ℚ) = (F x).eval (t : ℚ))
    (h2 : ∀ r < M, ∃ N : ℕ, ∀ t ≥ N, ∀ L, IsLeast (losses (M * t + r)) L →
      ∃ x ∈ cand r, (L : ℚ) = (F x).eval (t : ℚ)) :
    ∃ (Q : ℕ → ℚ[X]) (N : ℕ), ∀ n ≥ N, ∀ L, IsLeast (losses n) L →
      (L : ℚ) = (Q (n % M)).eval (n : ℚ) := by
  obtain ⟨N₀, hN₀⟩ := hex
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hr : ∀ r, ∃ Q : ℚ[X], ∃ N : ℕ, r < M → ∀ t ≥ N, ∀ L, IsLeast (losses (M * t + r)) L →
      (L : ℚ) = Q.eval ((M * t + r : ℕ) : ℚ) := by
    intro r
    by_cases hrM : r < M
    swap
    · exact ⟨0, 0, fun h => absurd h hrM⟩
    obtain ⟨N₁, hN₁⟩ := h1 r hrM
    obtain ⟨N₂, hN₂⟩ := h2 r hrM
    have hne : (cand r).Nonempty := by
      obtain ⟨L, hL⟩ := hN₀ (M * max N₀ N₂ + r) (by
        have : max N₀ N₂ ≤ M * max N₀ N₂ := Nat.le_mul_of_pos_left _ hM
        have := le_max_left N₀ N₂; omega)
      obtain ⟨x, hx, _⟩ := hN₂ _ (le_max_right _ _) L hL
      exact ⟨x, hx⟩
    obtain ⟨i, hi, N₃, hN₃⟩ := poly_min F (cand r) hne
    refine ⟨(F i).comp (C (1 / (M : ℚ)) * (X - C (r : ℚ))), max N₁ (max N₂ N₃),
      fun _ t ht L hL => ?_⟩
    simp only [ge_iff_le, max_le_iff] at ht
    have e : (1 / (M : ℚ)) * (((M * t + r : ℕ) : ℚ) - r) = t := by push_cast; field_simp; ring
    simp only [eval_comp, eval_mul, eval_C, eval_sub, eval_X]
    rw [e]
    obtain ⟨x, hx, hxL⟩ := hN₂ t ht.2.1 L hL
    obtain ⟨L', hL', hL'e⟩ := hN₁ t ht.1 i hi
    have h3 : (L : ℚ) ≤ L' := by exact_mod_cast hL.2 hL'
    have h4 := hN₃ t ht.2.2 x hx
    rw [← hxL, ← hL'e] at h4
    rw [← hL'e]; exact le_antisymm h3 h4
  choose Q N hQ using hr
  refine ⟨Q, M * ((range M).sup N + 1), fun n hn L hL => ?_⟩
  have hrM := Nat.mod_lt n hM
  have hdiv := Nat.div_add_mod n M
  have ht : N (n % M) ≤ n / M := by
    have h3 : N (n % M) ≤ (range M).sup N := le_sup (mem_range.2 hrM)
    have h4 : (range M).sup N + 1 ≤ n / M := (Nat.le_div_iff_mul_le hM).2 (by
      rw [mul_comm]; exact hn)
    omega
  have := hQ (n % M) hrM (n / M) ht L (by rw [hdiv]; exact hL)
  rwa [hdiv] at this

/-! ### Losses along a residue class -/

/-- The polynomial of `B` along the sizes `k t + x`. -/
noncomputable def BP (k : ℕ) (x : ℤ) : ℚ[X] :=
  C (1 / 6) * ((C (k : ℚ) * X + C (x : ℚ)) ^ 3 - 6 * (C (k : ℚ) * X + C (x : ℚ)) ^ 2 +
    C (eps x : ℚ) * (C (k : ℚ) * X + C (x : ℚ)))

lemma eps_add (k t : ℕ) (hk : 6 ∣ k) (x : ℤ) : eps ((k : ℤ) * t + x) = eps x := by
  obtain ⟨j, rfl⟩ := hk
  have h : ((6 * j : ℕ) : ℤ) * t + x = x + 6 * (j * t) := by push_cast; ring
  rw [h]; unfold eps
  have h2 : (x + 6 * ((j : ℤ) * t)) % 2 = x % 2 := by omega
  have h6 : (x + 6 * ((j : ℤ) * t)) % 6 = x % 6 := by omega
  rw [h2, h6]

lemma BP_eval {k : ℕ} (hk : 6 ∣ k) {x : ℤ} {t c : ℕ} (hc : (c : ℤ) = k * t + x) :
    (B c : ℚ) = (BP k x).eval (t : ℚ) := by
  have h1 := six_B c
  rw [hc, eps_add k t hk x] at h1
  have h2 : 6 * (B c : ℚ) = ((k : ℚ) * t + x) ^ 3 - 6 * ((k : ℚ) * t + x) ^ 2 +
      eps x * ((k : ℚ) * t + x) := by exact_mod_cast h1
  simp only [BP, eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X, eval_ofNat]
  linarith

/-- The polynomial of the even loss. -/
noncomputable def evenP {p : ℕ} (x : Fin p → ℤ) : ℚ[X] :=
  ∑ i, (BP 6 (x i) + C (if x i % 6 = 2 then 1 else 0))

/-- The polynomial of the odd loss. -/
noncomputable def oddP {p : ℕ} (x : (Fin p → ℤ) × ℤ) : ℚ[X] :=
  ∑ i, BP (12 * p) (x.1 i) + C (1 / 6) * ((6 * X + C (x.2 : ℚ)) *
      ((6 * X + C (x.2 : ℚ) - 1) * (6 * X + C (x.2 : ℚ) - 2))) +
    C (1 / 2) * (∑ i, (C ((12 * p : ℕ) : ℚ) * X + C (x.1 i : ℚ))) *
      ((6 * X + C (x.2 : ℚ)) ^ 2 - 4 * (6 * X + C (x.2 : ℚ)) +
        C (if x.2 % 2 = 1 then 1 else 0))

lemma evenP_eval {p : ℕ} {x : Fin p → ℤ} {t : ℕ} {c : Fin p → ℕ}
    (hc : ∀ i, (c i : ℤ) = 6 * t + x i) : (evenLoss c : ℚ) = (evenP x).eval (t : ℚ) := by
  unfold evenLoss evenP
  rw [eval_finsetSum]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  rw [eval_add, eval_C, ← BP_eval (dvd_refl 6) (c := c i) (by exact_mod_cast hc i), B₀]
  have h := hc i
  have : c i % 6 = 2 ↔ x i % 6 = 2 := by omega
  simp only [this]; push_cast; rfl

lemma oddP_eval {p : ℕ} {x : (Fin p → ℤ) × ℤ} {t : ℕ} {c : Fin p → ℕ} {m : ℕ}
    (hc : ∀ i, (c i : ℤ) = (12 * p : ℕ) * t + x.1 i) (hm : (m : ℤ) = 6 * t + x.2) :
    (oddLoss c m : ℚ) = (oddP x).eval (t : ℚ) := by
  have h1 := six_oddLoss c m
  have h2 : 6 * (oddLoss c m : ℚ) = ∑ i, 6 * (B (c i) : ℚ) + m * ((m - 1) * (m - 2)) +
      3 * (∑ i, (c i : ℚ)) * (m ^ 2 - 4 * m + od m) := by exact_mod_cast h1
  have hm' : (m : ℚ) = 6 * t + x.2 := by exact_mod_cast hm
  have hod : (od m : ℚ) = if x.2 % 2 = 1 then 1 else 0 := by
    have : m % 2 = 1 ↔ x.2 % 2 = 1 := by omega
    unfold od; simp only [this]; push_cast; rfl
  have hc' : ∀ i, (c i : ℚ) = ((12 * p : ℕ) : ℚ) * t + x.1 i := fun i => by exact_mod_cast hc i
  have hB : ∑ i, (B (c i) : ℚ) = ∑ i, (BP (12 * p) (x.1 i)).eval (t : ℚ) :=
    sum_congr rfl fun i _ => BP_eval (by omega) (hc i)
  unfold oddP
  simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_C, eval_X, eval_ofNat, eval_one,
    eval_finsetSum]
  rw [← hB, ← hm', ← hod, ← sum_congr rfl fun i _ => hc' i]
  rw [← mul_sum] at h2
  linarith

/-- The set of even losses for `n` points. -/
def evenLosses (p n : ℕ) : Set ℤ := {L | ∃ c : Fin p → ℕ, ∑ i, c i + 1 = n ∧ evenLoss c = L}

/-- The set of odd losses for `n` points. -/
def oddLosses (p n : ℕ) : Set ℤ :=
  {L | ∃ (c : Fin p → ℕ) (m : ℕ), ∑ i, c i + m = n ∧ oddLoss c m = L}

lemma least_exists {S : Set ℤ} (hS : S.Finite) (hne : S.Nonempty) : ∃ L, IsLeast S L := by
  obtain ⟨L, hL, h⟩ := Set.exists_min_image S id hS hne
  exact ⟨L, hL, fun x hx => h x hx⟩

lemma tuples_finite (p n : ℕ) : {c : Fin p → ℕ | ∑ i, c i ≤ n}.Finite := by
  refine Set.Finite.subset (Set.Finite.pi' fun _ : Fin p => Set.finite_Iic n) fun c hc i => ?_
  exact (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hc

lemma sums_least {p : ℕ} (hp : 0 < p) {n : ℕ} (hn : 1 ≤ n) (f : ℕ → ℤ) :
    ∃ L, IsLeast {L | ∃ c : Fin p → ℕ, ∑ i, c i + 1 = n ∧ ∑ i, f (c i) = L} L := by
  refine least_exists (((tuples_finite p n).image fun c => ∑ i, f (c i)).subset ?_) ?_
  · rintro L ⟨c, hc, rfl⟩
    exact ⟨c, by change ∑ i, c i ≤ n; omega, rfl⟩
  · refine ⟨_, Function.update (fun _ => 0) ⟨0, hp⟩ (n - 1), ?_, rfl⟩
    have := sum_update_one (fun x => (x : ℤ)) (fun _ : Fin p => 0) ⟨0, hp⟩ (n - 1)
    zify; rw [this]; push_cast [hn]; simp

lemma evenLosses_least {p : ℕ} (hp : 0 < p) {n : ℕ} (hn : 1 ≤ n) :
    ∃ L, IsLeast (evenLosses p n) L :=
  sums_least hp hn B₀

lemma oddLosses_least (p n : ℕ) : ∃ L, IsLeast (oddLosses p n) L := by
  refine least_exists ((((tuples_finite p n).prod (Set.finite_Iic n)).image
    fun t => oddLoss t.1 t.2).subset ?_) ⟨_, fun _ => 0, n, by simp, rfl⟩
  rintro L ⟨c, m, hc, rfl⟩
  exact ⟨(c, m), ⟨by change ∑ i, c i ≤ n; omega, by change m ≤ n; omega⟩, rfl⟩

lemma isLeast_even {p n : ℕ} {L : ℤ} (h : IsLeast (evenLosses p n) L) :
    ∃ c : Fin p → ℕ, ∑ i, c i + 1 = n ∧ evenLoss c = L ∧
      ∀ c' : Fin p → ℕ, ∑ i, c' i + 1 = n → evenLoss c ≤ evenLoss c' := by
  obtain ⟨⟨c, hc, rfl⟩, h2⟩ := h
  exact ⟨c, hc, rfl, fun c' hc' => h2 ⟨c', hc', rfl⟩⟩

lemma isLeast_odd {p n : ℕ} {L : ℤ} (h : IsLeast (oddLosses p n) L) :
    ∃ (c : Fin p → ℕ) (m : ℕ), ∑ i, c i + m = n ∧ oddLoss c m = L ∧
      ∀ (c' : Fin p → ℕ) (m' : ℕ), ∑ i, c' i + m' = n → oddLoss c m ≤ oddLoss c' m' := by
  obtain ⟨⟨c, m, hc, rfl⟩, h2⟩ := h
  exact ⟨c, m, hc, rfl, fun c' m' hc' => h2 ⟨c', m', hc', rfl⟩⟩

lemma even_min_spread {p : ℕ} (hp : 0 < p) : ∃ N, ∀ n ≥ N, ∀ c : Fin p → ℕ, ∑ i, c i + 1 = n →
    (∀ c' : Fin p → ℕ, ∑ i, c' i + 1 = n → evenLoss c ≤ evenLoss c') →
    ∀ i j, c i ≤ c j + 2 := by
  obtain ⟨N, hN⟩ := even_min_shape False hp 0
  refine ⟨N + 1, fun n hn c hc hmin => (hN (n - 1) (by omega) c (by omega) fun c' hc' => ?_).2⟩
  have h := hmin c' (by omega)
  simpa only [BB, evenLoss, ite_false] using h

/-- The even minimum is eventually quasipolynomial with period dividing `6p`. -/
theorem even_quasi {p : ℕ} (hp : 0 < p) : ∃ (Q : ℕ → ℚ[X]) (N : ℕ), ∀ n ≥ N, ∀ L,
    IsLeast (evenLosses p n) L → (L : ℚ) = (Q (n % (6 * p))).eval (n : ℚ) := by
  refine quasi_of_candidates (by omega) (evenLosses p) ⟨1, fun n hn => evenLosses_least hp hn⟩
    (fun r => {x ∈ Fintype.piFinset fun _ : Fin p => Icc (-10 : ℤ) 10 | ∑ i, x i + 1 = (r : ℤ)})
    evenP (fun r _ => ⟨2, fun t ht x hx => ?_⟩) fun r hr => ?_
  · obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    have hx3 : ∀ i, -10 ≤ x i := fun i => (mem_Icc.1 (Fintype.mem_piFinset.1 hx1 i)).1
    have hc : ∀ i, (((6 * (t : ℤ) + x i).toNat : ℕ) : ℤ) = 6 * t + x i := fun i =>
      Int.toNat_of_nonneg (by have := hx3 i; omega)
    refine ⟨_, ⟨fun i => (6 * (t : ℤ) + x i).toNat, ?_, rfl⟩, evenP_eval hc⟩
    zify
    simp only [hc]
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← hx2]; ring
  · obtain ⟨N, hN⟩ := even_min_spread hp
    refine ⟨N, fun t ht L hL => ?_⟩
    obtain ⟨c, hc, rfl, hmin⟩ := isLeast_even hL
    have hsp := hN _ (by
      have : t ≤ 6 * p * t := Nat.le_mul_of_pos_left _ (by omega)
      omega) c hc hmin
    refine ⟨fun i => (c i : ℤ) - 6 * t, mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, ?_⟩,
      evenP_eval fun i => by ring⟩
    · have hs : (∑ k, (c k : ℤ)) + 1 = 6 * p * t + r := by exact_mod_cast hc
      have h1 : ∑ k, (c k : ℤ) ≤ p * (c i + 2) := by
        have := sum_le_card_nsmul univ (fun k => (c k : ℤ)) (c i + 2) fun k _ => by
          have := hsp k i; omega
        simpa using this
      have h2 : (p : ℤ) * (c i - 2) ≤ ∑ k, (c k : ℤ) := by
        have := card_nsmul_le_sum univ (fun k => (c k : ℤ)) ((c i : ℤ) - 2) fun k _ => by
          have := hsp i k; omega
        simpa using this
      have hr' : (r : ℤ) < 6 * p := by exact_mod_cast hr
      have hp' : (1 : ℤ) ≤ p := by exact_mod_cast hp
      rw [mem_Icc]
      constructor
      · by_contra hlt
        push Not at hlt
        have : (p : ℤ) * (c i + 2) ≤ p * (6 * t - 9) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        nlinarith
      · by_contra hlt
        push Not at hlt
        have : (p : ℤ) * (6 * t + 9) ≤ p * (c i - 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        nlinarith
    · have hs : (∑ k, (c k : ℤ)) + 1 = 6 * p * t + r := by exact_mod_cast hc
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith

/-- The odd minimum is eventually quasipolynomial with period dividing `6(2p²+1)`. -/
theorem odd_quasi {p : ℕ} (hp : 0 < p) : ∃ (Q : ℕ → ℚ[X]) (N : ℕ), ∀ n ≥ N, ∀ L,
    IsLeast (oddLosses p n) L → (L : ℚ) = (Q (n % (6 * (2 * p ^ 2 + 1)))).eval (n : ℚ) := by
  set Y : ℤ := 30 * p ^ 2 + 30 with hY
  set X' : ℤ := 2 * p * Y + 6 * p + 9 with hX'
  refine quasi_of_candidates (by omega) (oddLosses p) ⟨0, fun n _ => oddLosses_least p n⟩
    (fun r => {x ∈ (Fintype.piFinset fun _ : Fin p => Icc (-X') X') ×ˢ Icc (-Y) Y |
      ∑ i, x.1 i + x.2 = (r : ℤ)}) oddP (fun r _ => ⟨(X' + Y).toNat, fun t ht x hx => ?_⟩) fun r hr => ?_
  · obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    obtain ⟨hx3, hx4⟩ := mem_product.1 hx1
    have hp' : (1 : ℤ) ≤ p := by exact_mod_cast hp
    have hY0 : 0 ≤ Y := by positivity
    have hX0 : 0 ≤ X' := by positivity
    have ht' : X' + Y ≤ t := Int.toNat_le.1 ht
    have hc : ∀ i, (((((12 * p : ℕ) : ℤ) * t + x.1 i).toNat : ℕ) : ℤ) =
        (12 * p : ℕ) * t + x.1 i := fun i => Int.toNat_of_nonneg (by
      have h1 := (mem_Icc.1 (Fintype.mem_piFinset.1 hx3 i)).1
      push_cast; nlinarith)
    have hm : (((6 * (t : ℤ) + x.2).toNat : ℕ) : ℤ) = 6 * t + x.2 := Int.toNat_of_nonneg (by
      have h1 := (mem_Icc.1 hx4).1; linarith)
    refine ⟨_, ⟨fun i => (((12 * p : ℕ) : ℤ) * t + x.1 i).toNat, (6 * (t : ℤ) + x.2).toNat,
      ?_, rfl⟩, oddP_eval hc hm⟩
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_add, Nat.cast_sum, hm, sum_congr rfl fun i _ => hc i, sum_add_distrib, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add _ r, ← hx2]
    push_cast; ring
  · obtain ⟨N, hN⟩ := odd_min_shape hp 0
    refine ⟨N, fun t ht L hL => ?_⟩
    obtain ⟨c, m, hc, rfl, hmin⟩ := isLeast_odd hL
    obtain ⟨_, _, hsh⟩ := hN _ (by
      have : t ≤ 6 * (2 * p ^ 2 + 1) * t := Nat.le_mul_of_pos_left _ (by omega)
      omega) c m hc hmin
    have hs : (∑ k, (c k : ℤ)) + m = 6 * (2 * p ^ 2 + 1) * t + r := by exact_mod_cast hc
    have h1 : ∑ k, (c k : ℤ) ≤ p * (2 * p * m + 9) := by
      have := sum_le_card_nsmul univ (fun k => (c k : ℤ)) _ fun k _ => (hsh k).1
      simpa using this
    have h2 : (p : ℤ) * (2 * p * m - 6 * p - 5) ≤ ∑ k, (c k : ℤ) := by
      have := card_nsmul_le_sum univ (fun k => (c k : ℤ)) (2 * p * (m : ℤ) - 6 * p - 5)
        fun k _ => by linarith [(hsh k).2]
      simpa using this
    have hr' : (r : ℤ) < 6 * (2 * p ^ 2 + 1) := by exact_mod_cast hr
    have hr0 : (0 : ℤ) ≤ r := Nat.cast_nonneg _
    have hp' : (1 : ℤ) ≤ p := by exact_mod_cast hp
    set y : ℤ := (m : ℤ) - 6 * t with hy
    have hym : (m : ℤ) = 6 * t + y := by rw [hy]; ring
    have hyI : -Y ≤ y ∧ y ≤ Y := by
      have e1 : (2 * (p : ℤ) ^ 2 + 1) * y ≤ r + 6 * p ^ 2 + 5 * p := by
        rw [hym] at hs h2; nlinarith
      have e2 : r - 9 * (p : ℤ) ≤ (2 * (p : ℤ) ^ 2 + 1) * y := by
        rw [hym] at hs h1; nlinarith
      constructor
      · by_contra hlt
        push Not at hlt
        have : (2 * (p : ℤ) ^ 2 + 1) * y ≤ 1 * y :=
          mul_le_mul_of_nonpos_right (by nlinarith) (by nlinarith)
        nlinarith
      · by_contra hlt
        push Not at hlt
        have : 1 * y ≤ (2 * (p : ℤ) ^ 2 + 1) * y :=
          mul_le_mul_of_nonneg_right (by nlinarith) (by nlinarith)
        nlinarith
    refine ⟨(fun i => (c i : ℤ) - (12 * p : ℕ) * t, y), mem_filter.2 ⟨mem_product.2
      ⟨Fintype.mem_piFinset.2 fun i => ?_, mem_Icc.2 hyI⟩, ?_⟩, oddP_eval (fun i => by
        dsimp only; ring) hym⟩
    · obtain ⟨h3, h4⟩ := hsh i
      rw [hym] at h3 h4
      have h5 : 2 * (p : ℤ) * y ≤ 2 * p * Y := mul_le_mul_of_nonneg_left hyI.2 (by linarith)
      have h6 : 2 * (p : ℤ) * (-Y) ≤ 2 * p * y := mul_le_mul_of_nonneg_left hyI.1 (by linarith)
      rw [mem_Icc, hX']
      push_cast
      constructor <;> nlinarith
    · dsimp only
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hy]
      push_cast; linarith

end ErdosPurdyIsoscelesTriangles
