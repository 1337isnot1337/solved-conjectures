import Conjectures.CantorMahlerKoksma.Compete
import Conjectures.CantorMahlerKoksma.Mass

/-!
# Finitely many degrees

The parameters of the finite-degree theorem and its proof. The degrees run cyclically through
`1, …, D`, each scale is about `2 R_k / u_k'` times the previous one, and all free digits are used.
-/

namespace CantorMahlerKoksma

open Finset Filter Topology Polynomial MeasureTheory
open scoped ENNReal

noncomputable section

/-- Relations between the parameters of one degree. -/
theorem stage_facts {u Δ : ℝ} {k : ℕ} (hk : 1 ≤ k) (hu0 : 0 < u) (hu : u ≤ 1 / 2) (h1 : k = 1 → Δ = 0)
    (h2 : 2 ≤ k → 0 ≤ k * Δ / (k - 1)) (h3 : 2 ≤ k → k * Δ / (k - 1) < 2 / (1 + u)) :
    0 < stageA u Δ k ∧ u ≤ stageA u Δ k ∧ stageA u Δ k ≤ k * (1 + u) ∧
      (2 ≤ k → (k : ℝ) ≤ stageA u Δ k) ∧ 0 ≤ stageS u Δ k ∧ stageS u Δ k < 2 ∧
      ((k : ℝ) - 1) * stageS u Δ k = stageA u Δ k * Δ ∧ 0 ≤ Δ := by
  rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
  · simp only [stageA, stageS, ite_true, h1 rfl]
    norm_num; exact hu0
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have a2 := h2 hk2
  have a3 := h3 hk2
  have hne : ¬ k = 1 := by omega
  rw [stageA, stageS, ite_eq_right hne, ite_eq_right hne]
  have e : ((k : ℝ) - 1) * (k * Δ / (k - 1)) = k * Δ := by
    have : (k : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  have hΔ : 0 ≤ Δ := by
    have : 0 ≤ k * Δ := by rw [← e]; exact mul_nonneg (by linarith) a2
    exact nonneg_of_mul_nonneg_right this (by linarith)
  set d := (k : ℝ) * Δ / (k - 1) with hd
  rw [lt_div_iff₀ (by linarith)] at a3
  by_cases hd1 : d < 1
  · rw [ite_eq_left hd1, ite_eq_left hd1]
    exact ⟨by linarith, by linarith, by nlinarith, fun _ => le_rfl, a2, by linarith, e, hΔ⟩
  · rw [ite_eq_right hd1, ite_eq_right hd1]
    refine ⟨by positivity, by nlinarith, le_rfl, fun _ => by nlinarith, by positivity, by linarith, ?_, hΔ⟩
    rw [mul_left_comm, e]; ring

/-- The parameter `u_k` of the finite-degree theorem. -/
def uPar (Δ : ℝ) (k : ℕ) : ℝ :=
  if k = 1 then 1 / 2 else if k * Δ / (k - 1) < 1 then 1 / 2
    else (2 - k * Δ / (k - 1)) / (2 * (k * Δ / (k - 1)))

/-- The parameter `A_k` of the finite-degree theorem. -/
def aPar (Δ : ℝ) (k : ℕ) : ℝ := stageA (uPar Δ k) Δ k

theorem uPar_facts {Δ : ℝ} {k : ℕ} (hk : 1 ≤ k) (h0 : 2 ≤ k → 0 ≤ Δ)
    (h1 : 2 ≤ k → Δ < 2 * (k - 1) / k) : 0 < uPar Δ k ∧ uPar Δ k ≤ 1 / 2 ∧
      (2 ≤ k → 0 ≤ k * Δ / (k - 1)) ∧ (2 ≤ k → k * Δ / (k - 1) < 2 / (1 + uPar Δ k)) := by
  rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
  · simp [uPar]
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have a0 := h0 hk2
  have a1 := h1 hk2
  have hd0 : 0 ≤ (k : ℝ) * Δ / (k - 1) := div_nonneg (by positivity) (by linarith)
  have hd2 : (k : ℝ) * Δ / (k - 1) < 2 := by
    rw [lt_div_iff₀ (by linarith)] at a1
    rw [div_lt_iff₀ (by linarith)]; linarith
  rw [uPar, ite_eq_right (by omega : ¬ k = 1)]
  set d := (k : ℝ) * Δ / (k - 1) with hd
  by_cases hd1 : d < 1
  · rw [ite_eq_left hd1]
    refine ⟨by norm_num, le_rfl, fun _ => hd0, fun _ => hd1.trans (by norm_num)⟩
  · rw [ite_eq_right hd1]
    rw [not_lt] at hd1
    have hu : 0 < (2 - d) / (2 * d) := div_pos (by linarith) (by linarith)
    refine ⟨hu, ?_, fun _ => hd0, fun _ => ?_⟩
    · rw [div_le_iff₀ (by linarith)]; linarith
    · rw [lt_div_iff₀ (by linarith)]
      have : d * (1 + (2 - d) / (2 * d)) = d + (2 - d) / 2 := by field_simp
      rw [this]; linarith

theorem bound_upto (f : ℕ+ → ℕ) (D : ℕ) : ∃ B : ℕ, ∀ k : ℕ+, (k : ℕ) ≤ D → f k ≤ B := by
  refine ⟨∑ i ∈ range D, f i.succPNat, fun k hk => ?_⟩
  have h1 : (k : ℕ) - 1 ∈ range D := by have := k.pos; simp; omega
  have h2 := single_le_sum (f := fun i : ℕ => f i.succPNat) (fun _ _ => Nat.zero_le _) h1
  have h3 : ((k : ℕ) - 1).succPNat = k := by
    apply PNat.eq; have := k.pos; simp [Nat.succPNat]; omega
  simpa only [h3] using h2

/-- Scales with prescribed residues and approximately prescribed ratios. -/
theorem exists_scales (L ρ : ℕ → ℕ) (hL : ∀ j, 0 < L j) (q : ℕ → ℝ) (hq : ∀ j, 0 ≤ q j) (X0 : ℕ) :
    ∃ x : ℕ → ℕ, (∀ j, x j ≡ ρ j [MOD L j]) ∧ X0 ≤ x 0 ∧
      ∀ j, |(x (j + 1) : ℝ) - q j * x j| ≤ L (j + 1) := by
  have step : ∀ j n : ℕ, ∃ n' : ℕ, n' ≡ ρ (j + 1) [MOD L (j + 1)] ∧ |(n' : ℝ) - q j * n| ≤ L (j + 1) :=
    fun j n => exists_mod_near (hL _) _ (mul_nonneg (hq j) (by positivity))
  choose f f1 f2 using step
  obtain ⟨n0, h1, h2⟩ := exists_mod_near (hL 0) (ρ 0) (w := X0 + L 0) (by positivity)
  let x : ℕ → ℕ := fun j => Nat.rec n0 (fun j n => f j n) j
  refine ⟨x, fun j => ?_, ?_, fun j => f2 j (x j)⟩
  · cases j with
    | zero => exact h1
    | succ j => exact f1 j (x j)
  · have := (abs_le.1 h2).1
    have h3 : (X0 : ℝ) ≤ n0 := by linarith
    exact_mod_cast h3

namespace Scheme

variable {b c : ℕ} {A : Finset ℕ} {U Λ s R : ℕ → ℝ}
  {G : ∀ k : ℕ+, Gadget b A c k (U k) (Λ k) (s k) (R k)} (P : Scheme b A c U Λ s R G)

/-- The whole block after stage `j` is free. -/
theorem card_ge_block (j n n0 : ℕ) (hn : n < P.t (j + 1)) (hn0 : n0 ≤ P.a j + 1) (hle : n0 ≤ n) :
    (n : ℝ) - P.a j - 1 + (P.freeSet n0).card ≤ (P.freeSet n).card := by
  classical
  have h1 : Icc (P.a j + 2) n ∪ P.freeSet n0 ⊆ P.freeSet n := by
    refine union_subset ?_ (filter_subset_filter _ (Icc_subset_Icc_right hle))
    intro i hi
    rw [mem_Icc] at hi
    refine mem_filter.2 ⟨mem_Icc.2 ⟨by omega, hi.2⟩, ?_⟩
    have ht := P.ta j
    have hs : P.stage i = j := P.stage_eq (by omega) (by omega)
    have h0 : P.t 0 ≤ P.t j := P.t_strictMono.monotone (Nat.zero_le _)
    exact ⟨by omega, by rw [hs]; omega⟩
  have hdis : Disjoint (Icc (P.a j + 2) n) (P.freeSet n0) := by
    rw [disjoint_left]
    intro i hi hi'
    have := (mem_Icc.1 (mem_filter.1 hi').1).2
    have := (mem_Icc.1 hi).1
    omega
  have h2 := card_le_card h1
  rw [card_union_of_disjoint hdis, Nat.card_Icc] at h2
  have h3 : n + (P.freeSet n0).card ≤ (P.freeSet n).card + P.a j + 1 := by omega
  have h4 : (n : ℝ) + (P.freeSet n0).card ≤ (P.freeSet n).card + P.a j + 1 := by exact_mod_cast h3
  linarith

theorem card_mono {n n' : ℕ} (h : n ≤ n') : (P.freeSet n).card ≤ (P.freeSet n').card := by
  classical
  exact card_le_card (filter_subset_filter _ (Icc_subset_Icc_right h))

/-- **The exact exponents in one degree**, from a bound for all competitors. -/
theorem exact (h : DigitCondition b A c) (m : ℕ+) {V Δ : ℝ} (hR : R m = Λ m * (V + 1))
    (hs : ((m : ℕ) - 1 : ℝ) * s m = Λ m * Δ) (hsR : s m < R m) (hΛ : 0 < Λ m) (hΔ : 0 ≤ Δ)
    (hx : Tendsto P.x atTop atTop) (hinf : {j | P.k j = m}.Infinite) (ω : ℕ → A)
    (hc : ∃ B : ℝ, ∀ F : ℤ[X], Irreducible F → F.natDegree = m → B ≤ height F →
      (∀ j, P.k j = m → F ≠ P.polyS ω j ∧ F ≠ -P.polyS ω j) → Beaten V (P.point ω) F) :
    PolyUpper m (V + Δ) (P.point ω) ∧ PolyLower m (V + Δ) (P.point ω) ∧
      RootUpper m V (P.point ω) ∧ RootLower m V (P.point ω) := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast h.two_le
  obtain ⟨κ, -, x0, h1⟩ := marked (G := G) h m hR hs hsR
  obtain ⟨j0, hj0⟩ := eventually_atTop.1 (hx.eventually_ge_atTop x0)
  obtain ⟨B, hB⟩ := hc
  have hJ : ({j | P.k j = m} \ Set.Iio j0).Infinite := hinf.sdiff (Set.finite_Iio j0)
  refine exact_degree hb1 m.ne_zero hΛ hΔ hJ hx (κ := κ) (α := P.alphaS ω) (F := P.polyS ω)
    (fun j hj => h1 P j hj.1 (hj0 j (not_lt.1 hj.2)) ω)
    ⟨max B (∑ j ∈ range j0, (height (P.polyS ω j) : ℝ) + 1), fun F hF hFm hH hne => ?_⟩
  refine hB F hF hFm ((le_max_left _ _).trans hH) fun j hj => ?_
  by_cases hjj : j < j0
  · have h2 := single_le_sum (f := fun j => (height (P.polyS ω j) : ℝ)) (fun _ _ => by positivity)
      (mem_range.2 hjj)
    have h3 := (le_max_right _ _).trans hH
    constructor
    · rintro rfl; linarith
    · rintro rfl; rw [height_neg] at h3; linarith
  · exact hne j ⟨hj, hjj⟩

end Scheme

/-- Locating a height in the ranges of consecutive stages. -/
theorem exists_range {b : ℝ} (hb : 1 < b) {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) (j1 : ℕ) {H : ℝ}
    (hH : b ^ f j1 ≤ H) : ∃ j, j1 ≤ j ∧ b ^ f j ≤ H ∧ H < b ^ f (j + 1) := by
  classical
  have hex : ∃ n, j1 ≤ n ∧ H < b ^ f n := by
    have h1 := ((tendsto_rpow_atTop_of_base_gt_one b hb).comp hf).eventually_gt_atTop H
    exact ((eventually_ge_atTop j1).and h1).exists
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  set n := Nat.find hex with hn
  have hne : n ≠ j1 := fun h0 => by rw [h0] at h2; linarith
  refine ⟨n - 1, by omega, ?_, by rwa [Nat.sub_add_cancel (by omega)]⟩
  have := Nat.find_min hex (m := n - 1) (by omega)
  push Not at this
  exact this (by omega)

/-- From the exact exponents in every degree up to `n` to the ordinary ones. -/
theorem all_exponents {V Δ : ℕ → ℝ} {ξ : ℝ} (hξ : Transcendental ℚ ξ) {n : ℕ} (hn : 1 ≤ n)
    (h0 : ∀ k ∈ Icc 1 n, 0 ≤ V k + Δ k)
    (hall : ∀ k ∈ Icc 1 n, PolyUpper k (V k + Δ k) ξ ∧ PolyLower k (V k + Δ k) ξ ∧
      RootUpper k (V k) ξ ∧ RootLower k (V k) ξ) :
    (eStar n ξ = (V n : EReal) ∧ eExp n ξ = ((V n + Δ n : ℝ) : EReal)) ∧
      wStar n ξ = ⨆ k ∈ Icc 1 n, (V k : EReal) ∧
      wExp n ξ = ⨆ k ∈ Icc 1 n, ((V k + Δ k : ℝ) : EReal) := by
  obtain ⟨a1, a2, a3, a4⟩ := hall n (mem_Icc.2 ⟨hn, le_rfl⟩)
  exact ⟨⟨eStar_eq hξ a3 a4, eExp_eq (by omega) hξ a1 a2⟩,
    wStar_eq hn hξ (fun k hk => (hall k hk).2.2.1) (fun k hk => (hall k hk).2.2.2),
    wExp_eq hn hξ h0 (fun k hk => (hall k hk).1) (fun k hk => (hall k hk).2.1)⟩

/-- The degrees `1, …, D` in cyclic order. -/
def cyc (D j : ℕ) : ℕ+ := (j % D).succPNat

theorem cyc_le {D : ℕ} (hD : 0 < D) (j : ℕ) : (cyc D j : ℕ) ≤ D := by
  have := Nat.mod_lt j hD; simp [cyc, Nat.succPNat]; omega

theorem cyc_infinite {D : ℕ} (m : ℕ+) (hm : (m : ℕ) ≤ D) : {j | cyc D j = m}.Infinite := by
  have hm0 := m.pos
  refine Set.infinite_of_injective_forall_mem (f := fun i : ℕ => D * i + ((m : ℕ) - 1)) ?_ ?_
  · intro i i' h
    have : D * i = D * i' := by simp only at h; omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  · intro i
    apply PNat.eq
    simp only [cyc, Nat.succPNat_coe, Nat.succ_eq_add_one, Nat.mul_add_mod]
    rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- The construction for finitely many degrees, with abstract parameters. -/
theorem finite_core {b c : ℕ} {A : Finset ℕ} (h : DigitCondition b A c) {D : ℕ} (hD : 2 ≤ D)
    {U Λ s R V Δ : ℕ → ℝ} (G : ∀ k : ℕ+, Gadget b A c k (U k) (Λ k) (s k) (R k))
    (hU0 : ∀ k : ℕ+, 0 < U k) (hU : ∀ k : ℕ+, U k ≤ 1 / 2) (hΛ : ∀ k : ℕ+, 0 < Λ k)
    (hs2 : ∀ k : ℕ+, s k < 2) (hs : ∀ k : ℕ+, ((k : ℕ) - 1 : ℝ) * s k = Λ k * Δ k)
    (hΔ : ∀ k : ℕ+, 0 ≤ Δ k) (hR : ∀ k : ℕ+, R k = Λ k * (V k + 1)) (hR2 : ∀ k : ℕ+, 5 / 2 ≤ R k)
    (hV1 : ∀ k : ℕ+, (k : ℕ) ≤ D → 2 * (D : ℝ) < V k)
    (hV2 : ∀ i k : ℕ+, (i : ℕ) ≤ D → (k : ℕ) ≤ D →
      ((k : ℕ) : ℝ) - 1 + D * Λ k / (U k / (4 * D)) < V i) :
    ∃ E : Set ℝ, E ⊆ digitSet b A ∧
      (∀ ξ ∈ E, Transcendental ℚ ξ ∧ ∀ m : ℕ+, (m : ℕ) ≤ D →
        PolyUpper m (V m + Δ m) ξ ∧ PolyLower m (V m + Δ m) ξ ∧ RootUpper m (V m) ξ ∧
          RootLower m (V m) ξ) ∧
      ∀ θ : ℝ, 0 < θ → (∀ k : ℕ+, (k : ℕ) ≤ D → θ ≤ U k / (2 * R k)) →
        ENNReal.ofReal (sdim b A * θ) ≤ dimH E := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast h.two_le
  have hD0 : 0 < D := by omega
  have hDR : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hkD := cyc_le hD0
  obtain ⟨T, hT⟩ := exists_scheme G hU0 hU fun k => by linarith [hR2 k]
  obtain ⟨Tb, hTb⟩ := bound_upto T D
  obtain ⟨Lb, hLb⟩ := bound_upto (fun k => (G k).L) D
  have hLbR : ∀ j, ((G (cyc D j)).L : ℝ) ≤ Lb := fun j => by exact_mod_cast hLb _ (hkD j)
  obtain ⟨x, x1, x2, x3⟩ := exists_scales (fun j => (G (cyc D j)).L) (fun j => (G (cyc D j)).ρ)
    (fun j => (G _).L_pos) (fun j => 2 * R (cyc D j) / U (cyc D (j + 1)))
    (fun j => div_nonneg (by linarith [hR2 (cyc D j)]) (hU0 _).le) (Tb + 3 * Lb + 2)
  -- the scale of the next stage
  have hnext : ∀ j, |U (cyc D (j + 1)) * x (j + 1) - 2 * R (cyc D j) * x j| ≤ Lb := by
    intro j
    have u0 := hU0 (cyc D (j + 1))
    have e : U (cyc D (j + 1)) * x (j + 1) - 2 * R (cyc D j) * x j = U (cyc D (j + 1)) *
        (x (j + 1) - 2 * R (cyc D j) / U (cyc D (j + 1)) * x j) := by field_simp
    rw [e, abs_mul, abs_of_pos u0]
    calc _ ≤ 1 * (Lb : ℝ) := by
          gcongr
          · linarith [hU (cyc D (j + 1))]
          · exact (x3 j).trans (hLbR _)
      _ = _ := one_mul _
  have hxstep : ∀ j, Tb + 3 * Lb + 2 ≤ x j → 2 * x j ≤ x (j + 1) := by
    intro j hj
    have a1 := (abs_le.1 (hnext j)).1
    have a2 : (Lb : ℝ) ≤ x j := by exact_mod_cast (by omega : Lb ≤ x j)
    have a3 := mul_le_mul_of_nonneg_right (hR2 (cyc D j)) (by positivity : (0 : ℝ) ≤ x j)
    have a4 := mul_le_mul_of_nonneg_right (hU (cyc D (j + 1))) (by positivity : (0 : ℝ) ≤ x (j + 1))
    have : (2 * x j : ℝ) ≤ x (j + 1) := by linarith
    exact_mod_cast this
  have hxX : ∀ j, Tb + 3 * Lb + 2 ≤ x j := fun j => by
    induction j with
    | zero => exact x2
    | succ j ih => have := hxstep j ih; omega
  have hxmono : StrictMono x := strictMono_nat_of_lt_succ fun j => by
    have := hxstep j (hxX j); have := hxX j; omega
  have hxT : Tendsto x atTop atTop := hxmono.tendsto_atTop
  obtain ⟨P, hPk, hPx⟩ := hT (cyc D) x x1 (fun j => (hTb _ (hkD j)).trans (by have := hxX j; omega))
    fun j => by
      have a1 := (abs_le.1 (hnext j)).1
      have a2 : (3 * Lb + 2 : ℝ) ≤ x j := by exact_mod_cast (by have := hxX j; omega : 3 * Lb + 2 ≤ x j)
      have a3 := mul_le_mul_of_nonneg_right (hR2 (cyc D j)) (by positivity : (0 : ℝ) ≤ x j)
      have a4 := hLbR j
      have a5 := hLbR (j + 1)
      linarith
  have hPxT : Tendsto P.x atTop atTop := by rw [hPx]; exact hxT
  -- competitors
  have hcomp : ∀ m : ℕ+, (m : ℕ) ≤ D → ∀ ω : ℕ → A, ∃ B : ℝ, ∀ F : ℤ[X], Irreducible F →
      F.natDegree = m → B ≤ height F →
      (∀ j, P.k j = m → F ≠ P.polyS ω j ∧ F ≠ -P.polyS ω j) → Scheme.Beaten (V m) (P.point ω) F := by
    intro m hm ω
    have hgap : ∀ k : ℕ+, (k : ℕ) ≤ D → 0 < R k / 2 - D * Λ k := fun k hk => by
      rw [hR]
      have := mul_pos (hΛ k) (by linarith [hV1 k hk] : 0 < (V k + 1) / 2 - D)
      linarith
    have hthr : ∀ k : ℕ+, ∃ x0 : ℕ, (k : ℕ) ≤ D → (∀ P : Scheme b A c U Λ s R G, ∀ j, P.k j = k →
        x0 ≤ P.x j → ∀ ω : ℕ → A, ∀ F : ℤ[X], Irreducible F →
        F.natDegree = m → F ≠ P.polyS ω j → F ≠ -P.polyS ω j →
        (b : ℝ) ^ (U k / (4 * D) * P.x j) ≤ height F →
        (height F : ℝ) ^ (k : ℕ) ≤ (b : ℝ) ^ ((R k / 2 + (R k / 2 - D * Λ k) / 2) * P.x j) →
        Scheme.Beaten (V m) (P.point ω) F) ∧
        (∀ y : ℕ, x0 ≤ y → (Lb : ℝ) ≤ (R k / 2 - D * Λ k) / 2 * y) ∧
        ∀ P : Scheme b A c U Λ s R G, ∀ j, P.k j = k → x0 ≤ P.x j → ∀ ω : ℕ → A,
          (P.polyS ω j).natDegree = k := by
      intro k
      by_cases hk : (k : ℕ) ≤ D
      · have g0 := hgap k hk
        have hp : 0 < U k / (4 * D) := div_pos (hU0 k) (by linarith)
        have hmR : ((m : ℕ) : ℝ) ≤ D := by exact_mod_cast hm
        have hmΛ : (m : ℕ) * Λ k ≤ D * Λ k := mul_le_mul_of_nonneg_right hmR (hΛ k).le
        obtain ⟨y1, h1⟩ := Scheme.compete_res (G := G) h k m.ne_zero
          (Q := R k / 2 + (R k / 2 - D * Λ k) / 2) (V := V m) (hΛ k).le hp (by
            have a1 := hV2 m k hm hk
            have a2 : D * Λ k / (U k / (4 * D)) < V m - (((k : ℕ) - 1 : ℕ) : ℝ) := by
              rw [Nat.cast_sub k.pos]; push_cast; linarith
            rw [div_lt_iff₀ hp] at a2
            linarith) (by linarith)
        obtain ⟨y2, h2⟩ := slope_ge (ε := (R k / 2 - D * Λ k) / 2) (by linarith) Lb
        obtain ⟨y3, h3⟩ := Scheme.polyS_natDegree (G := G) h k
        exact ⟨max y1 (max y2 y3), fun _ => ⟨fun P j hj hx => h1 P j hj (by omega),
          fun y hy => h2 y (by omega), fun P j hj hx => h3 P j hj (by omega)⟩⟩
      · exact ⟨0, fun h' => absurd h' hk⟩
    choose y0 hy0 using hthr
    obtain ⟨Yb, hYb⟩ := bound_upto y0 D
    obtain ⟨j1, hj1⟩ := eventually_atTop.1 (hPxT.eventually_ge_atTop Yb)
    -- the ranges of heights
    set f : ℕ → ℝ := fun j => U (P.k j) / (4 * D) * P.x j with hf
    have hPkD : ∀ j, (P.k j : ℕ) ≤ D := fun j => by rw [hPk]; exact hkD j
    have hfT : Tendsto f atTop atTop := by
      have hstep : ∀ j : ℕ, (j : ℝ) / (4 * D) - Lb ≤ f (j + 1) := by
        intro j
        have a1 := (abs_le.1 (hnext j)).1
        have a2 : (j : ℝ) ≤ x j := by exact_mod_cast hxmono.id_le j
        have a3 := mul_le_mul_of_nonneg_right (hR2 (cyc D j)) (by positivity : (0 : ℝ) ≤ x j)
        have a4 : (j : ℝ) - Lb ≤ U (cyc D (j + 1)) * x (j + 1) := by linarith
        simp only [hf, hPk, hPx]
        have a5 : ((j : ℝ) - Lb) / (4 * D) ≤ U (cyc D (j + 1)) * x (j + 1) / (4 * D) := by gcongr
        have a6 : (Lb : ℝ) / (4 * D) ≤ Lb := div_le_self (by positivity) (by linarith)
        rw [sub_div] at a5
        rw [div_mul_eq_mul_div]; linarith
      refine (tendsto_add_atTop_iff_nat 1).1 (tendsto_atTop_mono hstep ?_)
      exact tendsto_atTop_add_const_right _ _
        (tendsto_natCast_atTop_atTop.atTop_div_const (by positivity))
    refine ⟨(b : ℝ) ^ f j1, fun F hF hFm hH hne => ?_⟩
    obtain ⟨j, hj, r1, r2⟩ := exists_range hb1 hfT j1 hH
    obtain ⟨c1, c2, c3⟩ := hy0 (P.k j) (hPkD j)
    have hyj : y0 (P.k j) ≤ P.x j := (hYb _ (hPkD j)).trans (hj1 j hj)
    have hlin := c2 _ hyj
    have hpow : (height F : ℝ) ^ (P.k j : ℕ) ≤
        (b : ℝ) ^ ((R (P.k j) / 2 + (R (P.k j) / 2 - D * Λ (P.k j)) / 2) * P.x j) := by
      have hH1 := one_le_height hF.ne_zero
      calc _ ≤ (height F : ℝ) ^ D := pow_le_pow_right₀ hH1 (hPkD j)
        _ ≤ ((b : ℝ) ^ f (j + 1)) ^ D := by gcongr
        _ = (b : ℝ) ^ (f (j + 1) * D) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        _ ≤ _ := by
            refine Real.rpow_le_rpow_of_exponent_le hb1.le ?_
            have a1 := (abs_le.1 (hnext j)).2
            simp only [hf, hPk, hPx] at hlin ⊢
            have a2 : U (cyc D (j + 1)) / (4 * D) * x (j + 1) * D =
                U (cyc D (j + 1)) * x (j + 1) / 4 := by field_simp
            rw [a2]; linarith [(Nat.cast_nonneg Lb : (0 : ℝ) ≤ Lb)]
    by_cases hkm : P.k j = m
    · exact c1 P j rfl hyj ω F hF hFm (hne j hkm).1 (hne j hkm).2 r1 hpow
    · have hd : ∀ e : ℤ[X], e.natDegree = (P.polyS ω j).natDegree → F ≠ e := by
        rintro e he rfl
        rw [c3 P j rfl hyj ω, hFm] at he
        exact hkm (PNat.eq he.symm)
      exact c1 P j rfl hyj ω F hF hFm (hd _ rfl) (hd _ (natDegree_neg _)) r1 hpow
  have hexact : ∀ m : ℕ+, (m : ℕ) ≤ D → ∀ ω : ℕ → A,
      PolyUpper m (V m + Δ m) (P.point ω) ∧ PolyLower m (V m + Δ m) (P.point ω) ∧
        RootUpper m (V m) (P.point ω) ∧ RootLower m (V m) (P.point ω) := fun m hm ω =>
    P.exact h m (hR m) (hs m) (by linarith [hs2 m, hR2 m]) (hΛ m) (hΔ m) hPxT
      (by rw [hPk]; exact cyc_infinite m hm) ω (hcomp m hm ω)
  refine ⟨{ξ | Transcendental ℚ ξ ∧ ∃ ω, ξ = P.point ω}, ?_, ?_, fun θ hθ hθk => ?_⟩
  · rintro ξ ⟨-, ω, rfl⟩; exact P.point_mem_digitSet ω
  · rintro ξ ⟨h1, ω, rfl⟩; exact ⟨h1, fun m hm => hexact m hm ω⟩
  -- the number of free positions
  have hθ1 : θ ≤ 1 := by
    refine (hθk (cyc D 0) (hkD 0)).trans ?_
    rw [div_le_one (by linarith [hR2 (cyc D 0)])]
    linarith [hR2 (cyc D 0), hU (cyc D 0)]
  have hN : ∀ n : ℕ, θ * n - (P.t 1 + 5 * Lb + 5) ≤ (P.freeSet n).card := by
    intro n
    have hn0 : (0 : ℝ) ≤ n := by positivity
    have hLb0 : (0 : ℝ) ≤ Lb := by positivity
    rcases lt_or_ge n (P.t 1) with hn | hn
    · have a1 : (n : ℝ) ≤ P.t 1 := by exact_mod_cast hn.le
      have a2 : θ * n ≤ 1 * n := by gcongr
      have a3 : (0 : ℝ) ≤ (P.freeSet n).card := by positivity
      linarith
    have hj1 : P.t (P.stage n) ≤ n := by
      have : P.t 1 ≤ n := hn
      exact Nat.findGreatest_spec (P := fun j => P.t j ≤ n) (m := 1)
        ((P.t_strictMono.id_le 1).trans hn) hn
    have hj0 : 1 ≤ P.stage n := Nat.le_findGreatest ((P.t_strictMono.id_le 1).trans hn) hn
    have hj2 : n < P.t (P.stage n + 1) := by
      by_contra hcon
      have h1 := Nat.le_findGreatest (P := fun j => P.t j ≤ n)
        ((P.t_strictMono.id_le _).trans (not_lt.1 hcon)) (not_lt.1 hcon)
      have h2 : P.stage n + 1 ≤ P.stage n := h1
      omega
    obtain ⟨i, hi⟩ : ∃ i, P.stage n = i + 1 := ⟨P.stage n - 1, by omega⟩
    rw [hi] at hj1 hj2
    have ht0 : 1 ≤ P.t (i + 1) := P.tpos _
    have hai := P.aT i
    have b1 := P.card_ge_block i (P.t (i + 1) - 1) 0 (by omega) (by omega) (by omega)
    have b2 : (0 : ℝ) ≤ (P.freeSet 0).card := by positivity
    rw [Nat.cast_sub ht0] at b1
    have c1 := abs_le.1 (P.anear i)
    have c2 := abs_le.1 (P.tnear (i + 1))
    have c3 := abs_le.1 (P.anear (i + 1))
    have c4 := abs_le.1 (hnext i)
    simp only [hPk, hPx] at c1 c2 c3
    have hLbP : ∀ j, ((G (P.k j)).L : ℝ) ≤ Lb := fun j => by rw [hPk]; exact hLbR j
    have c5 := hLbP i
    have c6 := hLbP (i + 1)
    have c7 := Real.sqrt_nonneg (x i : ℝ)
    have c8 := Real.sqrt_nonneg (x (i + 1) : ℝ)
    have hbase : (P.t (i + 1) : ℝ) / 2 - 2 * Lb - 2 ≤ (P.freeSet (P.t (i + 1) - 1)).card := by
      push_cast at b1; linarith
    have hθR : θ * (R (cyc D (i + 1)) * x (i + 1)) ≤ U (cyc D (i + 1)) * x (i + 1) / 2 := by
      have r0 : 0 < 2 * R (cyc D (i + 1)) := by linarith [hR2 (cyc D (i + 1))]
      have := (le_div_iff₀ r0).1 (hθk _ (hkD (i + 1)))
      have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ x (i + 1))
      linarith
    have hbound : ∀ r : ℝ, r ≤ R (cyc D (i + 1)) * x (i + 1) + Lb + 1 →
        θ * r ≤ P.t (i + 1) / 2 + 2 * Lb + 1 := fun r hr => by
      have d1 := mul_le_mul_of_nonneg_left hr hθ.le
      have d2 : θ * (Lb + 1) ≤ 1 * (Lb + 1) := by gcongr
      linarith
    have ht1 : (0 : ℝ) ≤ P.t 1 := by positivity
    rcases le_or_gt n (P.a (i + 1) + 1) with hna | hna
    · have d1 : (n : ℝ) ≤ P.a (i + 1) + 1 := by exact_mod_cast hna
      have d2 := hbound n (by linarith)
      have d3 : ((P.freeSet (P.t (i + 1) - 1)).card : ℝ) ≤ (P.freeSet n).card := by
        exact_mod_cast P.card_mono (by omega)
      linarith
    · have hta := P.ta (i + 1)
      have d1 := P.card_ge_block (i + 1) n (P.t (i + 1) - 1) hj2 (by omega) (by omega)
      have d2 := hbound (P.a (i + 1) + 1) (by linarith)
      have d3 : (P.a (i + 1) : ℝ) + 1 ≤ n := by exact_mod_cast hna.le
      have d4 : θ * (n - (P.a (i + 1) + 1)) ≤ 1 * (n - (P.a (i + 1) + 1)) := by
        gcongr
      linarith
  have hNT : Tendsto (fun n => (P.freeSet n).card) atTop atTop := by
    refine (tendsto_natCast_atTop_iff (R := ℝ)).1 (tendsto_atTop_mono hN ?_)
    exact tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop hθ)
  refine P.le_dimH h hθ hN fun h0 => ?_
  have hprob := mu_prob h
  have h1 := P.ae_transcendental h hNT
  have h2 : (Set.univ : Set (ℕ → A)) ⊆ {ω | P.point ω ∈ {ξ | Transcendental ℚ ξ ∧ ∃ ω, ξ = P.point ω}} ∪
      {ω | ¬ Transcendental ℚ (P.point ω)} := fun ω _ => by
    by_cases ht : Transcendental ℚ (P.point ω)
    · exact Or.inl ⟨ht, ω, rfl⟩
    · exact Or.inr ht
  have h3 := (measure_mono h2).trans (measure_union_le (μ := mu A) _ _)
  rw [h0, h1, measure_univ, add_zero] at h3
  exact absurd h3 (by simp)

/-- **The finite-degree theorem**, with the explicit threshold and dimension bound (4). -/
theorem finite_degrees {b c : ℕ} {A : Finset ℕ} (h : DigitCondition b A c) {D : ℕ} (hD : 2 ≤ D)
    {V Δ : ℕ → ℝ} (hΔ1 : Δ 1 = 0) (hΔ : ∀ k, 2 ≤ k → k ≤ D → 0 ≤ Δ k ∧ Δ k < 2 * (k - 1) / k)
    (hV1 : ∀ i ∈ Icc 1 D, 2 * (D : ℝ) < V i)
    (hV2 : ∀ i ∈ Icc 1 D, ∀ k ∈ Icc 1 D,
      (k : ℝ) - 1 + D * aPar (Δ k) k / (uPar (Δ k) k / (4 * D)) < V i) :
    ∃ E : Set ℝ, E ⊆ digitSet b A ∧
      (∀ ξ ∈ E, Transcendental ℚ ξ ∧ ∀ n ∈ Icc 1 D,
        (eStar n ξ = (V n : EReal) ∧ eExp n ξ = ((V n + Δ n : ℝ) : EReal)) ∧
          wStar n ξ = ⨆ k ∈ Icc 1 n, (V k : EReal) ∧
          wExp n ξ = ⨆ k ∈ Icc 1 n, ((V k + Δ k : ℝ) : EReal)) ∧
      ∀ θ : ℝ, 0 < θ → (∀ k ∈ Icc 1 D, θ ≤ uPar (Δ k) k / (2 * (aPar (Δ k) k * (V k + 1)))) →
        ENNReal.ofReal (Real.log A.card / Real.log b * θ) ≤ dimH E := by
  have hb := h.two_le
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hDR : (2 : ℝ) ≤ D := by exact_mod_cast hD
  -- parameters in every degree
  let Δ' : ℕ → ℝ := fun k => if k ≤ D then Δ k else 0
  let V' : ℕ → ℝ := fun k => if k ≤ D then V k else 4
  let U : ℕ → ℝ := fun k => uPar (Δ' k) k
  let Λ : ℕ → ℝ := fun k => aPar (Δ' k) k
  let s : ℕ → ℝ := fun k => stageS (uPar (Δ' k) k) (Δ' k) k
  let R : ℕ → ℝ := fun k => Λ k * (V' k + 1)
  have hΔ' : ∀ k, 1 ≤ k → (k = 1 → Δ' k = 0) ∧ (2 ≤ k → 0 ≤ Δ' k) ∧
      (2 ≤ k → Δ' k < 2 * (k - 1) / k) := by
    intro k hk
    simp only [Δ']
    by_cases hkD : k ≤ D
    · simp only [ite_eq_left hkD]
      exact ⟨fun e => by subst e; exact hΔ1, fun h2 => (hΔ k h2 hkD).1, fun h2 => (hΔ k h2 hkD).2⟩
    · simp only [ite_eq_right hkD]
      refine ⟨fun _ => trivial, fun _ => le_rfl, fun h2 => ?_⟩
      have : (2 : ℝ) ≤ k := by exact_mod_cast h2
      exact div_pos (by linarith) (by linarith)
  have hU : ∀ k, 1 ≤ k → 0 < U k ∧ U k ≤ 1 / 2 ∧ (2 ≤ k → 0 ≤ k * Δ' k / (k - 1)) ∧
      (2 ≤ k → k * Δ' k / (k - 1) < 2 / (1 + U k)) := fun k hk =>
    uPar_facts hk (hΔ' k hk).2.1 (hΔ' k hk).2.2
  have hF : ∀ k, 1 ≤ k → 0 < Λ k ∧ U k ≤ Λ k ∧ Λ k ≤ k * (1 + U k) ∧ (2 ≤ k → (k : ℝ) ≤ Λ k) ∧
      0 ≤ s k ∧ s k < 2 ∧ ((k : ℝ) - 1) * s k = Λ k * Δ' k ∧ 0 ≤ Δ' k := fun k hk =>
    stage_facts hk (hU k hk).1 (hU k hk).2.1 (hΔ' k hk).1 (hU k hk).2.2.1 (hU k hk).2.2.2
  have hΛ2 : ∀ k, 1 ≤ k → 1 / 2 ≤ Λ k := by
    intro k hk
    rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
    · simp [Λ, aPar, stageA, uPar]
    · have := (hF k hk).2.2.2.1 hk2
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      linarith
  have hV4 : ∀ k, 1 ≤ k → 4 ≤ V' k := by
    intro k hk
    simp only [V']
    split_ifs with hkD
    · linarith [hV1 k (mem_Icc.2 ⟨hk, hkD⟩)]
    · exact le_rfl
  have hR : ∀ k, 1 ≤ k → 5 / 2 ≤ R k := fun k hk => by
    have := hΛ2 k hk; have := hV4 k hk; simp only [R]; nlinarith
  have G : ∀ k : ℕ+, Gadget b A c k (U k) (Λ k) (s k) (R k) := fun k => Classical.choice
    (exists_gadget h k.pos (hU k k.pos).1 (hU k k.pos).2.1 (hU k k.pos).2.2.1 (hU k k.pos).2.2.2 (R k))
  have hle : ∀ k, k ≤ D → Δ' k = Δ k ∧ V' k = V k := fun k hk =>
    ⟨ite_eq_left hk, ite_eq_left hk⟩
  obtain ⟨E, e1, e2, e3⟩ := finite_core (Λ := Λ) (s := s) (R := R) (V := V') (Δ := Δ') h hD G
    (fun k => (hU k k.pos).1) (fun k => (hU k k.pos).2.1) (fun k => (hF k k.pos).1)
    (fun k => (hF k k.pos).2.2.2.2.2.1) (fun k => (hF k k.pos).2.2.2.2.2.2.1)
    (fun k => (hF k k.pos).2.2.2.2.2.2.2) (fun k => rfl) (fun k => hR k k.pos)
    (fun k hk => by rw [(hle k hk).2]; exact hV1 k (mem_Icc.2 ⟨k.pos, hk⟩))
    (fun i k hi hk => by
      have := hV2 i (mem_Icc.2 ⟨i.pos, hi⟩) k (mem_Icc.2 ⟨k.pos, hk⟩)
      simp only [Λ, U]
      rw [(hle i hi).2, (hle k hk).1]; exact this)
  refine ⟨E, e1, fun ξ hξ => ⟨(e2 ξ hξ).1, fun n hn => ?_⟩, fun θ hθ hθk => ?_⟩
  · obtain ⟨n1, n2⟩ := mem_Icc.1 hn
    refine all_exponents (e2 ξ hξ).1 n1 (fun k hk => ?_) fun k hk => ?_
    all_goals
      obtain ⟨k1, k2⟩ := mem_Icc.1 hk
      have hkD : k ≤ D := k2.trans n2
    · have a1 := hV4 k k1
      have a2 := (hF k k1).2.2.2.2.2.2.2
      rw [(hle k hkD).2] at a1
      rw [(hle k hkD).1] at a2
      linarith
    · have := (e2 ξ hξ).2 ⟨k, k1⟩ hkD
      simp only [PNat.mk_coe, (hle k hkD).1, (hle k hkD).2] at this
      exact this
  · have := e3 θ hθ fun k hk => by
      have := hθk k (mem_Icc.2 ⟨k.pos, hk⟩)
      simp only [R, Λ, U]
      rw [(hle k hk).1, (hle k hk).2]; exact this
    rwa [sdim, Real.logb] at this


end

end CantorMahlerKoksma
