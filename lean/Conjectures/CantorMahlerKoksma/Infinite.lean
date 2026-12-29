import Conjectures.CantorMahlerKoksma.Dim
import Conjectures.CantorMahlerKoksma.Exclude
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# All degrees

The parameters of the all-degree theorem and its proof. Every degree recurs infinitely often, each
scale is chosen after all thresholds of the stage, and almost every choice of the free digits avoids
all unwanted polynomials.
-/

namespace CantorMahlerKoksma

open Finset Filter Topology Polynomial MeasureTheory
open scoped ENNReal NNReal

noncomputable section

/-- The degrees `1 + v₂(j+1)`, in which every positive integer recurs. -/
def dyadic (j : ℕ) : ℕ+ := (padicValNat 2 (j + 1)).succPNat

theorem dyadic_infinite (m : ℕ+) : {j | dyadic j = m}.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun i : ℕ => 2 ^ ((m : ℕ) - 1) * (2 * i + 1) - 1) ?_ ?_
  · intro i i' h
    have h1 : 0 < 2 ^ ((m : ℕ) - 1) * (2 * i + 1) := by positivity
    have h2 : 0 < 2 ^ ((m : ℕ) - 1) * (2 * i' + 1) := by positivity
    have : 2 ^ ((m : ℕ) - 1) * (2 * i + 1) = 2 ^ ((m : ℕ) - 1) * (2 * i' + 1) := by
      simp only at h; omega
    have := Nat.eq_of_mul_eq_mul_left (by positivity) this
    omega
  · intro i
    apply PNat.eq
    have h1 : 0 < 2 ^ ((m : ℕ) - 1) * (2 * i + 1) := by positivity
    have hm := m.pos
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [dyadic, Nat.sub_add_cancel h1, Nat.succPNat_coe, padicValNat.mul (by positivity) (by omega),
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by omega)]
    omega

/-- Schemes whose scales grow as fast as required. -/
theorem exists_fast_scheme {b c : ℕ} {A : Finset ℕ} {u : ℝ} {Λ s R : ℕ → ℝ}
    (G : ∀ k : ℕ+, Gadget b A c k u (Λ k) (s k) (R k)) (hu0 : 0 < u) (hu : u ≤ 1 / 2)
    (hR : ∀ k : ℕ+, 1 < R k) (k : ℕ → ℕ+) (T : ℕ → ℕ) :
    ∃ P : Scheme b A c (fun _ => u) Λ s R G, P.k = k ∧ (∀ j, T j ≤ P.x j) ∧
      ∀ j : ℕ, ((j : ℝ) + 4) * (R (P.k j) * P.x j + (G (P.k j)).L) + (G (P.k (j + 1))).L ≤
        u * P.x (j + 1) := by
  obtain ⟨T0, hT0⟩ := exists_scheme (U := fun _ => u) G (fun _ => hu0) (fun _ => hu) hR
  have step : ∀ j N : ℕ, ∃ n : ℕ, n ≡ (G (k j)).ρ [MOD (G (k j)).L] ∧ N ≤ n := fun j N => by
    refine ⟨(G (k j)).ρ + (G (k j)).L * N, by simp [Nat.ModEq], ?_⟩
    have := Nat.le_mul_of_pos_left N (G (k j)).L_pos; omega
  choose f f1 f2 using step
  let B : ℕ → ℕ → ℕ := fun j n => max (max (T j) (T0 (k j)))
    ⌈((j + 4) * (R (k (j - 1)) * n + (G (k (j - 1))).L) + 2 + (G (k j)).L) / u⌉₊
  obtain ⟨x, hx0, hxs⟩ : ∃ x : ℕ → ℕ, x 0 = f 0 (B 0 0) ∧ ∀ j, x (j + 1) = f (j + 1) (B (j + 1) (x j)) :=
    ⟨fun j => Nat.rec (f 0 (B 0 0)) (fun j n => f (j + 1) (B (j + 1) n)) j, rfl, fun _ => rfl⟩
  have hx : ∀ j, x j ≡ (G (k j)).ρ [MOD (G (k j)).L] ∧ max (T j) (T0 (k j)) ≤ x j := by
    intro j
    cases j with
    | zero => rw [hx0]; exact ⟨f1 _ _, (le_max_left _ _).trans (f2 0 (B 0 0))⟩
    | succ j => rw [hxs]; exact ⟨f1 _ _, (le_max_left _ _).trans (f2 (j + 1) (B (j + 1) (x j)))⟩
  have hgrow : ∀ j : ℕ, ((j : ℝ) + 5) * (R (k j) * (x j : ℝ) + (G (k j)).L) + 2 + (G (k (j + 1))).L ≤
      u * (x (j + 1) : ℝ) := by
    intro j
    have h1 := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).2
      ((le_max_right _ _).trans (f2 (j + 1) (B (j + 1) (x j)))))
    rw [div_le_iff₀ hu0] at h1
    rw [hxs]
    push_cast at h1
    rw [Nat.add_sub_cancel] at h1
    linarith
  have hRx : ∀ j, 0 ≤ R (k j) * (x j : ℝ) + (G (k j)).L := fun j =>
    add_nonneg (mul_nonneg (by linarith [hR (k j)]) (by positivity)) (by positivity)
  obtain ⟨P, hPk, hPx⟩ := hT0 k x (fun j => (hx j).1) (fun j => (le_max_right _ _).trans (hx j).2)
    fun j => by
      have := hgrow j
      have := mul_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) + 4) (hRx j)
      linarith
  refine ⟨P, hPk, fun j => ?_, fun j => ?_⟩
  · rw [hPx]; exact (le_max_left _ _).trans (hx j).2
  · rw [hPk, hPx]
    have := hgrow j
    have := hRx j
    linarith

/-- The exponent `η_m` of the first range of heights. -/
def etaPar (u σ : ℝ) (m : ℕ) : ℝ := u * σ / (16 * (m + 1))

open Classical in
/-- The exponent of the height `H₀` where counting begins, at a stage of degree `k`. -/
def topPar (u σ : ℝ) (V R : ℕ → ℝ) (m k : ℕ) : ℝ :=
  if m ≤ k ∨ 4 * (m : ℝ) ≤ V k then R k / (4 * (m + 1)) else etaPar u σ m

theorem etaPar_facts {u σ v : ℝ} {m : ℕ} (hu0 : 0 < u) (hu : u ≤ 1 / 2) (hσ0 : 0 < σ)
    (hm : 1 ≤ m) (hv : 4096 * (m : ℝ) ^ 3 ≤ u * σ * v) :
    0 < etaPar u σ m ∧ etaPar u σ m * (m + 1) ≤ σ / 32 ∧ 8192 * (m : ℝ) ^ 3 ≤ σ * v ∧
      128 * (m : ℝ) ^ 2 ≤ etaPar u σ m * v := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm3 : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
  have hv0 : 0 < v := pos_of_mul_pos_right (a := u * σ) (by linarith) (by positivity)
  have hη : 0 < etaPar u σ m := by unfold etaPar; positivity
  refine ⟨hη, ?_, ?_, ?_⟩
  · have : etaPar u σ m * (m + 1) = u * σ / 16 := by unfold etaPar; field_simp
    rw [this]; nlinarith
  · have : u * (σ * v) ≤ 1 / 2 * (σ * v) := by gcongr
    linarith
  · have : etaPar u σ m * v = u * σ * v / (16 * (m + 1)) := by unfold etaPar; ring
    rw [this, le_div_iff₀ (by positivity)]
    have : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := pow_le_pow_right₀ hmR (by norm_num)
    nlinarith

/-- The exponent of the first term of the counting bound. -/
theorem first_exponent {u σ : ℝ} {V R : ℕ → ℝ} {Λ : ℝ} {m k : ℕ} (hu0 : 0 < u) (hu : u ≤ 1 / 2)
    (hσ0 : 0 < σ) (hσ : σ ≤ 1) (hm : 1 ≤ m) (hv : 4096 * (m : ℝ) ^ 3 ≤ u * σ * V m)
    (hΛ : Λ ≤ k * (1 + u)) (hR : R k = Λ * (V k + 1)) (hR1 : 1 ≤ R k) (hV : 0 ≤ V k) :
    σ * R k + (m + 3 - σ * (V m - 2 * m)) * topPar u σ V R m k ≤ -σ := by
  obtain ⟨h1, h2, h3, h4⟩ := etaPar_facts hu0 hu hσ0 hm hv
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (m : ℝ) ≤ (m : ℝ) ^ 3 := le_self_pow₀ hmR (by norm_num)
  have hσm : σ * (2 * m) ≤ 1 * (2 * m) := by gcongr
  unfold topPar
  split_ifs with hc
  · have h5 : (m : ℝ) + 3 - σ * (V m - 2 * m) ≤ -8 * (m + 1) := by nlinarith
    have h6 := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ R k / (4 * ((m : ℝ) + 1)))
    have h7 : -8 * ((m : ℝ) + 1) * (R k / (4 * (m + 1))) = -2 * R k := by field_simp; norm_num
    rw [h7] at h6
    nlinarith
  · push Not at hc
    obtain ⟨c1, c2⟩ := hc
    have hkm : (k : ℝ) ≤ m := by exact_mod_cast c1.le
    have h5 : R k ≤ 15 / 2 * (m : ℝ) ^ 2 := by
      rw [hR]
      calc Λ * (V k + 1) ≤ (m * (3 / 2)) * (5 * m) := by
            refine mul_le_mul (hΛ.trans ?_) (by linarith) (by linarith) (by positivity)
            gcongr; linarith
        _ = _ := by ring
    have h6 : 128 * (m : ℝ) ^ 2 * σ ≤ etaPar u σ m * V m * σ := by gcongr
    have h7 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hmR
    have h8 : σ * R k ≤ σ * (15 / 2 * (m : ℝ) ^ 2) := by gcongr
    have h9 : ((m : ℝ) + 3 + σ * (2 * m)) * etaPar u σ m ≤ 3 * (etaPar u σ m * (m + 1)) := by
      nlinarith
    have h10 : σ * 1 ≤ σ * (m : ℝ) ^ 2 := by gcongr
    linarith

namespace Scheme

variable {b c : ℕ} {A : Finset ℕ} {u : ℝ} {Λ s R V : ℕ → ℝ}
  {G : ∀ k : ℕ+, Gadget b A c k u (Λ k) (s k) (R k)} (h : DigitCondition b A c)
include h

/-- **The counted range.** The exceptional probability decays with the scale. -/
theorem bad_small (hu0 : 0 < u) (hu : u ≤ 1 / 2)
    (hV : ∀ k : ℕ+, 4096 * ((k : ℕ) : ℝ) ^ 3 ≤ u * sdim b A * V k)
    (hΛ : ∀ k : ℕ+, Λ k ≤ (k : ℕ) * (1 + u)) (hR : ∀ k : ℕ+, R k = Λ k * (V k + 1))
    (hR1 : ∀ k : ℕ+, 1 ≤ R k) (m : ℕ+) :
    ∃ K : ℝ, 0 < K ∧ ∀ (P : Scheme b A c (fun _ => u) Λ s R G) (j : ℕ),
      4 * (R (P.k j) * P.x j) + (G (P.k j)).L + (G (P.k (j + 1))).L ≤ u * P.x (j + 1) →
      (mu A).real (P.Bad h m (V m) ((b : ℝ) ^ (topPar u (sdim b A) V R m (P.k j) * P.x j))
        ((b : ℝ) ^ (etaPar u (sdim b A) m * P.x (j + 1)))) ≤
        K * (b : ℝ) ^ ((G (P.k j)).L + (G (P.k (j + 1))).L - sdim b A * P.x j) := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast h.two_le
  have hb0 : (0 : ℝ) < b := by linarith
  have hs := sdim_pos h
  have hs1 := sdim_le_one h
  set σ := sdim b A with hσ
  have mono : ∀ {r s : ℝ}, r ≤ s → (b : ℝ) ^ r ≤ (b : ℝ) ^ s := fun h =>
    Real.rpow_le_rpow_of_exponent_le hb1.le h
  have hm := m.pos
  have hmR : (1 : ℝ) ≤ (m : ℕ) := by exact_mod_cast hm
  obtain ⟨K, hK, hbad⟩ := bad_le (U := fun _ => u) (G := G) h m m.ne_zero
  obtain ⟨h1, h2, h3, h4⟩ := etaPar_facts hu0 hu hs hm (hV m)
  have hV0 : ∀ k : ℕ+, 0 ≤ V k := fun k => by
    have h1 : 0 ≤ u * σ * V k := le_trans (by positivity) (hV k)
    exact nonneg_of_mul_nonneg_right h1 (by positivity)
  refine ⟨2 * K, by positivity, fun P j hgr => ?_⟩
  have htop : 0 ≤ topPar u σ V R m (P.k j) := by
    unfold topPar; split_ifs
    · have := hR1 (P.k j); positivity
    · exact h1.le
  have hm1 : ((m : ℕ) : ℝ) ≤ ((m : ℕ) : ℝ) ^ 3 := le_self_pow₀ hmR (by norm_num)
  have hσm : σ * (2 * (m : ℕ)) ≤ 1 * (2 * (m : ℕ)) := by gcongr
  refine (hbad P j (V m) _ _ (Real.one_le_rpow hb1.le (by positivity)) (by positivity)
    (by nlinarith)).trans ?_
  set L := ((G (P.k j)).L : ℝ) with hL
  set L' := ((G (P.k (j + 1))).L : ℝ) with hL'
  have hL0 : 0 ≤ L := by positivity
  have hL0' : 0 ≤ L' := by positivity
  set X := (P.x j : ℝ) with hX
  have hX0 : 0 ≤ X := by positivity
  have ha : (P.a j : ℝ) ≤ R (P.k j) * X + L := by
    have a1 := (abs_le.1 (P.anear j)).2
    have := Real.sqrt_nonneg X
    linarith
  have ht : u * P.x (j + 1) - L' ≤ P.t (j + 1) := by
    have a1 := (abs_le.1 (P.tnear (j + 1))).1
    linarith
  have hRX : X ≤ R (P.k j) * X := le_mul_of_one_le_left hX0 (hR1 _)
  have hσa := mul_le_mul_of_nonneg_left ha hs.le
  have hσL : σ * (L + L') ≤ 1 * (L + L') := by gcongr
  have e1 : (b : ℝ) ^ (σ * P.a j) * ((b : ℝ) ^ (topPar u σ V R m (P.k j) * X)) ^
      ((m : ℕ) + 3 - σ * (V m - 2 * (m : ℕ))) ≤ (b : ℝ) ^ (L + L' - σ * X) := by
    rw [← Real.rpow_mul hb0.le, ← Real.rpow_add hb0]
    refine mono ?_
    have f1 := first_exponent (R := R) hu0 hu hs hs1 hm (hV m) (hΛ (P.k j)) (hR _) (hR1 _)
      (hV0 _)
    have f2 := mul_le_mul_of_nonneg_right f1 hX0
    linarith [mul_nonneg hs.le hL0']
  have e2 : (b : ℝ) ^ (σ * P.a j) * (((b : ℝ) ^ (etaPar u σ m * P.x (j + 1))) ^ ((m : ℕ) + 2) *
      (b : ℝ) ^ (-(σ * P.t (j + 1)))) ≤ (b : ℝ) ^ (L + L' - σ * X) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le, ← Real.rpow_add hb0, ← Real.rpow_add hb0]
    refine mono ?_
    push_cast
    have f1 : etaPar u σ m * ((m : ℕ) + 2) ≤ u * σ / 8 := by
      have : etaPar u σ m * ((m : ℕ) + 1) = u * σ / 16 := by unfold etaPar; field_simp
      nlinarith
    have f2 := mul_le_mul_of_nonneg_right f1 (by positivity : (0 : ℝ) ≤ P.x (j + 1))
    have f3 := mul_le_mul_of_nonneg_left ht hs.le
    have f4 := mul_le_mul_of_nonneg_left hgr hs.le
    have f5 := mul_le_mul_of_nonneg_left hRX hs.le
    have f6 := mul_nonneg hs.le hX0
    have f7 := mul_nonneg hs.le (add_nonneg hL0 hL0')
    linarith
  calc _ = K * ((b : ℝ) ^ (σ * P.a j) * ((b : ℝ) ^ (topPar u σ V R m (P.k j) * X)) ^
        ((m : ℕ) + 3 - σ * (V m - 2 * (m : ℕ))) + (b : ℝ) ^ (σ * P.a j) *
        (((b : ℝ) ^ (etaPar u σ m * P.x (j + 1))) ^ ((m : ℕ) + 2) *
          (b : ℝ) ^ (-(σ * P.t (j + 1))))) := by ring
    _ ≤ K * ((b : ℝ) ^ (L + L' - σ * X) + (b : ℝ) ^ (L + L' - σ * X)) := by gcongr
    _ = _ := by ring

/-- **The first range.** Every competitor fails there. -/
theorem first_range (hu0 : 0 < u) (hu : u ≤ 1 / 2)
    (hV : ∀ k : ℕ+, 4096 * ((k : ℕ) : ℝ) ^ 3 ≤ u * sdim b A * V k) (hΛu : ∀ k : ℕ+, u ≤ Λ k)
    (hΛ : ∀ k : ℕ+, Λ k ≤ (k : ℕ) * (1 + u)) (hR : ∀ k : ℕ+, R k = Λ k * (V k + 1)) (m k : ℕ+) :
    ∃ N : ℕ, ∀ P : Scheme b A c (fun _ => u) Λ s R G, ∀ j, P.k j = k → N ≤ P.x j → ∀ ω : ℕ → A,
      ∀ F : ℤ[X], Irreducible F → F.natDegree = m →
      (P.k j = m → F ≠ P.polyS ω j ∧ F ≠ -P.polyS ω j) →
      (b : ℝ) ^ (etaPar u (sdim b A) m * P.x j) ≤ height F →
      (height F : ℝ) < (b : ℝ) ^ (topPar u (sdim b A) V R m k * P.x j) →
      Beaten (V m) (P.point ω) F := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast h.two_le
  have hb0 : (0 : ℝ) < b := by linarith
  have hs := sdim_pos h
  have hs1 := sdim_le_one h
  set σ := sdim b A with hσ
  have hm := m.pos
  have hmR : (1 : ℝ) ≤ (m : ℕ) := by exact_mod_cast hm
  have hkR : (1 : ℝ) ≤ (k : ℕ) := by exact_mod_cast k.pos
  obtain ⟨h1, h2, h3, h4⟩ := etaPar_facts hu0 hu hs hm (hV m)
  obtain ⟨-, -, k3, -⟩ := etaPar_facts hu0 hu hs k.pos (hV k)
  have hη : etaPar u σ m * (m : ℕ) ≤ 1 := by nlinarith
  have hV0 : ∀ k : ℕ+, 0 ≤ V k := fun k => by
    have h1 : 0 ≤ u * σ * V k := le_trans (by positivity) (hV k)
    exact nonneg_of_mul_nonneg_right h1 (by positivity)
  have hΛk := hu0.trans_le (hΛu k)
  have hRu : 4096 * ((k : ℕ) : ℝ) ^ 3 ≤ R k := by
    rw [hR]
    calc _ ≤ u * σ * V k := hV k
      _ ≤ u * 1 * V k := by have := hV0 k; gcongr
      _ ≤ Λ k * (V k + 1) := by have := hV0 k; have := hΛu k; rw [mul_one]; gcongr; linarith
  have hk3 : (1 : ℝ) ≤ ((k : ℕ) : ℝ) ^ 3 := one_le_pow₀ hkR
  have hR0 : 0 < R k := by linarith
  have hm2 : ((m : ℕ) : ℝ) ≤ ((m : ℕ) : ℝ) ^ 2 := le_self_pow₀ hmR (by norm_num)
  -- powers of the height
  have hpow : ∀ (H : ℝ) (y : ℕ) (e : ℕ), 1 ≤ H → e ≤ (m : ℕ) + 1 →
      H < (b : ℝ) ^ (R k / (4 * ((m : ℕ) + 1)) * y) → H ^ e ≤ (b : ℝ) ^ (R k / 4 * y) := by
    intro H y e hH he hHy
    calc H ^ e ≤ H ^ ((m : ℕ) + 1) := pow_le_pow_right₀ hH he
      _ ≤ ((b : ℝ) ^ (R k / (4 * ((m : ℕ) + 1)) * y)) ^ ((m : ℕ) + 1) := by gcongr
      _ = _ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
          congr 1; push_cast; field_simp
  by_cases hc : (m : ℕ) ≤ k ∨ 4 * ((m : ℕ) : ℝ) ≤ V k
  · have htop : topPar u σ V R m k = R k / (4 * ((m : ℕ) + 1)) := ite_eq_left hc
    rw [htop]
    by_cases hmk : (m : ℕ) < k
    · have hmkR : ((m : ℕ) : ℝ) ≤ (k : ℕ) := by exact_mod_cast hmk.le
      have hm3 : ((m : ℕ) : ℝ) ^ 2 ≤ ((k : ℕ) : ℝ) ^ 3 :=
        (pow_le_pow_left₀ (by positivity) hmkR 2).trans (pow_le_pow_right₀ hkR (by norm_num))
      obtain ⟨N, hN⟩ := compete_low (U := fun _ => u) (G := G) h k hm hmk h1 (Q := R k / 4)
        (V := V m) (by nlinarith) (by linarith)
      exact ⟨N, fun P j hj hx ω F hF hFm _ g1 g2 => hN P j hj hx ω F hF hFm g1
        (hpow _ _ _ (one_le_height hF.ne_zero) le_rfl g2)⟩
    · rw [not_lt] at hmk
      have hkmR : ((k : ℕ) : ℝ) ≤ (m : ℕ) := by exact_mod_cast hmk
      have hVk : 4 * ((m : ℕ) : ℝ) ≤ V k := by
        rcases hc with hc | hc
        · have : (m : ℕ) = k := le_antisymm hc hmk
          rw [this]
          have : ((k : ℕ) : ℝ) ≤ ((k : ℕ) : ℝ) ^ 3 := le_self_pow₀ hkR (by norm_num)
          have : σ * V k ≤ 1 * V k := by have := hV0 k; gcongr
          linarith
        · exact hc
      have hmΛ : ((m : ℕ) : ℝ) * Λ k ≤ 3 / 2 * ((m : ℕ) : ℝ) ^ 2 := by
        calc ((m : ℕ) : ℝ) * Λ k ≤ (m : ℕ) * ((m : ℕ) * (3 / 2)) := by
              gcongr
              exact (hΛ k).trans (by gcongr; linarith)
          _ = _ := by ring
      obtain ⟨N, hN⟩ := compete_res (U := fun _ => u) (G := G) h k m.ne_zero hΛk.le h1
        (Q := R k / 4) (V := V m) (by
          have e1 : ((((k : ℕ) - 1 : ℕ)) : ℝ) ≤ (m : ℕ) := by exact_mod_cast (by omega)
          have e2 := mul_le_mul_of_nonneg_left e1 h1.le
          nlinarith) (by rw [hR]; nlinarith)
      obtain ⟨N', hN'⟩ := polyS_natDegree (U := fun _ => u) (G := G) h k
      refine ⟨max N N', fun P j hj hx ω F hF hFm hne g1 g2 => ?_⟩
      have hne' : F ≠ P.polyS ω j ∧ F ≠ -P.polyS ω j := by
        by_cases hkm : P.k j = m
        · exact hne hkm
        · have hd := hN' P j hj (by omega) ω
          have : ∀ e : ℤ[X], e.natDegree = (P.polyS ω j).natDegree → F ≠ e := by
            rintro e he rfl
            rw [hd, hFm] at he
            exact hkm (hj.trans (PNat.eq he.symm))
          exact ⟨this _ rfl, this _ (natDegree_neg _)⟩
      exact hN P j hj (by omega) ω F hF hFm hne'.1 hne'.2 g1
        (hpow _ _ _ (one_le_height hF.ne_zero) (by omega) g2)
  · have htop : topPar u σ V R m k = etaPar u σ m := ite_eq_right hc
    rw [htop]
    exact ⟨0, fun P j _ _ ω F _ _ _ g1 g2 => absurd g1 (not_le.2 g2)⟩

end Scheme

/-- The construction in all degrees. -/
theorem infinite_core {b c : ℕ} {A : Finset ℕ} (h : DigitCondition b A c) {u : ℝ}
    {Λ s R V Δ : ℕ → ℝ} (G : ∀ k : ℕ+, Gadget b A c k u (Λ k) (s k) (R k)) (hu0 : 0 < u)
    (hu : u ≤ 1 / 2) (hV : ∀ k : ℕ+, 4096 * ((k : ℕ) : ℝ) ^ 3 ≤ u * sdim b A * V k)
    (hΛu : ∀ k : ℕ+, u ≤ Λ k) (hΛ : ∀ k : ℕ+, Λ k ≤ (k : ℕ) * (1 + u)) (hs2 : ∀ k : ℕ+, s k < 2)
    (hs : ∀ k : ℕ+, ((k : ℕ) - 1 : ℝ) * s k = Λ k * Δ k) (hΔ : ∀ k : ℕ+, 0 ≤ Δ k)
    (hR : ∀ k : ℕ+, R k = Λ k * (V k + 1)) :
    ∃ E : Set ℝ, E ⊆ digitSet b A ∧ dimH E = 0 ∧ packingDim E = ENNReal.ofReal (sdim b A) ∧
      ∀ ξ ∈ E, Transcendental ℚ ξ ∧ ∀ m : ℕ+,
        PolyUpper m (V m + Δ m) ξ ∧ PolyLower m (V m + Δ m) ξ ∧ RootUpper m (V m) ξ ∧
          RootLower m (V m) ξ := by
  have := mu_prob h
  have hb1 : (1 : ℝ) < b := by exact_mod_cast h.two_le
  have hb0 : (0 : ℝ) < b := by linarith
  have hs0 := sdim_pos h
  have hs1 := sdim_le_one h
  set σ := sdim b A with hσ
  have hV0 : ∀ k : ℕ+, 0 ≤ V k := fun k => by
    have h1 : 0 ≤ u * σ * V k := le_trans (by positivity) (hV k)
    exact nonneg_of_mul_nonneg_right h1 (by positivity)
  have hRk : ∀ k : ℕ+, 4096 * ((k : ℕ) : ℝ) ≤ R k := fun k => by
    have hkR : (1 : ℝ) ≤ (k : ℕ) := by exact_mod_cast k.pos
    have h0 := hV0 k
    have h1 := hΛu k
    rw [hR]
    calc 4096 * ((k : ℕ) : ℝ) ≤ 4096 * ((k : ℕ) : ℝ) ^ 3 := by
          gcongr; exact le_self_pow₀ hkR (by norm_num)
      _ ≤ u * σ * V k := hV k
      _ ≤ u * 1 * V k := by gcongr
      _ ≤ Λ k * (V k + 1) := by
          rw [mul_one]
          exact mul_le_mul h1 (by linarith) h0 (by linarith)
  have hR2 : ∀ k : ℕ+, 2 < R k := fun k => by
    have hkR : (1 : ℝ) ≤ (k : ℕ) := by exact_mod_cast k.pos
    linarith [hRk k]
  -- thresholds
  choose N1 hN1 using fun m k : ℕ+ => Scheme.first_range (G := G) h hu0 hu hV hΛu hΛ hR m k
  choose K hK hbad using fun m : ℕ+ => Scheme.bad_small (G := G) h hu0 hu hV hΛ hR
    (fun k => by linarith [hR2 k]) m
  have hthr : ∀ (j : ℕ) (m : ℕ+), ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
      K m * (b : ℝ) ^ ((G (dyadic j)).L + (G (dyadic (j + 1))).L - σ * x) ≤ (1 / 2) ^ j := by
    intro j m
    have h1 : Tendsto (fun x : ℕ => ((G (dyadic j)).L + (G (dyadic (j + 1))).L : ℝ) - σ * x)
        atTop atBot := by
      simp only [sub_eq_add_neg]
      exact tendsto_atBot_add_const_left _ _
        (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hs0))
    have h2 := ((tendsto_rpow_atBot_of_base_gt_one _ hb1).comp h1).const_mul (K m)
    rw [mul_zero] at h2
    exact eventually_atTop.1 (h2.eventually_le_const (by positivity : (0 : ℝ) < (1 / 2) ^ j))
  choose N2 hN2 using hthr
  let T : ℕ → ℕ := fun j => j + ∑ i ∈ range (j + 1), (N1 i.succPNat (dyadic j) + N2 j i.succPNat)
  have hT : ∀ (j : ℕ) (m : ℕ+), (m : ℕ) ≤ j + 1 → N1 m (dyadic j) + N2 j m ≤ T j := by
    intro j m hm
    have hm0 := m.pos
    have e : ((m : ℕ) - 1).succPNat = m := by
      apply PNat.eq; rw [Nat.succPNat_coe]; omega
    have h1 := single_le_sum
      (f := fun i : ℕ => N1 i.succPNat (dyadic j) + N2 j i.succPNat) (fun _ _ => Nat.zero_le _)
      (mem_range.2 (by omega : (m : ℕ) - 1 < j + 1))
    simp only [e] at h1
    exact h1.trans (Nat.le_add_left _ _)
  obtain ⟨P, hPk, hPx, hgr⟩ := exists_fast_scheme G hu0 hu (fun k => by linarith [hR2 k]) dyadic T
  have hRx : ∀ j, (P.x j : ℝ) ≤ R (P.k j) * P.x j := fun j =>
    le_mul_of_one_le_left (by positivity) (by linarith [hR2 (P.k j)])
  have hPxT : Tendsto P.x atTop atTop :=
    tendsto_atTop_mono (fun j => (Nat.le_add_right j _).trans (hPx j)) tendsto_id
  -- almost every choice avoids the bad events
  have hae : ∀ m : ℕ+, ∀ᵐ ω ∂(mu A), ∀ᶠ j in atTop, ω ∉ P.Bad h m (V m)
      ((b : ℝ) ^ (topPar u σ V R m (P.k j) * P.x j)) ((b : ℝ) ^ (etaPar u σ m * P.x (j + 1))) := by
    intro m
    set B : ℕ → Set (ℕ → A) := fun j => P.Bad h m (V m)
      ((b : ℝ) ^ (topPar u σ V R m (P.k j) * P.x j)) ((b : ℝ) ^ (etaPar u σ m * P.x (j + 1))) with hB
    have hBle : ∀ j, mu A (B (j + m)) ≤ ENNReal.ofReal ((1 / 2) ^ j) := by
      intro j
      rw [← ENNReal.ofReal_toReal (measure_ne_top (mu A) (B (j + m)))]
      refine ENNReal.ofReal_le_ofReal ?_
      have g1 := hgr (j + m)
      have g2 := hRx (j + m)
      have g4 : (0 : ℝ) ≤ (G (P.k (j + m))).L := by positivity
      have g3 : 0 ≤ ((j + (m : ℕ) : ℕ) : ℝ) * (R (P.k (j + m)) * P.x (j + m) + (G (P.k (j + m))).L) :=
        mul_nonneg (by positivity) (add_nonneg (le_trans (by positivity) g2) g4)
      refine (hbad m P (j + m) (by linarith)).trans ?_
      rw [hPk]
      refine (hN2 (j + m) m _ ((Nat.le_add_left _ _).trans
        ((hT _ m (by omega)).trans (hPx _)))).trans ?_
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right _ _)
    have hsum : ∑' j, mu A (B (j + m)) ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hBle)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) summable_geometric_two]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem hsum] with ω hω
    obtain ⟨N, hN⟩ := eventually_atTop.1 hω
    refine eventually_atTop.2 ⟨N + m, fun j hj => ?_⟩
    have g := hN (j - m) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at g
  -- competitors
  have hcomp : ∀ ω : ℕ → A, ∀ m : ℕ+, (∀ᶠ j in atTop, ω ∉ P.Bad h m (V m)
      ((b : ℝ) ^ (topPar u σ V R m (P.k j) * P.x j)) ((b : ℝ) ^ (etaPar u σ m * P.x (j + 1)))) →
      ∃ B : ℝ, ∀ F : ℤ[X], Irreducible F → F.natDegree = m → B ≤ height F →
        (∀ j, P.k j = m → F ≠ P.polyS ω j ∧ F ≠ -P.polyS ω j) →
        Scheme.Beaten (V m) (P.point ω) F := by
    intro ω m hω
    obtain ⟨j0, hj0⟩ := eventually_atTop.1 hω
    have hη := (etaPar_facts hu0 hu hs0 m.pos (hV m)).1
    have hfT : Tendsto (fun j => etaPar u σ m * (P.x j : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hPxT).const_mul_atTop hη
    refine ⟨(b : ℝ) ^ (etaPar u σ m * (P.x (max j0 m) : ℝ)), fun F hF hFm hH hne => ?_⟩
    obtain ⟨j, hj, r1, r2⟩ := exists_range hb1 hfT (max j0 m) hH
    rcases lt_or_ge (height F : ℝ) ((b : ℝ) ^ (topPar u σ V R m (P.k j) * P.x j)) with hc | hc
    · refine hN1 m (P.k j) P j rfl ?_ ω F hF hFm (hne j) r1 hc
      have h1 := hT j m (by omega)
      rw [hPk]; exact (Nat.le_add_right _ _).trans (h1.trans (hPx j))
    · by_contra hcon
      exact hj0 j (by omega) ⟨F, hF, hFm, hc, r2, hcon⟩
  have hexact : ∀ ω : ℕ → A, ∀ m : ℕ+, (∀ᶠ j in atTop, ω ∉ P.Bad h m (V m)
      ((b : ℝ) ^ (topPar u σ V R m (P.k j) * P.x j)) ((b : ℝ) ^ (etaPar u σ m * P.x (j + 1)))) →
      PolyUpper m (V m + Δ m) (P.point ω) ∧ PolyLower m (V m + Δ m) (P.point ω) ∧
        RootUpper m (V m) (P.point ω) ∧ RootLower m (V m) (P.point ω) := fun ω m hω =>
    P.exact h m (hR m) (hs m) (by linarith [hs2 m, hR2 m]) (hu0.trans_le (hΛu m)) (hΔ m) hPxT
      (by rw [hPk]; exact dyadic_infinite m) ω (hcomp ω m hω)
  -- the forced stretches are relatively short
  have hta : ∀ j : ℕ, ((j : ℝ) + 4) * P.a j ≤ P.t (j + 1) := by
    intro j
    have g1 := hgr j
    have g2 := (abs_le.1 (P.anear j)).2
    have g3 := (abs_le.1 (P.tnear (j + 1))).1
    have g4 := Real.sqrt_nonneg (P.x j : ℝ)
    have g5 : ((j : ℝ) + 4) * P.a j ≤ (j + 4) * (R (P.k j) * P.x j + (G (P.k j)).L) := by
      gcongr; linarith
    linarith
  have hat : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, (P.a j : ℝ) ≤ ε * P.t (j + 1) := by
    intro ε hε
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / ε)] with j hj
    rw [div_le_iff₀ hε] at hj
    calc (P.a j : ℝ) = 1 * P.a j := (one_mul _).symm
      _ ≤ ε * (j + 4) * P.a j := by gcongr; linarith
      _ = ε * ((j + 4) * P.a j) := by ring
      _ ≤ _ := by gcongr; exact hta j
  have hNT : Tendsto (fun n => (P.freeSet n).card) atTop atTop := by
    refine tendsto_atTop_atTop_of_monotone (fun _ _ => P.card_mono) fun M => ?_
    refine ⟨P.t (M + 1) - 1, ?_⟩
    have g1 := P.tpos (M + 1)
    have g2 := P.card_ge_block M (P.t (M + 1) - 1) 0 (by omega) (by omega) (by omega)
    rw [Nat.cast_sub g1] at g2
    have g3 := hta M
    have g4 : ((M + 1 : ℕ) : ℝ) ≤ P.a M := by
      exact_mod_cast (P.t_strictMono.id_le M).trans_lt (P.ta M)
    have g5 : (0 : ℝ) ≤ (P.freeSet 0).card := by positivity
    have g6 : (0 : ℝ) ≤ (M : ℝ) * P.a M := by positivity
    push_cast at g2 g4
    have : (M : ℝ) ≤ (P.freeSet (P.t (M + 1) - 1)).card := by
      have : (0 : ℝ) ≤ M := by positivity
      linarith
    exact_mod_cast this
  set E : Set ℝ := {ξ | (Transcendental ℚ ξ ∧ ∃ ω, ξ = P.point ω) ∧ ∀ m : ℕ+,
    PolyUpper m (V m + Δ m) ξ ∧ PolyLower m (V m + Δ m) ξ ∧ RootUpper m (V m) ξ ∧
      RootLower m (V m) ξ} with hE
  have hEK : E ⊆ digitSet b A := by
    rintro ξ ⟨⟨-, ω, rfl⟩, -⟩; exact P.point_mem_digitSet ω
  have hEmu : mu A {ω | P.point ω ∈ E} ≠ 0 := by
    have h1 : ∀ᵐ ω ∂(mu A), P.point ω ∈ E := by
      have h2 : ∀ᵐ ω ∂(mu A), Transcendental ℚ (P.point ω) := P.ae_transcendental h hNT
      filter_upwards [h2, ae_all_iff.2 hae] with ω g1 g2
      exact ⟨⟨g1, ω, rfl⟩, fun m => hexact ω m (g2 m)⟩
    have h3 : mu A {ω | P.point ω ∈ E} = 1 := by
      rw [← measure_univ (μ := mu A)]; exact measure_congr (eventuallyEqSet_univ.2 h1)
    rw [h3]; exact one_ne_zero
  refine ⟨E, hEK, ?_, le_antisymm (packingDim_le h hEK) (P.le_packingDim h hat hEmu),
    fun ξ hξ => ⟨hξ.1.1, hξ.2⟩⟩
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  rw [zero_add]
  have hεR : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (ε : ℝ))
  rw [div_lt_iff₀ hεR] at hn
  refine (dimH_mono ?_).trans (P.dimH_le h n.succPNat (by rw [hPk]; exact dyadic_infinite _) hPxT ?_)
  · rintro ξ ⟨⟨-, ω, rfl⟩, -⟩; exact ⟨ω, rfl⟩
  · have h1 := hRk n.succPNat
    rw [Nat.succPNat_coe] at h1 ⊢
    push_cast at h1
    have h2 : (n : ℝ) ≤ R (n.succ) := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h3 := mul_le_mul_of_nonneg_left h2 hεR.le
    linarith

end

end CantorMahlerKoksma
