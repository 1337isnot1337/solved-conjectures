import Conjectures.ErdosPurdyTriangleShapes.Orders
import Conjectures.ErdosPurdyTriangleShapes.Upper

/-!
# The maxima

The balanced equilateral scores are attained, and the exceptional score beats them exactly when
`n = 12 k + J` with `1 ≤ |J| ≤ 3` and `k` composite.
-/

namespace ErdosPurdyTriangleShapes

open Finset
open scoped Classical Real

set_option linter.unusedSectionVars false

/-- The exceptional case for `n = 12 k + J`. -/
def Exc (k : ℕ) (J : ℤ) : Prop := J ≠ 0 ∧ -3 ≤ J ∧ J ≤ 3 ∧ 1 < k ∧ ¬ k.Prime

/-- The exceptional maximum for `n = 12 k + J`. -/
def excScore (k : ℕ) (J : ℤ) : ℤ := base (4 * k) J + tt3 J - 16 * k.minFac

lemma Exc.minFac {k : ℕ} {J : ℤ} (h : Exc k J) :
    k.minFac.Prime ∧ k.minFac * k.minFac ≤ k ∧ k.minFac ∣ k := by
  obtain ⟨-, -, -, h1, h2⟩ := h
  refine ⟨Nat.minFac_prime (by omega), ?_, Nat.minFac_dvd k⟩
  have := Nat.minFac_sq_le_self (by omega) h2
  rwa [sq] at this

/-- The exceptional score is larger than the equilateral one. -/
lemma regular_lt_exc {n k : ℕ} {J : ℤ} (hk : (n : ℤ) = 12 * k + J) (h : Exc k J)
    (hn : 100000 ≤ n) : (regularScore n (balanced 3 n) : ℤ) < excScore k J := by
  have hJ : -6 ≤ J ∧ J ≤ 6 := by have := h.2.1; have := h.2.2.1; omega
  have h1 := six_regular (balanced_sum le_rfl (by omega) : ∑ i, balanced 3 n i = n)
  have h2 := score_six hk (balanced_cast hk) (bZ_sum hJ) 1
  have e : ∀ x, 3 * iE x ≤ x := fun x => by unfold iE; omega
  have e0 := e (4 * k + bZ J 0)
  have e1 := e (4 * k + bZ J 1)
  have e2 := e (4 * k + bZ J 2)
  have e3 := bZ_sum hJ
  have hc : cf (bZ J) = -2 ∧ kf (bZ J) ≤ 7 ∧ 0 ≤ tt3 J := by
    obtain ⟨j0, j1, j2, -⟩ := h
    clear * - j0 j1 j2
    have : J = -3 ∨ J = -2 ∨ J = -1 ∨ J = 1 ∨ J = 2 ∨ J = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨c1, c2, c3⟩ := hc
  rw [c1] at h2
  obtain ⟨-, p2, -⟩ := h.minFac
  have p3 : ((k.minFac : ℤ)) * k.minFac ≤ k := by exact_mod_cast p2
  unfold excScore
  have hkb : (8000 : ℤ) ≤ k := by omega
  nlinarith [sq_nonneg ((k.minFac : ℤ) - 3)]

lemma angs_one {p : ℕ} (hp : p.Prime) :
    Angs (angP p 1) (betaOf (angP p 1).cos) (deltaOf (angP p 1).cos) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : 0 < 2 * π * (1 : ℕ) / (4 * p) := by have := Real.pi_pos; positivity
  have hlt : 2 * π * (1 : ℕ) / (4 * p) < π / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    have := Real.pi_pos
    push_cast; nlinarith
  have h1 : 0 < (angP p 1).cos := by
    unfold angP; rw [Real.Angle.cos_coe]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩
  refine angs_of (by linarith) ?_ h1.ne'
  unfold angP
  rw [Real.Angle.cos_coe, ← Real.cos_zero]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hpos

/-- The exceptional score is attained by any shape whose level group has order `4 p`. -/
lemma exists_exc {n k : ℕ} {J : ℤ} (hk : (n : ℤ) = 12 * k + J) (h : Exc k J) (hn : 1000 ≤ n)
    {α : Real.Angle} (ha : Angs α (betaOf α.cos) (deltaOf α.cos)) (hl : 0 < addOrderOf α)
    (hcard : Nat.card (lev qt α) = 4 * k.minFac) {τ : Target} (hL : τ.L = Set.Ioi 0)
    (hτ : τ.Shape α.cos) : ∃ S : Finset (Site (2 * 3)), #S = n ∧ excScore k J ≤ τ.N S := by
  obtain ⟨p1, p2, f, hf⟩ := h.minFac
  have hf3 : 3 ≤ f := by
    by_contra hlt
    have h1 : f ≤ 2 := by omega
    have h2 : k ≤ k.minFac * 2 := by
      conv_lhs => rw [hf]
      exact Nat.mul_le_mul_left _ h1
    have h3 : k.minFac ≤ 2 := by
      by_contra h4
      have : k.minFac * 3 ≤ k.minFac * k.minFac := Nat.mul_le_mul_left _ (by omega)
      have := p1.pos
      omega
    have := h.2.2.1
    omega
  obtain ⟨S, h1, h2⟩ := exists_exceptional (E := Site (2 * 3)) (by simp) ha hl hf3 (k := k) (by
    rw [hcard]; conv_rhs => rw [hf]
    push_cast; ring) h.1 ⟨h.2.1, h.2.2.1⟩ hk hL hτ
  refine ⟨S, h1, le_trans (le_of_eq ?_) h2⟩
  rw [hcard]; unfold excScore; push_cast; ring

/-- The divisor condition puts the third case of the upper bound below the exceptional score. -/
lemma exc_of_level {k : ℕ} {J : ℤ} {L : ℕ} (h1 : J ≠ 0) (h2 : -3 ≤ J) (h3 : J ≤ 3)
    (h4 : (L : ℤ) ∣ 4 * (k : ℤ)) (h5 : 4 ∣ L) (h6 : 8 ≤ L) (h7 : (2 * L : ℤ) ≤ 4 * k + 1) :
    Exc k J ∧ base (4 * k) J + tt3 J - 4 * L ≤ excScore k J := by
  obtain ⟨b, rfl⟩ := h5
  have hb : b ∣ k := by
    have : 4 * b ∣ 4 * k := by exact_mod_cast h4
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) this
  have hbk : b < k := by push_cast at h7; omega
  have hmin : k.minFac ≤ b := Nat.minFac_le_of_dvd (by omega) hb
  refine ⟨⟨h1, h2, h3, by omega, fun hp => ?_⟩, ?_⟩
  · rcases (Nat.dvd_prime hp).1 hb with h | h <;> omega
  · unfold excScore
    have : (k.minFac : ℤ) ≤ b := by exact_mod_cast hmin
    push_cast; linarith

lemma exists_kJ_nat (n : ℕ) :
    ∃ (k : ℕ) (J : ℤ), (n : ℤ) = 12 * k + J ∧ -6 ≤ J ∧ J ≤ 6 :=
  ⟨(n + 6) / 12, n - 12 * ((n + 6) / 12 : ℕ), by ring, by omega, by omega⟩

/-- Representations with a small deviation are unique. -/
lemma rep_unique {n k k' : ℕ} {J J' : ℤ} (h : (n : ℤ) = 12 * k + J) (h' : (n : ℤ) = 12 * k' + J')
    (hJ : -6 ≤ J ∧ J ≤ 6) (hJ' : -3 ≤ J' ∧ J' ≤ 3) : k = k' ∧ J = J' := by omega

/-! ### Counts of triangles -/

/-- The counts reached by `n` points and a nondegenerate target with sides `a ≤ b ≤ c`. -/
def classCounts (d n : ℕ) (scales : Set ℝ) (a b c : ℝ) : Set ℤ :=
  {v | 0 < a ∧ a ≤ b ∧ b ≤ c ∧ c < a + b ∧
    ∃ S : Finset (Site d), S.card = n ∧ (triangleCount S scales a b c : ℤ) = v}

lemma mem_classCounts {d n : ℕ} {L : Set ℝ} (hL : ∀ t ∈ L, 0 < t) {a b c : ℝ} {v : ℤ} :
    v ∈ classCounts d n L a b c ↔ ∃ τ : Target, τ.L = L ∧ τ.a = a ∧ τ.b = b ∧ τ.c = c ∧
      ∃ S : Finset (Site d), #S = n ∧ (τ.N S : ℤ) = v := by
  constructor
  · rintro ⟨h1, h2, h3, h4, S, hS, hv⟩
    refine ⟨⟨L, a, b, c, h1, h2, h3, h4, hL⟩, rfl, rfl, rfl, rfl, S, hS, ?_⟩
    rw [← Target.triangleCount_eq]; exact hv
  · rintro ⟨τ, rfl, rfl, rfl, rfl, S, hS, hv⟩
    exact ⟨τ.pos, τ.hab, τ.hbc, τ.tri, S, hS, by rw [τ.triangleCount_eq]; exact hv⟩

lemma Target.equi_iff_eq (τ : Target) : τ.Equi ↔ τ.a = τ.c :=
  ⟨fun h => h.1.trans h.2, fun h => ⟨le_antisymm τ.hab (h ▸ τ.hbc), le_antisymm τ.hbc
    (h ▸ τ.hab)⟩⟩

lemma one_pos' : ∀ t ∈ ({1} : Set ℝ), 0 < t := by rintro t rfl; exact one_pos

lemma ioi_pos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < t := fun _ h => h

/-- The equilateral scores of the balanced sizes are reached. -/
lemma balanced_attained {r : ℕ} (hr : 3 ≤ r) {n : ℕ} (hn : max 10000 (100 * r) ≤ n) :
    (rigidScore n (balanced r n) : ℤ) ∈ classCounts (2 * r) n {1} 1 1 1 ∧
      (regularScore n (balanced r n) : ℤ) ∈ classCounts (2 * r) n (Set.Ioi 0) 1 1 1 := by
  have hs := balanced_sum hr hn
  constructor
  · obtain ⟨S, h1, h2⟩ := exists_rigid (E := Site (2 * r)) (by simp) (τ := unitT _ one_pos') rfl
      ⟨rfl, rfl⟩ (balanced r n)
    rw [hs] at h1 h2
    exact (mem_classCounts one_pos').2 ⟨unitT _ one_pos', rfl, rfl, rfl, rfl, S, h1, by rw [h2]⟩
  · obtain ⟨S, h1, h2⟩ := exists_regular (E := Site (2 * r)) (by simp) (τ := unitT _ ioi_pos) rfl
      ⟨rfl, rfl⟩ (balanced r n)
    rw [hs] at h1 h2
    exact (mem_classCounts ioi_pos).2 ⟨unitT _ ioi_pos, rfl, rfl, rfl, rfl, S, h1, by rw [h2]⟩

/-- Everything about the similarity counts in dimension six. -/
theorem similarity_three : ∃ N : ℕ, ∀ n ≥ N, ∀ (k : ℕ) (J : ℤ), (n : ℤ) = 12 * k + J → -6 ≤ J →
    J ≤ 6 → ∀ (τ : Target), τ.L = Set.Ioi 0 → ∀ S : Finset (Site (2 * 3)), #S = n →
      (τ.Equi → τ.N S ≤ regularScore n (balanced 3 n)) ∧
      (¬ τ.Equi → τ.N S < regularScore n (balanced 3 n) ∨
        (Exc k J ∧ (τ.N S : ℤ) ≤ excScore k J)) := by
  obtain ⟨N, hN⟩ := similarity_upper_three (E := Site (2 * 3)) (by simp)
  refine ⟨N, fun n hn k J hk hJ1 hJ2 τ hL S hS => ?_⟩
  subst hS
  rcases hN τ S hn hL k J hk hJ1 hJ2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, a1, a2, a3, L, a4, a5, a6, a7, a8⟩
  · exact ⟨fun _ => h2, fun h => absurd h1 h⟩
  · exact ⟨fun h => absurd h h1, fun _ => Or.inl h2⟩
  · obtain ⟨b1, b2⟩ := exc_of_level a1 a2 a3 a4 a5 a6 a7
    exact ⟨fun h => absurd h h1, fun _ => Or.inr ⟨b1, a8.trans b2⟩⟩

end ErdosPurdyTriangleShapes
