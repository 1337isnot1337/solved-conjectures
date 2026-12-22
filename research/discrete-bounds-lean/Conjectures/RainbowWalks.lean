import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Weighted inequalities and closed walks

This file treats the scalar inequalities in `WALKS.md` and constructs common
closed walks of length seven. The walks may repeat vertices.
-/

namespace RainbowSevenCycle

open Finset
open scoped Classical

/-! ## 1. Scalar inequalities and AM–GM inversion (`WALKS.md` §3) -/

/-- Exact identity `δ + 4T = u + 4T²/u²` when `T = (u/2)(u + √D)` and `D = δ - u + u²`. -/
lemma delta_add_four_T {δ u T : ℝ} (hu : 0 < u)
    (hD : 0 ≤ δ - u + u ^ 2)
    (hT : T = u / 2 * (u + Real.sqrt (δ - u + u ^ 2))) :
    δ + 4 * T = u + 4 * T ^ 2 / u ^ 2 := by
  have hsq : Real.sqrt (δ - u + u ^ 2) ^ 2 = δ - u + u ^ 2 := Real.sq_sqrt hD
  have h1 : 2 * T / u - u = Real.sqrt (δ - u + u ^ 2) := by
    rw [hT]; field_simp; ring
  have h2 : (2 * T / u - u) ^ 2 = δ - u + u ^ 2 := by rw [h1, hsq]
  have hu2 : u ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hu)
  field_simp at h2 ⊢
  nlinarith

/-- AM–GM bound `u + 4T²/u² ≥ 3 T^{2/3}` for `u > 0`, `T ≥ 0` (`WALKS.md` §3). -/
lemma amgm_three_terms {u T : ℝ} (hu : 0 < u) (hT : 0 ≤ T) :
    3 * T ^ ((2 : ℝ) / 3) ≤ u + 4 * T ^ 2 / u ^ 2 := by
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · simp only [Real.zero_rpow (by norm_num : (2 : ℝ) / 3 ≠ 0), mul_zero]
    positivity
  · -- Write `x = (u/2)^(1/3)` and `y = (4 T² / u²)^(1/3)`; use `x³ + x³ + y³ ≥ 3 x² y`.
    set a : ℝ := u / 2
    set b : ℝ := 4 * T ^ 2 / u ^ 2
    have ha : 0 < a := by positivity
    have hb : 0 < b := by positivity
    set x : ℝ := a ^ ((1 : ℝ) / 3)
    set y : ℝ := b ^ ((1 : ℝ) / 3)
    have hx : 0 < x := Real.rpow_pos_of_pos ha _
    have hy : 0 < y := Real.rpow_pos_of_pos hb _
    have hx3 : x ^ 3 = a := by
      rw [show (3 : ℕ) = (3 : ℕ) from rfl, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ha)]
      norm_num
    have hy3 : y ^ 3 = b := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hb)]
      norm_num
    have hamgm : 3 * x ^ 2 * y ≤ 2 * x ^ 3 + y ^ 3 := by
      have hfac : 2 * x ^ 3 + y ^ 3 - 3 * x ^ 2 * y = (x - y) ^ 2 * (2 * x + y) := by ring
      nlinarith [sq_nonneg (x - y)]
    have hprod : x ^ 2 * y = T ^ ((2 : ℝ) / 3) := by
      have hmul : a ^ 2 * b = T ^ 2 := by
        dsimp only [a, b]; field_simp; ring
      have hlhs : (x ^ 2 * y) ^ 3 = T ^ 2 := by
        calc
          (x ^ 2 * y) ^ 3 = (x ^ 3) ^ 2 * y ^ 3 := by ring
          _ = a ^ 2 * b := by rw [hx3, hy3]
          _ = T ^ 2 := hmul
      have hrhs : (T ^ ((2 : ℝ) / 3)) ^ 3 = T ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hTpos)]
        norm_num
      have heq3 : (x ^ 2 * y) ^ 3 = (T ^ ((2 : ℝ) / 3)) ^ 3 := hlhs.trans hrhs.symm
      exact (Odd.strictMono_pow (show Odd 3 by decide)).injective heq3
    have hsum : 2 * x ^ 3 + y ^ 3 = u + 4 * T ^ 2 / u ^ 2 := by
      rw [hx3, hy3]; dsimp only [a, b]; ring
    linarith [hprod, hsum]

/-- Combined scalar bound `3 T^{2/3} - 4 T ≤ δ` (`WALKS.md` §3). -/
theorem scalar_density_inversion_bound {δ u T : ℝ} (hu : 0 ≤ u) (hδ : 0 ≤ δ)
    (hD : 0 ≤ δ - u + u ^ 2)
    (hT : T = u / 2 * (u + Real.sqrt (δ - u + u ^ 2))) :
    3 * T ^ ((2 : ℝ) / 3) - 4 * T ≤ δ := by
  rcases eq_or_lt_of_le hu with rfl | hupos
  · rw [hT]; simp [hδ]
  · have hTnn : 0 ≤ T := by
      rw [hT]
      exact mul_nonneg (by positivity) (add_nonneg (le_of_lt hupos) (Real.sqrt_nonneg _))
    have h1 := delta_add_four_T hupos hD hT
    have h2 := amgm_three_terms hupos hTnn
    linarith

/-- The threshold estimate `T ≤ u/4 ≤ 1/8 - (1/4)√(Q - 1/4)` used in `PROOF.md` §2 (`WALKS.md` §3). -/
theorem threshold_T_bound {Q u T : ℝ} (hQ : 1 / 4 < Q) (hu0 : 0 ≤ u)
    (hu_le : u ≤ 1 / 2 - Real.sqrt (Q - 1 / 4))
    (_hD : 0 ≤ 1 / 2 - Q - u + u ^ 2)
    (hT : T = u / 2 * (u + Real.sqrt (1 / 2 - Q - u + u ^ 2))) :
    T ≤ u / 4 ∧ u / 4 ≤ 1 / 8 - (1 / 4) * Real.sqrt (Q - 1 / 4) := by
  have hsqrt_le : Real.sqrt (1 / 2 - Q - u + u ^ 2) ≤ 1 / 2 - u := by
    have h1 : 0 ≤ 1 / 2 - u := by
      have : 0 ≤ Real.sqrt (Q - 1 / 4) := Real.sqrt_nonneg _
      linarith
    rw [Real.sqrt_le_left h1]
    nlinarith
  constructor
  · rw [hT]
    nlinarith
  · linarith

/-- The density inversion function `f(a) = 3 a^{2/3} - 4 a` is strictly increasing on `[0, 1/8]`. -/
theorem strictMonoOn_densityFn :
    StrictMonoOn (fun a : ℝ => 3 * a ^ ((2 : ℝ) / 3) - 4 * a) (Set.Icc 0 (1 / 8)) := by
  intro a ha b hb hab
  -- Substitute `x = a^(1/3)`, `y = b^(1/3)` with `0 ≤ x < y ≤ 1/2`.
  set x : ℝ := a ^ ((1 : ℝ) / 3)
  set y : ℝ := b ^ ((1 : ℝ) / 3)
  have hx0 : 0 ≤ x := Real.rpow_nonneg ha.1 _
  have hy0 : 0 ≤ y := Real.rpow_nonneg hb.1 _
  have hxy : x < y := Real.rpow_lt_rpow ha.1 hab (by norm_num)
  have hy_le : y ≤ 1 / 2 := by
    have h1 : (1 / 8 : ℝ) ^ ((1 : ℝ) / 3) = 1 / 2 := by
      have : (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    calc
      y ≤ (1 / 8 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow hb.1 hb.2 (by norm_num)
      _ = 1 / 2 := h1
  have hx2 : a ^ ((2 : ℝ) / 3) = x ^ 2 := by
    dsimp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.1]; norm_num
  have hy2 : b ^ ((2 : ℝ) / 3) = y ^ 2 := by
    dsimp only [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.1]; norm_num
  have hx3 : a = x ^ 3 := by
    dsimp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.1]; norm_num
  have hy3 : b = y ^ 3 := by
    dsimp only [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.1]; norm_num
  dsimp only
  rw [hx2, hy2, hx3, hy3]
  have hid : (3 * y ^ 2 - 4 * y ^ 3) - (3 * x ^ 2 - 4 * x ^ 3) =
      (y - x) * ((1 - 2 * y) * (2 * y + x) + (1 - 2 * x) * (2 * x + y)) := by ring
  have hpos_factor : 0 < (1 - 2 * y) * (2 * y + x) + (1 - 2 * x) * (2 * x + y) := by
    have h1 : 0 ≤ (1 - 2 * y) * (2 * y + x) := by nlinarith
    have h2 : 0 < (1 - 2 * x) * (2 * x + y) := by nlinarith
    linarith
  nlinarith

/-! ## 2. Scaling quadratic argument (`WALKS.md` §2.3) -/

/-- The quadratic `P(t) = h - t*G + t²*b - 4*(R - t*b)² / u²` from `WALKS.md` §2.3. -/
noncomputable def scalingPoly (h G b R u t : ℝ) : ℝ :=
  h - t * G + t ^ 2 * b - 4 * (R - t * b) ^ 2 / u ^ 2

/-- `WALKS.md` §2.3: If `P(1) < 0` and the clock bounds `R ≤ √h * u / 2` and `R ≤ √(h * b)` hold,
then `P(t) < 0` for every `t ∈ [1, R / b]` (both when `b ≥ u²/4` and when `b < u²/4`). -/
theorem scalingPoly_neg_on_interval {h G b R u : ℝ}
    (hu : 0 < u) (hb : 0 < b) (hR : b < R)
    (hclock1 : 4 * R ^ 2 ≤ h * u ^ 2)
    (hclock2 : R ^ 2 ≤ h * b)
    (hP1 : scalingPoly h G b R u 1 < 0) :
    ∀ t ∈ Set.Icc 1 (R / b), scalingPoly h G b R u t < 0 := by
  intro t ⟨ht1, htr⟩
  unfold scalingPoly at hP1 ⊢
  have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu
  have hRb_gt1 : 1 < R / b := (one_lt_div hb).mpr hR
  -- Clear denominator `u² > 0`
  have hP1' : u ^ 2 * (h - G + b) - 4 * (R - b) ^ 2 < 0 := by
    have := mul_lt_mul_of_pos_right hP1 hu2
    have heq : (h - 1 * G + 1 ^ 2 * b - 4 * (R - 1 * b) ^ 2 / u ^ 2) * u ^ 2 =
        u ^ 2 * (h - G + b) - 4 * (R - b) ^ 2 := by field_simp
    linarith
  -- Equivalent goal: `u² * (h - t*G + t²*b) - 4*(R - t*b)² < 0`
  suffices hgoal : u ^ 2 * (h - t * G + t ^ 2 * b) - 4 * (R - t * b) ^ 2 < 0 by
    have heq : scalingPoly h G b R u t * u ^ 2 =
        u ^ 2 * (h - t * G + t ^ 2 * b) - 4 * (R - t * b) ^ 2 := by
      unfold scalingPoly; field_simp
    have : (h - t * G + t ^ 2 * b - 4 * (R - t * b) ^ 2 / u ^ 2) * u ^ 2 < 0 := by
      simpa [scalingPoly] using heq.symm ▸ hgoal
    nlinarith
  by_cases hcase : u ^ 2 ≤ 4 * b
  · -- Case 1: `b ≥ u²/4` (quadratic is concave: `b(u² - 4b) ≤ 0`).
    -- At `t = 0`: `u² h - 4 R² ≥ 0`. At `t = 1`: `< 0`.
    -- `Q(t) - t*Q(1) + (t - 1)*Q(0) = t*(t - 1)*b*(u² - 4b) ≤ 0`
    have hid :
        (u ^ 2 * (h - t * G + t ^ 2 * b) - 4 * (R - t * b) ^ 2)
        - t * (u ^ 2 * (h - G + b) - 4 * (R - b) ^ 2)
        + (t - 1) * (u ^ 2 * h - 4 * R ^ 2)
        = t * (t - 1) * b * (u ^ 2 - 4 * b) := by ring
    have hnonpos : t * (t - 1) * b * (u ^ 2 - 4 * b) ≤ 0 := by
      have h1 : 0 ≤ t * (t - 1) * b := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hb.le
      nlinarith
    nlinarith
  · -- Case 2: `b < u²/4` (quadratic is convex: `b(u² - 4b) > 0`).
    have hG : 2 * R < G := by
      have h1 : b * (u ^ 2 * (h - G + b) - 4 * (R - b) ^ 2) < 0 :=
        mul_neg_of_pos_of_neg hb hP1'
      have h2 : u ^ 2 * R ^ 2 ≤ u ^ 2 * (h * b) :=
        mul_le_mul_of_nonneg_left hclock2 (le_of_lt hu2)
      have hid2 :
          (u ^ 2 * R ^ 2 + b ^ 2 * u ^ 2 - 4 * b * (R - b) ^ 2) - 2 * R * b * u ^ 2 =
          (R - b) ^ 2 * (u ^ 2 - 4 * b) := by ring
      have hpos3 : 0 ≤ (R - b) ^ 2 * (u ^ 2 - 4 * b) := by nlinarith [sq_nonneg (R - b)]
      have h3 : 2 * R * b * u ^ 2 < G * b * u ^ 2 := by nlinarith
      have hbu2 : 0 < b * u ^ 2 := mul_pos hb hu2
      nlinarith
    -- Factor the difference using the two nonnegative endpoint distances.
    have hid3 :
        (u ^ 2 * (h - t * G + t ^ 2 * b) - 4 * (R - t * b) ^ 2)
        - (u ^ 2 * (h - G + b) - 4 * (R - b) ^ 2)
        = (t - 1) * (u ^ 2 * (2 * R - G) - (u ^ 2 - 4 * b) * (2 * R - (t + 1) * b)) := by ring
    have htb : t * b ≤ R := (le_div_iff₀ hb).mp htr
    have hterm : u ^ 2 * (2 * R - G) - (u ^ 2 - 4 * b) * (2 * R - (t + 1) * b) ≤ 0 := by
      have h1 : u ^ 2 * (2 * R - G) < 0 := by nlinarith
      have h2 : 0 ≤ (u ^ 2 - 4 * b) * (2 * R - (t + 1) * b) := by nlinarith
      linarith
    have hdiff : (t - 1) * (u ^ 2 * (2 * R - G) - (u ^ 2 - 4 * b) * (2 * R - (t + 1) * b)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hterm
    linarith

/-! ## 3. Weighted walk graphs, joint cliques, absorption, and 7-walk family (`WALKS.md` §§1–3) -/

section WalkGraph

variable {V : Type*} [Fintype V]

/-- Presence of a 2-walk between `u` and `v` in `G`. -/
def HasWalk2 (G : SimpleGraph V) (u v : V) : Prop :=
  ∃ z : V, G.Adj u z ∧ G.Adj z v

/-- Presence of a 3-walk between `u` and `v` in `G`. -/
def HasWalk3 (G : SimpleGraph V) (u v : V) : Prop :=
  ∃ x y : V, G.Adj u x ∧ G.Adj x y ∧ G.Adj y v

/-- A joint clique in `G` (`WALKS.md` §1): every pair (including a vertex with itself)
admits walks of lengths both 2 and 3 in the ambient graph `G`. -/
def IsJointClique (G : SimpleGraph V) (K : Finset V) : Prop :=
  ∀ u ∈ K, ∀ v ∈ K, HasWalk2 G u v ∧ HasWalk3 G u v

/-- The auxiliary compatibility graph `Γ` on `V`: distinct vertices joined by a 2-walk or 3-walk. -/
def gammaGraph (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (HasWalk2 G u v ∨ HasWalk3 G u v)
  symm := by
    constructor
    intro u v ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with ⟨z, h1, h2⟩ | ⟨x, y, h1, h2, h3⟩
    · exact Or.inl ⟨z, h2.symm, h1.symm⟩
    · exact Or.inr ⟨y, x, h3.symm, h2.symm, h1.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Two edges `e₁, e₂` lie on a common closed 7-walk in `G`. -/
def OnClosedSevenWalk (G : SimpleGraph V) (e₁ e₂ : Sym2 V) : Prop :=
  ∃ w : Fin 7 → V,
    (∀ i : Fin 7, G.Adj (w i) (w ⟨(i.val + 1) % 7, Nat.mod_lt _ (by omega)⟩)) ∧
    (∃ i : Fin 7, s(w i, w ⟨(i.val + 1) % 7, Nat.mod_lt _ (by omega)⟩) = e₁) ∧
    (∃ j : Fin 7, s(w j, w ⟨(j.val + 1) % 7, Nat.mod_lt _ (by omega)⟩) = e₂)

omit [Fintype V] in
/-- Helper: given adjacent `u₁ ~ v₁`, adjacent `u₂ ~ v₂`, a 2-walk from `v₁` to `u₂`,
and a 3-walk from `v₂` to `u₁`, the edges `s(u₁, v₁)` and `s(u₂, v₂)` lie on a common
closed 7-walk in `G`! -/
lemma onClosedSevenWalk_of_connectors {G : SimpleGraph V} {u₁ v₁ u₂ v₂ : V}
    (he1 : G.Adj u₁ v₁) (he2 : G.Adj u₂ v₂)
    (hw2 : HasWalk2 G v₁ u₂) (hw3 : HasWalk3 G v₂ u₁) :
    OnClosedSevenWalk G s(u₁, v₁) s(u₂, v₂) := by
  rcases hw2 with ⟨p, hp1, hp2⟩
  rcases hw3 with ⟨q, r, hq1, hq2, hq3⟩
  let w : Fin 7 → V := ![u₁, v₁, p, u₂, v₂, q, r]
  refine ⟨w, ?_, ⟨0, rfl⟩, ⟨3, rfl⟩⟩
  intro i
  fin_cases i <;> simpa [w]

/-- `WALKS.md` §3: Given a joint clique `K` and a clique `C` of `gammaGraph G`,
every pair of edges in `E(K) ∪ E(K, C)` lies on a common closed 7-walk in `G`. -/
theorem selected_edges_onClosedSevenWalk {G : SimpleGraph V} {K C : Finset V}
    (hK : IsJointClique G K) (hC : (gammaGraph G).IsClique (C : Set V))
    {e₁ e₂ : Sym2 V}
    (h1 : e₁ ∈ G.edgeFinset ∧ (∃ a ∈ K, ∃ b ∈ K ∪ C, e₁ = s(a, b)))
    (h2 : e₂ ∈ G.edgeFinset ∧ (∃ c ∈ K, ∃ d ∈ K ∪ C, e₂ = s(c, d))) :
    OnClosedSevenWalk G e₁ e₂ := by
  rcases h1 with ⟨he1mem, a, haK, b, hbKC, rfl⟩
  rcases h2 with ⟨he2mem, c, hcK, d, hdKC, rfl⟩
  have he1 : G.Adj a b := (SimpleGraph.mem_edgeFinset.mp he1mem)
  have he2 : G.Adj c d := (SimpleGraph.mem_edgeFinset.mp he2mem)
  rw [Finset.mem_union] at hbKC hdKC
  rcases hbKC with hbK | hbC <;> rcases hdKC with hdK | hdC
  · -- Both edges internal to `K`: both 2-walks and 3-walks exist in `K`.
    exact onClosedSevenWalk_of_connectors he1 he2 (hK b hbK c hcK).1 (hK d hdK a haK).2
  · -- `ab` internal to `K`, `cd` cut edge (`c ∈ K, d ∈ C`):
    obtain ⟨z, hz1, hz2⟩ := (hK c hcK a haK).1
    exact onClosedSevenWalk_of_connectors he1 he2 (hK b hbK c hcK).1 ⟨c, z, he2.symm, hz1, hz2⟩
  · -- `ab` cut edge (`a ∈ K, b ∈ C`), `cd` internal to `K`:
    rw [Sym2.eq_swap (a := a) (b := b)]
    obtain ⟨z, hz1, hz2⟩ := (hK d hdK a haK).1
    exact onClosedSevenWalk_of_connectors he1.symm he2 (hK a haK c hcK).1 ⟨z, a, hz1, hz2, he1⟩
  · -- Both cut edges (`a, c ∈ K` and `b, d ∈ C`):
    by_cases hbd : b = d
    · -- Same outside endpoint `b = d`: 2-step return `b - c - b` is a 2-walk from `b` to `d`!
      subst hbd
      have hw2 : HasWalk2 G b b := ⟨c, he2.symm, he2⟩
      rw [Sym2.eq_swap (a := c) (b := b)]
      exact onClosedSevenWalk_of_connectors he1 he2.symm hw2 (hK c hcK a haK).2
    · -- Distinct outside endpoints in `Γ`-clique `C`: joined by a 2-walk or a 3-walk!
      have hadj : (gammaGraph G).Adj b d := hC hbC hdC hbd
      rcases hadj.2 with hw2 | hw3
      · rw [Sym2.eq_swap (a := c) (b := d)]
        exact onClosedSevenWalk_of_connectors he1 he2.symm hw2 (hK c hcK a haK).2
      · rw [Sym2.eq_swap (a := a) (b := b)]
        obtain ⟨x, y, hx, hxy, hy⟩ := hw3
        exact onClosedSevenWalk_of_connectors he1.symm he2 (hK a haK c hcK).1
          ⟨y, x, hy.symm, hxy.symm, hx.symm⟩

end WalkGraph

end RainbowSevenCycle
