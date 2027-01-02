import Conjectures.AckelsbergRichterStability.SparseRepair
import Mathlib.NumberTheory.Real.Irrational

/-!
# Stability for the inverse theorem on density sumsets

Let `A` and `B` be sets of positive integers with natural densities `α, β > 0`, where `α + β < 1`,
and let `B` meet every residue class.  Suppose that `A + B` has density `α + β + κ` along a
sequence `N`.  Ackelsberg and Richter asked (arXiv 2604.12864, Question 16.7) whether for small `κ`
a small change of both sets along a subsequence gives equality.  This development proves the
stronger results of `results/ackelsberg-richter-density-stability`:

* `stability`: for every `ε > 0` there is `δ > 0` such that for `κ ≤ δ` there are sets `A'`, `B'`
  of natural densities `α`, `β` whose sumset has natural density `α + β` and that differ from `A`,
  `B` by density at most `ε` along a subsequence of `N`.  The new pair has one of two explicit
  forms, `RotationPair` and `SparsePair`.
* `linear_stability`: for small `κ` both changes are at most `2 κ` in the rotation form, and at most
  `2 κ / (1 - h α)` in the sparse form with `h` classes.

Both theorems have one hypothesis, `GriesmerTheorem`: the theorem of John T. Griesmer on sets of
small sumset in compact abelian groups (arXiv 1807.01694, Theorem 1.15), in the generality of the
source.  Everything else is proved here, including

* `comparison`: the finite comparison of local sumsets with cyclic sumsets, with the removal lemma
  it needs (`Comparison`, `Removal`);
* `prefix_inequality`: the lower bound `u + (1 - u) d_M(Y) - o(1)` for the density of `X + Y` in
  `[1, M]`, where `X` has density `u` and `Y` meets every residue class (`PrefixInequality`).

These two results do not use the theorem of Griesmer.  It enters through `cyclic_input`, the
structure of pairs of sets with small sumset in cyclic groups (`Cyclic`), which gives `dichotomy`,
the structure of a pair before the repair (`Dichotomy`).

`dens S M` is the density of `S` in `[1, M]`, `HasDensity S d` states that `S` has natural density
`d`, and `MeetsAll S` states that `S` meets every residue class modulo every positive integer.
-/

namespace AckelsbergRichterStability

open Filter Topology
open scoped Pointwise

/-- The first form of the repaired pair.  The first set is a rotation interval of length `h α`
inside the class `r` modulo `h`.  The second consists of all classes except `y`, together with an
interval of length `h β - h + 1` of the same irrational rotation inside that class.  The distance to
the nearest integer is the norm of `UnitAddCircle`. -/
def RotationPair (α β : ℝ) (A' B' : Set ℕ) : Prop :=
  ∃ h r y : ℕ, r < h ∧ y < h ∧ 0 < h * α ∧ 0 < h * β - h + 1 ∧
    ∃ θ d e : ℝ, Irrational θ ∧
      A' = {n | 1 ≤ n ∧ n % h = r ∧ ‖((n * θ - d : ℝ) : UnitAddCircle)‖ ≤ h * α / 2} ∧
      B' = {n | 1 ≤ n ∧
        (n % h = y → ‖((n * θ - e : ℝ) : UnitAddCircle)‖ ≤ (h * β - h + 1) / 2)}

/-- The second form of the repaired pair.  The first set is unchanged and lies in one class modulo
`h`, and the second consists of all classes but one together with one point of that class. -/
def SparsePair (h : ℕ) (β : ℝ) (A A' B' : Set ℕ) : Prop :=
  2 ≤ h ∧ β = 1 - 1 / h ∧ A' = A ∧ ∃ r < h, ∃ y < h, (∀ a ∈ A, a % h = r) ∧
    ∃ p, 1 ≤ p ∧ p % h = y ∧ B' = {n | 1 ≤ n ∧ n % h ≠ y} ∪ {p}

theorem rotationPair_of_circle {α β : ℝ} {h r y : ℕ} (hr : r < h) (hy : y < h) (hα : 0 < α)
    (hv : 0 < h * β - h + 1) {θ : UnitAddCircle} (hθ : ¬ IsOfFinAddOrder θ) (d e : UnitAddCircle) :
    RotationPair α β (rot h r θ d (h * α / 2)) (cot h y θ e ((h * β - h + 1) / 2)) := by
  obtain ⟨t, rfl, -⟩ := exists_lift θ
  obtain ⟨d, rfl, -⟩ := exists_lift d
  obtain ⟨e, rfl, -⟩ := exists_lift e
  have hhR : (0 : ℝ) < h := Nat.cast_pos.2 (by omega)
  have key : ∀ (n : ℕ) (s : ℝ), ((n * t - s : ℝ) : UnitAddCircle) = n • (t : UnitAddCircle) - s :=
    fun n s => by rw [AddCircle.coe_sub, ← nsmul_eq_mul, AddCircle.coe_nsmul]
  refine ⟨h, r, y, hr, hy, by positivity, hv, t, d, e, ?_, ?_, ?_⟩
  · rintro ⟨q, rfl⟩
    refine hθ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨q.den, q.den_pos, ?_⟩)
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, AddCircle.coe_eq_zero_iff]
    refine ⟨q.num, ?_⟩
    rw [zsmul_eq_mul, mul_one]
    have h1 := Rat.den_mul_eq_num q
    exact_mod_cast h1.symm
  · simp only [key]; rfl
  · simp only [key]; rfl

/-- **Linear cost of the repair.**  For small excess `κ` both changes are at most `2 κ` for a
rotation pair.  For a sparse pair the first set is unchanged and the change of the second is at most
`2 κ / (1 - h α)`.  The last two clauses are the same bounds with the constant determined by `α` and
`β` alone. -/
theorem linear_stability (hG : GriesmerTheorem) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hσ : α + β < 1) :
    ∃ δ₀ > 0, ∀ (A B : Set ℕ) (N : ℕ → ℕ) (κ : ℝ), 0 ∉ A → 0 ∉ B → HasDensity A α →
      HasDensity B β → MeetsAll B → Tendsto N atTop atTop →
      Tendsto (fun s => dens (A + B) (N s)) atTop (𝓝 (α + β + κ)) → 0 ≤ κ → κ ≤ δ₀ →
      ∃ (A' B' : Set ℕ) (φ : ℕ → ℕ) (p q : ℝ), StrictMono φ ∧
        HasDensity A' α ∧ HasDensity B' β ∧ HasDensity (A' + B') (α + β) ∧
        Tendsto (fun s => dens (symmDiff A A') (N (φ s))) atTop (𝓝 p) ∧
        Tendsto (fun s => dens (symmDiff B B') (N (φ s))) atTop (𝓝 q) ∧
        (RotationPair α β A' B' ∧ p ≤ 2 * κ ∧ q ≤ 2 * κ ∨
          ∃ h, SparsePair h β A A' B' ∧ p = 0 ∧ q ≤ 2 / (1 - h * α) * κ) ∧
        (∀ h : ℕ, 2 ≤ h → β = 1 - 1 / h →
          p ≤ 2 / (1 - h * α) * κ ∧ q ≤ 2 / (1 - h * α) * κ) ∧
        ((∀ h : ℕ, 2 ≤ h → β ≠ 1 - 1 / h) → p ≤ 2 * κ ∧ q ≤ 2 * κ) := by
  classical
  set P : ℕ → Prop := fun h => 0 < h * α ∧ 0 < h * β - h + 1 ∧ h * α + (h * β - h + 1) < 1
  set η : ℕ → ℝ := fun h => if P h then
    min (min (h * α) (h * β - h + 1)) (1 - (h * α + (h * β - h + 1))) / 17 else 1
  have hη : ∀ h, 0 < η h := by
    intro h
    simp only [η]
    split_ifs with hP
    · have := lt_min (lt_min hP.1 hP.2.1) (sub_pos.2 hP.2.2)
      positivity
    · exact one_pos
  obtain ⟨δ, hδ, hdi⟩ := dichotomy hG hα hβ hσ hη
  refine ⟨δ, hδ, fun A B N κ hA0 hB0 hA hB hm hN hc hκ0 hκ => ?_⟩
  have hNnu : Tendsto N nu atTop := hN.mono_left nu_le
  have hcnu := hc.mono_left nu_le
  -- the repaired pair, with bounds for the limits of the changes along the ultrafilter
  obtain ⟨A', B', hA', hB', hAB', hform⟩ : ∃ A' B' : Set ℕ, HasDensity A' α ∧ HasDensity B' β ∧
      HasDensity (A' + B') (α + β) ∧ ∀ p q,
        Tendsto (fun s => dens (symmDiff A A') (N s)) nu (𝓝 p) →
        Tendsto (fun s => dens (symmDiff B B') (N s)) nu (𝓝 q) →
        (RotationPair α β A' B' ∧ p ≤ 2 * κ ∧ q ≤ 2 * κ ∨
          ∃ h, SparsePair h β A A' B' ∧ p = 0 ∧ q ≤ 2 / (1 - h * α) * κ) := by
    obtain ⟨h, hh, hhα, H | H⟩ := hdi A B N _ hA0 hB0 hA hB hm hNnu hcnu (by linarith) (by linarith)
    · have hhR : (0 : ℝ) < h := Nat.cast_pos.2 hh
      have hP : P h := by
        refine ⟨by positivity, H.1, ?_⟩
        have := mul_lt_mul_of_pos_left hσ hhR
        linarith
      have h1 : η h * 17
          = min (min (h * α) (h * β - h + 1)) (1 - (h * α + (h * β - h + 1))) := by
        simp only [η]; rw [ite_eq_left hP, div_mul_cancel₀ _ (by norm_num)]
      have h2 := min_le_left (min (h * α) (h * β - h + 1)) (1 - (h * α + (h * β - h + 1)))
      have h3 := min_le_right (min (h * α) (h * β - h + 1)) (1 - (h * α + (h * β - h + 1)))
      have h4 := min_le_left (h * α) (h * β - h + 1)
      have h5 := min_le_right (h * α) (h * β - h + 1)
      have h6 := hη h
      obtain ⟨r, hr, y, hy, θ, d, e, hθ, hp, hq⟩ := rotation_repair hα hA0 hB0 hA hB hm H h6
        (by linarith) (by linarith) (by linarith) hNnu hcnu
      obtain ⟨g1, g2, g3⟩ := density_sum hθ hr hy d e hα H.1 hP.2.2
      refine ⟨_, _, g1, g2, g3, fun p q hp' hq' => .inl
        ⟨rotationPair_of_circle hr hy hα H.1 hθ d e, ?_, ?_⟩⟩
      · have := hp p hp'; linarith
      · have := hq q hq'; linarith
    · have hhR : (0 : ℝ) < h := Nat.cast_pos.2 hh
      have hβ' : β = 1 - 1 / h := by have := H.1; field_simp; linarith
      have h2 : 2 ≤ h := by
        by_contra h2
        have h3 : h = 1 := by omega
        rw [h3] at hβ'
        norm_num at hβ'
        exact hβ.ne' hβ'
      obtain ⟨r, hr, y, hy, hAr, hq⟩ := sparse_repair hα hh hhα hB0 hA hB hm H hNnu hcnu
      refine ⟨A, punctured h y, hA, ?_, ?_, fun p q hp' hq' => .inr ⟨h, ⟨h2, hβ', rfl, r, hr, y, hy,
        hAr, y + h, by omega, by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hy], rfl⟩, ?_, ?_⟩⟩
      · rw [hβ']; exact density_punctured hy
      · have := density_sum_punctured hA hα hA0 hy hAr
        rwa [← hβ', add_comm β α] at this
      · refine tendsto_nhds_unique hp' (tendsto_const_nhds.congr fun s => ?_)
        simp [dens, cnt]
      · refine (hq q hq').trans (le_of_eq ?_)
        ring
  obtain ⟨p, -, hp⟩ := exists_lim_Icc nu (a := 0) (b := 1)
    (f := fun s => dens (symmDiff A A') (N s))
    (Eventually.of_forall fun s => ⟨dens_nonneg _ _, dens_le_one _ _⟩)
  obtain ⟨q, -, hq⟩ := exists_lim_Icc nu (a := 0) (b := 1)
    (f := fun s => dens (symmDiff B B') (N s))
    (Eventually.of_forall fun s => ⟨dens_nonneg _ _, dens_le_one _ _⟩)
  have hcl : MapClusterPt (p, q) atTop
      fun s => (dens (symmDiff A A') (N s), dens (symmDiff B B') (N s)) :=
    (hp.prodMk_nhds hq).mapClusterPt.mono nu_le
  obtain ⟨φ, hφ, hlim⟩ := hcl.tendsto_subseq
  have hf := hform p q hp hq
  have hsmall : ∀ h : ℕ, 2 ≤ h → β = 1 - 1 / h → 0 < 1 - h * α := by
    intro h h2 h3
    have hhR : (0 : ℝ) < h := Nat.cast_pos.2 (by omega)
    have h4 := mul_lt_mul_of_pos_left hσ hhR
    have h5 : (h : ℝ) * β = h - 1 := by rw [h3]; field_simp
    linarith
  refine ⟨A', B', φ, p, q, hφ, hA', hB', hAB', (continuous_fst.tendsto _).comp hlim,
    (continuous_snd.tendsto _).comp hlim, hf, fun h h2 h3 => ?_, fun hne => ?_⟩
  · have h4 := hsmall h h2 h3
    have hhR : (0 : ℝ) < h := Nat.cast_pos.2 (by omega)
    have h5 : (2 : ℝ) ≤ 2 / (1 - h * α) := by
      rw [le_div_iff₀ h4]
      have := mul_pos hhR hα
      linarith
    have h6 : 2 * κ ≤ 2 / (1 - h * α) * κ := mul_le_mul_of_nonneg_right h5 hκ0
    rcases hf with ⟨-, h7, h8⟩ | ⟨h', h7, h8, h9⟩
    · exact ⟨h7.trans h6, h8.trans h6⟩
    · have h10 : h' = h := by
        have h11 : (1 : ℝ) / h' = 1 / h := by linarith [h7.2.1]
        have h12 := (one_div_one_div (h' : ℝ)).symm.trans ((congrArg (1 / ·) h11).trans
          (one_div_one_div (h : ℝ)))
        exact_mod_cast h12
      rw [h10] at h9
      exact ⟨by rw [h8]; linarith, h9⟩
  · rcases hf with ⟨-, h7, h8⟩ | ⟨h', h7, -⟩
    · exact ⟨h7, h8⟩
    · exact (hne h' h7.1 h7.2.1).elim

/-- **Stability in the density sumset theorem** (affirmative answer to Question 16.7 of Ackelsberg
and Richter, with both densities preserved and with ordinary natural density for the new sumset). -/
theorem stability (hG : GriesmerTheorem) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hσ : α + β < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (A B : Set ℕ) (N : ℕ → ℕ) (c : ℝ), 0 ∉ A → 0 ∉ B → HasDensity A α →
      HasDensity B β → MeetsAll B → Tendsto N atTop atTop →
      Tendsto (fun s => dens (A + B) (N s)) atTop (𝓝 c) → α + β ≤ c → c ≤ α + β + δ →
      ∃ (A' B' : Set ℕ) (φ : ℕ → ℕ) (p q : ℝ), StrictMono φ ∧
        HasDensity A' α ∧ HasDensity B' β ∧ HasDensity (A' + B') (α + β) ∧
        Tendsto (fun s => dens (symmDiff A A') (N (φ s))) atTop (𝓝 p) ∧
        Tendsto (fun s => dens (symmDiff B B') (N (φ s))) atTop (𝓝 q) ∧ p ≤ ε ∧ q ≤ ε ∧
        (RotationPair α β A' B' ∨ ∃ h, SparsePair h β A A' B') := by
  obtain ⟨δ₀, hδ₀, H⟩ := linear_stability hG hα hβ hσ
  obtain ⟨C, hC, hC1, hC2⟩ : ∃ C > 0, (∀ h : ℕ, 2 ≤ h → β = 1 - 1 / h → 2 / (1 - h * α) = C) ∧
      ((∀ h : ℕ, 2 ≤ h → β ≠ 1 - 1 / h) → C = 2) := by
    by_cases hex : ∃ h : ℕ, 2 ≤ h ∧ β = 1 - 1 / h
    · obtain ⟨h, h2, h3⟩ := hex
      have hhR : (0 : ℝ) < h := Nat.cast_pos.2 (by omega)
      have h4 := mul_lt_mul_of_pos_left hσ hhR
      have h5 : (h : ℝ) * β = h - 1 := by rw [h3]; field_simp
      refine ⟨2 / (1 - h * α), div_pos two_pos (by linarith), fun h' h2' h3' => ?_,
        fun hne => (hne h h2 h3).elim⟩
      have h6 : (1 : ℝ) / h' = 1 / h := by linarith
      have h7 := (one_div_one_div (h' : ℝ)).symm.trans ((congrArg (1 / ·) h6).trans
        (one_div_one_div (h : ℝ)))
      rw [h7]
    · push Not at hex
      exact ⟨2, two_pos, fun h h2 h3 => (hex h h2 h3).elim, fun _ => rfl⟩
  refine ⟨min δ₀ (ε / C), lt_min hδ₀ (by positivity), fun A B N c hA0 hB0 hA hB hm hN hc h1 h2 => ?_⟩
  have hκ : c - (α + β) ≤ min δ₀ (ε / C) := by linarith
  have hκε : C * (c - (α + β)) ≤ ε := by
    have := hκ.trans (min_le_right _ _)
    rw [le_div_iff₀ hC] at this
    linarith
  obtain ⟨A', B', φ, p, q, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := H A B N (c - (α + β)) hA0 hB0 hA hB
    hm hN (by rwa [add_sub_cancel]) (sub_nonneg.2 h1) (hκ.trans (min_le_left _ _))
  have hpq : p ≤ ε ∧ q ≤ ε := by
    by_cases hex : ∃ h : ℕ, 2 ≤ h ∧ β = 1 - 1 / h
    · obtain ⟨h, h2, h3⟩ := hex
      have h4 := g8 h h2 h3
      rw [hC1 h h2 h3] at h4
      exact ⟨h4.1.trans hκε, h4.2.trans hκε⟩
    · push Not at hex
      have h4 := g9 hex
      rw [hC2 hex] at hκε
      exact ⟨h4.1.trans hκε, h4.2.trans hκε⟩
  exact ⟨A', B', φ, p, q, g1, g2, g3, g4, g5, g6, hpq.1, hpq.2,
    g7.imp (fun h => h.1) fun ⟨h, h'⟩ => ⟨h, h'.1⟩⟩

end AckelsbergRichterStability

namespace AckelsbergRichterStability

open Filter Topology
open scoped Pointwise

/-- The question in the form in which it was asked: along one subsequence the new sumset has density
`d(A') + d(B')` and both changes are at most `ε`. -/
theorem question_16_7 (hG : GriesmerTheorem) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hσ : α + β < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (A B : Set ℕ) (N : ℕ → ℕ) (c : ℝ), 0 ∉ A → 0 ∉ B → HasDensity A α →
      HasDensity B β → MeetsAll B → Tendsto N atTop atTop →
      Tendsto (fun s => dens (A + B) (N s)) atTop (𝓝 c) → α + β ≤ c → c ≤ α + β + δ →
      ∃ (A' B' : Set ℕ) (φ : ℕ → ℕ) (a b p q : ℝ), StrictMono φ ∧ 0 ∉ A' ∧ 0 ∉ B' ∧
        HasDensity A' a ∧ HasDensity B' b ∧
        Tendsto (fun s => dens (A' + B') (N (φ s))) atTop (𝓝 (a + b)) ∧
        Tendsto (fun s => dens (symmDiff A A') (N (φ s))) atTop (𝓝 p) ∧
        Tendsto (fun s => dens (symmDiff B B') (N (φ s))) atTop (𝓝 q) ∧ p ≤ ε ∧ q ≤ ε := by
  obtain ⟨δ, hδ, H⟩ := stability hG hα hβ hσ hε
  refine ⟨δ, hδ, fun A B N c hA0 hB0 hA hB hm hN hc h1 h2 => ?_⟩
  obtain ⟨A', B', φ, p, q, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ :=
    H A B N c hA0 hB0 hA hB hm hN hc h1 h2
  refine ⟨A', B', φ, α, β, p, q, g1, ?_, ?_, g2, g3, g4.comp (hN.comp g1.tendsto_atTop),
    g5, g6, g7, g8⟩
  · rcases g9 with ⟨h, r, y, -, -, -, -, θ, d, e, -, rfl, -⟩ | ⟨h, -, -, rfl, -⟩
    · simp
    · exact hA0
  · rcases g9 with ⟨h, r, y, -, -, -, -, θ, d, e, -, -, rfl⟩ |
      ⟨h, -, -, -, r, -, y, -, -, p, hp, -, rfl⟩
    · simp
    · rintro (h' | h')
      · exact absurd h'.1 (by omega)
      · have : 0 = p := h'
        omega

end AckelsbergRichterStability
