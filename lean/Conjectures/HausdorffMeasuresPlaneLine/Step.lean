import Conjectures.HausdorffMeasuresPlaneLine.Family

/-!
# The random step

The random step from a piece `p` of a square `c` of order `n` to a piece of a square of order
`n + d` inside `c`, and its distribution.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal unitInterval

namespace HausdorffMeasuresPlaneLine

/-- A square, given by its index, and the index of one of its pieces. -/
abbrev St : Type := (ℕ × ℕ) × ℕ

/-- The piece belonging to a state. -/
def Fam.pc (F : Fam) (n : ℕ) (st : St) : Set ℂ := F.piece n st.1 st.2

/-- States with a square in the unit square and a piece of positive area. -/
def Fam.V (F : Fam) (n : ℕ) (st : St) : Prop :=
  st.1 ∈ cells n ∧ st.2 ≤ F.K ∧ 0 < ar (F.pc n st)

/-- The area of the piece of `st` in the `2ᵈ` squares with label `t`. -/
noncomputable def rowSum (F : Fam) (n d : ℕ) (sh : ℕ × ℕ → ℕ → ℕ) (st : St) (t : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (2 ^ d),
    ar (cell (n + d) (child (2 ^ d) st.1 ((t + sh st.1 l) % 2 ^ d) l) ∩ F.pc n st)

/-- The labelling given by the shifts `sh` is balanced up to the factor `1 ± e`. -/
def Balanced (F : Fam) (n d : ℕ) (sh : ℕ × ℕ → ℕ → ℕ) (e : ℝ) : Prop :=
  ∀ st, F.V n st → ∀ t < 2 ^ d, (1 - e) * (ar (F.pc n st) / 2 ^ d) ≤ rowSum F n d sh st t ∧
    rowSum F n d sh st t ≤ (1 + e) * (ar (F.pc n st) / 2 ^ d)

/-- The ideal probability of the step from `st` to `st'`. -/
noncomputable def wt (F : Fam) (n : ℕ) (F' : Fam) (n' : ℕ) (st st' : St) : ℝ :=
  ar (cell n' st'.1 ∩ F.pc n st) / ar (F.pc n st) * (ar (F'.pc n' st') / ar (cell n' st'.1))

theorem wt_nonneg (F : Fam) (n : ℕ) (F' : Fam) (n' : ℕ) (st st' : St) : 0 ≤ wt F n F' n' st st' :=
  mul_nonneg (div_nonneg (ar_nonneg _) (ar_nonneg _)) (div_nonneg (ar_nonneg _) (ar_nonneg _))

variable {F F' : Fam} {n d : ℕ} {r r' e : ℝ} {sh : ℕ × ℕ → ℕ → ℕ}

theorem Balanced.pos (h : Balanced F n d sh e) (he : e < 1) {st : St} (hst : F.V n st) {t : ℕ}
    (ht : t < 2 ^ d) : 0 < rowSum F n d sh st t :=
  lt_of_lt_of_le (mul_pos (by linarith) (div_pos hst.2.2 (by positivity))) (h st hst t ht).1

theorem exists_step (hF' : F'.Valid (n + d) r') (hb : Balanced F n d sh e) (he : e < 1) :
    ∃ G : St → ℕ → I → St, (∀ st t, Measurable (G st t)) ∧ ∀ st, F.V n st → ∀ t < 2 ^ d,
      (∀ u, F'.V (n + d) (G st t u) ∧
        ∃ l < 2 ^ d, (G st t u).1 = child (2 ^ d) st.1 ((t + sh st.1 l) % 2 ^ d) l) ∧
      ∀ φ : St → ℝ≥0∞, ∫⁻ u, φ (G st t u) = ∑ l ∈ Finset.range (2 ^ d),
        ∑ p' ∈ Finset.range (F'.K + 1),
          ENNReal.ofReal (ar (cell (n + d) (child (2 ^ d) st.1 ((t + sh st.1 l) % 2 ^ d) l) ∩
              F.pc n st) / rowSum F n d sh st t *
            (ar (F'.piece (n + d) (child (2 ^ d) st.1 ((t + sh st.1 l) % 2 ^ d) l) p') /
              ar (cell (n + d) (child (2 ^ d) st.1 ((t + sh st.1 l) % 2 ^ d) l)))) *
          φ (child (2 ^ d) st.1 ((t + sh st.1 l) % 2 ^ d) l, p') := by
  have hd := Nat.two_pow_pos d
  have key : ∀ st t, ∃ g : I → St, Measurable g ∧ (F.V n st → t < 2 ^ d →
      (∀ u, F'.V (n + d) (g u) ∧
        ∃ l < 2 ^ d, (g u).1 = child (2 ^ d) st.1 ((t + sh st.1 l) % 2 ^ d) l) ∧
      ∀ φ : St → ℝ≥0∞, ∫⁻ u, φ (g u) = ∑ l ∈ Finset.range (2 ^ d),
        ∑ p' ∈ Finset.range (F'.K + 1),
          ENNReal.ofReal (ar (cell (n + d) (child (2 ^ d) st.1 ((t + sh st.1 l) % 2 ^ d) l) ∩
              F.pc n st) / rowSum F n d sh st t *
            (ar (F'.piece (n + d) (child (2 ^ d) st.1 ((t + sh st.1 l) % 2 ^ d) l) p') /
              ar (cell (n + d) (child (2 ^ d) st.1 ((t + sh st.1 l) % 2 ^ d) l)))) *
          φ (child (2 ^ d) st.1 ((t + sh st.1 l) % 2 ^ d) l, p')) := by
    intro st t
    by_cases hst : F.V n st
    swap
    · exact ⟨fun _ => st, measurable_const, fun h => absurd h hst⟩
    by_cases ht : t < 2 ^ d
    swap
    · exact ⟨fun _ => st, measurable_const, fun _ h => absurd h ht⟩
    have hS := hb.pos he hst ht
    let ch : ℕ → ℕ × ℕ := fun l => child (2 ^ d) st.1 ((t + sh st.1 l) % 2 ^ d) l
    let q : ℕ × ℕ → ℝ := fun x => ar (cell (n + d) (ch x.1) ∩ F.pc n st) / rowSum F n d sh st t *
      (ar (F'.piece (n + d) (ch x.1) x.2) / ar (cell (n + d) (ch x.1)))
    have hq : ∀ x, 0 ≤ q x := fun x =>
      mul_nonneg (div_nonneg (ar_nonneg _) hS.le) (div_nonneg (ar_nonneg _) (ar_nonneg _))
    obtain ⟨h, hm, hmem, hl⟩ := exists_discrete
      (Finset.range (2 ^ d) ×ˢ Finset.range (F'.K + 1)) q (fun x _ => hq x) (by
        rw [Finset.sum_product]
        have : ∀ l ∈ Finset.range (2 ^ d), ∑ p' ∈ Finset.range (F'.K + 1), q (l, p') =
            ar (cell (n + d) (ch l) ∩ F.pc n st) / rowSum F n d sh st t := fun l _ => by
          simp only [q]
          rw [← Finset.mul_sum, ← Finset.sum_div, hF'.sum_piece',
            div_self (ar_cell_pos _ _).ne', mul_one]
        rw [Finset.sum_congr rfl this, ← Finset.sum_div]
        exact div_self hS.ne')
    refine ⟨fun u => (ch (h u).1, (h u).2),
      (measurable_of_countable (fun x : ℕ × ℕ => ((ch x.1, x.2) : St))).comp hm, fun _ _ =>
      ⟨fun u => ⟨⟨?_, ?_, ?_⟩, (h u).1, ?_, rfl⟩, fun φ => ?_⟩⟩
    · exact child_mem_cells hst.1 (Nat.mod_lt _ hd)
        (Finset.mem_range.1 (Finset.mem_product.1 (hmem u).1).1)
    · exact Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 (hmem u).1).2)
    · refine lt_of_le_of_ne (ar_nonneg _) fun h0 => ?_
      have := (hmem u).2
      simp only [q] at this
      rw [show ar (F'.piece (n + d) (ch (h u).1) (h u).2) = 0 from h0.symm] at this
      simp at this
    · exact Finset.mem_range.1 (Finset.mem_product.1 (hmem u).1).1
    · rw [hl fun x => φ (ch x.1, x.2), Finset.sum_product]
  choose G hGm hG using key
  exact ⟨G, hGm, fun st hst t ht => hG st t hst ht⟩

/-- A uniformly distributed label as a function on the unit interval. -/
theorem exists_label (b : ℕ) (hb : 0 < b) : ∃ h : I → ℕ, Measurable h ∧ (∀ u, h u < b) ∧
    ∀ φ : ℕ → ℝ≥0∞, ∫⁻ u, φ (h u) = ∑ t ∈ Finset.range b, ENNReal.ofReal (1 / b) * φ t := by
  obtain ⟨h, hm, h1, h2⟩ := exists_discrete (Finset.range b) (fun _ => (1 / b : ℝ))
    (fun _ _ => by positivity) (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp)
  exact ⟨h, hm, fun u => Finset.mem_range.1 (h1 u).1, h2⟩

/-- The sum over the label and the row equals the sum over all squares of the next order. -/
theorem sum_label_row {M : Type*} [AddCommMonoid M] {st : St} (hc : st.1 ∈ cells n)
    (g : ℕ × ℕ → M) (hg : ∀ c' ∈ cells (n + d),
      Disjoint (cell (n + d) c') (cell n st.1) → g c' = 0) :
    ∑ t ∈ Finset.range (2 ^ d), ∑ l ∈ Finset.range (2 ^ d),
      g (child (2 ^ d) st.1 ((t + sh st.1 l) % 2 ^ d) l) = ∑ c' ∈ cells (n + d), g c' := by
  rw [sum_children hc g hg, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact sum_shift (Nat.two_pow_pos d) (sh st.1 l) fun k => g (child (2 ^ d) st.1 k l)

theorem wt_eq_zero {st st' : St} (h : Disjoint (cell (n + d) st'.1) (cell n st.1)) :
    wt F n F' (n + d) st st' = 0 := by
  have : cell (n + d) st'.1 ∩ F.pc n st = ∅ := (h.mono_right (Fam.piece_subset _ _)).inter_eq
  rw [wt, this]; simp [ar]

section Bounds

variable {G : St → ℕ → I → St} {lab : I → ℕ}

/-- Both bounds for the distribution of a step with a random label. -/
theorem step_bounds (hb : Balanced F n d sh e) (he : e < 1) (he0 : 0 ≤ e)
    (hG : ∀ st, F.V n st → ∀ t < 2 ^ d, ∀ φ : St → ℝ≥0∞, ∫⁻ u, φ (G st t u) =
      ∑ l ∈ Finset.range (2 ^ d), ∑ p' ∈ Finset.range (F'.K + 1),
          ENNReal.ofReal (ar (cell (n + d) (child (2 ^ d) st.1 ((t + sh st.1 l) % 2 ^ d) l) ∩
              F.pc n st) / rowSum F n d sh st t *
            (ar (F'.piece (n + d) (child (2 ^ d) st.1 ((t + sh st.1 l) % 2 ^ d) l) p') /
              ar (cell (n + d) (child (2 ^ d) st.1 ((t + sh st.1 l) % 2 ^ d) l)))) *
          φ (child (2 ^ d) st.1 ((t + sh st.1 l) % 2 ^ d) l, p'))
    (hlab : ∀ φ : ℕ → ℝ≥0∞, ∫⁻ u, φ (lab u) =
      ∑ t ∈ Finset.range (2 ^ d), ENNReal.ofReal (1 / (2 ^ d : ℕ)) * φ t)
    {st : St} (hst : F.V n st) (φ : St → ℝ≥0∞) :
    ENNReal.ofReal (1 + e)⁻¹ * ∑ c' ∈ cells (n + d), ∑ p' ∈ Finset.range (F'.K + 1),
        ENNReal.ofReal (wt F n F' (n + d) st (c', p')) * φ (c', p') ≤
      ∫⁻ u₁, ∫⁻ u₂, φ (G st (lab u₁) u₂) ∧
    ∫⁻ u₁, ∫⁻ u₂, φ (G st (lab u₁) u₂) ≤
      ENNReal.ofReal (1 - e)⁻¹ * ∑ c' ∈ cells (n + d), ∑ p' ∈ Finset.range (F'.K + 1),
        ENNReal.ofReal (wt F n F' (n + d) st (c', p')) * φ (c', p') := by
  have hP := hst.2.2
  rw [hlab fun t => ∫⁻ u₂, φ (G st t u₂)]
  have hsum := sum_label_row (sh := sh) (d := d) hst.1
    (fun c' => ∑ p' ∈ Finset.range (F'.K + 1),
      ENNReal.ofReal (wt F n F' (n + d) st (c', p')) * φ (c', p')) (fun c' _ h =>
      Finset.sum_eq_zero fun p' _ => by rw [wt_eq_zero h]; simp)
  rw [← hsum]
  simp only [Finset.mul_sum]
  have hterm : ∀ t ∈ Finset.range (2 ^ d), ∀ c' : ℕ × ℕ, ∀ p' : ℕ,
      (1 + e)⁻¹ * wt F n F' (n + d) st (c', p') ≤ 1 / (2 ^ d : ℕ) *
        (ar (cell (n + d) c' ∩ F.pc n st) / rowSum F n d sh st t *
          (ar (F'.piece (n + d) c' p') / ar (cell (n + d) c'))) ∧
      1 / (2 ^ d : ℕ) *
        (ar (cell (n + d) c' ∩ F.pc n st) / rowSum F n d sh st t *
          (ar (F'.piece (n + d) c' p') / ar (cell (n + d) c'))) ≤
        (1 - e)⁻¹ * wt F n F' (n + d) st (c', p') := by
    intro t ht c' p'
    have ht' := Finset.mem_range.1 ht
    have hS := hb.pos he hst ht'
    obtain ⟨h1, h2⟩ := hb st hst t ht'
    have hx : 0 ≤ ar (cell (n + d) c' ∩ F.pc n st) *
      (ar (F'.piece (n + d) c' p') / ar (cell (n + d) c')) :=
      mul_nonneg (ar_nonneg _) (div_nonneg (ar_nonneg _) (ar_nonneg _))
    have hb0 : (0 : ℝ) < 2 ^ d := by positivity
    have e1 : ∀ y : ℝ, y * wt F n F' (n + d) st (c', p') = ar (cell (n + d) c' ∩ F.pc n st) *
        (ar (F'.piece (n + d) c' p') / ar (cell (n + d) c')) * (y / ar (F.pc n st)) := fun y => by
      simp only [wt, Fam.pc]; ring
    have e2 : 1 / (2 ^ d : ℕ) * (ar (cell (n + d) c' ∩ F.pc n st) / rowSum F n d sh st t *
        (ar (F'.piece (n + d) c' p') / ar (cell (n + d) c'))) =
        ar (cell (n + d) c' ∩ F.pc n st) * (ar (F'.piece (n + d) c' p') / ar (cell (n + d) c')) *
          (1 / (2 ^ d * rowSum F n d sh st t)) := by
      push_cast; field_simp
    rw [e1, e1, e2]
    constructor
    · refine mul_le_mul_of_nonneg_left ?_ hx
      rw [inv_eq_one_div, div_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      rw [← mul_div_assoc, le_div_iff₀ hb0] at h2
      linarith
    · refine mul_le_mul_of_nonneg_left ?_ hx
      rw [inv_eq_one_div, div_div]
      refine one_div_le_one_div_of_le (mul_pos (by linarith) hP) ?_
      rw [← mul_div_assoc, div_le_iff₀ hb0] at h1
      linarith
  have h1e : 0 ≤ (1 + e)⁻¹ := by positivity
  have h1e' : 0 ≤ (1 - e)⁻¹ := inv_nonneg.2 (by linarith)
  constructor
  · refine Finset.sum_le_sum fun t ht => ?_
    rw [hG st hst t (Finset.mem_range.1 ht), Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p' _ => ?_
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul h1e, ← ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hterm t ht _ p').1) _
  · refine Finset.sum_le_sum fun t ht => ?_
    rw [hG st hst t (Finset.mem_range.1 ht), Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p' _ => ?_
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul h1e', ← ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hterm t ht _ p').2) _

end Bounds

end HausdorffMeasuresPlaneLine
