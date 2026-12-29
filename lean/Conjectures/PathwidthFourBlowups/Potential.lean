import Conjectures.PathwidthFourBlowups.Padded
import Conjectures.PathwidthFourBlowups.Spread

/-!
# A function that separates two large sets

`exists_potential`: in a graph without a `K_h` minor there are a weight `ω` with bounded `∑ ω²` and a
function `f` that changes along an edge `uv` by at most `(ω u + ω v) / 2`, such that `f = 0` on two
fifths of the vertices and `f = 1` on another two fifths.
-/

namespace PathwidthFourBlowups

open Finset
open scoped Classical

universe u

/-- The function `f` of the written proof of Lemma 2, scaled to the range `[0, 1]`. -/
theorem exists_potential (h : ℕ) : ∃ (C : ℝ) (m₀ : ℕ), 1 ≤ C ∧ 1 ≤ m₀ ∧
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), NoMinor h G → ∀ U : Finset V, m₀ ≤ U.card →
      ∃ f ω : V → ℝ, (∀ v, 0 ≤ ω v) ∧ ∑ v ∈ U, ω v ^ 2 ≤ C ∧
        (∀ u ∈ U, ∀ v ∈ U, G.Adj u v → |f u - f v| ≤ (ω u + ω v) / 2) ∧
        2 * U.card ≤ 5 * (U.filter fun v => f v = 0).card ∧
        2 * U.card ≤ 5 * (U.filter fun v => f v = 1).card := by
  let A : ℝ := (4 ^ 6 * ((h : ℝ) + 1) ^ 2) ^ 2
  let K : ℕ := 20 * h + 20
  let δ : ℝ := 1 / (64 * K * (2 * K + 1) ^ h)
  have hK0 : (1 : ℝ) ≤ K := by simp only [K]; push_cast; linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  have hδ : 0 < δ := by positivity
  have hA : 0 ≤ A := by positivity
  refine ⟨A / δ ^ 2 + 1, ⌈320 * A⌉₊ + 1, by have : 0 ≤ A / δ ^ 2 := by positivity
                                            linarith, by omega, ?_⟩
  intro V _ G hG U hU
  obtain ⟨p, hp0, hpA, hspread⟩ := exists_spreading hG 6 U
  obtain ⟨cl, P, hPU, hPc, hself, hclU, hpart, hpad, hdiam⟩ :=
    exists_padded hG hp0 U (K := K) (by omega) hδ
  -- the padded vertices of small weight
  let P' := P.filter fun v => p v < 1 / 4
  have hP'U : P' ⊆ U := (filter_subset _ _).trans hPU
  have hbig : 9 * U.card ≤ 10 * P'.card := by
    have h1 : 20 * (U \ P).card ≤ U.card := by
      rcases Nat.eq_zero_or_pos h with rfl | hh
      · simp only [K] at hPc; omega
      · refine Nat.le_of_mul_le_mul_left ?_ hh
        calc h * (20 * (U \ P).card) ≤ K * (U \ P).card := by simp only [K]; nlinarith
          _ ≤ _ := hPc
    have h2 : 20 * (P.filter fun v => ¬ p v < 1 / 4).card ≤ U.card := by
      have h3 : ((P.filter fun v => ¬ p v < 1 / 4).card : ℝ) * (1 / 16) ≤ A := by
        rw [← nsmul_eq_mul]
        refine (card_nsmul_le_sum _ (fun v => p v ^ 2) _ fun v hv => ?_).trans
          ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _).trans hpA)
        have := not_lt.1 (mem_filter.1 hv).2
        nlinarith
      have h4 : 320 * A ≤ U.card := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈320 * A⌉₊ ≤ U.card))
      have h5 : (20 : ℝ) * (P.filter fun v => ¬ p v < 1 / 4).card ≤ U.card := by linarith
      exact_mod_cast h5
    have h3 := card_filter_add_card_filter_not (s := P) (fun v => p v < 1 / 4)
    have h4 := card_sdiff_add_card_eq_card hPU
    change P'.card + _ = _ at h3
    omega
  -- clusters are small
  have hsmall : ∀ v ∈ P', 32 * (P'.filter fun y => y ∈ cl v).card ≤ U.card := by
    intro v hv
    obtain ⟨hvP, hv4⟩ := mem_filter.1 hv
    have h1 := hspread v (P'.filter fun y => y ∈ cl v) hv4
      (fun y hy => (mem_filter.1 (mem_filter.1 hy).1).2) fun y hy => by
        obtain ⟨r, hr, hr'⟩ := hdiam v hvP y (mem_filter.1 hy).2
        refine ⟨r, hr.trans (le_of_eq ?_), hr'⟩
        simp only [δ]; field_simp; norm_num
    omega
  -- a union `W` of clusters with about half of the vertices of `P'`
  obtain ⟨W, hW, hWmax⟩ := exists_max_image (P'.powerset.filter fun W =>
    (∀ v ∈ W, ∀ y ∈ P', y ∈ cl v → y ∈ W) ∧ 20 * W.card ≤ 9 * U.card) card
    ⟨∅, by simp⟩
  simp only [mem_filter, mem_powerset] at hW hWmax
  obtain ⟨hWP, hWcl, hWc⟩ := hW
  have hUpos : 0 < U.card := by omega
  have hWbig : 2 * U.card ≤ 5 * W.card := by
    obtain ⟨v, hv, hvW⟩ : ∃ v ∈ P', v ∉ W := by
      by_contra! hc
      have := card_le_card (show P' ⊆ W from hc)
      omega
    have h1 := hsmall v hv
    by_contra hlt
    have h2 := card_union_le W (P'.filter fun y => y ∈ cl v)
    have h3 := hWmax (W ∪ P'.filter fun y => y ∈ cl v) ⟨union_subset hWP (filter_subset _ _), ?_,
      by omega⟩
    · have h4 : W ⊂ W ∪ P'.filter fun y => y ∈ cl v := (ssubset_iff_of_subset subset_union_left).2
        ⟨v, mem_union_right _ (mem_filter.2 ⟨hv, hself v (hP'U hv)⟩), hvW⟩
      exact absurd (card_lt_card h4) (not_lt.2 h3)
    · intro u hu y hy hyu
      rcases mem_union.1 hu with hu | hu
      · exact mem_union_left _ (hWcl u hu y hy hyu)
      · refine mem_union_right _ (mem_filter.2 ⟨hy, ?_⟩)
        rwa [← hpart v u (mem_filter.1 hu).2]
  -- the truncated distance to the vertices outside the clusters of `W`
  let out : V → Prop := fun u => u ∈ U ∧ ∀ v ∈ W, u ∉ cl v
  let R : V → Set ℝ := fun v => {r | r = δ ∨ ∃ u, out u ∧ WPath G p (U : Set V) u v r}
  have hR0 : ∀ v, ∀ r ∈ R v, 0 ≤ r := by
    rintro v r (rfl | ⟨u, -, hr⟩)
    exacts [hδ.le, hr.nonneg hp0]
  have hRb : ∀ v, BddBelow (R v) := fun v => ⟨0, hR0 v⟩
  have hRn : ∀ v, (R v).Nonempty := fun v => ⟨δ, .inl rfl⟩
  have hLip : ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → sInf (R v) ≤ sInf (R u) + (p u + p v) / 2 := by
    intro u _ v hv huv
    rw [← sub_le_iff_le_add]
    refine le_csInf (hRn u) ?_
    have h1 := hp0 u
    have h2 := hp0 v
    rintro r (rfl | ⟨x, hx, hr⟩)
    · have := csInf_le (hRb v) (.inl rfl : δ ∈ R v)
      linarith
    · have := csInf_le (hRb v) (.inr ⟨x, hx, hr.step huv hv⟩ : r + (p u + p v) / 2 ∈ R v)
      linarith
  refine ⟨fun v => sInf (R v) / δ, fun v => p v / δ, fun v => div_nonneg (hp0 v) hδ.le, ?_, ?_, ?_, ?_⟩
  · simp only [div_pow]
    rw [← sum_div]
    have : (∑ v ∈ U, p v ^ 2) / δ ^ 2 ≤ A / δ ^ 2 := div_le_div_of_nonneg_right
      ((sum_le_sum_of_subset_of_nonneg (subset_univ U) fun _ _ _ => sq_nonneg _).trans hpA)
      (sq_nonneg δ)
    linarith
  · intro u hu v hv huv
    have h1 := hLip u hu v hv huv
    have h2 := hLip v hv u hu huv.symm
    rw [← sub_div, abs_div, abs_of_pos hδ, ← add_div, div_right_comm]
    refine div_le_div_of_nonneg_right ?_ hδ.le
    rw [abs_le]; constructor <;> linarith
  · have h1 : P' \ W ⊆ U.filter fun v => sInf (R v) / δ = 0 := by
      intro v hv
      obtain ⟨hvP, hvW⟩ := mem_sdiff.1 hv
      have hvU := hP'U hvP
      refine mem_filter.2 ⟨hvU, ?_⟩
      have h0 : (0 : ℝ) ∈ R v := .inr ⟨v, ⟨hvU, fun w hw hvw => hvW (hWcl w hw v hvP hvw)⟩, .refl hvU⟩
      rw [le_antisymm (csInf_le (hRb v) h0) (Real.sInf_nonneg (hR0 v)), zero_div]
    have h2 := card_le_card h1
    have h3 := card_sdiff_add_card_eq_card hWP
    beta_reduce
    omega
  · have h1 : W ⊆ U.filter fun v => sInf (R v) / δ = 1 := by
      intro v hv
      have hvU := hP'U (hWP hv)
      refine mem_filter.2 ⟨hvU, ?_⟩
      have h0 : sInf (R v) = δ := by
        refine le_antisymm (csInf_le (hRb v) (.inl rfl)) (le_csInf (hRn v) ?_)
        rintro r (rfl | ⟨u, ⟨-, hu⟩, hr⟩)
        · exact le_rfl
        · by_contra! hlt
          exact hu v hv (hpad v (mem_filter.1 (hWP hv)).1 u r hr.symm hlt.le)
      rw [h0, div_self hδ.ne']
    have h2 := card_le_card h1
    beta_reduce
    omega

end PathwidthFourBlowups
