import Conjectures.FoxWigdersonRemovalThresholds.Rate
import Conjectures.FoxWigdersonRemovalThresholds.UpperTuran
import Conjectures.PolynomialRemovalThresholdsDense.UpperBound

/-!
# Many copies in dense graphs

If all large graphs with minimum degree at least `γ₀ n` contain `H`, then the graphs with minimum
degree at least `γ n`, `γ > γ₀`, contain a positive proportion of all possible copies of `H`. Graphs
with a positive proportion of all edges contain a positive proportion of the possible copies of a
given bipartite graph.
-/

namespace FoxWigdersonRemovalThresholds

open Finset SimpleGraph PolynomialRemovalThresholdsDense

theorem exists_sample (n₀ : ℕ) {b : ℝ} (hb : 0 < b) : ∃ m : ℕ, n₀ ≤ m + 1 ∧
    ((m : ℝ) + 1) * Real.exp (1 - b * m) ≤ 1 / 2 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max (n₀ : ℝ) (max 1 (48 / b ^ 2)))
  have h1 : (n₀ : ℝ) < m := (le_max_left _ _).trans_lt hm
  have h2 : (1 : ℝ) < m := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hm
  have h3 : 48 / b ^ 2 < m := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hm
  rw [div_lt_iff₀ (by positivity)] at h3
  have hn : n₀ < m := by exact_mod_cast h1
  refine ⟨m, by omega, ?_⟩
  have hm0 : (0 : ℝ) < m := by linarith
  have h4 : (b * m / 2) ^ 2 ≤ Real.exp (b * m) := by
    have h5 : b * m / 2 ≤ Real.exp (b * m / 2) := by linarith [Real.add_one_le_exp (b * m / 2)]
    calc _ ≤ Real.exp (b * m / 2) ^ 2 := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [Real.exp_sub, mul_div_assoc', div_le_iff₀ (Real.exp_pos _)]
  have h6 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  calc ((m : ℝ) + 1) * Real.exp 1 ≤ (2 * m) * 3 := by gcongr; linarith
    _ ≤ 1 / 2 * (b * m / 2) ^ 2 := by nlinarith
    _ ≤ _ := by gcongr

/-- A rate for large graphs gives a rate for all graphs. -/
theorem hasRate_of_large {W : Type*} [Fintype W] {H : SimpleGraph W} {γ c : ℝ} {g : ℝ → ℝ}
    (hc : 0 < c) (n₀ : ℕ) (hg0 : ∀ ε, 0 < ε → ε < 1 → 0 ≤ g ε) (hg1 : ∀ ε, 0 < ε → ε < 1 → g ε ≤ 1)
    (h : ∀ ε, 0 < ε → ε < 1 → ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      n₀ ≤ Fintype.card V → γ * Fintype.card V ≤ G.minDegree →
      ¬ CanRemove H G (ε * (Fintype.card V : ℝ) ^ 2) →
      c * g ε * (Fintype.card V : ℝ) ^ Fintype.card W ≤ G.labelledCopyCount H) :
    ∃ c' : ℝ, 0 < c' ∧ HasRate H γ fun ε => c' * g ε := by
  refine ⟨min c (1 / ((n₀ : ℝ) + 1) ^ Fintype.card W), by positivity,
    fun ε h0 h1 V _ G _ h2 h3 => ?_⟩
  have hg := hg0 ε h0 h1
  rcases le_total n₀ (Fintype.card V) with hn | hn
  · refine le_trans ?_ (h ε h0 h1 V G hn h2 h3)
    beta_reduce
    gcongr
    exact min_le_left _ _
  · have h4 : (1 : ℝ) ≤ G.labelledCopyCount H := by
      exact_mod_cast one_le_copies (by positivity) h3
    refine le_trans ?_ h4
    beta_reduce
    calc _ ≤ 1 / ((n₀ : ℝ) + 1) ^ Fintype.card W * 1 * ((n₀ : ℝ) + 1) ^ Fintype.card W := by
          gcongr
          · exact min_le_right _ _
          · exact hg1 ε h0 h1
          · have : (Fintype.card V : ℝ) ≤ n₀ := by exact_mod_cast hn
            linarith
      _ = 1 := by field_simp

/-- Supersaturation: containment at `γ₀` gives many copies at `γ > γ₀`. -/
theorem copies_of_contained {W : Type} [Fintype W] [Nonempty W] {H : SimpleGraph W} {γ₀ γ : ℝ}
    (h0 : 0 ≤ γ₀) (h1 : γ₀ ≤ 1) (hγ : γ₀ < γ) (n₀ : ℕ)
    (h : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], n₀ ≤ Fintype.card V →
      0 < Fintype.card V → γ₀ * Fintype.card V ≤ G.minDegree → H ⊑ G) :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      n₀ ≤ Fintype.card V → 0 < Fintype.card V → γ * Fintype.card V ≤ G.minDegree →
        c * (Fintype.card V : ℝ) ^ Fintype.card W ≤ G.labelledCopyCount H := by
  classical
  set e := min (γ - γ₀) 1 with he
  have he0 : 0 < e := lt_min (by linarith) one_pos
  obtain ⟨m, hm, hm'⟩ := exists_sample n₀ (b := e ^ 2 / 8) (by positivity)
  have hW : 0 < Fintype.card W := Fintype.card_pos
  refine ⟨((1 / (2 * ((m + 1 : ℕ) : ℝ) ^ Fintype.card W)) ^ (Fintype.card W ^ Fintype.card W) /
      (2 * (Fintype.card W : ℝ) ^ 2)) ^ Fintype.card W, by positivity,
    fun V _ G inst hn hV hd => ?_⟩
  obtain rfl : inst = fun a b => Classical.propDecidable (G.Adj a b) := Subsingleton.elim _ _
  have hV' : Nonempty V := Fintype.card_pos_iff.1 hV
  have hcontained : H ⊑ G := h V G hn hV (le_trans (by gcongr) hd)
  refine copies_ge_of_samples (Nat.succ_pos m) ?_ ?_
  · obtain ⟨f⟩ := hcontained
    rw [labelledCopyCount_eq]
    have : Nonempty (Copy H G) := ⟨f⟩
    have : Finite (Copy H G) := DFunLike.finite _
    exact Nat.card_pos
  · have h2 := card_lowDegree_le G h0 h1 he0 (min_le_right _ _) (fun v => by
      refine le_trans ?_ (hd.trans (Nat.cast_le.2 (G.minDegree_le_degree v)))
      gcongr
      linarith [min_le_left (γ - γ₀) 1]) m
    obtain ⟨bad, hbad, h4⟩ : ∃ bad : Finset (Fin (m + 1) → V), (∀ s, s ∉ bad → ∀ i,
        γ₀ * (m + 1) ≤ ((univ.filter fun j => G.Adj (s i) (s j)).card : ℝ)) ∧
        (bad.card : ℝ) ≤ 1 / 2 * (Fintype.card V : ℝ) ^ (m + 1) := by
      refine ⟨_, fun s hs => ?_, h2.trans ?_⟩
      · by_contra! hlt
        exact hs (mem_filter.2 ⟨mem_univ _, hlt⟩)
      · calc _ = ((m : ℝ) + 1) * Real.exp (1 - e ^ 2 / 8 * m) * (Fintype.card V : ℝ) ^ (m + 1) := by
              ring
          _ ≤ _ := by gcongr
    have h3 : (univ \ bad) ⊆ univ.filter fun s : Fin (m + 1) → V =>
        ∃ f : W → Fin (m + 1), IsHom H G (s ∘ f) := by
      intro s hs
      have hs' := hbad s (mem_sdiff.1 hs).2
      obtain ⟨f⟩ := h (Fin (m + 1)) (G.comap s) (by simpa using hm) (by simp) (by
        obtain ⟨i, hi⟩ := (G.comap s).exists_minimal_degree_vertex
        rw [hi, Fintype.card_fin, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
        push_cast
        convert hs' i using 3
        ext; simp)
      exact mem_filter.2 ⟨mem_univ _, f, fun u v huv => f.toHom.map_adj huv⟩
    have h5 : (univ \ bad).card + bad.card = Fintype.card V ^ (m + 1) := by
      rw [card_sdiff_add_card_eq_card (subset_univ _), card_univ, Fintype.card_fun,
        Fintype.card_fin]
    have h6 : ((univ \ bad).card : ℝ) + bad.card = (Fintype.card V : ℝ) ^ (m + 1) := by
      exact_mod_cast h5
    have h7 : ((univ \ bad).card : ℝ) ≤ _ := Nat.cast_le.2 (card_le_card h3)
    linarith

/-- The upper bound `(r - 2) / (r - 1)` for the linear removal threshold, `r = m + 1`. -/
theorem linRemovalThreshold_le_of_colorable {W : Type} [Fintype W] [Nonempty W] (H : SimpleGraph W)
    {m : ℕ} (hm : 0 < m) (hH : H.Colorable (m + 1)) : linRemovalThreshold H ≤ 1 - 1 / m := by
  classical
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hle : (1 : ℝ) / m ≤ 1 := div_le_one_of_le₀ hm1 (by linarith)
  have hpos : (0 : ℝ) < 1 / m := by positivity
  refine le_of_forall_pos_le_add fun α hα => ?_
  rcases le_or_gt 1 (1 - 1 / m + α) with h | h
  · exact (linRemovalThreshold_le_one H).trans h
  obtain ⟨f⟩ := hH
  obtain ⟨n₀, hn₀⟩ := isContained_of_minDegree H hm f (α := α / 2) (by positivity)
  obtain ⟨c, hc, hcop⟩ := copies_of_contained (H := H) (γ₀ := 1 - 1 / m + α / 2)
    (γ := 1 - 1 / m + α) (by linarith) (by linarith) (by linarith) n₀ hn₀
  obtain ⟨c', hc', hrate⟩ := hasRate_of_large (H := H) (γ := 1 - 1 / m + α) (g := id) hc (n₀ + 1)
    (fun ε h _ => h.le) (fun ε _ h => h.le) fun ε h0 h1 V _ G _ hn hd _ => by
      refine le_trans ?_ (hcop V G (by omega) (by omega) hd)
      gcongr
      exact mul_le_of_le_one_right hc.le h1.le
  exact linRemovalThreshold_le (by linarith) h.le hc' hrate

/-- Many edges give many copies of a bipartite graph. -/
theorem copies_of_bipartite {W : Type} [Fintype W] {B : SimpleGraph W} (hB : B.Colorable 2) {β : ℝ}
    (hβ : 0 < β) : ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V)
      [DecidableRel G.Adj], n₀ ≤ Fintype.card V →
      β * (Fintype.card V : ℝ) ^ 2 ≤ ((univ.filter fun x : V × V => G.Adj x.1 x.2).card : ℝ) →
        c * (Fintype.card V : ℝ) ^ Fintype.card W ≤ G.labelledCopyCount B := by
  classical
  wlog hβ1 : β ≤ 1 generalizing β
  · obtain ⟨c, hc, n₀, h⟩ := this one_pos le_rfl
    refine ⟨c, hc, n₀, fun V _ G _ hn hd => h V G hn (le_trans ?_ hd)⟩
    gcongr
    exact (not_le.1 hβ1).le
  rcases isEmpty_or_nonempty W with hW | hW
  · exact ⟨1, one_pos, 0, fun V _ G _ _ _ => by simp⟩
  obtain ⟨f⟩ := hB
  have hh : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  set h := Fintype.card W with hhdef
  set a : ℝ := β ^ (h ^ h) with ha
  have ha0 : 0 < a := by positivity
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 * (h : ℝ) ^ 2 / a)
  rw [div_lt_iff₀ ha0] at hn₀
  refine ⟨a / 2, by positivity, n₀ + 1, fun V _ G inst hn hd => ?_⟩
  have hV : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have h1 := homCount_ge (H := B) (G := G) (S := 2) f hβ hβ1 (by
    refine hd.trans ?_
    norm_cast
    refine card_le_card_of_injOn (fun x => ![x.1, x.2]) (fun x hx => ?_) fun x _ y _ hxy => ?_
    · refine mem_filter.2 ⟨mem_univ _, fun u v huv => ?_⟩
      have hx' := (mem_filter.1 hx).2
      have h2 := f.valid huv
      simp only [Function.comp_apply]
      generalize f u = i at *
      generalize f v = j at *
      fin_cases i <;> fin_cases j
      · exact absurd rfl h2
      · exact hx'
      · exact hx'.symm
      · exact absurd rfl h2
    · have e1 := congrFun hxy 0
      have e2 := congrFun hxy 1
      exact Prod.ext e1 e2)
  have h2 : ((univ.filter (IsHom B G)).card : ℝ) * Fintype.card V ≤
      G.labelledCopyCount B * Fintype.card V + (h : ℝ) ^ 2 * (Fintype.card V : ℝ) ^ h := by
    exact_mod_cast homCount_le B G
  have h3 : (n₀ : ℝ) ≤ Fintype.card V := by exact_mod_cast (by omega : n₀ ≤ Fintype.card V)
  have h4 : (h : ℝ) ^ 2 ≤ a / 2 * Fintype.card V := by nlinarith
  refine le_of_mul_le_mul_right ?_ hn0
  have h5 : a * (Fintype.card V : ℝ) ^ h * Fintype.card V ≤
      (univ.filter (IsHom B G)).card * Fintype.card V := by gcongr
  have h6 : (h : ℝ) ^ 2 * (Fintype.card V : ℝ) ^ h ≤
      a / 2 * Fintype.card V * (Fintype.card V : ℝ) ^ h := by gcongr
  linarith

end FoxWigdersonRemovalThresholds
