import Conjectures.FoxWigdersonRemovalThresholds.UpperNear

/-!
# The trivial upper bound for the chromatic threshold

A graph `H` with a proper colouring in `m + 1` colours, `m ≥ 1`, has chromatic threshold at most
`1 - 1 / m`: large graphs with larger minimum degree contain `H`.
-/

namespace FoxWigdersonRemovalThresholds

open Finset SimpleGraph

local notation "‖" s "‖" => ((Finset.card s : ℕ) : ℝ)

/-- Large graphs with minimum degree at least `(1 - 1 / m + α) n` contain all graphs with chromatic
number at most `m + 1`. -/
theorem isContained_of_minDegree {W : Type} [Fintype W] (H : SimpleGraph W) {m : ℕ} (hm : 0 < m)
    (f : H.Coloring (Fin (m + 1))) {α : ℝ} (hα : 0 < α) : ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj], n₀ ≤ Fintype.card V → 0 < Fintype.card V →
        (1 - 1 / m + α) * Fintype.card V ≤ G.minDegree → H ⊑ G := by
  classical
  wlog hα1 : α ≤ 1 generalizing α
  · obtain ⟨n₀, h⟩ := this one_pos le_rfl
    refine ⟨n₀, fun V _ G _ h1 h2 h3 => h V G h1 h2 (le_trans ?_ h3)⟩
    have := (not_le.1 hα1).le
    gcongr
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set d := α / 32 with hd
  have hd0 : 0 < d := by positivity
  obtain ⟨ε₀, hε₀, hembed⟩ := embed_clusters (Fin (m + 1)) (Fintype.card W) one_pos hd0
    (by rw [hd]; linarith)
  obtain ⟨M, n₀, hM, hcl⟩ := exists_clusters (η := α / 4) (d := d) (by positivity) hε₀ hd0
    (by rw [hd]; linarith)
  obtain ⟨n₁, hembed⟩ := hembed M hM
  refine ⟨max n₀ n₁, fun V _ G inst hVn hV hdeg => ?_⟩
  obtain rfl : inst = fun a b => Classical.propDecidable (G.Adj a b) := Subsingleton.elim _ _
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  obtain ⟨κ, _, Q, R, hκ, hQ, hQn, hreg, hR, hc⟩ := hcl V G (1 - 1 / m + α)
    ((le_max_left _ _).trans hVn) hV
    (fun v => hdeg.trans (by exact_mod_cast G.minDegree_le_degree v))
  obtain ⟨q, -, hq⟩ := exists_clique (R := R) (w := fun i => ‖Q i‖) (fun _ => Nat.cast_nonneg _)
    (nonadj_weight hQ (l := 1 - 1 / m + α - α / 4) fun i => by convert hR i) (m + 1)
    (fun _ => univ) (fun a => by
      refine lt_of_lt_of_le ?_ hc
      have h1 : ((a : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ a.2
      have h2 : ((a : ℕ) : ℝ) * (1 - (1 - 1 / m + α - α / 4)) < 1 - α / 4 := by
        rcases Nat.eq_zero_or_pos (a : ℕ) with h | h
        · rw [h, Nat.cast_zero, zero_mul]; linarith
        · have h3 : (1 : ℝ) ≤ ((a : ℕ) : ℝ) := by exact_mod_cast h
          have h4 : ((a : ℕ) : ℝ) * (1 / m) ≤ 1 := by
            rw [mul_one_div]; exact div_le_one_of_le₀ h1 hm'.le
          have h5 : (1 / 2 : ℝ) * α ≤ ((a : ℕ) : ℝ) * (α * (3 / 4)) := by nlinarith
          nlinarith
      rw [← mul_assoc]
      exact mul_lt_mul_of_pos_right h2 hn)
  obtain ⟨x₀⟩ : Nonempty V := Fintype.card_pos_iff.1 hV
  exact hembed W V H G ∅ (fun _ => x₀) f (fun k => Q (q k)) (fun k => Q (q k)) ⊤ ε₀ rfl
    ((le_max_right _ _).trans hVn) hV le_rfl (fun i j hij => hreg _ _ (hq i j hij))
    (fun _ => subset_rfl) (fun _ => (one_mul _).le) (fun _ => hQn _) (Set.injOn_empty _)
    (fun u hu => absurd hu (Set.notMem_empty u)) (fun u hu => absurd hu (Set.notMem_empty u))
    (fun u _ v _ huv => f.valid huv)

theorem chromBounded_of_colorable {W : Type} [Fintype W] (H : SimpleGraph W) {m : ℕ} (hm : 0 < m)
    (f : H.Colorable (m + 1)) {α : ℝ} (hα : 0 < α) : ChromBounded H (1 - 1 / m + α) := by
  obtain ⟨f⟩ := f
  obtain ⟨n₀, h⟩ := isContained_of_minDegree H hm f hα
  refine ⟨n₀, fun V _ G _ hG hdeg => ?_⟩
  by_contra hcol
  have hVn : n₀ < Fintype.card V := by
    by_contra! h
    exact hcol (G.colorable_of_fintype.mono h)
  exact hG (h V G hVn.le ((Nat.zero_le _).trans_lt hVn) hdeg)

end FoxWigdersonRemovalThresholds
