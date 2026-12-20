import Conjectures.GeneralPositionNordhausGaddum.Coloring
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# From the mixed inequality to the two asserted inequalities

If every component of a graph has diameter at most three, every independent set is in general
position, so `χ_{gp,i} ≤ χ`. One graph of every complementary pair has this property.
-/

open Finset

namespace GeneralPositionNordhausGaddum

open SimpleGraph

noncomputable section

open Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V]

/-- `chiOn` on all vertices bounds Mathlib's chromatic number. -/
lemma chromaticNumber_le_chiOn [Fintype V] (H : SimpleGraph V) :
    H.chromaticNumber ≤ chiOn H univ := by
  obtain ⟨f, hf, hc⟩ := exists_optimal H univ
  apply Colorable.chromaticNumber_le
  rw [← hc]
  let e := (univ.image f).equivFin
  exact ⟨Coloring.mk (fun v => e ⟨f v, mem_image_of_mem f (mem_univ v)⟩) (by
    intro v w hvw h
    have := e.injective h
    simp only [Subtype.mk.injEq] at this
    exact hf v (mem_univ v) w (mem_univ w) hvw this)⟩

/-- In a graph whose components have diameter at most three, `χ_{gp,i} ≤ χ`. -/
lemma igp_le_chiOn_of_diam_le_three [Fintype V] (H : SimpleGraph V)
    (h : ∀ x z, H.Reachable x z → H.dist x z ≤ 3) : igpChromaticNumber H ≤ chiOn H univ := by
  obtain ⟨f, hf, hc⟩ := exists_optimal H univ
  rw [← hc]
  apply igpChromaticNumber_le_card_image f
  intro a
  have hind : ∀ v w, f v = a → f w = a → ¬ H.Adj v w := by
    intro v w hv hw hadj
    exact hf v (mem_univ v) w (mem_univ w) hadj (hv.trans hw.symm)
  refine ⟨fun v hv w hw _ => hind v w hv hw, ?_⟩
  apply isGPSet_of_metric
  intro x hx y hy z hz hxy hyz hxz hr he
  simp only [Set.mem_ofPred_eq] at hx hy hz
  have h3 := h x z hr
  have hpos := hr.pos_dist_of_ne hxz
  by_cases hry : H.Reachable x y
  · have h1 := hry.one_lt_dist_of_ne_of_not_adj hxy (hind x y hx hy)
    have h2 := (hry.symm.trans hr).one_lt_dist_of_ne_of_not_adj hyz (hind y z hy hz)
    omega
  · have h1 : H.dist x y = 0 := dist_eq_zero_of_not_reachable hry
    have h2 : H.dist y z = 0 :=
      dist_eq_zero_of_not_reachable (fun h' => hry (hr.trans h'.symm))
    omega

lemma dist_le_one_of {H : SimpleGraph V} {u v : V} (h : u = v ∨ H.Adj u v) : H.dist u v ≤ 1 := by
  rcases h with rfl | h
  · simp
  · rw [dist_eq_one_iff_adj.mpr h]

/-- Of a complementary pair, one graph has all components of diameter at most three. -/
lemma diam_le_three_or_compl (G : SimpleGraph V) :
    (∀ x z, G.Reachable x z → G.dist x z ≤ 3) ∨ (∀ x z, Gᶜ.Reachable x z → Gᶜ.dist x z ≤ 3) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨x, z, hr, hxz⟩, ⟨x', z', _, hxz'⟩⟩ := hcon
  suffices hsuff : ∀ u v, Gᶜ.dist u v ≤ 2 by have := hsuff x' z'; omega
  intro u v
  by_cases huv : u = v
  · subst huv; simp
  by_cases hadj : G.Adj u v
  · by_cases hw : ∃ w, w ≠ u ∧ w ≠ v ∧ ¬ G.Adj u w ∧ ¬ G.Adj v w
    · obtain ⟨w, hwu, hwv, hu, hv⟩ := hw
      have h1 : Gᶜ.Adj u w := (compl_adj _ _ _).mpr ⟨hwu.symm, hu⟩
      have h2 : Gᶜ.Adj w v := (compl_adj _ _ _).mpr ⟨hwv, fun h => hv h.symm⟩
      have := Gᶜ.dist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))
      simp at this; omega
    · -- `uv` is a dominating edge, so `G` has all distances at most three
      push Not at hw
      have hdom : ∀ t, ∃ s, (s = u ∨ s = v) ∧ (t = s ∨ G.Adj t s) := by
        intro t
        by_cases htu : t = u
        · exact ⟨u, Or.inl rfl, Or.inl htu⟩
        by_cases htv : t = v
        · exact ⟨v, Or.inr rfl, Or.inl htv⟩
        by_cases hut : G.Adj u t
        · exact ⟨u, Or.inl rfl, Or.inr hut.symm⟩
        · exact ⟨v, Or.inr rfl, Or.inr (hw t htu htv hut).symm⟩
      obtain ⟨a, ha, hxa⟩ := hdom x
      obtain ⟨b, hb, hzb⟩ := hdom z
      have hab : a = b ∨ G.Adj a b := by
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr hadj
        · exact Or.inr hadj.symm
        · exact Or.inl rfl
      have hra : G.Reachable x a := by
        rcases hxa with rfl | h
        · rfl
        · exact h.reachable
      have hrb : G.Reachable a b := by
        rcases hab with rfl | h
        · rfl
        · exact h.reachable
      have t1 := hra.dist_triangle_left z
      have t2 := hrb.dist_triangle_left z
      have d1 := dist_le_one_of hxa
      have d2 := dist_le_one_of hab
      have d3 : G.dist b z ≤ 1 := by
        rw [SimpleGraph.dist_comm]; exact dist_le_one_of hzb
      omega
  · have : Gᶜ.Adj u v := (compl_adj _ _ _).mpr ⟨huv, hadj⟩
    rw [dist_eq_one_iff_adj.mpr this]; omega

/-- The matching lemma for every vertex-critical induced subgraph with connected complement. -/
def MatchingLemma (V : Type*) [DecidableEq V] : Prop :=
  ∀ (J : SimpleGraph V) (C : Finset V), Critical J C → CoConnected J C → MatchingProperty J C

theorem igp_add_igp_compl_le_of_matching [Fintype V] (hML : MatchingLemma V)
    (G : SimpleGraph V) :
    igpChromaticNumber G + igpChromaticNumber Gᶜ ≤ Fintype.card V + 1 := by
  rcases diam_le_three_or_compl G with h | h
  · have h1 := igp_le_chiOn_of_diam_le_three G h
    have h2 := igp_add_chiOn_compl_le_of_matching Gᶜ (fun C => hML Gᶜᶜ C)
    rw [compl_compl] at h2
    omega
  · have h1 := igp_le_chiOn_of_diam_le_three Gᶜ h
    have h2 := igp_add_chiOn_compl_le_of_matching G (fun C => hML Gᶜ C)
    omega

theorem igp_mul_igp_compl_le_of_matching [Fintype V] (hML : MatchingLemma V)
    (G : SimpleGraph V) :
    (igpChromaticNumber G * igpChromaticNumber Gᶜ : ℝ) ≤ ((Fintype.card V + 1) / 2) ^ 2 := by
  have h := igp_add_igp_compl_le_of_matching hML G
  have h' : (igpChromaticNumber G : ℝ) + igpChromaticNumber Gᶜ ≤ Fintype.card V + 1 := by
    exact_mod_cast h
  have ha : (0 : ℝ) ≤ igpChromaticNumber G := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ igpChromaticNumber Gᶜ := Nat.cast_nonneg _
  nlinarith [sq_nonneg ((igpChromaticNumber G : ℝ) - igpChromaticNumber Gᶜ)]

end

end GeneralPositionNordhausGaddum
