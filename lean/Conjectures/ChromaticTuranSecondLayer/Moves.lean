import Conjectures.ChromaticTuranSecondLayer.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Extremal graphs are saturated and their repeated classes are joined

Section 1 of the structure theorem: the vertex move that replaces one vertex by a twin of another,
saturation, and adjacency of distinct repeated twin classes, for the spectral problem and for a
selected edge maximizer.
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- `G` maximizes the spectral radius among the admissible graphs on its vertex set. -/
def SpecMax (r s : ℕ) (G : SimpleGraph V) : Prop :=
  Admissible r s G ∧ ∀ H : SimpleGraph V, Admissible r s H → rho H ≤ rho G

/-- `G` maximizes the number of edges among the admissible graphs on its vertex set. -/
def EdgeMax (r s : ℕ) (G : SimpleGraph V) : Prop :=
  Admissible r s G ∧ ∀ H : SimpleGraph V, Admissible r s H → edges H ≤ edges G

/-- Adding any edge creates a clique of order `r + 1`. -/
def Saturated {V : Type*} (r : ℕ) (G : SimpleGraph V) : Prop :=
  ∀ H : SimpleGraph V, G ≤ H → H.CliqueFree (r + 1) → H = G

/-- Equal open neighborhoods. -/
def Twin {V : Type*} (G : SimpleGraph V) (u v : V) : Prop := ∀ w, G.Adj u w ↔ G.Adj v w

/-- `v` has a twin different from itself. -/
def Repeated {V : Type*} (G : SimpleGraph V) (v : V) : Prop := ∃ u, u ≠ v ∧ Twin G v u

/-- The properties of extremal graphs used in the structure theorem. -/
structure Good (r s : ℕ) (G : SimpleGraph V) : Prop where
  adm : Admissible r s G
  sat : Saturated r G
  joined : ∀ a b, Repeated G a → Repeated G b → ¬ Twin G a b → G.Adj a b

lemma Twin.symm {V : Type*} {G : SimpleGraph V} {u v : V} (h : Twin G u v) : Twin G v u :=
  fun w => (h w).symm

lemma Twin.refl {V : Type*} (G : SimpleGraph V) (u : V) : Twin G u u := fun _ => Iff.rfl

lemma Twin.trans {V : Type*} {G : SimpleGraph V} {u v w : V} (h : Twin G u v) (h' : Twin G v w) :
    Twin G u w := fun z => (h z).trans (h' z)

lemma Twin.not_adj {V : Type*} {G : SimpleGraph V} {u v : V} (h : Twin G u v) : ¬ G.Adj u v :=
  fun h' => G.irrefl ((h v).1 h')

lemma cliqueFree_of_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) {n : ℕ}
    (h : H.CliqueFree n) : G.CliqueFree n := by
  intro s hs
  refine h (s.image f) ⟨?_, ?_⟩
  · intro a ha b hb hab
    simp only [coe_image, Set.mem_image, mem_coe] at ha hb
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨v, hv, rfl⟩ := hb
    exact f.map_adj (hs.1 hu hv fun h => hab (by rw [h]))
  · rw [card_image_of_injOn, hs.2]
    intro a ha b hb hab
    by_contra hne
    exact (f.map_adj (hs.1 ha hb hne)).ne hab

lemma Admissible.mono {V : Type*} {r s : ℕ} {G H : SimpleGraph V} (h : Admissible r s G)
    (hle : G ≤ H) (hc : H.CliqueFree (r + 1)) : Admissible r s H :=
  ⟨hc, h.2.trans (SimpleGraph.chromaticNumber_mono H hle)⟩

/-- Replace the vertex `a` by a twin of `b`. -/
noncomputable def move {V : Type*} (G : SimpleGraph V) (a b : V) : SimpleGraph V :=
  G.comap (Function.update id a b)

lemma move_adj {V : Type*} (G : SimpleGraph V) (a b u v : V) :
    (move G a b).Adj u v ↔ G.Adj (if u = a then b else u) (if v = a then b else v) := by
  simp [move, Function.update_apply]

lemma move_admissible {V : Type*} {r s : ℕ} {G : SimpleGraph V} (h : Admissible r s G) {a b : V}
    (ha : Repeated G a) : Admissible r s (move G a b) := by
  refine ⟨cliqueFree_of_hom (SimpleGraph.Hom.comap _ G) h.1, h.2.trans ?_⟩
  obtain ⟨a', hne, ht⟩ := ha
  refine SimpleGraph.chromaticNumber_mono_of_hom
    (⟨fun u => if u = a then a' else u, ?_⟩ : G →g move G a b)
  intro u v huv
  rw [move_adj]
  have h1 : ∀ u, (if (if u = a then a' else u) = a then b else (if u = a then a' else u))
      = if u = a then a' else u := fun u => by
    split_ifs <;> simp_all
  rw [h1, h1]
  by_cases hu : u = a
  · subst hu
    rw [ite_eq_left rfl, ite_eq_right huv.ne']
    exact (ht v).1 huv
  · by_cases hv : v = a
    · subst hv
      rw [ite_eq_left rfl, ite_eq_right huv.ne]
      exact ((ht u).1 huv.symm).symm
    · rwa [ite_eq_right hu, ite_eq_right hv]

lemma nsum_move (G : SimpleGraph V) {a b : V} (hab : ¬ G.Adj a b) (x : V → ℝ) (v : V) :
    nsum (move G a b) x v = if v = a then nsum G x b else
      nsum G x v + (if G.Adj v b then x a else 0) - (if G.Adj v a then x a else 0) := by
  split_ifs with hv
  · subst hv
    refine sum_congr rfl fun w _ => ?_
    by_cases hw : w = v
    · subst hw; simp [hab, G.adj_comm b w]
    · simp [move_adj, hw]
  all_goals
    simp only [nsum]
    rw [← sum_erase_add _ _ (mem_univ a), ← sum_erase_add (a := a) univ
      (fun w => if G.Adj v w then x w else 0) (mem_univ a)]
    have : ∑ w ∈ univ.erase a, (if (move G a b).Adj v w then x w else 0)
        = ∑ w ∈ univ.erase a, (if G.Adj v w then x w else 0) :=
      sum_congr rfl fun w hw => by simp [move_adj, hv, ne_of_mem_erase hw]
    rw [this]
    simp [move_adj, *]

lemma sum_indicator_adj (G : SimpleGraph V) (x : V → ℝ) (b : V) :
    ∑ v, x v * (if G.Adj v b then (1 : ℝ) else 0) = nsum G x b := by
  refine sum_congr rfl fun v _ => ?_
  by_cases h : G.Adj v b
  · simp [h, h.symm]
  · simp [h, mt G.adj_symm h]

lemma quad_move (G : SimpleGraph V) {a b : V} (hab : ¬ G.Adj a b) (x : V → ℝ) :
    quad (move G a b) x = quad G x + 2 * x a * (nsum G x b - nsum G x a) := by
  have h : ∀ v, x v * nsum (move G a b) x v = x v * nsum G x v
      + x a * (x v * (if G.Adj v b then (1 : ℝ) else 0))
      - x a * (x v * (if G.Adj v a then (1 : ℝ) else 0))
      + if v = a then x a * (nsum G x b - nsum G x a) else 0 := by
    intro v
    rw [nsum_move G hab]
    by_cases hv : v = a
    · subst hv
      simp [hab]; ring
    · simp only [hv, ite_false]
      split_ifs <;> ring
  rw [quad, sum_congr rfl fun v _ => h v]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_indicator_adj, sum_ite_eq', mem_univ,
    ite_true, quad]
  ring

section Spectral

variable {r s : ℕ} {G : SimpleGraph V}

lemma quad_mono {H : SimpleGraph V} (h : G ≤ H) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    quad G x ≤ quad H x := by
  refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (sum_le_sum fun w _ => ?_) (hx v)
  by_cases hh : G.Adj v w
  · simp [hh, h hh]
  · simp only [hh, ite_false]; split_ifs <;> simp [hx w]

/-- Every nonnegative eigenvector of a spectral maximizer is positive. -/
lemma SpecMax.pos [Nonempty V] (hr : 2 ≤ r) (h : SpecMax r s G) {x : V → ℝ} (hx : x ≠ 0)
    (h0 : ∀ v, 0 ≤ x v) (he : ∀ v, nsum G x v = rho G * x v) (v : V) : 0 < x v := by
  by_contra hv
  have hz : x v = 0 := le_antisymm (not_lt.1 hv) (h0 v)
  obtain ⟨u, hu⟩ := Function.ne_iff.1 hx
  have hu : x u ≠ 0 := hu
  have hsep : ∀ a b, x a = 0 → G.Adj a b → x b = 0 := by
    intro a b ha hab
    have h1 := he a
    rw [ha, mul_zero] at h1
    have h2 := (sum_eq_zero_iff_of_nonneg
      (fun w _ => by split_ifs <;> simp [h0 w])).1 h1 b (mem_univ b)
    simpa [hab] using h2
  have huv : u ≠ v := fun h => hu (h ▸ hz)
  set H := G ⊔ SimpleGraph.edge v u with hH
  have hadj : ∀ a b, H.Adj a b ↔ G.Adj a b ∨ ((v = a ∧ u = b ∨ v = b ∧ u = a) ∧ a ≠ b) := by
    intro a b
    simp only [hH, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
    tauto
  have hcf : H.CliqueFree (r + 1) := by
    intro S hS
    by_cases hb : v ∈ S ∧ u ∈ S
    · have : ∃ w ∈ S, w ≠ v ∧ w ≠ u := by
        by_contra hcon
        push Not at hcon
        have : S ⊆ {v, u} := fun w hw => by
          by_cases hwv : w = v
          · simp [hwv]
          · simp [hcon w hw hwv]
        have := card_le_card this
        have h2 : #({v, u} : Finset V) ≤ 2 := card_le_two
        have := hS.2
        omega
      obtain ⟨w, hw, hwv, hwu⟩ := this
      have h1 := hS.1 hb.1 hw hwv.symm
      have h2 := hS.1 hb.2 hw hwu.symm
      rw [hadj] at h1 h2
      have h1' : G.Adj v w := by
        rcases h1 with h1 | ⟨h1 | h1, -⟩
        · exact h1
        · exact absurd h1.2.symm hwu
        · exact absurd h1.1.symm hwv
      have h2' : G.Adj u w := by
        rcases h2 with h2 | ⟨h2 | h2, -⟩
        · exact h2
        · exact absurd h2.1.symm huv
        · exact absurd h2.1.symm hwv
      exact hu (hsep _ _ (hsep _ _ hz h1') h2'.symm)
    · refine h.1.1 S ⟨fun a ha b hb' hab => ?_, hS.2⟩
      rcases (hadj a b).1 (hS.1 ha hb' hab) with h1 | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
      · exact h1
      · exact absurd ⟨ha, hb'⟩ hb
      · exact absurd ⟨hb', ha⟩ hb
  have hmax := h.2 H (h.1.mono le_sup_left hcf)
  have hq : quad H x = rho H * ∑ w, x w ^ 2 := by
    refine le_antisymm (quad_le H x) ?_
    calc _ ≤ rho G * ∑ w, x w ^ 2 :=
          mul_le_mul_of_nonneg_right hmax (sum_nonneg fun _ _ => sq_nonneg _)
      _ = quad G x := (quad_eq_of_eig G he).symm
      _ ≤ _ := quad_mono le_sup_left h0
  have h3 := eig_of_quad_eq H hq v
  rw [hz, mul_zero] at h3
  have h4 := (sum_eq_zero_iff_of_nonneg
      (fun w _ => by split_ifs <;> simp [h0 w])).1 h3 u (mem_univ u)
  have h5 : H.Adj v u := (hadj v u).2 (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv.symm⟩)
  simp [h5] at h4
  exact hu h4

lemma SpecMax.saturated [Nonempty V] (hr : 2 ≤ r) (h : SpecMax r s G) : Saturated r G := by
  intro H hle hc
  obtain ⟨x, hx, h0, he⟩ := exists_perron G
  have hpos := h.pos hr hx h0 he
  by_contra hne
  have : ∃ u v, H.Adj u v ∧ ¬ G.Adj u v := by
    by_contra hcon
    push Not at hcon
    exact hne (le_antisymm (fun u v huv => hcon u v huv) hle)
  obtain ⟨u, v, huv, hg⟩ := this
  have hlt : quad G x < quad H x := by
    have hn : ∀ a b, (if G.Adj a b then x b else 0) ≤ if H.Adj a b then x b else 0 := by
      intro a b
      by_cases hh : G.Adj a b
      · simp [hh, hle hh]
      · simp only [hh, ite_false]; split_ifs <;> simp [h0 b]
    refine sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => hn a b) (h0 a))
      ⟨u, mem_univ u, mul_lt_mul_of_pos_left ?_ (hpos u)⟩
    exact sum_lt_sum (fun b _ => hn u b) ⟨v, mem_univ v, by simp [huv, hg, hpos v]⟩
  rw [quad_eq_of_eig G he] at hlt
  exact absurd (h.2 H (h.1.mono hle hc)) (not_le.2 (lt_rho_of_quad H hlt))

/-- A spectral maximizer is saturated and its distinct repeated classes are joined. -/
theorem SpecMax.good [Nonempty V] (hr : 2 ≤ r) (h : SpecMax r s G) : Good r s G := by
  refine ⟨h.1, h.saturated hr, ?_⟩
  obtain ⟨x, hx, h0, he⟩ := exists_perron G
  have hpos := h.pos hr hx h0 he
  have main : ∀ a b, Repeated G a → ¬ Twin G a b → x a ≤ x b → G.Adj a b := by
    intro a b ha ht hle
    by_contra hab
    have hmax := h.2 _ (move_admissible h.1 (b := b) ha)
    have hS : 0 ≤ ∑ w, x w ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have hq : quad (move G a b) x = rho (move G a b) * ∑ w, x w ^ 2 := by
      refine le_antisymm (quad_le _ x) ((mul_le_mul_of_nonneg_right hmax hS).trans ?_)
      rw [quad_move G hab, he, he, ← quad_eq_of_eig G he]
      have : 0 ≤ 2 * x a * (rho G * (x b - x a)) :=
        mul_nonneg (by linarith [h0 a]) (mul_nonneg (rho_nonneg G) (by linarith))
      linarith
    have hrho : rho (move G a b) = rho G := by
      refine le_antisymm hmax (le_rho_of_quad _ hx ?_)
      rw [quad_move G hab, he, he, ← quad_eq_of_eig G he]
      have : 0 ≤ 2 * x a * (rho G * (x b - x a)) :=
        mul_nonneg (by linarith [h0 a]) (mul_nonneg (rho_nonneg G) (by linarith))
      linarith
    have : ∃ w, ¬ (G.Adj a w ↔ G.Adj b w) := by
      by_contra hcon; push Not at hcon; exact ht hcon
    obtain ⟨w, hw⟩ := this
    have hwa : w ≠ a := by
      rintro rfl
      exact hw ⟨fun h => absurd h (G.irrefl), fun h => absurd h.symm hab⟩
    have h1 := eig_of_quad_eq _ hq w
    rw [hrho, nsum_move G hab, ite_eq_right hwa, he] at h1
    have h2 := hpos a
    by_cases h3 : G.Adj a w <;> by_cases h4 : G.Adj b w
    · exact hw (by simp [h3, h4])
    · simp only [h3.symm, mt G.adj_symm h4, ite_true, ite_false] at h1; linarith
    · simp only [h4.symm, mt G.adj_symm h3, ite_true, ite_false] at h1; linarith
    · exact hw (by simp [h3, h4])
  intro a b ha hb ht
  rcases le_total (x a) (x b) with hle | hle
  · exact main a b ha ht hle
  · exact (main b a hb (fun h => ht h.symm) hle).symm

end Spectral

section Edges

variable {r s : ℕ} {G : SimpleGraph V}

lemma quad_one (G : SimpleGraph V) : quad G (fun _ => 1) = 2 * (edges G : ℝ) := by
  have h := G.sum_degrees_eq_twice_card_edges
  have h2 : ∀ v, nsum G (fun _ => 1) v = (G.degree v : ℝ) := fun v => by
    simp only [nsum, sum_boole]
    congr 1
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext w; simp
  simp only [quad, h2, one_mul, edges]
  exact_mod_cast h

/-- The number of ordered pairs of twins. -/
noncomputable def twinPairs (G : SimpleGraph V) : ℕ :=
  ∑ u, ∑ v, if Twin G u v then 1 else 0

lemma twinPairs_eq (G : SimpleGraph V) (a : V) :
    twinPairs G = (∑ u ∈ univ.erase a, ∑ v ∈ univ.erase a, if Twin G u v then 1 else 0)
      + 2 * (∑ v ∈ univ.erase a, if Twin G a v then 1 else 0) + 1 := by
  rw [twinPairs, ← sum_erase_add _ _ (mem_univ a),
    ← sum_erase_add (a := a) univ (fun v => if Twin G a v then 1 else 0) (mem_univ a),
    ite_eq_left (Twin.refl G a)]
  have : ∀ u, (∑ v, if Twin G u v then 1 else 0)
      = (∑ v ∈ univ.erase a, if Twin G u v then 1 else 0) + if Twin G a u then 1 else 0 := by
    intro u
    rw [← sum_erase_add _ _ (mem_univ a)]
    congr 1
    exact if_congr ⟨Twin.symm, Twin.symm⟩ rfl rfl
  rw [sum_congr rfl fun u _ => this u, sum_add_distrib]
  ring

/-- Some edge maximizer is saturated with its distinct repeated classes joined. -/
theorem exists_edgeMax_good (hex : ∃ H : SimpleGraph V, Admissible r s H) :
    ∃ G : SimpleGraph V, EdgeMax r s G ∧ Good r s G := by
  have h1 : (univ.filter fun H : SimpleGraph V => Admissible r s H).Nonempty := by
    obtain ⟨H, hH⟩ := hex; exact ⟨H, by simp [hH]⟩
  obtain ⟨G₀, hG₀, hmax₀⟩ := exists_max_image _ edges h1
  have h2 : (univ.filter fun H : SimpleGraph V => EdgeMax r s H).Nonempty :=
    ⟨G₀, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hG₀).2,
      fun H hH => hmax₀ H (mem_filter.2 ⟨mem_univ _, hH⟩)⟩⟩
  obtain ⟨G, hG, hmax⟩ := exists_max_image _ twinPairs h2
  have hG : EdgeMax r s G := (mem_filter.1 hG).2
  refine ⟨G, hG, hG.1, ?_, ?_⟩
  · intro H hle hc
    have hle' : G.edgeFinset ⊆ H.edgeFinset := SimpleGraph.edgeFinset_mono hle
    have := eq_of_subset_of_card_le hle' (hG.2 H (hG.1.mono hle hc))
    exact (SimpleGraph.edgeFinset_inj.1 this).symm
  have hdeg : ∀ a b, Repeated G a → ¬ G.Adj a b →
      edges (move G a b) + nsum G (fun _ => 1) a = edges G + nsum G (fun _ => 1) b := by
    intro a b _ hab
    have := quad_move G hab (fun _ => 1)
    rw [quad_one, quad_one] at this
    linarith
  have main : ∀ a b, Repeated G a → Repeated G b → ¬ Twin G a b →
      (∑ v, if Twin G a v then 1 else 0) ≤ (∑ v, if Twin G b v then 1 else 0) → G.Adj a b := by
    intro a b ha hb ht hle
    by_contra hab
    have e1 := hdeg a b ha hab
    have e2 := hdeg b a hb (mt G.adj_symm hab)
    have l1 : (edges (move G a b) : ℝ) ≤ edges G := by
      exact_mod_cast hG.2 _ (move_admissible hG.1 ha)
    have l2 : (edges (move G b a) : ℝ) ≤ edges G := by
      exact_mod_cast hG.2 _ (move_admissible hG.1 hb)
    have e3 : edges (move G a b) = edges G := by
      have : (edges (move G a b) : ℝ) = edges G := by linarith
      exact_mod_cast this
    have hm : EdgeMax r s (move G a b) :=
      ⟨move_admissible hG.1 ha, fun H hH => e3 ▸ hG.2 H hH⟩
    have h3 := hmax _ (mem_filter.2 ⟨mem_univ _, hm⟩)
    rw [twinPairs_eq G a, twinPairs_eq (move G a b) a] at h3
    have h4 : (∑ u ∈ univ.erase a, ∑ v ∈ univ.erase a, if Twin G u v then 1 else 0)
        ≤ ∑ u ∈ univ.erase a, ∑ v ∈ univ.erase a, if Twin (move G a b) u v then 1 else 0 := by
      refine sum_le_sum fun u hu => sum_le_sum fun v hv => ?_
      by_cases h : Twin G u v
      · rw [ite_eq_left h, ite_eq_left]
        intro w
        rw [move_adj, move_adj, ite_eq_right (ne_of_mem_erase hu), ite_eq_right (ne_of_mem_erase hv)]
        exact h _
      · rw [ite_eq_right h]; exact Nat.zero_le _
    have h5 : (∑ v, if Twin G b v then 1 else 0)
        ≤ ∑ v ∈ univ.erase a, if Twin (move G a b) a v then 1 else 0 := by
      rw [← sum_erase_add _ _ (mem_univ a), ite_eq_right (fun h => ht h.symm), add_zero]
      refine sum_le_sum fun v hv => ?_
      by_cases h : Twin G b v
      · rw [ite_eq_left h, ite_eq_left]
        intro w
        rw [move_adj, move_adj, ite_eq_left rfl, ite_eq_right (ne_of_mem_erase hv)]
        exact h _
      · rw [ite_eq_right h]; exact Nat.zero_le _
    have h6 : (∑ v, if Twin G a v then 1 else 0)
        = (∑ v ∈ univ.erase a, if Twin G a v then 1 else 0) + 1 := by
      rw [← sum_erase_add _ _ (mem_univ a), ite_eq_left (Twin.refl G a)]
    omega
  intro a b ha hb ht
  rcases le_total (∑ v, if Twin G a v then 1 else 0) (∑ v, if Twin G b v then 1 else 0) with h | h
  · exact main a b ha hb ht h
  · exact (main b a hb ha (fun h => ht h.symm) h).symm

end Edges

end ChromaticTuranSecondLayer
