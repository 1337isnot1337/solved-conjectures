import Mathlib
import Definitions.Def_Prove2MeBraunBrueggeMaximum

/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b, the
modules in the import closure of lean/Conjectures/BraunBrueggeBicyclicMaximum.lean (BraunBruegge*
files), curated by OpenAI Codex and Cinna Davis (discovery issue #481). The conjectures are
Conjectures 32-33 of B. Braun and K. Bruegge, "Facets of Symmetric Edge Polytopes for Graphs with
Few Edges", J. Integer Seq. 26 (2023), Article 23.7.2, whose graph reductions are credited there. Used under the MIT License:

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Changes for Prove2Me: imports removed and each module wrapped in a `section`. Backports for
Mathlib 0df444a, written for this port and placed before the first module:
`SimpleGraph.connected_pathGraph_add_one` and `SimpleGraph.connected_cycleGraph_add_one` (aliases
of `pathGraph_connected` and `cycleGraph_connected`) and
`SimpleGraph.Preconnected.connected_deleteEdges_of_not_isBridge` (short proof). In the source:
`abbrev ThetaTotal` marked `noncomputable`; in `bridgeJoinPolarEquiv` the `obtain` inside `toFun`
replaced by projections (so that later `rfl`/`change` steps unfold it); one `convert hm using 1 <;>
ring` replaced by `linear_combination hm`. The finite check was restructured for the verification
time limit: the twelve modules BraunBrueggeBicyclicFiniteRows005To024 ... FiniteRows139To143 (139
kernel evaluations of the exact counts `checkMixedAtTotal l`) are left out, and the proof of
`mixedRows_checked` in BraunBrueggeBicyclicFiniteRows is replaced. A new section (marked "New for
Prove2Me") checks the same rows against a cheaper upper bound `cheapMixed` (central binomial
coefficients from the stored table `midTab`, verified against `Nat.fast_choose`), in three
`decide +kernel` evaluations, and proves `checkMixed_of_cheap`, which recovers
`checkMixedAtTotal l = true`; its statement is unchanged. No other change. The namespace
`BraunMaxBridge` and the
final theorem `solution` are new: they identify the platform's `polytope`, `IsFacet`, `facetCount`
and `benchmark` with the repository's definitions and `ncard` with `Nat.card`, then apply
`braun_bruegge_bicyclic_facet_maximum`.
-/

-- ===== backports for Mathlib 0df444a (written for this port) =====
section
theorem SimpleGraph.connected_pathGraph_add_one (n : ℕ) :
    (SimpleGraph.pathGraph (n + 1)).Connected :=
  SimpleGraph.pathGraph_connected n

theorem SimpleGraph.connected_cycleGraph_add_one {n : ℕ} :
    (SimpleGraph.cycleGraph (n + 1)).Connected :=
  SimpleGraph.cycleGraph_connected

theorem SimpleGraph.Preconnected.connected_deleteEdges_of_not_isBridge {V : Type*}
    {G : SimpleGraph V} (hG : G.Preconnected) {e : Sym2 V} (he : ¬ G.IsBridge e) :
    (G.deleteEdges {e}).Connected := by
  induction e using Sym2.ind with
  | h u v =>
    have hr : (G.deleteEdges {s(u, v)}).Reachable u v := by
      by_contra h
      exact he (SimpleGraph.isBridge_iff.mpr h)
    have hadj : ∀ a b, G.Adj a b → (G.deleteEdges {s(u, v)}).Reachable a b := by
      intro a b hab
      by_cases hs : s(a, b) = s(u, v)
      · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hr
        · exact hr.symm
      · exact SimpleGraph.Adj.reachable
          (SimpleGraph.deleteEdges_adj.mpr ⟨hab, by simpa using hs⟩)
    haveI : Nonempty V := ⟨u⟩
    refine SimpleGraph.Connected.mk ?_
    intro x y
    obtain ⟨p⟩ := hG x y
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons h _ ih => exact (hadj _ _ h).trans ih
end

set_option autoImplicit false

-- ===== from lean/Conjectures/BraunBrueggeMinimumPolar.lean =====
section
/-! The normalized polar of a symmetric edge polytope and its extreme
point criterion. Tight edges determine the label on each connected
component up to a constant. -/

open Finset Set

namespace BraunBruegge

variable {V : Type*}

def polar (G : SimpleGraph V) (root : V) : Set (V → ℝ) :=
  {f | f root = 0 ∧ ∀ ⦃u v⦄, G.Adj u v → |f u - f v| ≤ 1}

def tightGraph (G : SimpleGraph V) (f : V → ℝ) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ |f u - f v| = 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [abs_sub_comm]; exact h.2⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

theorem eq_of_reachable {G : SimpleGraph V} {A : Type*} (f : V → A)
    (h : ∀ ⦃u v⦄, G.Adj u v → f u = f v) {u v : V} (hr : G.Reachable u v) : f u = f v := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => rfl
  | cons e _ ih => exact (h e).trans ih

theorem endpoint_eq_of_tight {a b x y z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : a + b = 1)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : a * x + b * y = z) (he : |z| = 1) : x = z := by
  have upper (a b x y : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hs : a + b = 1)
      (hx : x ≤ 1) (hy : y ≤ 1) (he : a * x + b * y = 1) : x = 1 := by
    apply le_antisymm hx
    by_contra! hh
    have h1 := mul_lt_mul_of_pos_left hh ha
    have h2 := mul_le_mul_of_nonneg_left hy hb
    linarith
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  by_cases h : 0 ≤ z
  · rw [abs_of_nonneg h] at he
    exact (upper a b x y ha hb.le hs hx'.2 hy'.2 (hz.trans he)).trans he.symm
  · rw [abs_of_neg (lt_of_not_ge h)] at he
    have e := upper a b (-x) (-y) ha hb.le hs (by linarith [hx'.1]) (by linarith [hy'.1]) (by linarith)
    linarith

private theorem extreme_of_tight_connected {G : SimpleGraph V} {root : V} {f : V → ℝ}
    (hf : f ∈ polar G root) (hc : (tightGraph G f).Connected) :
    f ∈ (polar G root).extremePoints ℝ := by
  apply mem_extremePoints_iff_left.mpr
  refine ⟨hf, ?_⟩
  intro x hx y hy hseg
  obtain ⟨a, b, ha, hb, hab, hz⟩ := hseg
  have hdiff {u v : V} (h : (tightGraph G f).Adj u v) : x u - f u = x v - f v := by
    have hu := congrFun hz u
    have hv := congrFun hz v
    change a * x u + b * y u = f u at hu
    change a * x v + b * y v = f v at hv
    have e := endpoint_eq_of_tight ha hb hab (hx.2 h.1) (hy.2 h.1)
      (by linear_combination hu - hv) h.2
    linarith
  funext v
  have hr := eq_of_reachable (G := tightGraph G f) (fun u => x u - f u)
    (fun _ _ h => hdiff h) (hc root v)
  change x root - f root = x v - f v at hr
  rw [hx.1, hf.1] at hr
  linarith

private theorem tight_connected_of_extreme [Fintype V] {G : SimpleGraph V} {root : V}
    {f : V → ℝ} (hf : f ∈ (polar G root).extremePoints ℝ) : (tightGraph G f).Connected := by
  classical
  let : Nonempty V := ⟨root⟩
  rw [mem_extremePoints_iff_left] at hf
  let H := tightGraph G f
  by_contra hnot
  have hv : ∃ v, ¬H.Reachable root v := by
    by_contra! h
    have hconnected : H.Connected := { preconnected := fun u w => (h u).symm.trans (h w) }
    exact hnot hconnected
  obtain ⟨v, hv⟩ := hv
  let shift (u : V) : ℝ := if H.Reachable root u then 0 else 1
  have shift_root : shift root = 0 := by simp [shift]
  have shift_v : shift v = 1 := by simp [shift, hv]
  have shift_tight {u w : V} (h : H.Adj u w) : shift u = shift w := by
    have he : H.Reachable root u ↔ H.Reachable root w :=
      ⟨fun hu => hu.trans h.reachable, fun hw => hw.trans h.symm.reachable⟩
    simp only [shift, he]
  let slack (p : V × V) : ℝ := if |f p.1 - f p.2| < 1 then 1 - |f p.1 - f p.2| else 1
  have hslack (p : V × V) : 0 < slack p := by
    dsimp [slack]
    split_ifs <;> linarith
  let gaps := Finset.univ.image slack
  have hgaps : gaps.Nonempty := ⟨slack (root, root), mem_image_of_mem _ (mem_univ _)⟩
  let ε := gaps.min' hgaps
  have hε : 0 < ε := by
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (min'_mem gaps hgaps)
    rw [← show slack p = ε from hp]
    exact hslack p
  let perturbed (t : ℝ) (u : V) := f u + t * shift u
  have valid (t : ℝ) (ht : |t| ≤ ε) : perturbed t ∈ polar G root := by
    refine ⟨by simp [perturbed, shift_root, hf.1.1], ?_⟩
    intro u w he
    have hbound := hf.1.2 he
    by_cases htight : |f u - f w| = 1
    · have hshift := shift_tight (show H.Adj u w from ⟨he, htight⟩)
      have habs : perturbed t u - perturbed t w = f u - f w := by
        simp only [perturbed, hshift]
        ring
      rwa [habs]
    · have hs : |f u - f w| < 1 := lt_of_le_of_ne hbound htight
      have hmin : ε ≤ 1 - |f u - f w| := by
        have hle := min'_le gaps (slack (u, w)) (mem_image_of_mem _ (mem_univ _))
        simpa only [ε, slack, hs, ite_true] using hle
      have hshift : |shift u - shift w| ≤ 1 := by
        unfold shift
        split_ifs <;> norm_num
      calc
        |perturbed t u - perturbed t w| = |(f u - f w) + t * (shift u - shift w)| := by
          congr 1
          unfold perturbed
          ring
        _ ≤ |f u - f w| + |t| * |shift u - shift w| := by
          rw [← abs_mul]
          exact abs_add_le _ _
        _ ≤ 1 := by
          have hmul := mul_le_mul_of_nonneg_left hshift (abs_nonneg t)
          linarith
  have hp := valid ε (by simp [abs_of_pos hε])
  have hm := valid (-ε) (by simp [abs_of_pos hε])
  have hseg : f ∈ openSegment ℝ (perturbed ε) (perturbed (-ε)) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext u
    change 1 / 2 * perturbed ε u + 1 / 2 * perturbed (-ε) u = f u
    unfold perturbed
    ring
  have he := congrFun (hf.2 _ hp _ hm hseg) v
  simp only [perturbed, shift_v, mul_one] at he
  linarith

/-- A normalized feasible potential is an extreme point exactly when its
tight edges form a connected spanning graph. -/
theorem mem_extreme_polar_iff [Fintype V] {G : SimpleGraph V} {root : V} {f : V → ℝ} :
    f ∈ (polar G root).extremePoints ℝ ↔ f ∈ polar G root ∧ (tightGraph G f).Connected :=
  ⟨fun hf => ⟨hf.1, tight_connected_of_extreme hf⟩,
    fun ⟨hf, hc⟩ => extreme_of_tight_connected hf hc⟩

theorem int_difference_of_tight_reachable {G : SimpleGraph V} {f : V → ℝ} {u v : V}
    (h : (tightGraph G f).Reachable u v) : ∃ z : ℤ, f u - f v = z := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ⟨0, by simp⟩
  | @cons u w v he _ ih =>
    obtain ⟨z, hz⟩ := ih
    have ha : |f u - f w| = 1 := he.2
    by_cases hnonneg : 0 ≤ f u - f w
    · rw [abs_of_nonneg hnonneg] at ha
      refine ⟨1 + z, ?_⟩
      push_cast
      linarith
    · rw [abs_of_neg (lt_of_not_ge hnonneg)] at ha
      refine ⟨-1 + z, ?_⟩
      push_cast
      linarith

theorem int_label_of_mem_extreme_polar [Fintype V] {G : SimpleGraph V} {root : V}
    {f : V → ℝ} (hf : f ∈ (polar G root).extremePoints ℝ) (v : V) : ∃ z : ℤ, f v = z := by
  obtain ⟨hmem, hconn⟩ := mem_extreme_polar_iff.mp hf
  obtain ⟨z, hz⟩ := int_difference_of_tight_reachable (hconn v root)
  exact ⟨z, by simpa [hmem.1] using hz⟩

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeMinimumCompact.lean =====
section
/-! A connected graph gives a compact normalized polar with finitely many
vertices. The bounds come from walk lengths and the integer labels. -/

open Finset Set

namespace BraunBruegge

variable {V : Type*} {G : SimpleGraph V} {root : V}

private theorem abs_difference_le_walk_length {f : V → ℝ} (hf : f ∈ polar G root)
    {u v : V} (p : G.Walk u v) : |f u - f v| ≤ (p.length : ℝ) := by
  induction p with
  | nil => simp
  | @cons u w v h p ih =>
    have he := hf.2 h
    calc
      |f u - f v| = |(f u - f w) + (f w - f v)| := by congr 1; ring
      _ ≤ |f u - f w| + |f w - f v| := abs_add_le _ _
      _ ≤ ((p.cons h).length : ℝ) := by simp [SimpleGraph.Walk.length_cons]; linarith

theorem polar_isClosed (G : SimpleGraph V) (root : V) : IsClosed (polar G root) := by
  have he : polar G root = {f | f root = 0} ∩ ⋂ u, ⋂ v, ⋂ (_ : G.Adj u v),
      {f | |f u - f v| ≤ (1 : ℝ)} := by
    ext f
    simp [polar]
  rw [he]
  apply (isClosed_eq (continuous_apply root) continuous_const).inter
  apply isClosed_iInter fun u => isClosed_iInter fun v => isClosed_iInter fun _ => ?_
  exact isClosed_le ((continuous_apply u).sub (continuous_apply v)).abs continuous_const

private theorem polar_uniform_bound [Fintype V] (hG : G.Connected) (root : V) :
    ∃ N : ℕ, ∀ f ∈ polar G root, ∀ v, |f v| ≤ (N : ℝ) := by
  classical
  let p (v : V) := (hG root v).some
  refine ⟨∑ v, (p v).length, ?_⟩
  intro f hf v
  have h := abs_difference_le_walk_length hf (p v)
  rw [hf.1, zero_sub, abs_neg] at h
  exact h.trans (by exact_mod_cast (single_le_sum (f := fun u => (p u).length)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ v) :
    (p v).length ≤ ∑ u, (p u).length))

theorem polar_isCompact [Fintype V] (hG : G.Connected) (root : V) : IsCompact (polar G root) := by
  obtain ⟨N, hN⟩ := polar_uniform_bound hG root
  apply (isCompact_closedBall (0 : V → ℝ) (N : ℝ)).of_isClosed_subset (polar_isClosed G root)
  intro f hf
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg N)).mpr
  intro v
  exact (Real.norm_eq_abs _).symm ▸ hN f hf v

theorem finite_polar_vertices [Fintype V] (hG : G.Connected) (root : V) :
    Finite ((polar G root).extremePoints ℝ) := by
  classical
  obtain ⟨N, hN⟩ := polar_uniform_bound hG root
  let bounds : Set ℤ := Set.Icc (-(N : ℤ)) (N : ℤ)
  have : Finite bounds := Set.finite_Icc _ _
  let label (p : ((polar G root).extremePoints ℝ)) (v : V) : ℤ :=
    (int_label_of_mem_extreme_polar p.property v).choose
  have he (p : ((polar G root).extremePoints ℝ)) (v : V) : p.val v = label p v :=
    (int_label_of_mem_extreme_polar p.property v).choose_spec
  let phi (p : ((polar G root).extremePoints ℝ)) (v : V) : bounds :=
    ⟨label p v, by
      have hbound := abs_le.mp (hN p.val p.property.1 v)
      rw [he p v] at hbound
      exact ⟨by exact_mod_cast hbound.1, by exact_mod_cast hbound.2⟩⟩
  apply Finite.of_injective phi
  intro f g h
  apply Subtype.ext
  funext v
  have eq := congrArg Subtype.val (congrFun h v)
  change label f v = label g v at eq
  rw [he f v, he g v, eq]

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicCycleGeometry.lean =====
section
/-! A cycle's tight-edge graph is connected precisely when at most one
cyclic step is slack. The graph here is Mathlib's cycle on `Fin (n+3)`. -/

open Set
open scoped Sym2

namespace BraunBruegge

variable {n : ℕ}

theorem cycle_adj_step {u v : Fin (n + 3)} :
    (SimpleGraph.cycleGraph (n + 3)).Adj u v ↔ v = u + 1 ∨ u = v + 1 := by
  change (u - v = 1 ∨ v - u = 1) ↔ _
  rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add, or_comm]
  simp only [add_comm (1 : Fin (n + 3))]

theorem cycle_next_adj (i : Fin (n + 3)) : (SimpleGraph.cycleGraph (n + 3)).Adj i (i + 1) :=
  cycle_adj_step.mpr (Or.inl rfl)

private theorem cycle_step_edge_injective :
    Function.Injective (fun i : Fin (n + 3) => s(i, i + 1)) := by
  intro i j he
  rcases Sym2.eq_iff.mp he with ⟨h, _⟩ | ⟨h₁, h₂⟩
  · exact h
  · have he' : i + (1 + 1) = i + 0 := by
      simpa only [← add_assoc, h₂, add_zero] using h₁.symm
    have hzero : (1 : Fin (n + 3)) + 1 = 0 := add_left_cancel he'
    have hz := congrArg Fin.val hzero
    rw [Fin.val_add_one_of_lt' (by simp), Fin.val_zero] at hz
    simp at hz

noncomputable def cycleStepsEquivEdges (G : SimpleGraph (Fin (n + 3)))
    (hG : G ≤ SimpleGraph.cycleGraph (n + 3)) : {i // G.Adj i (i + 1)} ≃ G.edgeSet := by
  let f (i : {i // G.Adj i (i + 1)}) : G.edgeSet := ⟨s(i.val, i.val + 1), i.property⟩
  apply Equiv.ofBijective f
  refine ⟨?_, ?_⟩
  · intro i j h
    exact Subtype.ext (cycle_step_edge_injective (congrArg Subtype.val h))
  · rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | hf u v =>
      have he' : G.Adj u v := he
      rcases cycle_adj_step.mp (hG he') with h | h
      · subst v
        exact ⟨⟨u, he'⟩, rfl⟩
      · subst u
        exact ⟨⟨v, he'.symm⟩, Subtype.ext (Sym2.eq_swap)⟩

theorem cycle_edge_card (n : ℕ) : Nat.card (SimpleGraph.cycleGraph (n + 3)).edgeSet = n + 3 := by
  let e : {i // (SimpleGraph.cycleGraph (n + 3)).Adj i (i + 1)} ≃ Fin (n + 3) :=
    ⟨Subtype.val, fun i => ⟨i, cycle_next_adj i⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← Nat.card_congr (cycleStepsEquivEdges _ le_rfl), Nat.card_congr e, Nat.card_fin]

private theorem rotate_away_from_missing_step (T : SimpleGraph (Fin (n + 3))) (s : Fin (n + 3))
    (ht : ∀ i, i ≠ s → T.Adj i (i + 1)) : T.Connected := by
  let e : Fin (n + 3) ≃ Fin (n + 3) :=
    ⟨fun i => i + (s + 1), fun i => i - (s + 1), by intro i; simp, by intro i; simp⟩
  have hstep (i j : Fin (n + 3)) (h : i.val + 1 = j.val) : T.Adj (e i) (e j) := by
    have hi : i.val + 1 < n + 3 := h ▸ j.isLt
    have hj : j = i + 1 := Fin.ext (h.symm.trans (Fin.val_add_one_of_lt' hi).symm)
    have hne : e i ≠ s := by
      intro he
      change i + (s + 1) = s at he
      have h₀ : (i + 1) + s = 0 + s := by
        simpa only [add_assoc, add_comm (1 : Fin (n + 3)) s, zero_add] using he
      have hz := congrArg Fin.val (add_right_cancel h₀)
      rw [Fin.val_add_one_of_lt' hi, Fin.val_zero] at hz
      omega
    have heq : e j = e i + 1 := by rw [hj]; change (i + 1) + (s + 1) = (i + (s + 1)) + 1; ac_rfl
    exact heq.symm ▸ ht (e i) hne
  let f : SimpleGraph.pathGraph (n + 3) →g T := {
    toFun := e
    map_rel' := by
      intro u v he
      rcases SimpleGraph.pathGraph_adj.mp he with h | h
      · exact hstep u v h
      · exact (hstep v u h).symm }
  exact (SimpleGraph.connected_pathGraph_add_one (n + 2)).map f e.surjective

theorem tight_cycle_connected_iff (f : Fin (n + 3) → ℝ) :
    (tightGraph (SimpleGraph.cycleGraph (n + 3)) f).Connected ↔
      ∀ i j : Fin (n + 3), |f (i + 1) - f i| ≠ 1 → |f (j + 1) - f j| ≠ 1 → i = j := by
  classical
  let T := tightGraph (SimpleGraph.cycleGraph (n + 3)) f
  let P (i : Fin (n + 3)) := T.Adj i (i + 1)
  have hp (i : Fin (n + 3)) : P i ↔ |f (i + 1) - f i| = 1 := by
    change ((SimpleGraph.cycleGraph (n + 3)).Adj i (i + 1) ∧ |f i - f (i + 1)| = 1) ↔ _
    rw [abs_sub_comm]
    exact and_iff_right (cycle_next_adj i)
  have hnP (i : Fin (n + 3)) : (|f (i + 1) - f i| ≠ 1) ↔ ¬P i := not_congr (hp i).symm
  simp_rw [hnP]
  constructor
  · intro h
    have hle : T ≤ SimpleGraph.cycleGraph (n + 3) := fun _ _ e => e.1
    have hcard : Nat.card {i // P i} = Nat.card T.edgeSet :=
      Nat.card_congr (cycleStepsEquivEdges T hle)
    have hsum := Nat.card_congr (Equiv.sumCompl P)
    have he := h.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_sum, Nat.card_fin] at hsum
    rw [Nat.card_fin, ← hcard] at he
    change n + 3 ≤ Nat.card {i // P i} + 1 at he
    have hcomp : Nat.card {i // ¬P i} ≤ 1 := by omega
    let : Fintype {i // ¬P i} := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff] at hcomp
    intro i j hi hj
    exact congrArg Subtype.val (hcomp ⟨i, hi⟩ ⟨j, hj⟩)
  · intro h
    by_cases hex : ∃ s, ¬P s
    · obtain ⟨s, hs⟩ := hex
      exact rotate_away_from_missing_step T s (fun i hne => by
        by_contra hi
        exact hne (h i s hi hs))
    · push Not at hex
      exact rotate_away_from_missing_step T 0 (fun i _ => hex i)

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicRank.lean =====
section
/-! The cycle rank of an embedded connected graph cannot exceed that of
its connected ambient graph. At equality, every remaining edge is a bridge. -/

open scoped Sym2

namespace BraunBruegge

variable {V W : Type*}

private theorem acyclic_map_embedding [Nonempty W] {H : SimpleGraph W} (hH : H.IsAcyclic)
    (f : W ↪ V) : (H.map f).IsAcyclic := by
  apply SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr
  intro x y hxy
  obtain ⟨a, b, hab, rfl, rfl⟩ := (SimpleGraph.map_adj f H x y).mp hxy
  have hInv := Function.leftInverse_invFun f.injective
  let inv : (H.map f).deleteEdges {s(f a, f b)} →g H.deleteEdges {s(a, b)} :=
    ⟨Function.invFun f, fun {p q} hpq => by
      obtain ⟨hadj, hne⟩ := SimpleGraph.deleteEdges_adj.mp hpq
      obtain ⟨u, v, huv, rfl, rfl⟩ := (SimpleGraph.map_adj f H p q).mp hadj
      rw [hInv u, hInv v]
      apply SimpleGraph.deleteEdges_adj.mpr
      refine ⟨huv, ?_⟩
      intro h
      apply hne
      simpa only [Set.mem_singleton_iff, Sym2.map_mk] using
        congrArg (Sym2.map (f : W → V)) (Set.mem_singleton_iff.mp h)⟩
  rw [SimpleGraph.isBridge_iff]
  intro hReach
  apply SimpleGraph.isBridge_iff.mp
    (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hH hab)
  have hm := hReach.map inv
  change (H.deleteEdges {s(a, b)}).Reachable (Function.invFun f (f a))
    (Function.invFun f (f b)) at hm
  simpa only [hInv a, hInv b] using hm

private theorem tree_intersection_edges {H T : SimpleGraph W} {S : SimpleGraph V}
    (hT : T.Connected) (hS : S.IsAcyclic) (f : W ↪ V) (hTH : T ≤ H) (hTS : T.map f ≤ S) :
    S.edgeSet ∩ (H.map f).edgeSet = (T.map f).edgeSet := by
  apply Set.Subset.antisymm
  · intro e he
    obtain ⟨e', he', rfl⟩ := (SimpleGraph.edgeSet_map f H) ▸ he.2
    induction e' using Sym2.inductionOn with
    | hf a b =>
      change s(f a, f b) ∈ (T.map f).edgeSet
      by_contra hn
      have hle : T.map f ≤ S.deleteEdges {s(f a, f b)} := by
        intro x y hxy
        refine SimpleGraph.deleteEdges_adj.mpr ⟨hTS hxy, ?_⟩
        intro h
        exact hn ((Set.mem_singleton_iff.mp h) ▸ ((SimpleGraph.mem_edgeSet _).mpr hxy))
      have hr := ((hT.preconnected a b).map (SimpleGraph.Embedding.map f T).toHom).mono hle
      exact SimpleGraph.isBridge_iff.mp (SimpleGraph.isAcyclic_iff_forall_isBridge.mp hS he.1) hr
  · intro e he
    exact ⟨SimpleGraph.edgeSet_mono hTS he,
      SimpleGraph.edgeSet_mono (SimpleGraph.map_monotone f hTH) he⟩

/-- A connected subgraph has at most the cycle rank of its connected ambient graph. -/
theorem embedded_connected_rank_le [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (f : W ↪ V) (hle : H.map f ≤ G) :
    Nat.card H.edgeSet + Nat.card V ≤ Nat.card G.edgeSet + Nat.card W := by
  obtain ⟨T, hTH, hT⟩ := hH.exists_isTree_le
  let _ := hH.nonempty
  obtain ⟨S, hTS, hSG, hS⟩ := hG.exists_isTree_le_of_le_of_isAcyclic
    ((SimpleGraph.map_monotone f hTH).trans hle) (acyclic_map_embedding hT.isAcyclic f)
  have hUnion : (S.edgeSet ∪ (H.map f).edgeSet).ncard ≤ G.edgeSet.ncard :=
    Set.ncard_le_ncard (Set.union_subset (SimpleGraph.edgeSet_mono hSG) (SimpleGraph.edgeSet_mono hle))
  have hMapped (A : SimpleGraph W) : (A.map f).edgeSet.ncard = A.edgeSet.ncard := by
    rw [SimpleGraph.edgeSet_map, Set.ncard_image_of_injective _ f.sym2Map.injective]
  have hCount := Set.ncard_union_add_ncard_inter S.edgeSet (H.map f).edgeSet
  rw [tree_intersection_edges hT.connected hS.isAcyclic f hTH hTS,
    hMapped T, hMapped H] at hCount
  have hCardS := (SimpleGraph.isTree_iff_connected_and_card.mp hS).2
  have hCardT := (SimpleGraph.isTree_iff_connected_and_card.mp hT).2
  change Nat.card S.edgeSet + 1 = Nat.card V at hCardS
  change Nat.card T.edgeSet + 1 = Nat.card W at hCardT
  change (S.edgeSet ∪ (H.map f).edgeSet).ncard + Nat.card T.edgeSet =
    Nat.card S.edgeSet + Nat.card H.edgeSet at hCount
  change (S.edgeSet ∪ (H.map f).edgeSet).ncard ≤ Nat.card G.edgeSet at hUnion
  omega

/-- A connected subgraph of equal cycle rank contains every non-bridge edge. -/
theorem extra_edge_isBridge_of_equal_rank [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected) (f : W ↪ V)
    (hle : H.map f ≤ G)
    (hRank : Nat.card H.edgeSet + Nat.card V = Nat.card G.edgeSet + Nat.card W)
    {e : Sym2 V} (he : e ∈ G.edgeSet) (hExtra : e ∉ (H.map f).edgeSet) :
    G.IsBridge e := by
  by_contra hb
  have hConnected := hG.preconnected.connected_deleteEdges_of_not_isBridge hb
  have hle' : H.map f ≤ G.deleteEdges {e} := by
    intro x y hxy
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hle hxy, ?_⟩
    intro h
    exact hExtra ((Set.mem_singleton_iff.mp h) ▸ ((SimpleGraph.mem_edgeSet _).mpr hxy))
  have hSmaller : (G.deleteEdges {e}).edgeSet.ncard < G.edgeSet.ncard := by
    rw [SimpleGraph.edgeSet_deleteEdges]
    exact Set.ncard_lt_ncard (lt_of_le_not_ge Set.sdiff_subset
      (fun h => (h he).2 (Set.mem_singleton e))) (Set.toFinite _)
  change Nat.card (G.deleteEdges {e}).edgeSet < Nat.card G.edgeSet at hSmaller
  have hBound := embedded_connected_rank_le hConnected hH f hle'
  omega

/-- In a bridgeless connected graph, an embedded connected subgraph of equal
cycle rank is the entire graph. -/
noncomputable def iso_of_equal_rank_of_no_bridges [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected) (f : W ↪ V)
    (hle : H.map f ≤ G)
    (hRank : Nat.card H.edgeSet + Nat.card V = Nat.card G.edgeSet + Nat.card W)
    (hNoBridge : ∀ e ∈ G.edgeSet, ¬G.IsBridge e) : H ≃g G := by
  classical
  have hEq : H.map f = G := by
    apply SimpleGraph.edgeSet_injective
    refine Set.Subset.antisymm (SimpleGraph.edgeSet_mono hle) ?_
    intro e he
    by_contra hExtra
    exact hNoBridge e he (extra_edge_isBridge_of_equal_rank hG hH f hle hRank he hExtra)
  have hf : Function.Surjective f := by
    intro v
    rcases subsingleton_or_nontrivial V with hSub | hNontrivial
    · obtain ⟨w⟩ := hH.nonempty
      exact ⟨w, Subsingleton.elim _ _⟩
    · obtain ⟨p, hp⟩ := hG.preconnected.exists_adj_of_nontrivial v
      obtain ⟨a, _, _, ha, _⟩ := (SimpleGraph.map_adj f H v p).mp (hEq.symm ▸ hp)
      exact ⟨a, ha⟩
  let e := Equiv.ofBijective f ⟨f.injective, hf⟩
  exact hEq ▸ SimpleGraph.Iso.map e H

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicCycleEmbedding.lean =====
section
/-! A simple closed walk gives an embedded cyclic graph. A connected graph of
cycle rank one with no bridges is therefore an actual cycle. -/

open scoped Sym2

namespace BraunBruegge

variable {V : Type*} {G : SimpleGraph V} {v : V}

private theorem cycle_getVert_injective {c : G.Walk v v} (hc : c.IsCycle)
    {i j : ℕ} (hi : i < c.length) (hj : j < c.length)
    (he : c.getVert i = c.getVert j) : i = j := by
  have hlen : c.support.dropLast.length = c.length := by
    simp [List.length_dropLast, c.length_support]
  have hi' : i < c.support.dropLast.length := hlen.symm ▸ hi
  have hj' : j < c.support.dropLast.length := hlen.symm ▸ hj
  apply (hc.nodup_dropLast_support.getElem_inj_iff (hi := hi') (hj := hj')).mp
  rw [List.getElem_dropLast, List.getElem_dropLast]
  simpa only [← c.getVert_eq_support_getElem hi.le, ← c.getVert_eq_support_getElem hj.le] using he

/-- The canonical vertex embedding follows the vertices of the closed walk. -/
def cycleWalkEmbedding {c : G.Walk v v} (hc : c.IsCycle) {n : ℕ} (hlen : c.length = n + 3) :
    Fin (n + 3) ↪ V where
  toFun i := c.getVert i.val
  inj' := fun i j he => Fin.ext (cycle_getVert_injective hc (hlen.symm ▸ i.isLt) (hlen.symm ▸ j.isLt) he)

theorem cycleWalkEmbedding_le {c : G.Walk v v} (hc : c.IsCycle) {n : ℕ} (hlen : c.length = n + 3) :
    (SimpleGraph.cycleGraph (n + 3)).map (cycleWalkEmbedding hc hlen) ≤ G := by
  have hstep (i : Fin (n + 3)) : G.Adj (cycleWalkEmbedding hc hlen i)
      (cycleWalkEmbedding hc hlen (i + 1)) := by
    have hiLength : i.val < c.length := hlen.symm ▸ i.isLt
    have h := c.adj_getVert_succ hiLength
    change G.Adj (c.getVert i.val) (c.getVert (i + 1).val)
    by_cases hi : i.val + 1 < n + 3
    · rwa [Fin.val_add_one_of_lt' hi]
    · have he : i.val + 1 = n + 3 := by omega
      have hLast : i = Fin.last (n + 2) := Fin.ext (by simp; omega)
      have hEnd : i.val + 1 = c.length := he.trans hlen.symm
      rw [hEnd, c.getVert_length] at h
      simpa only [hLast, Fin.val_add_one, ite_true, c.getVert_zero] using h
  intro x y hadj
  obtain ⟨a, b, hab, rfl, rfl⟩ :=
    (SimpleGraph.map_adj (cycleWalkEmbedding hc hlen) _ x y).mp hadj
  rcases cycle_adj_step.mp hab with rfl | rfl
  · exact hstep a
  · exact (hstep b).symm

/-- A finite connected bridgeless graph with as many edges as vertices is a cycle. -/
theorem bridgeless_unicyclic_is_cycle [Finite V] (hG : G.Connected)
    (hRank : Nat.card G.edgeSet = Nat.card V)
    (hNoBridge : ∀ e ∈ G.edgeSet, ¬G.IsBridge e) :
    ∃ n : ℕ, Nonempty (SimpleGraph.cycleGraph (n + 3) ≃g G) := by
  classical
  have hNotAcyclic : ¬G.IsAcyclic := fun ha => by
    have hTree : G.IsTree := ⟨hG, ha⟩
    have hTreeCard := (SimpleGraph.isTree_iff_connected_and_card.mp hTree).2
    change Nat.card G.edgeSet + 1 = Nat.card V at hTreeCard
    omega
  obtain ⟨v, c, hc⟩ := by simpa only [SimpleGraph.IsAcyclic, not_forall, not_not] using hNotAcyclic
  let n := c.length - 3
  have hlen : c.length = n + 3 := by have ht := hc.three_le_length; dsimp [n]; omega
  refine ⟨n, ⟨iso_of_equal_rank_of_no_bridges hG SimpleGraph.connected_cycleGraph_add_one
    (cycleWalkEmbedding hc hlen) (cycleWalkEmbedding_le hc hlen) ?_ hNoBridge⟩⟩
  rw [cycle_edge_card, Nat.card_fin, hRank, Nat.add_comm]

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeMinimumGeometry.lean =====
section
/-! The geometric symmetric edge polytope and the spanning property of
its actual oriented edge vectors. -/

open Finset Set

namespace BraunBruegge

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def edgeVector (u v : V) : V → ℝ := Pi.single u 1 - Pi.single v 1

def edgeVectors (G : SimpleGraph V) : Set (V → ℝ) :=
  {z | ∃ u v, G.Adj u v ∧ z = edgeVector u v}

def symmetricEdgePolytope (G : SimpleGraph V) : Set (V → ℝ) := convexHull ℝ (edgeVectors G)

noncomputable def pairing (f : V → ℝ) : (V → ℝ) →ₗ[ℝ] ℝ :=
  ∑ u, (f u) • LinearMap.proj u

omit [DecidableEq V] in
theorem pairing_apply (f z : V → ℝ) : pairing f z = ∑ u, f u * z u := by
  simp [pairing, LinearMap.sum_apply]

@[simp] theorem pairing_edgeVector (f : V → ℝ) (u v : V) :
    pairing f (edgeVector u v) = f u - f v := by
  simp only [edgeVector, map_sub, pairing_apply]
  simp [Pi.single_apply, mul_ite]

theorem polar_iff_polytope_pairing (G : SimpleGraph V) (root : V) (f : V → ℝ) :
    f ∈ polar G root ↔ f root = 0 ∧ ∀ z ∈ symmetricEdgePolytope G, pairing f z ≤ 1 := by
  constructor
  · rintro ⟨h0, hf⟩
    refine ⟨h0, ?_⟩
    change symmetricEdgePolytope G ⊆ (pairing f) ⁻¹' Set.Iic 1
    apply convexHull_min _ ((convex_Iic (1 : ℝ)).linear_preimage (pairing f))
    rintro z ⟨u, v, huv, rfl⟩
    change pairing f (edgeVector u v) ≤ 1
    rw [pairing_edgeVector]
    exact (abs_le.mp (hf huv)).2
  · rintro ⟨h0, hf⟩
    refine ⟨h0, ?_⟩
    intro u v huv
    have h1 := hf _ (subset_convexHull ℝ _ ⟨u, v, huv, rfl⟩)
    have h2 := hf _ (subset_convexHull ℝ _ ⟨v, u, huv.symm, rfl⟩)
    rw [pairing_edgeVector] at h1 h2
    exact abs_le.mpr ⟨by linarith, h1⟩

noncomputable def zeroSumSpace : Submodule ℝ (V → ℝ) := LinearMap.ker (pairing (fun _ => 1))

omit [DecidableEq V] in
@[simp] theorem mem_zeroSumSpace_iff (z : V → ℝ) :
    z ∈ (zeroSumSpace : Submodule ℝ (V → ℝ)) ↔ ∑ u, z u = 0 := by
  simp [zeroSumSpace, pairing_apply]

omit [Fintype V] in
private theorem edgeVector_add (u v w : V) : edgeVector u v + edgeVector v w = edgeVector u w := by
  unfold edgeVector
  abel

omit [Fintype V] in
private theorem difference_mem_span_of_reachable {G : SimpleGraph V} {u v : V} (h : G.Reachable u v) :
    edgeVector u v ∈ Submodule.span ℝ (edgeVectors G) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => simp [edgeVector]
  | cons h _ ih =>
    rw [← edgeVector_add _ _ _]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨_, _, h, rfl⟩) ih

theorem sum_smul_edgeVector_eq_of_zeroSum (root : V) {z : V → ℝ} (hz : ∑ u, z u = 0) :
    (∑ u, z u • edgeVector u root) = z := by
  change (∑ u, z u • (Pi.single u 1 - Pi.single root 1)) = z
  simp_rw [smul_sub, sum_sub_distrib, ← sum_smul, hz, zero_smul, sub_zero]
  exact (pi_eq_sum_univ' z).symm

theorem span_edgeVectors_of_connected {G : SimpleGraph V} (hG : G.Connected) :
    Submodule.span ℝ (edgeVectors G) = zeroSumSpace := by
  obtain ⟨root⟩ := hG.nonempty
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro z ⟨u, v, _, rfl⟩
    change pairing (fun _ => 1) (edgeVector u v) = 0
    simp
  · intro z hz
    have hsum := (mem_zeroSumSpace_iff z).mp hz
    rw [← sum_smul_edgeVector_eq_of_zeroSum root hsum]
    exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _
      (difference_mem_span_of_reachable (hG u root))

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeMinimumMatchingFaces.lean =====
section
/-! Nonempty oriented tight-edge faces supply vertices of the actual
normalized polar. A matching gives a disjoint family of these faces. -/

open Set

namespace BraunBruegge

variable {V : Type*}

def orientedEdgeFace (G : SimpleGraph V) (root : V) (E : Set (V × V)) : Set (V → ℝ) :=
  {f ∈ polar G root | ∀ uv ∈ E, f uv.2 - f uv.1 = 1}

theorem orientedEdgeFace_isClosed (G : SimpleGraph V) (root : V) (E : Set (V × V)) :
    IsClosed (orientedEdgeFace G root E) := by
  have he : orientedEdgeFace G root E = polar G root ∩ ⋂ uv ∈ E, {f | f uv.2 - f uv.1 = 1} := by
    ext f
    simp [orientedEdgeFace]
  rw [he]
  exact (polar_isClosed G root).inter <| isClosed_iInter fun uv => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply uv.2).sub (continuous_apply uv.1)) continuous_const

theorem orientedEdgeFace_isExtreme (G : SimpleGraph V) (root : V) (E : Set (V × V))
    (hE : ∀ uv ∈ E, G.Adj uv.1 uv.2) : IsExtreme ℝ (polar G root) (orientedEdgeFace G root E) := by
  refine ⟨fun _ h => h.1, ?_⟩
  intro x hx y hy f hf hseg
  refine ⟨hx, ?_⟩
  intro uv huv
  obtain ⟨a, b, ha, hb, hab, h⟩ := hseg
  have h₀ := congrFun h uv.1
  have h₁ := congrFun h uv.2
  change a * x uv.1 + b * y uv.1 = f uv.1 at h₀
  change a * x uv.2 + b * y uv.2 = f uv.2 at h₁
  have ht := hf.2 uv huv
  have he := (hE uv huv).symm
  have e := endpoint_eq_of_tight (z := f uv.2 - f uv.1) ha hb hab (hx.2 he) (hy.2 he)
    (by linear_combination h₁ - h₀) (by rw [ht, abs_one])
  exact e.trans ht

theorem exists_polar_vertex_of_nonempty_orientedEdgeFace [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (root : V) (E : Set (V × V)) (hE : ∀ uv ∈ E, G.Adj uv.1 uv.2)
    (hn : (orientedEdgeFace G root E).Nonempty) :
    ∃ f ∈ orientedEdgeFace G root E, f ∈ (polar G root).extremePoints ℝ := by
  have hf := orientedEdgeFace_isExtreme G root E hE
  have hc := (polar_isCompact hG root).of_isClosed_subset (orientedEdgeFace_isClosed G root E) hf.subset
  obtain ⟨f, h⟩ := hc.extremePoints_nonempty hn
  exact ⟨f, h.1, hf.extremePoints_subset_extremePoints h⟩

def swapEnds {M : Type*} (d : M → Bool) : M ⊕ M ≃ M ⊕ M where
  toFun := Sum.elim (fun i => if d i then .inl i else .inr i) (fun i => if d i then .inr i else .inl i)
  invFun := Sum.elim (fun i => if d i then .inl i else .inr i) (fun i => if d i then .inr i else .inl i)
  left_inv v := by cases v with | inl i | inr i => cases he : d i <;> simp [he]
  right_inv v := by cases v with | inl i | inr i => cases he : d i <;> simp [he]

private def low {M : Type*} (m : M ⊕ M ↪ V) (d : M → Bool) (i : M) : V := m (swapEnds d (.inl i))

private def high {M : Type*} (m : M ⊕ M ↪ V) (d : M → Bool) (i : M) : V := m (swapEnds d (.inr i))

private theorem low_ne_high {M : Type*} (m : M ⊕ M ↪ V) (d : M → Bool) (i j : M) :
    low m d i ≠ high m d j := by
  intro h
  exact Sum.inl_ne_inr ((swapEnds d).injective (m.injective h))

private def matchingEdges {M : Type*} (m : M ⊕ M ↪ V) (d : M → Bool) : Set (V × V) :=
  Set.range (fun i : M => (low m d i, high m d i))

private theorem matchingEdges_adj {M : Type*} {G : SimpleGraph V} (m : M ⊕ M ↪ V)
    (hm : ∀ i : M, G.Adj (m (.inl i)) (m (.inr i))) (d : M → Bool) :
    ∀ uv ∈ matchingEdges m d, G.Adj uv.1 uv.2 := by
  rintro _ ⟨i, rfl⟩
  cases e : d i
  · simpa [low, high, swapEnds, e] using (hm i).symm
  · simpa [low, high, swapEnds, e] using hm i

private theorem matchingFace_nonempty {M : Type*} (G : SimpleGraph V) (root : V)
    (m : M ⊕ M ↪ V) (d : M → Bool) : (orientedEdgeFace G root (matchingEdges m d)).Nonempty := by
  classical
  let label (x : V) : ℝ := if x ∈ Set.range (high m d) then 1 else
    if x ∈ Set.range (low m d) then 0 else 1 / 2
  have hhi (i : M) : label (high m d i) = 1 := by simp [label]
  have hlo (i : M) : label (low m d i) = 0 := by
    have hx : low m d i ∉ Set.range (high m d) := by
      rintro ⟨j, he⟩
      exact low_ne_high m d i j he.symm
    simp only [label, hx, ite_false, Set.mem_range_self, ite_true]
  have hb (v : V) : 0 ≤ label v ∧ label v ≤ 1 := by
    unfold label
    split_ifs <;> norm_num
  let f (v : V) := label v - label root
  refine ⟨f, ⟨by simp [f], ?_⟩, ?_⟩
  · intro u v _
    apply abs_le.mpr
    dsimp [f]
    constructor <;> linarith [(hb u).1, (hb u).2, (hb v).1, (hb v).2]
  · rintro _ ⟨i, rfl⟩
    change f (high m d i) - f (low m d i) = 1
    unfold f
    rw [hhi, hlo]
    ring

private theorem distinct_orientations_disjoint {M : Type*} {G : SimpleGraph V} (root : V)
    (m : M ⊕ M ↪ V) {a b : M → Bool} {f : V → ℝ}
    (ha : f ∈ orientedEdgeFace G root (matchingEdges m a))
    (hb : f ∈ orientedEdgeFace G root (matchingEdges m b)) : a = b := by
  funext i
  have h₁ := ha.2 (low m a i, high m a i) ⟨i, rfl⟩
  have h₂ := hb.2 (low m b i, high m b i) ⟨i, rfl⟩
  cases ea : a i <;> cases eb : b i <;> simp [ea, eb, low, high, swapEnds] at h₁ h₂ ⊢ <;> linarith

/-- Every matching of size `m` supplies `2^m` distinct vertices through its
two orientations on each edge. Later matching arguments can impose extra
tight equalities inside these same faces. -/
theorem pow_card_matching_le_polar_vertices [Fintype V] {M : Type*} [Fintype M]
    {G : SimpleGraph V} (hG : G.Connected) (root : V) (m : M ⊕ M ↪ V)
    (hm : ∀ i : M, G.Adj (m (.inl i)) (m (.inr i))) :
    2 ^ Fintype.card M ≤ Nat.card ((polar G root).extremePoints ℝ) := by
  classical
  have : Finite ((polar G root).extremePoints ℝ) := finite_polar_vertices hG root
  have h (d : M → Bool) := exists_polar_vertex_of_nonempty_orientedEdgeFace hG root
    (matchingEdges m d) (matchingEdges_adj m hm d) (matchingFace_nonempty G root m d)
  let f (d : M → Bool) : ((polar G root).extremePoints ℝ) := ⟨(h d).choose, (h d).choose_spec.2⟩
  have hi : Function.Injective f := by
    intro a b e
    have eq : (h a).choose = (h b).choose := congrArg Subtype.val e
    exact distinct_orientations_disjoint root m (h a).choose_spec.1 (eq ▸ (h b).choose_spec.1)
  simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective f hi

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeMinimumFacets.lean =====
section
/-! Actual geometric facets of the symmetric edge polytope are in
bijection with the vertices of the normalized polar. A facet is a maximal
proper nonempty exposed face of the polytope. -/

open Finset Set

namespace BraunBruegge

variable {V : Type*} [Fintype V] [DecidableEq V]

def tightFace (G : SimpleGraph V) (f : V → ℝ) : Set (V → ℝ) :=
  {x ∈ symmetricEdgePolytope G | pairing f x = 1}

def IsFacet (G : SimpleGraph V) (F : Set (V → ℝ)) : Prop :=
  IsExposed ℝ (symmetricEdgePolytope G) F ∧ F.Nonempty ∧ F ≠ symmetricEdgePolytope G ∧
    ∀ S : Set (V → ℝ), IsExposed ℝ (symmetricEdgePolytope G) S →
      S ≠ symmetricEdgePolytope G → F ⊆ S → F = S

omit [Fintype V] in
private theorem zero_mem_polytope [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (root : V) :
    (0 : V → ℝ) ∈ symmetricEdgePolytope G := by
  obtain ⟨v, hv⟩ := hG.preconnected.exists_adj_of_nontrivial root
  have h₁ : edgeVector root v ∈ symmetricEdgePolytope G := subset_convexHull ℝ _ ⟨root, v, hv, rfl⟩
  have h₂ : edgeVector v root ∈ symmetricEdgePolytope G := subset_convexHull ℝ _ ⟨v, root, hv.symm, rfl⟩
  have h := (convex_convexHull ℝ (edgeVectors G)) h₁ h₂ (a := (1 : ℝ) / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have he : (1 / 2 : ℝ) • edgeVector root v + (1 / 2 : ℝ) • edgeVector v root = 0 := by
    rw [← smul_add]
    unfold edgeVector
    rw [sub_add_sub_cancel, sub_self, smul_zero]
  rwa [he] at h

private theorem zeroSum_of_mem_polytope {G : SimpleGraph V} {z : V → ℝ}
    (hz : z ∈ symmetricEdgePolytope G) : ∑ u, z u = 0 := by
  apply (mem_zeroSumSpace_iff _).mp
  apply convexHull_min _ (zeroSumSpace : Submodule ℝ (V → ℝ)).convex hz
  rintro _ ⟨u, v, _, rfl⟩
  change pairing (fun _ => 1) (edgeVector u v) = 0
  simp

theorem tightFace_exposed {G : SimpleGraph V} {root : V} {f : V → ℝ} (hf : f ∈ polar G root) :
    IsExposed ℝ (symmetricEdgePolytope G) (tightFace G f) := by
  rintro ⟨w, hw⟩
  let l : StrongDual ℝ (V → ℝ) := ⟨pairing f, (pairing f).continuous_of_finiteDimensional⟩
  have hle := ((polar_iff_polytope_pairing G root f).mp hf).2
  refine ⟨l, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, he⟩
    exact ⟨hx, fun y hy => by change pairing f y ≤ pairing f x; rw [he]; exact hle y hy⟩
  · rintro ⟨hx, hopt⟩
    have hlo : pairing f w ≤ pairing f x := hopt w hw.1
    exact ⟨hx, (hle x hx).antisymm (hw.2 ▸ hlo)⟩

private theorem exposed_eq_tightFace [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (root : V)
    {F : Set (V → ℝ)} (he : IsExposed ℝ (symmetricEdgePolytope G) F) (hn : F.Nonempty)
    (hp : F ≠ symmetricEdgePolytope G) : ∃ f ∈ polar G root, F = tightFace G f := by
  obtain ⟨l, hF⟩ := he hn
  obtain ⟨w, hw⟩ := hn
  have hmax : ∀ z ∈ symmetricEdgePolytope G, l z ≤ l w := (hF ▸ hw).2
  have h0 : 0 ≤ l w := by simpa using hmax 0 (zero_mem_polytope hG root)
  have hp' : 0 < l w := by
    by_contra! h
    have hz : l w = 0 := le_antisymm h h0
    have he₀ : symmetricEdgePolytope G ⊆ LinearMap.ker l.toLinearMap := by
      apply convexHull_min _ (LinearMap.ker l.toLinearMap).convex
      rintro _ ⟨u, v, huv, rfl⟩
      have h₁ := hmax _ (subset_convexHull ℝ _ ⟨u, v, huv, rfl⟩)
      have h₂ := hmax _ (subset_convexHull ℝ _ ⟨v, u, huv.symm, rfl⟩)
      simp only [edgeVector, map_sub, hz] at h₁ h₂ ⊢
      change l (Pi.single u 1 - Pi.single v 1) = 0
      rw [map_sub]
      linarith
    apply hp
    ext z
    rw [hF]
    exact ⟨fun h => h.1, fun h => ⟨h, fun y hy => by
      have hy0 : l y = 0 := he₀ hy
      have hz0 : l z = 0 := he₀ h
      rw [hy0, hz0]⟩⟩
  let f (v : V) := l (edgeVector v root) / l w
  have hf (z : V → ℝ) (hz : z ∈ symmetricEdgePolytope G) : pairing f z = l z / l w := by
    have hsum := sum_smul_edgeVector_eq_of_zeroSum root (zeroSum_of_mem_polytope hz)
    calc
      pairing f z = (∑ v, z v * l (edgeVector v root)) / l w := by
        rw [pairing_apply, sum_div]
        apply sum_congr rfl
        intro v _
        unfold f
        ring
      _ = l z / l w := by
        have hlin := congrArg l hsum
        simp only [map_sum, map_smul, smul_eq_mul] at hlin
        rw [hlin]
  refine ⟨f, (polar_iff_polytope_pairing G root f).mpr ⟨by simp [f, edgeVector], ?_⟩, ?_⟩
  · intro z hz
    rw [hf z hz, div_le_one hp']
    exact hmax z hz
  · rw [hF]
    ext z
    constructor
    · rintro ⟨hz, hzmax⟩
      refine ⟨hz, ?_⟩
      rw [hf z hz, div_eq_one_iff_eq hp'.ne']
      exact (hmax z hz).antisymm (hzmax w (hF ▸ hw).1)
    · rintro ⟨hz, hh⟩
      have ee : l z = l w := by rwa [hf z hz, div_eq_one_iff_eq hp'.ne'] at hh
      exact ⟨hz, fun a ha => ee ▸ hmax a ha⟩

private theorem tightFace_mono {G : SimpleGraph V} {root : V} {f g : V → ℝ}
    (hf : f ∈ polar G root)
    (h : ∀ u v, G.Adj u v → f u - f v = 1 → g u - g v = 1) : tightFace G f ⊆ tightFace G g := by
  rintro x ⟨hx, he⟩
  obtain ⟨ι, hi, w, p, h0, h1, hp, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hx
  have hf₀ i : pairing f (p i) ≤ 1 := ((polar_iff_polytope_pairing G root f).mp hf).2 _
    (subset_convexHull ℝ _ (hp i))
  have hd : (∑ i, w i * pairing f (p i)) = 1 := by
    have hh := congrArg (pairing f) hsum
    simp only [map_sum, map_smul, smul_eq_mul] at hh
    exact hh.trans he
  have hz : ∑ i, w i * (1 - pairing f (p i)) = 0 := by
    simp_rw [mul_sub, mul_one, sum_sub_distrib, h1, hd, sub_self]
  have hh (i : ι) : w i * pairing g (p i) = w i := by
    by_cases hn : w i = 0
    · simp [hn]
    · have hle : w i * (1 - pairing f (p i)) ≤ 0 := by
        rw [← hz]
        exact single_le_sum (f := fun j => w j * (1 - pairing f (p j)))
          (fun j _ => mul_nonneg (h0 j) (sub_nonneg.mpr (hf₀ j))) (Finset.mem_univ i)
      have he' : pairing f (p i) = 1 := by
        have hwi := lt_of_le_of_ne (h0 i) (Ne.symm hn)
        by_contra! nn
        have hlt := lt_of_le_of_ne (hf₀ i) nn
        have := mul_pos hwi (sub_pos.mpr hlt)
        linarith
      obtain ⟨u, v, huv, hu⟩ := hp i
      rw [hu, pairing_edgeVector] at he' ⊢
      rw [h u v huv he', mul_one]
  refine ⟨hx, ?_⟩
  rw [← hsum, map_sum]
  simp_rw [map_smul, smul_eq_mul, hh, h1]

private theorem tightGraph_le_of_face_le {G : SimpleGraph V} {f g : V → ℝ}
    (hfg : tightFace G f ⊆ tightFace G g) : tightGraph G f ≤ tightGraph G g := by
  intro u v he
  refine ⟨he.1, ?_⟩
  by_cases h : 0 ≤ f u - f v
  · have e : f u - f v = 1 := by simpa [abs_of_nonneg h] using he.2
    have hg := (hfg ⟨subset_convexHull ℝ _ ⟨u, v, he.1, rfl⟩, (pairing_edgeVector f u v).trans e⟩).2
    rw [pairing_edgeVector] at hg
    simp [hg]
  · have e : f v - f u = 1 := by
      have h' : |f u - f v| = 1 := he.2
      rw [abs_of_neg (lt_of_not_ge h)] at h'
      linarith
    have hg := (hfg ⟨subset_convexHull ℝ _ ⟨v, u, he.1.symm, rfl⟩, (pairing_edgeVector f v u).trans e⟩).2
    rw [pairing_edgeVector] at hg
    rw [abs_sub_comm, hg, abs_one]

private theorem normal_eq_of_face_le {G : SimpleGraph V} {root : V} {f g : V → ℝ}
    (hf : f ∈ polar G root) (hg : g ∈ polar G root) (hc : (tightGraph G f).Connected)
    (hle : tightFace G f ⊆ tightFace G g) : f = g := by
  have hsign (u v : V) (e : G.Adj u v) (h : f u - f v = 1) : g u - g v = 1 := by
    have ht : edgeVector u v ∈ tightFace G f :=
      ⟨subset_convexHull ℝ _ ⟨u, v, e, rfl⟩, (pairing_edgeVector f u v).trans h⟩
    have hh := (hle ht).2
    rwa [pairing_edgeVector] at hh
  have hstep {u v : V} (e : (tightGraph G f).Adj u v) : f u - g u = f v - g v := by
    have he : |f u - f v| = 1 := e.2
    by_cases hn : 0 ≤ f u - f v
    · rw [abs_of_nonneg hn] at he
      linarith [hsign u v e.1 he]
    · rw [abs_of_neg (lt_of_not_ge hn)] at he
      linarith [hsign v u e.1.symm (by linarith)]
  funext v
  have e := eq_of_reachable (G := tightGraph G f) (fun u => f u - g u)
    (fun _ _ e => hstep e) (hc root v)
  change f root - g root = f v - g v at e
  rw [hf.1, hg.1] at e
  linarith

private theorem tightFace_ne_polytope [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    (root : V) (f : V → ℝ) : tightFace G f ≠ symmetricEdgePolytope G := by
  intro e
  have h : (0 : V → ℝ) ∈ tightFace G f := e.symm ▸ zero_mem_polytope hG root
  have h' : pairing f 0 = 1 := h.2
  simp at h'

theorem facet_of_extreme_polar [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    (root : V) {f : V → ℝ} (hf : f ∈ (polar G root).extremePoints ℝ) : IsFacet G (tightFace G f) := by
  obtain ⟨hf0, hfc⟩ := mem_extreme_polar_iff.mp hf
  obtain ⟨v, e⟩ := hfc.preconnected.exists_adj_of_nontrivial root
  have hn : (tightFace G f).Nonempty := by
    have ee : |f root - f v| = 1 := e.2
    by_cases h : 0 ≤ f root - f v
    · rw [abs_of_nonneg h] at ee
      exact ⟨edgeVector root v, subset_convexHull ℝ _ ⟨root, v, e.1, rfl⟩,
        (pairing_edgeVector f root v).trans ee⟩
    · rw [abs_of_neg (lt_of_not_ge h)] at ee
      exact ⟨edgeVector v root, subset_convexHull ℝ _ ⟨v, root, e.1.symm, rfl⟩,
        (pairing_edgeVector f v root).trans (by linarith)⟩
  refine ⟨tightFace_exposed hf0, hn, tightFace_ne_polytope hG root f, ?_⟩
  intro S hS hp hle
  obtain ⟨g, hg, he⟩ := exposed_eq_tightFace hG root hS (hn.mono hle) hp
  rw [he] at hle ⊢
  rw [normal_eq_of_face_le hf0 hg hfc hle]

private theorem extreme_of_facet_normal [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    (root : V) {f : V → ℝ} (hf : f ∈ polar G root) (hfacet : IsFacet G (tightFace G f)) :
    f ∈ (polar G root).extremePoints ℝ := by
  let E : Set (V × V) := {uv | G.Adj uv.1 uv.2 ∧ f uv.2 - f uv.1 = 1}
  have hE (uv : V × V) (huv : uv ∈ E) : G.Adj uv.1 uv.2 := huv.1
  have hn : (orientedEdgeFace G root E).Nonempty := ⟨f, hf, fun _ huv => huv.2⟩
  obtain ⟨g, hg, hge⟩ := exists_polar_vertex_of_nonempty_orientedEdgeFace hG root E hE hn
  have hle : tightFace G f ⊆ tightFace G g := tightFace_mono hf fun u v e he =>
    hg.2 (v, u) ⟨e.symm, he⟩
  have he := hfacet.2.2.2 (tightFace G g) (tightFace_exposed hge.1) (tightFace_ne_polytope hG root g) hle
  have hc := (mem_extreme_polar_iff.mp hge).2.mono (tightGraph_le_of_face_le he.ge)
  exact mem_extreme_polar_iff.mpr ⟨hf, hc⟩

/-- Actual facets of the symmetric edge polytope correspond to extreme
points of the normalized polar, with the normal fixed by its root value. -/
noncomputable def polarVerticesEquivFacets [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (root : V) : ((polar G root).extremePoints ℝ) ≃ {F // IsFacet G F} := by
  let f (p : ((polar G root).extremePoints ℝ)) : {F // IsFacet G F} :=
    ⟨tightFace G p.val, facet_of_extreme_polar hG root p.property⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro p q he
    have hpq : tightFace G p.val = tightFace G q.val := congrArg Subtype.val he
    exact Subtype.ext (normal_eq_of_face_le p.property.1 q.property.1
      (mem_extreme_polar_iff.mp p.property).2 hpq.le)
  · intro F
    obtain ⟨g, hg, he⟩ := exposed_eq_tightFace hG root F.property.1 F.property.2.1 F.property.2.2.1
    have hfacet : IsFacet G (tightFace G g) := he ▸ F.property
    exact ⟨⟨g, extreme_of_facet_normal hG root hg hfacet⟩, Subtype.ext he.symm⟩

theorem finite_facets [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (root : V) :
    Finite {F // IsFacet G F} := by
  have := finite_polar_vertices hG root
  exact Finite.of_equiv _ (polarVerticesEquivFacets hG root)

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicCycleSteps.lean =====
section
/-! A facet of the actual cycle polytope is a cyclic integer step sequence
with zero sum, unit bounds and at most one zero. -/

open Finset Set
open Fin.NatCast

namespace BraunBruegge

variable {n : ℕ}

@[ext]
structure CycleSteps (n : ℕ) where
  step : Fin (n + 3) → ℤ
  bound : ∀ i, |step i| ≤ 1
  sum_zero : ∑ i, step i = 0
  one_slack : ∀ i j, step i = 0 → step j = 0 → i = j

private theorem cycle_cast_value (i : Fin (n + 3)) : (Nat.cast i.val : Fin (n + 3)) = i := by
  apply Fin.ext
  rw [Fin.val_natCast, Nat.mod_eq_of_lt i.isLt]

private def CycleSteps.prefix (d : CycleSteps n) (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range k, d.step (Nat.cast j : Fin (n + 3))

@[simp] private theorem CycleSteps.prefix_zero (d : CycleSteps n) : d.prefix 0 = 0 := by
  simp [CycleSteps.prefix]

private theorem CycleSteps.prefix_full (d : CycleSteps n) : d.prefix (n + 3) = 0 := by
  rw [CycleSteps.prefix, ← Fin.sum_univ_eq_sum_range]
  simp only [cycle_cast_value]
  exact d.sum_zero

private theorem CycleSteps.prefix_step (d : CycleSteps n) (i : Fin (n + 3)) :
    d.prefix (i + 1).val - d.prefix i.val = d.step i := by
  have h : d.prefix (i.val + 1) = d.prefix i.val + d.step i := by
    simp only [CycleSteps.prefix, Finset.sum_range_succ, cycle_cast_value]
  by_cases hi : i.val + 1 < n + 3
  · rw [Fin.val_add_one_of_lt' hi, h, add_sub_cancel_left]
  · have he : i.val + 1 = n + 3 := by omega
    have hz : (i + 1).val = 0 := by rw [Fin.val_add, Fin.val_one, he, Nat.mod_self]
    rw [he, CycleSteps.prefix_full] at h
    rw [hz, CycleSteps.prefix_zero]
    omega

private noncomputable def CycleSteps.potential (d : CycleSteps n) (i : Fin (n + 3)) : ℝ :=
  d.prefix i.val

private theorem CycleSteps.potential_step (d : CycleSteps n) (i : Fin (n + 3)) :
    d.potential (i + 1) - d.potential i = d.step i := by
  unfold potential
  exact_mod_cast d.prefix_step i

private theorem CycleSteps.potential_vertex (d : CycleSteps n) :
    d.potential ∈ (polar (SimpleGraph.cycleGraph (n + 3)) 0).extremePoints ℝ := by
  apply mem_extreme_polar_iff.mpr
  refine ⟨⟨by simp [potential], ?_⟩, (tight_cycle_connected_iff d.potential).mpr ?_⟩
  · intro u v he
    rcases cycle_adj_step.mp he with he | he
    · subst v
      rw [abs_sub_comm, potential_step]
      exact_mod_cast d.bound u
    · subst u
      rw [potential_step]
      exact_mod_cast d.bound v
  · have hz (i : Fin (n + 3)) (h : |d.potential (i + 1) - d.potential i| ≠ 1) : d.step i = 0 := by
      rw [potential_step, ← Int.cast_abs] at h
      have hb := abs_le.mp (d.bound i)
      rcases (show d.step i = -1 ∨ d.step i = 0 ∨ d.step i = 1 by omega) with he | he | he
      · exact (h (by norm_num [he])).elim
      · exact he
      · exact (h (by norm_num [he])).elim
    exact fun i j hi hj => d.one_slack i j (hz i hi) (hz j hj)

private abbrev CycleVertices (n : ℕ) := (polar (SimpleGraph.cycleGraph (n + 3)) 0).extremePoints ℝ

private noncomputable def cycleIntegerLabel (f : CycleVertices n) (i : Fin (n + 3)) : ℤ :=
  (int_label_of_mem_extreme_polar f.property i).choose

private theorem cycleIntegerLabel_spec (f : CycleVertices n) (i : Fin (n + 3)) :
    (cycleIntegerLabel f i : ℝ) = f.val i :=
  (int_label_of_mem_extreme_polar f.property i).choose_spec.symm

private noncomputable def cycleVertexSteps (f : CycleVertices n) : CycleSteps n where
  step i := cycleIntegerLabel f (i + 1) - cycleIntegerLabel f i
  bound i := by
    have h := f.property.1.2 (cycle_next_adj i).symm
    rw [← cycleIntegerLabel_spec f (i + 1), ← cycleIntegerLabel_spec f i] at h
    exact_mod_cast h
  sum_zero := by
    let e : Fin (n + 3) ≃ Fin (n + 3) :=
      ⟨fun i => i + 1, fun i => i - 1, by intro i; simp, by intro i; simp⟩
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp e (cycleIntegerLabel f))
  one_slack i j hi hj := by
    apply (tight_cycle_connected_iff f.val).mp (mem_extreme_polar_iff.mp f.property).2 i j
    · rw [← cycleIntegerLabel_spec f (i + 1), ← cycleIntegerLabel_spec f i, ← Int.cast_sub, hi]
      norm_num
    · rw [← cycleIntegerLabel_spec f (j + 1), ← cycleIntegerLabel_spec f j, ← Int.cast_sub, hj]
      norm_num

private theorem cycleVertexSteps_cast (f : CycleVertices n) (i : Fin (n + 3)) :
    ((cycleVertexSteps f).step i : ℝ) = f.val (i + 1) - f.val i := by
  simp [cycleVertexSteps, cycleIntegerLabel_spec]

noncomputable def cyclePolarVerticesEquivSteps (n : ℕ) : CycleVertices n ≃ CycleSteps n := by
  apply Equiv.ofBijective cycleVertexSteps
  refine ⟨?_, ?_⟩
  · intro f g he
    have hstep (i : Fin (n + 3)) : f.val (i + 1) - f.val i = g.val (i + 1) - g.val i := by
      rw [← cycleVertexSteps_cast f, ← cycleVertexSteps_cast g, he]
    have hadj {u v : Fin (n + 3)} (h : (SimpleGraph.cycleGraph (n + 3)).Adj u v) :
        f.val u - g.val u = f.val v - g.val v := by
      rcases cycle_adj_step.mp h with he | he
      · subst v
        linarith [hstep u]
      · subst u
        linarith [hstep v]
    apply Subtype.ext
    funext v
    have h := eq_of_reachable (fun i => f.val i - g.val i) (fun _ _ e => hadj e)
      (SimpleGraph.connected_cycleGraph_add_one (n := n + 2) 0 v)
    rw [f.property.1.1, g.property.1.1, sub_self] at h
    linarith
  · intro d
    let f : CycleVertices n := ⟨d.potential, d.potential_vertex⟩
    refine ⟨f, CycleSteps.ext ?_⟩
    funext i
    apply Int.cast_inj (α := ℝ).mp
    rw [cycleVertexSteps_cast]
    exact d.potential_step i

theorem cycle_facet_card_eq_steps (n : ℕ) :
    Nat.card {F // IsFacet (SimpleGraph.cycleGraph (n + 3)) F} = Nat.card (CycleSteps n) := by
  have hn : Nontrivial (Fin (n + 3)) := Fintype.one_lt_card_iff_nontrivial.mp (by simp)
  rw [← Nat.card_congr (polarVerticesEquivFacets (SimpleGraph.connected_cycleGraph_add_one (n := n + 2)) 0)]
  exact Nat.card_congr (cyclePolarVerticesEquivSteps n)

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicSigns.lean =====
section
/-! A sign word with prescribed total is counted by its set of positive
positions. This count applies to cycle and theta path increments. -/

open Finset

namespace BraunBruegge

variable {I : Type*}

def stepSign (b : Bool) : ℤ := if b then 1 else -1

@[simp] theorem stepSign_false : stepSign false = -1 := rfl
@[simp] theorem stepSign_true : stepSign true = 1 := rfl

@[simp] theorem stepSign_ne_zero (b : Bool) : stepSign b ≠ 0 := by
  cases b <;> decide

@[simp] theorem abs_stepSign (b : Bool) : |stepSign b| = 1 := by
  cases b <;> decide

theorem stepSign_injective : Function.Injective stepSign := by
  intro a b
  cases a <;> cases b <;> decide

theorem stepSign_test_of_unit_of_ne_zero {z : ℤ} (hb : |z| ≤ 1) (hn : z ≠ 0) :
    stepSign (decide (z = 1)) = z := by
  have he := abs_le.mp hb
  have h : z = -1 ∨ z = 1 := by omega
  rcases h with rfl | rfl <;> decide

abbrev SignsWithTotal (I : Type*) [Fintype I] (r : ℤ) := {b : I → Bool // ∑ i, stepSign (b i) = r}

private theorem sum_signs [Fintype I] (b : I → Bool) :
    ∑ i, stepSign (b i) = 2 * ((Finset.univ.filter fun i => b i).card : ℤ) - Fintype.card I := by
  calc
    ∑ i, stepSign (b i) = ∑ i, (2 * (if b i then 1 else 0 : ℤ) - 1) := by
      apply Finset.sum_congr rfl
      intro i _
      cases b i <;> decide
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]; simp

noncomputable def signsWithTotalEquivSubsets [Fintype I] [DecidableEq I] (k : ℕ) :
    SignsWithTotal I (2 * (k : ℤ) - Fintype.card I) ≃ (Finset.univ : Finset I).powersetCard k where
  toFun b := ⟨Finset.univ.filter (fun i => b.val i), by
    have h := b.property
    rw [sum_signs] at h
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by omega⟩⟩
  invFun s := ⟨fun i => decide (i ∈ s.val), by
    have hs := (Finset.mem_powersetCard.mp s.property).2
    have he : Finset.univ.filter (fun i => decide (i ∈ s.val)) = s.val := by ext; simp
    rw [sum_signs, he, hs]⟩
  left_inv b := by
    apply Subtype.ext
    funext i
    change decide (i ∈ Finset.univ.filter (fun j => b.val j)) = b.val i
    cases h : b.val i <;> simp [h]
  right_inv s := by
    apply Subtype.ext
    ext i
    change i ∈ Finset.univ.filter (fun j => decide (j ∈ s.val)) ↔ i ∈ s.val
    simp

theorem card_signsWithTotal_of_eq [Fintype I] (k : ℕ) (r : ℤ)
    (h : r = 2 * (k : ℤ) - Fintype.card I) : Nat.card (SignsWithTotal I r) = (Fintype.card I).choose k := by
  classical
  subst r
  rw [Nat.card_congr (signsWithTotalEquivSubsets (I := I) k), Nat.card_eq_fintype_card,
    Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]

theorem card_signsWithTotal_zero_of_even [Fintype I] (h : Even (Fintype.card I)) :
    Nat.card (SignsWithTotal I 0) = (Fintype.card I).choose (Fintype.card I / 2) := by
  obtain ⟨k, hk⟩ := h
  apply card_signsWithTotal_of_eq
  omega

theorem card_signsWithTotal_zero_of_odd [Fintype I] (h : Odd (Fintype.card I)) :
    Nat.card (SignsWithTotal I 0) = 0 := by
  apply Nat.card_eq_zero.mpr
  refine Or.inl ⟨fun b => ?_⟩
  have hb := b.property
  rw [sum_signs] at hb
  obtain ⟨k, hk⟩ := h
  omega

/-- The number of sign words of length `n` with integer total `r`. -/
def binomialSignCount (n : ℕ) (r : ℤ) : ℕ :=
  if 0 ≤ r + (n : ℤ) ∧ (r + (n : ℤ)) % 2 = 0 then
    n.choose ((r + (n : ℤ)) / 2).toNat
  else 0

theorem signsWithTotal_parity [Fintype I] {r : ℤ} (b : SignsWithTotal I r) :
    r % 2 = (Fintype.card I : ℤ) % 2 := by
  have h := b.property
  rw [sum_signs] at h
  omega

theorem card_signsWithTotal [Fintype I] (r : ℤ) :
    Nat.card (SignsWithTotal I r) = binomialSignCount (Fintype.card I) r := by
  unfold binomialSignCount
  split_ifs with h
  · apply card_signsWithTotal_of_eq
    omega
  · apply Nat.card_eq_zero.mpr
    refine Or.inl ⟨fun b => ?_⟩
    have e := b.property
    rw [sum_signs] at e
    exact h (by omega)

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicCycleCount.lean =====
section
/-! Cycle facets are counted by zero-sum signs. The sole slack step in
an odd cycle specifies which position is omitted from the sign word. -/

open Finset

namespace BraunBruegge

variable {n : ℕ}

private abbrev NonSlackIndex (s : Fin (n + 3)) := {i : Fin (n + 3) // i ≠ s}

private abbrev CycleSignData (n : ℕ) :=
  SignsWithTotal (Fin (n + 3)) 0 ⊕ (Σ s : Fin (n + 3), SignsWithTotal (NonSlackIndex s) 0)

private def fullSignSteps (b : SignsWithTotal (Fin (n + 3)) 0) : CycleSteps n where
  step i := stepSign (b.val i)
  bound _ := (abs_stepSign _).le
  sum_zero := b.property
  one_slack i _ h _ := (stepSign_ne_zero (b.val i) h).elim

private def withSlack (s : Fin (n + 3)) (b : SignsWithTotal (NonSlackIndex s) 0)
    (i : Fin (n + 3)) : ℤ := if h : i = s then 0 else stepSign (b.val ⟨i, h⟩)

@[simp] private theorem withSlack_at (s : Fin (n + 3)) (b : SignsWithTotal (NonSlackIndex s) 0) :
    withSlack s b s = 0 := by simp [withSlack]

private theorem withSlack_off (s : Fin (n + 3)) (b : SignsWithTotal (NonSlackIndex s) 0)
    (i : NonSlackIndex s) : withSlack s b i.val = stepSign (b.val i) := by
  simp [withSlack, i.property]

private theorem withSlack_zero_iff {s : Fin (n + 3)} (b : SignsWithTotal (NonSlackIndex s) 0)
    (i : Fin (n + 3)) : withSlack s b i = 0 ↔ i = s := by
  by_cases h : i = s <;> simp [withSlack, h]

private def slackSignSteps (s : Fin (n + 3)) (b : SignsWithTotal (NonSlackIndex s) 0) : CycleSteps n where
  step := withSlack s b
  bound i := by
    by_cases he : i = s
    · simp [he]
    · rw [withSlack_off s b ⟨i, he⟩, abs_stepSign]
  sum_zero := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ s, withSlack_at, zero_add]
    simp_rw [withSlack_off]
    exact b.property
  one_slack i j hi hj := ((withSlack_zero_iff b i).mp hi).trans ((withSlack_zero_iff b j).mp hj).symm

private noncomputable def cycleSignsEquivSteps (n : ℕ) : CycleSignData n ≃ CycleSteps n := by
  let f : CycleSignData n → CycleSteps n := Sum.elim fullSignSteps (fun p => slackSignSteps p.1 p.2)
  apply Equiv.ofBijective f
  refine ⟨?_, ?_⟩
  · intro a b hab
    rcases a with a | ⟨s, a⟩ <;> rcases b with b | ⟨t, b⟩
    · congr 1
      apply Subtype.ext
      funext i
      exact stepSign_injective (congrArg (fun q : CycleSteps n => q.step i) hab)
    · have h : stepSign (a.val t) = withSlack t b t := congrArg (fun q : CycleSteps n => q.step t) hab
      rw [withSlack_at] at h
      exact (stepSign_ne_zero _ h).elim
    · have h : withSlack s a s = stepSign (b.val s) := congrArg (fun q : CycleSteps n => q.step s) hab
      rw [withSlack_at] at h
      exact (stepSign_ne_zero _ h.symm).elim
    · have h₀ : withSlack s a s = withSlack t b s := congrArg (fun q : CycleSteps n => q.step s) hab
      have he : s = t := (withSlack_zero_iff b s).mp (h₀.symm.trans (withSlack_at s a))
      subst t
      have h₁ : a = b := by
        apply Subtype.ext
        funext i
        have hi : withSlack s a i.val = withSlack s b i.val := congrArg (fun q : CycleSteps n => q.step i.val) hab
        rw [withSlack_off s a i, withSlack_off s b i] at hi
        exact stepSign_injective hi
      subst b
      rfl
  · intro d
    by_cases h : ∃ s, d.step s = 0
    · obtain ⟨s, hs⟩ := h
      let b (i : NonSlackIndex s) : Bool := decide (d.step i.val = 1)
      have hb (i : NonSlackIndex s) : stepSign (b i) = d.step i.val :=
        stepSign_test_of_unit_of_ne_zero (d.bound i.val) (fun he => i.property (d.one_slack i.val s he hs))
      have hsum := d.sum_zero
      rw [Fintype.sum_eq_add_sum_subtype_ne _ s, hs, zero_add] at hsum
      let signs : SignsWithTotal (NonSlackIndex s) 0 := ⟨b, by simp_rw [hb]; exact hsum⟩
      refine ⟨.inr ⟨s, signs⟩, CycleSteps.ext ?_⟩
      funext i
      change withSlack s signs i = d.step i
      by_cases he : i = s
      · subst i
        rw [withSlack_at, hs]
      · exact (withSlack_off s signs ⟨i, he⟩).trans (hb ⟨i, he⟩)
    · push Not at h
      let b (i : Fin (n + 3)) : Bool := decide (d.step i = 1)
      have hb (i : Fin (n + 3)) : stepSign (b i) = d.step i := stepSign_test_of_unit_of_ne_zero (d.bound i) (h i)
      let signs : SignsWithTotal (Fin (n + 3)) 0 := ⟨b, by simp_rw [hb]; exact d.sum_zero⟩
      exact ⟨.inl signs, CycleSteps.ext (funext hb)⟩

private theorem cycleSteps_card_split (n : ℕ) :
    Nat.card (CycleSteps n) = Nat.card (SignsWithTotal (Fin (n + 3)) 0) +
      ∑ s : Fin (n + 3), Nat.card (SignsWithTotal (NonSlackIndex s) 0) := by
  classical
  rw [← Nat.card_congr (cycleSignsEquivSteps n)]
  change Nat.card (_ ⊕ _) = _
  rw [Nat.card_sum]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Nat.card_eq_fintype_card]

private theorem card_nonSlackIndex (s : Fin (n + 3)) : Fintype.card (NonSlackIndex s) = n + 2 := by
  rw [Fintype.card_subtype_compl (fun i => i = s), Fintype.card_subtype_eq, Fintype.card_fin]
  omega

theorem cycle_facet_card_even (n : ℕ) (h : Even (n + 3)) :
    Nat.card {F // IsFacet (SimpleGraph.cycleGraph (n + 3)) F} = (n + 3).choose ((n + 3) / 2) := by
  rw [cycle_facet_card_eq_steps, cycleSteps_card_split,
    card_signsWithTotal_zero_of_even (by simpa using h), Fintype.card_fin]
  have ho (s : Fin (n + 3)) : Odd (Fintype.card (NonSlackIndex s)) := by
    obtain ⟨k, hk⟩ := h
    exact ⟨k - 1, by rw [card_nonSlackIndex]; omega⟩
  simp_rw [card_signsWithTotal_zero_of_odd (ho _)]
  simp

theorem cycle_facet_card_odd (n : ℕ) (h : Odd (n + 3)) :
    Nat.card {F // IsFacet (SimpleGraph.cycleGraph (n + 3)) F} = (n + 3) * (n + 2).choose ((n + 2) / 2) := by
  rw [cycle_facet_card_eq_steps, cycleSteps_card_split,
    card_signsWithTotal_zero_of_odd (by simpa using h), zero_add]
  have he (s : Fin (n + 3)) : Even (Fintype.card (NonSlackIndex s)) := by
    obtain ⟨k, hk⟩ := h
    exact ⟨k, by rw [card_nonSlackIndex]; omega⟩
  simp_rw [card_signsWithTotal_zero_of_even (he _), card_nonSlackIndex]
  simp

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicCentralMass.lean =====
section
/-! Uniform central-mass bounds from the Wallis product and the exact
successive central-binomial ratio. -/

open Filter Real
open scoped Topology

namespace BraunBruegge

noncomputable def normalizedSignMass (m : ℕ) (r : ℤ) : ℝ :=
  (binomialSignCount m r : ℝ) / 2 ^ m

noncomputable def centralSignMass (m : ℕ) : ℝ := (m.choose (m / 2) : ℝ) / 2 ^ m

theorem normalizedSignMass_nonneg (m : ℕ) (r : ℤ) : 0 ≤ normalizedSignMass m r := by
  unfold normalizedSignMass
  positivity

theorem centralSignMass_nonneg (m : ℕ) : 0 ≤ centralSignMass m := by
  unfold centralSignMass
  positivity

theorem normalizedSignMass_le_center (m : ℕ) (r : ℤ) : normalizedSignMass m r ≤ centralSignMass m := by
  have h : binomialSignCount m r ≤ m.choose (m / 2) := by
    unfold binomialSignCount
    split_ifs
    · exact Nat.choose_le_middle _ _
    · exact Nat.zero_le _
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

private noncomputable def evenCenter (j : ℕ) : ℝ := (j.centralBinom : ℝ) / 4 ^ j

private theorem center_even (j : ℕ) : centralSignMass (2 * j) = evenCenter j := by
  unfold centralSignMass evenCenter
  rw [show 2 * j / 2 = j by omega, ← Nat.centralBinom_eq_two_mul_choose, pow_mul]
  norm_num

theorem center_odd_eq_next (j : ℕ) : centralSignMass (2 * j + 1) = centralSignMass (2 * j + 2) := by
  have hs : (2 * j + 1).choose (j + 1) = (2 * j + 1).choose j := by
    calc
      _ = (2 * j + 1).choose (2 * j + 1 - j) := by congr 1; omega
      _ = _ := Nat.choose_symm (by omega)
  have h : (2 * j + 2).choose (j + 1) = 2 * (2 * j + 1).choose j := by
    rw [show 2 * j + 2 = (2 * j + 1) + 1 by omega, Nat.choose_succ_succ, hs]
    omega
  unfold centralSignMass
  rw [show (2 * j + 1) / 2 = j by omega, show (2 * j + 2) / 2 = j + 1 by omega, h]
  push_cast
  rw [show 2 * j + 2 = (2 * j + 1) + 1 by omega, pow_succ]
  field_simp
  ring

private theorem evenCenter_succ (j : ℕ) :
    evenCenter (j + 1) = ((2 : ℝ) * j + 1) / (2 * j + 2) * evenCenter j := by
  have h : ((j : ℝ) + 1) * (Nat.centralBinom (j + 1) : ℝ) =
      2 * (2 * (j : ℝ) + 1) * (j.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ j
  have he : (Nat.centralBinom (j + 1) : ℝ) =
      (2 * (2 * (j : ℝ) + 1) * (j.centralBinom : ℝ)) / ((j : ℝ) + 1) :=
    (eq_div_iff (by positivity)).mpr (by linear_combination h)
  rw [evenCenter, evenCenter, he, pow_succ]
  field_simp
  ring

private theorem wallis_evenCenter_identity (j : ℕ) : Wallis.W j * (2 * (j : ℝ) + 1) * evenCenter j ^ 2 = 1 := by
  induction j with
  | zero => norm_num [Wallis.W, evenCenter]
  | succ j ih =>
    rw [Wallis.W_succ, evenCenter_succ]
    push_cast
    convert ih using 1
    field_simp
    ring

private theorem half_shift_evenCenter (j : ℕ) : evenCenter j ^ 2 * ((j : ℝ) + 1 / 2) = 1 / (2 * Wallis.W j) := by
  have hw := Wallis.W_pos j
  apply (eq_div_iff (by positivity)).mpr
  linear_combination wallis_evenCenter_identity j

private theorem evenCenter_half_lower (j : ℕ) : 1 / π ≤ evenCenter j ^ 2 * ((j : ℝ) + 1 / 2) := by
  rw [half_shift_evenCenter]
  exact one_div_le_one_div_of_le (by have := Wallis.W_pos j; positivity) (by linarith [Wallis.W_le j])

private theorem quarter_shift_tendsto :
    Tendsto (fun j : ℕ => evenCenter j ^ 2 * ((j : ℝ) + 1 / 4)) atTop (𝓝 (1 / π)) := by
  have hdiv : Tendsto (fun j : ℕ => (1 : ℝ) / (2 * Wallis.W j)) atTop (𝓝 (1 / π)) := by
    have hden : Tendsto (fun j : ℕ => (2 : ℝ) * Wallis.W j) atTop (𝓝 (2 * (π / 2))) :=
      tendsto_const_nhds.mul Wallis.tendsto_W_nhds_pi_div_two
    rw [show (2 : ℝ) * (π / 2) = π by ring] at hden
    exact tendsto_const_nhds.div hden Real.pi_ne_zero
  have htop : Tendsto (fun j : ℕ => (j : ℝ) + 1 / 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hrat : Tendsto (fun j : ℕ => 1 - (1 / 4 : ℝ) / ((j : ℝ) + 1 / 2)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds.div_atTop htop (a := (1 / 4 : ℝ))).const_sub 1
  have h := hdiv.mul hrat
  simp only [mul_one] at h
  apply h.congr'
  filter_upwards with j
  rw [← half_shift_evenCenter]
  field_simp
  ring

private theorem quarter_shift_mono : Monotone (fun j : ℕ => evenCenter j ^ 2 * ((j : ℝ) + 1 / 4)) := by
  apply monotone_nat_of_le_succ
  intro j
  have he : evenCenter (j + 1) ^ 2 * (((j + 1 : ℕ) : ℝ) + 1 / 4) =
      evenCenter j ^ 2 * ((j : ℝ) + 1 / 4) + evenCenter j ^ 2 / (4 * (2 * (j : ℝ) + 2) ^ 2) := by
    rw [evenCenter_succ, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  rw [he]
  exact le_add_of_nonneg_right (by positivity)

private theorem center_even_sq_upper (j : ℕ) :
    centralSignMass (2 * j) ^ 2 * (((2 * j : ℕ) : ℝ) + 1 / 2) ≤ 2 / π := by
  have h := quarter_shift_mono.ge_of_tendsto quarter_shift_tendsto j
  rw [center_even]
  push_cast
  calc
    _ = 2 * (evenCenter j ^ 2 * ((j : ℝ) + 1 / 4)) := by ring
    _ ≤ 2 * (1 / π) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by simp [div_eq_mul_inv]

theorem centralSignMass_sq_upper (m : ℕ) :
    centralSignMass m ^ 2 * ((m : ℝ) + 1 / 2) ≤ 2 / π := by
  rcases Nat.even_or_odd m with ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [show m = 2 * j by omega]
    exact center_even_sq_upper j
  · rw [show m = 2 * j + 1 by omega, center_odd_eq_next]
    have h := center_even_sq_upper (j + 1)
    rw [show 2 * (j + 1) = 2 * j + 2 by omega] at h
    apply le_trans _ h
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    push_cast
    linarith

theorem centralSignMass_sq_lower_of_even (m : ℕ) (h : Even m) :
    2 / π ≤ centralSignMass m ^ 2 * ((m : ℝ) + 1) := by
  obtain ⟨j, hj⟩ := h
  rw [show m = 2 * j by omega, center_even]
  push_cast
  calc
    2 / π = 2 * (1 / π) := by simp [div_eq_mul_inv]
    _ ≤ 2 * (evenCenter j ^ 2 * ((j : ℝ) + 1 / 2)) :=
      mul_le_mul_of_nonneg_left (evenCenter_half_lower j) (by norm_num)
    _ = _ := by ring

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicWedgeBenchmark.lean =====
section
/-! The balanced odd-cycle wedge benchmark and its uniform lower bound.
When the total edge count is odd, one bridge accounts for the extra edge. -/

open Real

namespace BraunBruegge

def oddCycleFacetNumber (n : ℕ) : ℕ := n * (n - 1).choose ((n - 1) / 2)

theorem cycle_facet_card_odd_as_number (n : ℕ) (h : Odd (n + 3)) :
    Nat.card {F // IsFacet (SimpleGraph.cycleGraph (n + 3)) F} = oddCycleFacetNumber (n + 3) := by
  rw [cycle_facet_card_odd n h, oddCycleFacetNumber, show n + 3 - 1 = n + 2 by omega]

private theorem normalized_oddCycleFacetNumber (n : ℕ) (hn : 0 < n) :
    (oddCycleFacetNumber n : ℝ) / 2 ^ n = (n : ℝ) / 2 * centralSignMass (n - 1) := by
  unfold oddCycleFacetNumber centralSignMass
  push_cast
  have h : (2 : ℝ) ^ n = 2 ^ (n - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ n by omega)]
  rw [h]
  field_simp

noncomputable def normalizedOddWedge (x y : ℕ) : ℝ :=
  2 * π / 2 ^ (x + y) * (oddCycleFacetNumber x : ℝ) * (oddCycleFacetNumber y : ℝ)

private theorem normalizedOddWedge_eq_centers (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    normalizedOddWedge x y = (π / 2) * x * y * centralSignMass (x - 1) * centralSignMass (y - 1) := by
  unfold normalizedOddWedge
  rw [pow_add]
  calc
    _ = (2 * π) * ((oddCycleFacetNumber x : ℝ) / 2 ^ x) * ((oddCycleFacetNumber y : ℝ) / 2 ^ y) := by ring
    _ = _ := by rw [normalized_oddCycleFacetNumber x hx, normalized_oddCycleFacetNumber y hy]; ring

theorem normalizedOddWedge_sq_lower (x y : ℕ) (hx : Odd x) (hy : Odd y) :
    (x : ℝ) * y ≤ normalizedOddWedge x y ^ 2 := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  have hx' : 0 < x := by omega
  have hy' : 0 < y := by omega
  have ha := centralSignMass_sq_lower_of_even (x - 1) ⟨i, by omega⟩
  have hb := centralSignMass_sq_lower_of_even (y - 1) ⟨j, by omega⟩
  have hxc : ((x - 1 : ℕ) : ℝ) + 1 = x := by exact_mod_cast Nat.sub_add_cancel (show 1 ≤ x by omega)
  have hyc : ((y - 1 : ℕ) : ℝ) + 1 = y := by exact_mod_cast Nat.sub_add_cancel (show 1 ≤ y by omega)
  rw [hxc] at ha
  rw [hyc] at hb
  have hprod := mul_le_mul ha hb (by positivity : 0 ≤ 2 / π) (by positivity : 0 ≤ centralSignMass (x - 1) ^ 2 * x)
  have hscaled : 1 ≤ ((π / 2) * centralSignMass (x - 1) * centralSignMass (y - 1)) ^ 2 * (x * (y : ℝ)) := by
    calc
      _ = (π / 2) ^ 2 * ((2 / π) * (2 / π)) := by field_simp
      _ ≤ (π / 2) ^ 2 * ((centralSignMass (x - 1) ^ 2 * x) * (centralSignMass (y - 1) ^ 2 * y)) :=
        mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
      _ = _ := by ring
  calc
    _ = 1 * ((x : ℝ) * y) := by ring
    _ ≤ (((π / 2) * centralSignMass (x - 1) * centralSignMass (y - 1)) ^ 2 * (x * (y : ℝ))) * (x * (y : ℝ)) :=
      mul_le_mul_of_nonneg_right hscaled (by positivity)
    _ = _ := by rw [normalizedOddWedge_eq_centers x y hx' hy']; ring

theorem normalizedOddWedge_lower (x y : ℕ) (hx : Odd x) (hy : Odd y) (hxy : x ≤ y + 2) (hyx : y ≤ x + 2)
    (hsum : 2 ≤ x + y) : ((x : ℝ) + y) / 2 - 2 / ((x : ℝ) + y) ≤ normalizedOddWedge x y := by
  have hs : (2 : ℝ) ≤ (x : ℝ) + y := by exact_mod_cast hsum
  have hpos : 0 < (x : ℝ) + y := by linarith
  have h₁ : (x : ℝ) ≤ (y : ℝ) + 2 := by exact_mod_cast hxy
  have h₂ : (y : ℝ) ≤ (x : ℝ) + 2 := by exact_mod_cast hyx
  have hd : ((x : ℝ) - y) ^ 2 ≤ (2 : ℝ) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have hu : 4 / ((x : ℝ) + y) ^ 2 ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    nlinarith
  apply le_of_sq_le_sq _ (by unfold normalizedOddWedge; positivity)
  apply le_trans _ (normalizedOddWedge_sq_lower x y hx hy)
  calc
    _ = ((x : ℝ) + y) ^ 2 / 4 - 2 + 4 / ((x : ℝ) + y) ^ 2 := by
      field_simp
      ring
    _ ≤ _ := by nlinarith only [hd, hu]

def wedgeEffectiveLength (l : ℕ) : ℕ := l - l % 2

def wedgeLeftLength (l : ℕ) : ℕ := 2 * ((wedgeEffectiveLength l - 2) / 4) + 1

def wedgeRightLength (l : ℕ) : ℕ := wedgeEffectiveLength l - wedgeLeftLength l

def wedgeBenchmark (l : ℕ) : ℕ :=
  2 ^ (l - wedgeEffectiveLength l) * oddCycleFacetNumber (wedgeLeftLength l) * oddCycleFacetNumber (wedgeRightLength l)

noncomputable def normalizedWedgeBenchmark (l : ℕ) : ℝ :=
  2 * π / (2 : ℝ) ^ l * wedgeBenchmark l

theorem wedge_lengths (l : ℕ) (hl : 6 ≤ l) :
    let x := wedgeLeftLength l
    let y := wedgeRightLength l
    3 ≤ x ∧ 3 ≤ y ∧ Odd x ∧ Odd y ∧ x + y = wedgeEffectiveLength l ∧ x ≤ y + 2 ∧ y ≤ x + 2 := by
  dsimp only
  unfold wedgeRightLength wedgeLeftLength wedgeEffectiveLength
  refine ⟨by omega, by omega, ⟨_, rfl⟩, ?_, by omega, by omega, by omega⟩
  let y := l - l % 2 - (2 * ((l - l % 2 - 2) / 4) + 1)
  exact ⟨y / 2, by dsimp [y]; omega⟩

theorem normalizedWedgeBenchmark_lower (l : ℕ) (hl : 6 ≤ l) :
    (wedgeEffectiveLength l : ℝ) / 2 - 2 / (wedgeEffectiveLength l : ℝ) ≤ normalizedWedgeBenchmark l := by
  obtain ⟨hx₁, hy₁, hx₂, hy₂, he, hxy, hyx⟩ := wedge_lengths l hl
  let x := wedgeLeftLength l
  let y := wedgeRightLength l
  have hs : 2 ≤ x + y := by change 2 ≤ wedgeLeftLength l + wedgeRightLength l; omega
  have hh := normalizedOddWedge_lower x y hx₂ hy₂ hxy hyx hs
  have hpow : (2 : ℝ) ^ l = 2 ^ (l - wedgeEffectiveLength l) * 2 ^ (x + y) := by
    have hle : wedgeEffectiveLength l ≤ l := Nat.sub_le _ _
    rw [← pow_add, show l - wedgeEffectiveLength l + (x + y) = l from by simp only [x, y, he, Nat.sub_add_cancel hle]]
  have hnorm : normalizedWedgeBenchmark l = normalizedOddWedge x y := by
    unfold normalizedWedgeBenchmark normalizedOddWedge wedgeBenchmark
    push_cast
    rw [hpow]
    field_simp
    rfl
  change x + y = wedgeEffectiveLength l at he
  rw [← hnorm, ← Nat.cast_add, he] at hh
  exact hh

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicCycleBalance.lean =====
section
/-! Normalized odd-cycle facet counts increase with length, and their
successive ratios decrease. These facts give the balanced product maximum. -/

namespace BraunBruegge

noncomputable def oddIndexMass (j : ℕ) : ℝ := ((2 : ℝ) * j + 1) / 2 * centralSignMass (2 * j)

theorem oddIndexMass_nonneg (j : ℕ) : 0 ≤ oddIndexMass j := by
  unfold oddIndexMass
  exact mul_nonneg (by positivity) (centralSignMass_nonneg _)

theorem normalized_oddCycle_index (j : ℕ) :
    (oddCycleFacetNumber (2 * j + 1) : ℝ) / (2 : ℝ) ^ (2 * j + 1) = oddIndexMass j := by
  unfold oddCycleFacetNumber oddIndexMass centralSignMass
  rw [show 2 * j + 1 - 1 = 2 * j by omega, pow_succ]
  push_cast
  ring

theorem centralSignMass_even_succ (j : ℕ) :
    centralSignMass (2 * (j + 1)) = ((2 : ℝ) * j + 1) / (2 * j + 2) * centralSignMass (2 * j) := by
  have h : ((j : ℝ) + 1) * (Nat.centralBinom (j + 1) : ℝ) =
      2 * (2 * (j : ℝ) + 1) * (j.centralBinom : ℝ) := by exact_mod_cast Nat.succ_mul_centralBinom_succ j
  have he : (Nat.centralBinom (j + 1) : ℝ) =
      2 * (2 * (j : ℝ) + 1) * (j.centralBinom : ℝ) / ((j : ℝ) + 1) :=
    (eq_div_iff (by positivity)).mpr (by linear_combination h)
  unfold centralSignMass
  rw [show 2 * (j + 1) / 2 = j + 1 by omega, show 2 * j / 2 = j by omega,
    ← Nat.centralBinom_eq_two_mul_choose, ← Nat.centralBinom_eq_two_mul_choose,
    he, Nat.mul_succ 2 j, pow_add]
  field_simp

theorem oddIndexMass_succ (j : ℕ) :
    oddIndexMass (j + 1) = oddIndexMass j * ((2 : ℝ) * j + 3) / (2 * j + 2) := by
  unfold oddIndexMass
  rw [centralSignMass_even_succ]
  push_cast
  ring

theorem oddIndexMass_monotone : Monotone oddIndexMass := by
  apply monotone_nat_of_le_succ
  intro j
  rw [oddIndexMass_succ]
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [oddIndexMass_nonneg j]

private theorem oddIndexMass_exchange (a b : ℕ) (hab : a + 2 ≤ b) :
    oddIndexMass a * oddIndexMass b ≤ oddIndexMass (a + 1) * oddIndexMass (b - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  rw [Nat.add_sub_cancel, oddIndexMass_succ k, oddIndexMass_succ a]
  have hak : (a : ℝ) ≤ k := by exact_mod_cast (show a ≤ k by omega)
  have hfrac : ((2 : ℝ) * k + 3) / (2 * k + 2) ≤ ((2 : ℝ) * a + 3) / (2 * a + 2) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [hak]
  have hm := mul_le_mul_of_nonneg_left hfrac (mul_nonneg (oddIndexMass_nonneg a) (oddIndexMass_nonneg k))
  linear_combination hm

private theorem oddIndexMass_product_balanced_sorted (a b : ℕ) (hab : a ≤ b) :
    oddIndexMass a * oddIndexMass b ≤ oddIndexMass ((a + b) / 2) * oddIndexMass ((a + b + 1) / 2) := by
  generalize hd : b - a = d
  induction d using Nat.strong_induction_on generalizing a b with
  | h d ih =>
    by_cases hclose : b ≤ a + 1
    · rw [show (a + b) / 2 = a by omega, show (a + b + 1) / 2 = b by omega]
    · have hsorted : a + 1 ≤ b - 1 := by omega
      have hsmall : b - 1 - (a + 1) < d := by omega
      have hIH := ih (b - 1 - (a + 1)) hsmall (a + 1) (b - 1) hsorted rfl
      rw [show a + 1 + (b - 1) = a + b by omega] at hIH
      exact (oddIndexMass_exchange a b (by omega)).trans hIH

theorem oddIndexMass_product_balanced (a b : ℕ) :
    oddIndexMass a * oddIndexMass b ≤ oddIndexMass ((a + b) / 2) * oddIndexMass ((a + b + 1) / 2) := by
  by_cases hab : a ≤ b
  · exact oddIndexMass_product_balanced_sorted a b hab
  · simpa only [mul_comm (oddIndexMass b) (oddIndexMass a), Nat.add_comm b a] using
      oddIndexMass_product_balanced_sorted b a (by omega)

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicCycleProducts.lean =====
section
/-! The balanced odd-cycle wedge dominates every product of two cycle
facet counts with bridges, and its normalized count is nondecreasing. -/

open Real

namespace BraunBruegge

def cycleFacetNumber (m : ℕ) : ℕ := if Even m then m.choose (m / 2) else oddCycleFacetNumber m

theorem cycle_facets_eq_number (m : ℕ) (hm : 3 ≤ m) :
    Nat.card {F // IsFacet (SimpleGraph.cycleGraph m) F} = cycleFacetNumber m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  rcases Nat.even_or_odd (k + 3) with he | ho
  · simpa only [cycleFacetNumber, he, ite_true] using cycle_facet_card_even k he
  · have hn : ¬Even (k + 3) := by
      rintro ⟨a, ha⟩
      obtain ⟨b, hb⟩ := ho
      omega
    simpa only [cycleFacetNumber, hn, ite_false] using cycle_facet_card_odd_as_number k ho

noncomputable def normalizedCycleMass (m : ℕ) : ℝ := (cycleFacetNumber m : ℝ) / 2 ^ m

private theorem normalizedCycleMass_nonneg (m : ℕ) : 0 ≤ normalizedCycleMass m := by
  unfold normalizedCycleMass
  positivity

theorem normalizedCycleMass_le_oddIndex (m : ℕ) (hm : 0 < m) :
    normalizedCycleMass m ≤ oddIndexMass ((m - 1) / 2) := by
  rcases Nat.even_or_odd m with ⟨j, hj⟩ | ho
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have e : m = 2 * (i + 1) := by omega
    have he : Even m := ⟨i + 1, hj⟩
    have hn : (m - 1) / 2 = i := by omega
    unfold normalizedCycleMass cycleFacetNumber
    simp only [he, ite_true, hn]
    change centralSignMass m ≤ oddIndexMass i
    rw [e, centralSignMass_even_succ, oddIndexMass]
    apply mul_le_mul_of_nonneg_right _ (centralSignMass_nonneg _)
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) i]
  · obtain ⟨j, hj⟩ := ho
    have hn : (m - 1) / 2 = j := by omega
    have h : ¬Even m := by rintro ⟨a, ha⟩; omega
    unfold normalizedCycleMass cycleFacetNumber
    simp only [h, ite_false, hn]
    rw [hj]
    exact (normalized_oddCycle_index j).le

private def wedgePairIndexSum (l : ℕ) : ℕ := (wedgeEffectiveLength l - 2) / 2

theorem normalizedWedgeBenchmark_eq_odd_indices (l : ℕ) (hl : 5 ≤ l) :
    normalizedWedgeBenchmark l = 2 * π * oddIndexMass (wedgePairIndexSum l / 2) *
      oddIndexMass ((wedgePairIndexSum l + 1) / 2) := by
  let s := wedgeEffectiveLength l
  let i := wedgePairIndexSum l / 2
  let j := (wedgePairIndexSum l + 1) / 2
  have hs : 4 ≤ s := by dsimp [s, wedgeEffectiveLength]; omega
  have hmod : s % 2 = 0 := by dsimp [s, wedgeEffectiveLength]; omega
  have hle : s ≤ l := Nat.sub_le _ _
  have hx : wedgeLeftLength l = 2 * i + 1 := by dsimp [wedgeLeftLength, i, wedgePairIndexSum]; omega
  have hy : wedgeRightLength l = 2 * j + 1 := by
    rw [wedgeRightLength, hx]
    change s - (2 * i + 1) = 2 * j + 1
    dsimp [i, j, wedgePairIndexSum]
    omega
  have hpow : (2 : ℝ) ^ l = 2 ^ (l - s) * 2 ^ (2 * i + 1) * 2 ^ (2 * j + 1) := by
    rw [← pow_add, ← pow_add]
    congr 1
    dsimp [i, j, wedgePairIndexSum]
    omega
  unfold normalizedWedgeBenchmark wedgeBenchmark
  rw [hx, hy, hpow]
  push_cast
  calc
    _ = 2 * π * ((oddCycleFacetNumber (2 * i + 1) : ℝ) / 2 ^ (2 * i + 1)) *
      ((oddCycleFacetNumber (2 * j + 1) : ℝ) / 2 ^ (2 * j + 1)) := by
      change 2 * π / ((2 : ℝ) ^ (l - s) * _ * _) * ((2 : ℝ) ^ (l - s) * _ * _) = _
      field_simp
    _ = _ := by rw [normalized_oddCycle_index i, normalized_oddCycle_index j]

theorem normalizedWedgeBenchmark_mono {l m : ℕ} (hl : 5 ≤ l) (h : l ≤ m) :
    normalizedWedgeBenchmark l ≤ normalizedWedgeBenchmark m := by
  have hm : 5 ≤ m := hl.trans h
  rw [normalizedWedgeBenchmark_eq_odd_indices l hl, normalizedWedgeBenchmark_eq_odd_indices m hm]
  have he : wedgePairIndexSum l ≤ wedgePairIndexSum m := by unfold wedgePairIndexSum wedgeEffectiveLength; omega
  have hi := oddIndexMass_monotone (show wedgePairIndexSum l / 2 ≤ wedgePairIndexSum m / 2 by omega)
  have hj := oddIndexMass_monotone (show (wedgePairIndexSum l + 1) / 2 ≤ (wedgePairIndexSum m + 1) / 2 by omega)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hi (by positivity)) hj
    (oddIndexMass_nonneg _) (mul_nonneg (by positivity) (oddIndexMass_nonneg _))

theorem wedgeBenchmark_bridge_le (l b : ℕ) (hl : 5 ≤ l) : 2 ^ b * wedgeBenchmark l ≤ wedgeBenchmark (l + b) := by
  have h := normalizedWedgeBenchmark_mono hl (show l ≤ l + b by omega)
  have hp : 0 < 2 * π / (2 : ℝ) ^ (l + b) := by positivity
  have he : (2 * π / (2 : ℝ) ^ (l + b)) * (2 ^ b * (wedgeBenchmark l : ℝ)) = normalizedWedgeBenchmark l := by
    unfold normalizedWedgeBenchmark
    rw [pow_add]
    field_simp
  have hh : (2 * π / (2 : ℝ) ^ (l + b)) * (2 ^ b * (wedgeBenchmark l : ℝ)) ≤
      (2 * π / (2 : ℝ) ^ (l + b)) * (wedgeBenchmark (l + b) : ℝ) := he ▸ h
  have hc : 2 ^ b * (wedgeBenchmark l : ℝ) ≤ (wedgeBenchmark (l + b) : ℝ) := by
    by_contra! hn
    exact (not_lt_of_ge hh) (mul_lt_mul_of_pos_left hn hp)
  exact_mod_cast hc

theorem cycleProducts_le_wedgeBenchmark (x y b : ℕ) (hx : 3 ≤ x) (hy : 3 ≤ y) :
    2 ^ b * cycleFacetNumber x * cycleFacetNumber y ≤ wedgeBenchmark (x + y + b) := by
  let l := x + y + b
  let a := (x - 1) / 2
  let c := (y - 1) / 2
  let n := wedgePairIndexSum l
  have hac : a + c ≤ n := by dsimp [n, a, c, l, wedgePairIndexSum, wedgeEffectiveLength]; omega
  have hprod : normalizedCycleMass x * normalizedCycleMass y ≤ oddIndexMass (n / 2) * oddIndexMass ((n + 1) / 2) := by
    calc
      _ ≤ oddIndexMass a * oddIndexMass c := mul_le_mul
          (normalizedCycleMass_le_oddIndex x (by omega)) (normalizedCycleMass_le_oddIndex y (by omega))
          (normalizedCycleMass_nonneg _) (oddIndexMass_nonneg _)
      _ ≤ oddIndexMass a * oddIndexMass (n - a) :=
        mul_le_mul_of_nonneg_left (oddIndexMass_monotone (by omega)) (oddIndexMass_nonneg _)
      _ ≤ _ := by
        have h := oddIndexMass_product_balanced a (n - a)
        rwa [Nat.add_sub_of_le (show a ≤ n by omega)] at h
  have hNorm : (2 * π / (2 : ℝ) ^ l) * (2 ^ b * (cycleFacetNumber x : ℝ) * (cycleFacetNumber y : ℝ)) ≤
      normalizedWedgeBenchmark l := by
    rw [normalizedWedgeBenchmark_eq_odd_indices l (by omega)]
    have e : (2 * π / (2 : ℝ) ^ l) * (2 ^ b * (cycleFacetNumber x : ℝ) * (cycleFacetNumber y : ℝ)) =
        (2 * π) * (normalizedCycleMass x * normalizedCycleMass y) := by
      unfold normalizedCycleMass
      dsimp [l]
      rw [pow_add, pow_add]
      field_simp
    rw [e]
    calc
      _ ≤ (2 * π) * (oddIndexMass (n / 2) * oddIndexMass ((n + 1) / 2)) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = _ := by dsimp [n]; ring
  have hp : 0 < 2 * π / (2 : ℝ) ^ l := by positivity
  have h : 2 ^ b * (cycleFacetNumber x : ℝ) * (cycleFacetNumber y : ℝ) ≤ (wedgeBenchmark l : ℝ) := by
    by_contra! hn
    exact (not_lt_of_ge hNorm) (mul_lt_mul_of_pos_left hn hp)
  exact_mod_cast h

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicBridgeJoin.lean =====
section
/-! The two sides of a bridge join are joined by a single prescribed edge.
Connectedness of a spanning tight graph factors across that edge. -/

namespace BraunBruegge

variable {V W : Type*}

def bridgeJoin (G : SimpleGraph V) (H : SimpleGraph W) (u : V) (v : W) (present : Prop := True) :
    SimpleGraph (V ⊕ W) where
  Adj
    | .inl a, .inl b => G.Adj a b
    | .inr a, .inr b => H.Adj a b
    | .inl a, .inr b => a = u ∧ b = v ∧ present
    | .inr a, .inl b => b = u ∧ a = v ∧ present
  symm := ⟨by rintro (a | a) (b | b) h; exacts [h.symm, h, h, h.symm]⟩
  loopless := ⟨by rintro (a | a) h; exacts [G.loopless.irrefl a h, H.loopless.irrefl a h]⟩

private theorem reach_under_projection {A : SimpleGraph V} {B : SimpleGraph W} (f : V → W)
    (h : ∀ ⦃x y⦄, A.Adj x y → B.Reachable (f x) (f y)) {x y : V} (r : A.Reachable x y) :
    B.Reachable (f x) (f y) := by
  rw [SimpleGraph.reachable_eq_reflTransGen] at r ⊢
  exact r.lift' f (fun _ _ e => (B.reachable_iff_reflTransGen _ _).mp (h e))

theorem bridgeJoin_connected_iff {G : SimpleGraph V} {H : SimpleGraph W} (u : V) (v : W) (present : Prop) :
    (bridgeJoin G H u v present).Connected ↔ G.Connected ∧ H.Connected ∧ present := by
  let J := bridgeJoin G H u v present
  constructor
  · intro hJ
    have hp : present := by
      by_contra hn
      have hstep {x y : V ⊕ W} (e : J.Adj x y) : x.isLeft = y.isLeft := by
        rcases x with x | x <;> rcases y with y | y
        · rfl
        · exact (hn e.2.2).elim
        · exact (hn e.2.2).elim
        · rfl
      have h := eq_of_reachable Sum.isLeft (fun _ _ e => hstep e) (hJ (.inl u) (.inr v))
      cases h
    let left : V ⊕ W → V := Sum.elim id (fun _ => u)
    let right : V ⊕ W → W := Sum.elim (fun _ => v) id
    have hL {x y : V ⊕ W} (e : J.Adj x y) : G.Reachable (left x) (left y) := by
      rcases x with x | x <;> rcases y with y | y
      · exact SimpleGraph.Adj.reachable e
      · have hx : x = u := e.1
        subst x
        exact SimpleGraph.Reachable.refl _
      · have hy : y = u := e.1
        subst y
        exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Reachable.refl _
    have hR {x y : V ⊕ W} (e : J.Adj x y) : H.Reachable (right x) (right y) := by
      rcases x with x | x <;> rcases y with y | y
      · exact SimpleGraph.Reachable.refl _
      · have hy : y = v := e.2.1
        subst y
        exact SimpleGraph.Reachable.refl _
      · have hx : x = v := e.2.1
        subst x
        exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable e
    let : Nonempty V := ⟨u⟩
    let : Nonempty W := ⟨v⟩
    refine ⟨⟨fun a b => ?_⟩, ⟨fun a b => ?_⟩, hp⟩
    · exact reach_under_projection left (fun _ _ e => hL e) (hJ (.inl a) (.inl b))
    · exact reach_under_projection right (fun _ _ e => hR e) (hJ (.inr a) (.inr b))
  · rintro ⟨hG, hH, hp⟩
    let l : G →g J := ⟨Sum.inl, fun e => e⟩
    let r : H →g J := ⟨Sum.inr, fun e => e⟩
    have he : J.Adj (.inl u) (.inr v) := ⟨rfl, rfl, hp⟩
    have h (z : V ⊕ W) : J.Reachable (.inl u) z := by
      rcases z with z | z
      · exact (hG u z).map l
      · exact he.reachable.trans ((hH v z).map r)
    let : Nonempty (V ⊕ W) := ⟨.inl u⟩
    exact ⟨fun x y => (h x).symm.trans (h y)⟩

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicBridgePartition.lean =====
section
/-! Deleting a bridge in a connected graph gives two induced connected
components. The original graph is isomorphic to their bridge join. -/

open Set SimpleGraph
open scoped Sym2

namespace BraunBruegge

variable {V : Type*} {G : SimpleGraph V} {u v : V}

abbrev bridgeDeletion (G : SimpleGraph V) (u v : V) := G.deleteEdges {s(u, v)}

abbrev bridgeLeft (G : SimpleGraph V) (u v : V) := (bridgeDeletion G u v).connectedComponentMk u
abbrev bridgeRight (G : SimpleGraph V) (u v : V) := (bridgeDeletion G u v).connectedComponentMk v

def bridgeLeftRoot (G : SimpleGraph V) (u v : V) : bridgeLeft G u v := ⟨u, rfl⟩
def bridgeRightRoot (G : SimpleGraph V) (u v : V) : bridgeRight G u v := ⟨v, rfl⟩

private theorem reach_either_among_bridgeDeletion {a b : V} (p : G.Walk a b)
    (ha : (bridgeDeletion G u v).Reachable u a ∨ (bridgeDeletion G u v).Reachable v a) :
    (bridgeDeletion G u v).Reachable u b ∨ (bridgeDeletion G u v).Reachable v b := by
  induction p with
  | nil => exact ha
  | @cons a c b e p ih =>
    apply ih
    by_cases hex : s(a, c) = s(u, v)
    · rcases Sym2.eq_iff.mp hex with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inr (SimpleGraph.Reachable.refl _)
      · exact Or.inl (SimpleGraph.Reachable.refl _)
    · have h : (bridgeDeletion G u v).Adj a c := SimpleGraph.deleteEdges_adj.mpr ⟨e, by simpa using hex⟩
      exact ha.imp (fun r => r.trans h.reachable) (fun r => r.trans h.reachable)

private theorem bridgeComponents_cover (hG : G.Connected) (x : V) :
    x ∈ bridgeLeft G u v ∨ x ∈ bridgeRight G u v := by
  obtain ⟨p⟩ := hG u x
  have h := reach_either_among_bridgeDeletion (u := u) (v := v) p (Or.inl (SimpleGraph.Reachable.refl _))
  exact h.imp (fun r => ConnectedComponent.sound r.symm) (fun r => ConnectedComponent.sound r.symm)

private theorem bridgeComponents_disjoint (h : G.IsBridge s(u, v)) {x : V}
    (h₁ : x ∈ bridgeLeft G u v) (h₂ : x ∈ bridgeRight G u v) : False := by
  exact (isBridge_iff.mp h) (ConnectedComponent.exact (h₁.symm.trans h₂))

noncomputable def bridgePartitionEquiv (hG : G.Connected) (hb : G.IsBridge s(u, v)) :
    (bridgeLeft G u v ⊕ bridgeRight G u v) ≃ V := by
  let f : bridgeLeft G u v ⊕ bridgeRight G u v → V := Sum.elim Subtype.val Subtype.val
  apply Equiv.ofBijective f
  constructor
  · rintro (x | x) (y | y) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · change x.val = y.val at h
      exact (bridgeComponents_disjoint hb x.property (h.symm ▸ y.property)).elim
    · change x.val = y.val at h
      exact (bridgeComponents_disjoint hb y.property (h ▸ x.property)).elim
    · exact congrArg Sum.inr (Subtype.ext h)
  · intro x
    rcases bridgeComponents_cover (u := u) (v := v) hG x with h | h
    · exact ⟨.inl ⟨x, h⟩, rfl⟩
    · exact ⟨.inr ⟨x, h⟩, rfl⟩

private theorem adj_within_bridgeComponent (hb : G.IsBridge s(u, v))
    (C : (bridgeDeletion G u v).ConnectedComponent) (a b : C) : G.Adj a.val b.val ↔ C.toSimpleGraph.Adj a b := by
  change G.Adj a.val b.val ↔ (bridgeDeletion G u v).Adj a.val b.val
  rw [SimpleGraph.deleteEdges_adj]
  refine ⟨fun h => ⟨h, ?_⟩, And.left⟩
  intro he
  have hd : s(a.val, b.val) = s(u, v) := Set.mem_singleton_iff.mp he
  have hr := C.reachable_of_mem_supp a.property b.property
  rcases Sym2.eq_iff.mp hd with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁, h₂] at hr
    exact (isBridge_iff.mp hb) hr
  · rw [h₁, h₂] at hr
    exact (isBridge_iff.mp hb) hr.symm

private theorem adj_across_bridgeComponents (hv : G.Adj u v) (hb : G.IsBridge s(u, v))
    (a : bridgeLeft G u v) (b : bridgeRight G u v) :
    G.Adj a.val b.val ↔ a = bridgeLeftRoot G u v ∧ b = bridgeRightRoot G u v ∧ True := by
  constructor
  · intro he
    have hd : s(a.val, b.val) = s(u, v) := by
      by_contra hn
      have h : (bridgeDeletion G u v).Adj a.val b.val := SimpleGraph.deleteEdges_adj.mpr ⟨he, by simpa using hn⟩
      exact bridgeComponents_disjoint hb ((bridgeLeft G u v).mem_supp_of_adj_mem_supp a.property h) b.property
    rcases Sym2.eq_iff.mp hd with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
    · exact ⟨Subtype.ext h₁, Subtype.ext h₂, trivial⟩
    · exact (bridgeComponents_disjoint hb a.property (h₁.symm ▸ (bridgeRightRoot G u v).property)).elim
  · rintro ⟨rfl, rfl, _⟩
    exact hv

noncomputable def bridgePartitionGraphIso (hG : G.Connected) (hv : G.Adj u v) (hb : G.IsBridge s(u, v)) :
    bridgeJoin (bridgeLeft G u v).toSimpleGraph (bridgeRight G u v).toSimpleGraph
      (bridgeLeftRoot G u v) (bridgeRightRoot G u v) ≃g G where
  toEquiv := bridgePartitionEquiv hG hb
  map_rel_iff' := by
    rintro (a | a) (b | b)
    · exact adj_within_bridgeComponent hb _ a b
    · exact adj_across_bridgeComponents hv hb a b
    · exact ⟨fun h => (adj_across_bridgeComponents hv hb b a).mp h.symm,
        fun h => ((adj_across_bridgeComponents hv hb b a).mpr h).symm⟩
    · exact adj_within_bridgeComponent hb _ a b

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeMinimumAugmenting.lean =====
section
/-! A path between two different uncovered vertices augments an actual
indexed matching. Permuting the right endpoints along the path keeps all
new endpoints disjoint. -/

open Set

namespace BraunBruegge

variable {V M J : Type*}

structure IndexedMatching (G : SimpleGraph V) (M : Type*) where
  endpoints : M ⊕ M ↪ V
  edge : ∀ i : M, G.Adj (endpoints (.inl i)) (endpoints (.inr i))

namespace IndexedMatching

variable {G : SimpleGraph V}

def low (m : IndexedMatching G M) (i : M) : V := m.endpoints (.inl i)

def high (m : IndexedMatching G M) (i : M) : V := m.endpoints (.inr i)

def Unmatched (m : IndexedMatching G M) (u : V) : Prop := u ∉ Set.range m.endpoints

def Arc (m : IndexedMatching G M) (i j : M) : Prop := G.Adj (m.high i) (m.low j)

def IsMaximum [Fintype M] (_m : IndexedMatching G M) : Prop :=
  ∀ (k : ℕ), IndexedMatching G (Fin k) → k ≤ Fintype.card M

def reindex (m : IndexedMatching G M) (e : J ≃ M) : IndexedMatching G J :=
  ⟨(e.sumCongr e).toEmbedding.trans m.endpoints, fun i => m.edge (e i)⟩

theorem low_ne_high (m : IndexedMatching G M) (i j : M) : m.low i ≠ m.high j := by
  intro h
  exact Sum.inl_ne_inr (m.endpoints.injective h)

theorem unmatched_ne_low (m : IndexedMatching G M) {u : V} (hu : m.Unmatched u) (i : M) : u ≠ m.low i :=
  fun h => hu ⟨.inl i, h.symm⟩

theorem unmatched_ne_high (m : IndexedMatching G M) {u : V} (hu : m.Unmatched u) (i : M) : u ≠ m.high i :=
  fun h => hu ⟨.inr i, h.symm⟩

end IndexedMatching

theorem list_simple_path_of_reachable {α : Type*} {r : α → α → Prop} {i j : α}
    (h : Relation.ReflTransGen r i j) :
    ∃ l : List α, l.head? = some i ∧ l.getLast? = some j ∧ l.IsChain r ∧ l.Nodup := by
  classical
  induction h with
  | refl => exact ⟨[i], by simp⟩
  | @tail u v _ he ih =>
    obtain ⟨l, hl, hr, hc, hn⟩ := ih
    by_cases hv : v ∈ l
    · obtain ⟨a, b, rfl, _⟩ := List.eq_append_cons_of_mem hv
      have hp : a ++ [v] <+: a ++ v :: b := ⟨b, by simp [List.append_assoc]⟩
      refine ⟨a ++ [v], ?_, by simp, hc.prefix hp, hp.sublist.nodup hn⟩
      cases a <;> simpa using hl
    · refine ⟨l ++ [v], by simp [hl], by simp, ?_, ?_⟩
      · apply hc.append (by simp)
        intro a ha b hb
        rw [hr] at ha
        simp at ha hb
        subst a
        subst b
        exact he
      · refine List.nodup_append.mpr ⟨hn, by simp, ?_⟩
        intro a ha b hb e
        simp only [List.mem_singleton] at hb
        rw [hb] at e
        exact hv (e ▸ ha)

private def optionEndpoint (f : M → V) (u : V) : Option M → V := fun x => x.elim u f

private theorem optionEndpoint_injective {f : M → V} {u : V} (hf : Function.Injective f)
    (hu : ∀ i, u ≠ f i) : Function.Injective (optionEndpoint f u) := by
  rintro (_ | i) (_ | j) h
  · rfl
  · exact (hu j h).elim
  · exact (hu i h.symm).elim
  · exact congrArg some (hf h)

private theorem augmenting_endpoints_injective {G : SimpleGraph V} (m : IndexedMatching G M)
    {u v : V} (hu : m.Unmatched u) (hv : m.Unmatched v) (hne : u ≠ v) (c : Equiv.Perm (Option M)) :
    Function.Injective (Sum.elim (optionEndpoint m.high u) (optionEndpoint m.low v ∘ c)) := by
  have hhigh : Function.Injective m.high := fun i j h => Sum.inr.inj (m.endpoints.injective h)
  have hlow : Function.Injective m.low := fun i j h => Sum.inl.inj (m.endpoints.injective h)
  have distinct (i j : Option M) : optionEndpoint m.high u i ≠ optionEndpoint m.low v j := by
    cases i with
    | none => cases j with
      | none => exact hne
      | some j => exact m.unmatched_ne_low hu j
    | some i => cases j with
      | none => exact (m.unmatched_ne_high hv i).symm
      | some j => exact (m.low_ne_high j i).symm
  rintro (i | i) (j | j) e
  · exact congrArg Sum.inl (optionEndpoint_injective hhigh (m.unmatched_ne_high hu) e)
  · exact (distinct i (c j) e).elim
  · exact (distinct j (c i) e.symm).elim
  · exact congrArg Sum.inr (c.injective (optionEndpoint_injective hlow (m.unmatched_ne_low hv) e))

private theorem cycle_nodup {α : Type*} {l : List α} (hn : l.Nodup) : (none :: l.map some).Nodup :=
  List.nodup_cons.mpr ⟨by simp, hn.map (fun _ _ e => Option.some.inj e)⟩

private theorem cycle_head {α : Type*} [DecidableEq α] {l : List α} {i : α}
    (hl : l.head? = some i) (hn : l.Nodup) :
    (none :: l.map some).formPerm none = some i := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hl
  exact List.formPerm_apply_head _ _ _ (cycle_nodup hn)

private theorem augmenting_arc {G : SimpleGraph V} [DecidableEq M] (m : IndexedMatching G M)
    {i j : M} {l : List M} (hl : l.head? = some i) (hr : l.getLast? = some j)
    (hchain : l.IsChain m.Arc) (hn : l.Nodup) {u v : V}
    (hstart : G.Adj u (m.low i)) (hfinish : G.Adj (m.high j) v) :
    ∀ k : Option M, G.Adj (optionEndpoint m.high u k)
      (optionEndpoint m.low v ((none :: l.map some).formPerm k)) := by
  intro k
  cases k with
  | none =>
    rw [cycle_head hl hn]
    exact hstart
  | some x =>
    by_cases hx : x ∈ l
    · obtain ⟨n, hlt, rfl⟩ := List.mem_iff_getElem.mp hx
      let t := none :: l.map some
      have ht : t.Nodup := cycle_nodup hn
      have htn : n + 1 < t.length := by simpa [t] using hlt
      have htidx : t[n + 1] = some l[n] := by simp [t]
      have hcycle := List.formPerm_apply_getElem t ht (n + 1) htn
      rw [htidx] at hcycle
      change G.Adj (m.high l[n]) (optionEndpoint m.low v (t.formPerm (some l[n])))
      rw [hcycle]
      by_cases hnext : n + 1 < l.length
      · have hmod : (n + 1 + 1) % t.length = n + 1 + 1 := Nat.mod_eq_of_lt (by simpa [t] using hnext)
        have hidx : t[(n + 1 + 1) % t.length]'(Nat.mod_lt _ (by omega)) = some l[n + 1] := by
          simp only [hmod]
          simp [t]
        rw [hidx]
        exact (List.isChain_iff_getElem.mp hchain) n hnext
      · have hen : n + 1 = l.length := by omega
        have hmod : (n + 1 + 1) % t.length = 0 := by simp [t, hen]
        have hidx : t[(n + 1 + 1) % t.length]'(Nat.mod_lt _ (by omega)) = none := by
          simp only [hmod]
          rfl
        rw [hidx]
        have hlne : l ≠ [] := by intro e; simp [e] at hl
        have hj : l[n] = j := by
          rw [List.getLast?_eq_some_getLast hlne, List.getLast_eq_getElem] at hr
          have he : l.length - 1 = n := by omega
          simpa only [he, Option.some.injEq] using hr
        rw [hj]
        exact hfinish
    · have hnot : some x ∉ none :: l.map some := by simpa using hx
      rw [List.formPerm_apply_of_notMem hnot]
      exact (m.edge x).symm

theorem no_alternating_path_between_unmatched {G : SimpleGraph V} [Fintype M]
    (m : IndexedMatching G M) (hm : m.IsMaximum) {u v : V} (hu : m.Unmatched u) (hv : m.Unmatched v)
    (hne : u ≠ v) {i j : M} (hi : G.Adj u (m.low i)) (hj : G.Adj (m.high j) v) :
    ¬Relation.ReflTransGen m.Arc i j := by
  classical
  intro h
  obtain ⟨l, hl, hr, hc, hn⟩ := list_simple_path_of_reachable h
  let c := (none :: l.map some).formPerm
  let e : Option M ⊕ Option M ↪ V := ⟨Sum.elim (optionEndpoint m.high u) (optionEndpoint m.low v ∘ c),
    augmenting_endpoints_injective m hu hv hne c⟩
  let m' : IndexedMatching G (Option M) := ⟨e, augmenting_arc m hl hr hc hn hi hj⟩
  have hcard := hm _ (m'.reindex (Fintype.equivFin (Option M)).symm)
  simp at hcard

theorem unmatched_independent {G : SimpleGraph V} [Fintype M] (m : IndexedMatching G M)
    (hm : m.IsMaximum) {u v : V} (hu : m.Unmatched u) (hv : m.Unmatched v) : ¬G.Adj u v := by
  classical
  intro he
  let e : Option M ⊕ Option M ↪ V := ⟨Sum.elim (optionEndpoint m.high u)
    (optionEndpoint m.low v ∘ (1 : Equiv.Perm (Option M))),
    augmenting_endpoints_injective m hu hv he.ne 1⟩
  let m' : IndexedMatching G (Option M) := ⟨e, fun i => by
    cases i with
    | none => exact he
    | some i => exact (m.edge i).symm⟩
  have hcard := hm _ (m'.reindex (Fintype.equivFin (Option M)).symm)
  simp at hcard

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeMinimumMatchingModel.lean =====
section
/-! Matching endpoints and uncovered vertices partition the vertex type. -/

open Set

namespace BraunBruegge

variable {V M : Type*} {G : SimpleGraph V}

namespace IndexedMatching

abbrev Uncovered (m : IndexedMatching G M) := {v : V // m.Unmatched v}

noncomputable def endpointsEquiv (m : IndexedMatching G M) : (M ⊕ M) ⊕ m.Uncovered ≃ V := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective m.endpoints m.endpoints.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (fun v => v ∈ Set.range m.endpoints))

@[simp] theorem endpointsEquiv_inl (m : IndexedMatching G M) (i : M ⊕ M) :
    m.endpointsEquiv (.inl i) = m.endpoints i := rfl

@[simp] theorem endpointsEquiv_inr (m : IndexedMatching G M) (v : m.Uncovered) :
    m.endpointsEquiv (.inr v) = v.val := rfl

noncomputable def label (m : IndexedMatching G M) (t : M → ℝ) (u : m.Uncovered → ℝ) : V → ℝ :=
  Sum.elim (Sum.elim t (fun i => t i + 1)) u ∘ m.endpointsEquiv.symm

@[simp] theorem label_low (m : IndexedMatching G M) (t : M → ℝ) (u : m.Uncovered → ℝ) (i : M) :
    m.label t u (m.low i) = t i := by
  rw [low, ← m.endpointsEquiv_inl (.inl i)]
  simp only [label, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]

@[simp] theorem label_high (m : IndexedMatching G M) (t : M → ℝ) (u : m.Uncovered → ℝ) (i : M) :
    m.label t u (m.high i) = t i + 1 := by
  rw [high, ← m.endpointsEquiv_inl (.inr i)]
  simp only [label, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]

@[simp] theorem label_uncovered (m : IndexedMatching G M) (t : M → ℝ) (u : m.Uncovered → ℝ)
    (v : m.Uncovered) : m.label t u v.val = u v := by
  rw [← m.endpointsEquiv_inr v]
  simp only [label, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]

theorem card_eq [Fintype V] [Fintype M] (m : IndexedMatching G M) :
    Fintype.card V = 2 * Fintype.card M + Nat.card m.Uncovered := by
  have h := Nat.card_congr m.endpointsEquiv
  have hv : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  have hm : Nat.card M = Fintype.card M := Nat.card_eq_fintype_card
  simp only [Nat.card_sum, hv, hm] at h
  omega

theorem exists_matched_neighbor [Fintype M] [Nontrivial V] (m : IndexedMatching G M)
    (hm : m.IsMaximum) (hG : G.Connected) (u : m.Uncovered) :
    ∃ v : M ⊕ M, G.Adj u.val (m.endpoints v) := by
  obtain ⟨v, he⟩ := hG.preconnected.exists_adj_of_nontrivial u.val
  have hv : v ∈ Set.range m.endpoints := by
    by_contra! hn
    exact unmatched_independent m hm u.property hn he
  obtain ⟨i, rfl⟩ := hv
  exact ⟨i, he⟩

end IndexedMatching

theorem exists_maximum_matching [Fintype V] (G : SimpleGraph V) :
    ∃ (m : ℕ) (M : IndexedMatching G (Fin m)), M.IsMaximum := by
  classical
  let P (n : ℕ) := Nonempty (IndexedMatching G (Fin n))
  have h0 : P 0 := ⟨⟨⟨fun i => isEmptyElim i, fun i _ _ => isEmptyElim i⟩, fun i => i.elim0⟩⟩
  let m := Nat.findGreatest P (Fintype.card V)
  have hm : P m := Nat.findGreatest_spec (Nat.zero_le _) h0
  obtain ⟨M⟩ := hm
  refine ⟨m, M, ?_⟩
  intro k K
  have hcard := Fintype.card_le_of_injective K.endpoints K.endpoints.injective
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard ⊢
  exact Nat.le_findGreatest (by omega) ⟨K⟩

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeMinimumUncoveredFaces.lean =====
section
/-! Independent tight-face choices for the uncovered vertices of an
oriented maximum matching. -/

open Set

namespace BraunBruegge
namespace IndexedMatching

variable {V M : Type*} {G : SimpleGraph V} (m : IndexedMatching G M)

def Anchored (u : m.Uncovered) : Prop :=
  ∃ i j : M, G.Adj u.val (m.low i) ∧ G.Adj (m.high j) u.val ∧ Relation.ReflTransGen m.Arc i j

private def fromUnanchored (j : M) : Prop :=
  ∃ u : m.Uncovered, ¬m.Anchored u ∧ ∃ i : M, G.Adj u.val (m.low i) ∧ Relation.ReflTransGen m.Arc i j

private theorem fromUnanchored_step {i j : M} (hi : m.fromUnanchored i) (he : m.Arc i j) :
    m.fromUnanchored j := by
  obtain ⟨u, h, k, hk, hr⟩ := hi
  exact ⟨u, h, k, hk, hr.tail he⟩

private theorem fromUnanchored_trans {i j : M} (hi : m.fromUnanchored i)
    (he : Relation.ReflTransGen m.Arc i j) : m.fromUnanchored j := by
  induction he with
  | refl => exact hi
  | tail _ he ih => exact m.fromUnanchored_step ih he

private theorem not_fromUnanchored_of_adj_high [Fintype M] (hm : m.IsMaximum)
    {u : m.Uncovered} {i : M} (h : G.Adj (m.high i) u.val) : ¬m.fromUnanchored i := by
  rintro ⟨v, hv, j, he, hp⟩
  by_cases hc : v = u
  · subst v
    exact hv ⟨j, i, he, h, hp⟩
  · exact no_alternating_path_between_unmatched m hm v.property u.property
      (fun e => hc (Subtype.ext e)) he h hp

private noncomputable def shift (i : M) : ℝ := by
  classical
  exact if m.fromUnanchored i then 1 else 0

private theorem shift_bounds (i : M) : 0 ≤ m.shift i ∧ m.shift i ≤ 1 := by
  unfold shift
  split_ifs <;> norm_num

private theorem shift_mono {i j : M} (h : m.Arc i j) : m.shift i ≤ m.shift j := by
  classical
  by_cases hi : m.fromUnanchored i
  · simp [shift, hi, m.fromUnanchored_step hi h]
  · simpa [shift, hi] using (m.shift_bounds j).1

private theorem shift_high_zero [Fintype M] (hm : m.IsMaximum) {u : m.Uncovered} {i : M}
    (h : G.Adj (m.high i) u.val) : m.shift i = 0 := by
  simp [shift, m.not_fromUnanchored_of_adj_high hm h]

private theorem shift_low_one {u : m.Uncovered} (hu : ¬m.Anchored u) {i : M}
    (h : G.Adj u.val (m.low i)) : m.shift i = 1 := by
  have hreach : m.fromUnanchored i := ⟨u, hu, i, h, Relation.ReflTransGen.refl⟩
  simp [shift, hreach]

private noncomputable def uncoveredLabel (b : m.Uncovered → Bool) (u : m.Uncovered) : ℝ := by
  classical
  exact if b u then (if m.Anchored u then 1 else 2) else 0

private noncomputable def rawLabel (b : m.Uncovered → Bool) : V → ℝ := m.label m.shift (m.uncoveredLabel b)

private theorem rawLabel_matched (b : m.Uncovered → Bool) (s t : M ⊕ M)
    (h : G.Adj (m.endpoints s) (m.endpoints t)) : |m.rawLabel b (m.endpoints s) - m.rawLabel b (m.endpoints t)| ≤ 1 := by
  apply abs_le.mpr
  cases s with
  | inl i =>
    cases t with
    | inl j =>
      change -1 ≤ m.rawLabel b (m.low i) - m.rawLabel b (m.low j) ∧
        m.rawLabel b (m.low i) - m.rawLabel b (m.low j) ≤ 1
      simp only [rawLabel, label_low]
      constructor <;> linarith [(m.shift_bounds i).1, (m.shift_bounds i).2,
        (m.shift_bounds j).1, (m.shift_bounds j).2]
    | inr j =>
      change -1 ≤ m.rawLabel b (m.low i) - m.rawLabel b (m.high j) ∧
        m.rawLabel b (m.low i) - m.rawLabel b (m.high j) ≤ 1
      simp only [rawLabel, label_low, label_high]
      have hmon := m.shift_mono (i := j) (j := i) h.symm
      constructor <;> linarith [(m.shift_bounds i).2, (m.shift_bounds j).1]
  | inr i =>
    cases t with
    | inl j =>
      change -1 ≤ m.rawLabel b (m.high i) - m.rawLabel b (m.low j) ∧
        m.rawLabel b (m.high i) - m.rawLabel b (m.low j) ≤ 1
      simp only [rawLabel, label_low, label_high]
      have hmon := m.shift_mono (i := i) (j := j) h
      constructor <;> linarith [(m.shift_bounds i).1, (m.shift_bounds j).2]
    | inr j =>
      change -1 ≤ m.rawLabel b (m.high i) - m.rawLabel b (m.high j) ∧
        m.rawLabel b (m.high i) - m.rawLabel b (m.high j) ≤ 1
      simp only [rawLabel, label_high]
      constructor <;> linarith [(m.shift_bounds i).1, (m.shift_bounds i).2,
        (m.shift_bounds j).1, (m.shift_bounds j).2]

private theorem rawLabel_uncovered_matched [Fintype M] (hm : m.IsMaximum) (b : m.Uncovered → Bool)
    (u : m.Uncovered) (s : M ⊕ M) (h : G.Adj u.val (m.endpoints s)) :
    |m.rawLabel b u.val - m.rawLabel b (m.endpoints s)| ≤ 1 := by
  classical
  cases s with
  | inl i =>
    change |m.rawLabel b u.val - m.rawLabel b (m.low i)| ≤ 1
    simp only [rawLabel, label_low, label_uncovered]
    by_cases hu : m.Anchored u
    · apply abs_le.mpr
      cases hb : b u <;> simp only [uncoveredLabel, hb, hu, Bool.false_eq_true, ite_false, ite_true] <;>
        constructor <;> linarith [(m.shift_bounds i).1, (m.shift_bounds i).2]
    · rw [m.shift_low_one hu h]
      cases hb : b u <;> norm_num [uncoveredLabel, hb, hu]
  | inr i =>
    change |m.rawLabel b u.val - m.rawLabel b (m.high i)| ≤ 1
    simp only [rawLabel, label_high, label_uncovered, m.shift_high_zero hm h.symm, zero_add]
    by_cases hu : m.Anchored u <;> cases hb : b u <;> norm_num [uncoveredLabel, hb, hu]

private theorem rawLabel_edge_bound [Fintype M] (hm : m.IsMaximum) (b : m.Uncovered → Bool)
    {v w : V} (h : G.Adj v w) : |m.rawLabel b v - m.rawLabel b w| ≤ 1 := by
  obtain ⟨v, rfl⟩ := m.endpointsEquiv.surjective v
  obtain ⟨w, rfl⟩ := m.endpointsEquiv.surjective w
  rcases v with s | u <;> rcases w with t | v
  · simp only [endpointsEquiv_inl] at h ⊢
    exact m.rawLabel_matched b s t h
  · simp only [endpointsEquiv_inl, endpointsEquiv_inr] at h ⊢
    rw [abs_sub_comm]
    exact m.rawLabel_uncovered_matched hm b v s h.symm
  · simp only [endpointsEquiv_inl, endpointsEquiv_inr] at h ⊢
    exact m.rawLabel_uncovered_matched hm b u t h
  · simp only [endpointsEquiv_inr] at h
    exact (unmatched_independent m hm u.property v.property h).elim

def pairEdges : Set (V × V) := Set.range fun i : M => (m.low i, m.high i)

private def onAnchoredPath (i j : M) : Prop :=
  m.Arc i j ∧ ∃ u : m.Uncovered, ∃ a z : M, G.Adj u.val (m.low a) ∧ G.Adj (m.high z) u.val ∧
    Relation.ReflTransGen m.Arc a i ∧ Relation.ReflTransGen m.Arc j z

private def anchorEdges : Set (V × V) :=
  {e | ∃ i j, m.onAnchoredPath i j ∧ e = (m.low j, m.high i)}

private structure AnchorEnds (u : m.Uncovered) where
  start : M
  finish : M
  start_adj : G.Adj u.val (m.low start)
  finish_adj : G.Adj (m.high finish) u.val
  path : Relation.ReflTransGen m.Arc start finish

private noncomputable def chooseAnchorEnds {u : m.Uncovered} (h : m.Anchored u) : m.AnchorEnds u :=
  Classical.choice (by
    obtain ⟨i, j, h₁, h₂, h₃⟩ := h
    exact ⟨⟨i, j, h₁, h₂, h₃⟩⟩)

private theorem zero_shift_at_anchor_start [Fintype M] (hm : m.IsMaximum) {u : m.Uncovered}
    {a z : M} (he : G.Adj (m.high z) u.val) (hp : Relation.ReflTransGen m.Arc a z) : m.shift a = 0 := by
  have hnot : ¬m.fromUnanchored a := fun e =>
    m.not_fromUnanchored_of_adj_high hm he (m.fromUnanchored_trans e hp)
  simp [shift, hnot]

private theorem both_shifts_zero_on_anchor [Fintype M] (hm : m.IsMaximum) {i j : M}
    (h : m.onAnchoredPath i j) : m.shift i = 0 ∧ m.shift j = 0 := by
  obtain ⟨e, u, _, z, _, h₂, _, hp⟩ := h
  exact ⟨m.zero_shift_at_anchor_start hm h₂ ((Relation.ReflTransGen.single e).trans hp),
    m.zero_shift_at_anchor_start hm h₂ hp⟩

private noncomputable def chooseNeighbor [Fintype M] [Nontrivial V]
    (hm : m.IsMaximum) (hG : G.Connected) (u : m.Uncovered) : M ⊕ M :=
  (m.exists_matched_neighbor hm hG u).choose

private theorem chooseNeighbor_adj [Fintype M] [Nontrivial V]
    (hm : m.IsMaximum) (hG : G.Connected) (u : m.Uncovered) :
    G.Adj u.val (m.endpoints (m.chooseNeighbor hm hG u)) :=
  (m.exists_matched_neighbor hm hG u).choose_spec

private theorem neighbor_label_of_unanchored [Fintype M] (hm : m.IsMaximum) {u : m.Uncovered}
    (hu : ¬m.Anchored u) (b : m.Uncovered → Bool) (s : M ⊕ M) (hs : G.Adj u.val (m.endpoints s)) :
    m.rawLabel b (m.endpoints s) = 1 := by
  cases s with
  | inl i =>
    change m.rawLabel b (m.low i) = 1
    simp only [rawLabel, label_low, m.shift_low_one hu hs]
  | inr i =>
    change m.rawLabel b (m.high i) = 1
    simp only [rawLabel, label_high, m.shift_high_zero hm hs.symm, zero_add]

private noncomputable def selectedEdge [Fintype M] [Nontrivial V] (hm : m.IsMaximum) (hG : G.Connected)
    (b : m.Uncovered → Bool) (u : m.Uncovered) : V × V := by
  classical
  exact if hu : m.Anchored u then
    let d := m.chooseAnchorEnds hu
    if b u then (m.low d.start, u.val) else (u.val, m.high d.finish)
  else
    let w := m.endpoints (m.chooseNeighbor hm hG u)
    if b u then (w, u.val) else (u.val, w)

private theorem selectedEdge_adj [Fintype M] [Nontrivial V] (hm : m.IsMaximum) (hG : G.Connected)
    (b : m.Uncovered → Bool) (u : m.Uncovered) :
    G.Adj (m.selectedEdge hm hG b u).1 (m.selectedEdge hm hG b u).2 := by
  classical
  by_cases hu : m.Anchored u
  · cases hbit : b u
    · simpa [selectedEdge, hu, hbit] using (m.chooseAnchorEnds hu).finish_adj.symm
    · simpa [selectedEdge, hu, hbit] using (m.chooseAnchorEnds hu).start_adj.symm
  · cases hbit : b u
    · simpa [selectedEdge, hu, hbit] using m.chooseNeighbor_adj hm hG u
    · simpa [selectedEdge, hu, hbit] using (m.chooseNeighbor_adj hm hG u).symm

private theorem selectedEdge_tight [Fintype M] [Nontrivial V] (hm : m.IsMaximum) (hG : G.Connected)
    (b : m.Uncovered → Bool) (u : m.Uncovered) :
    m.rawLabel b (m.selectedEdge hm hG b u).2 - m.rawLabel b (m.selectedEdge hm hG b u).1 = 1 := by
  classical
  by_cases hu : m.Anchored u
  · let d := m.chooseAnchorEnds hu
    have hstart := m.zero_shift_at_anchor_start hm d.finish_adj d.path
    have hfinish := m.shift_high_zero hm d.finish_adj
    cases hb : b u
    · simp [selectedEdge, hu, hb, rawLabel, uncoveredLabel, hfinish, d]
    · simp [selectedEdge, hu, hb, rawLabel, uncoveredLabel, hstart, d]
  · have h := m.neighbor_label_of_unanchored hm hu b _ (m.chooseNeighbor_adj hm hG u)
    cases hb : b u
    · simp only [selectedEdge, hu, dite_false, hb, Bool.false_eq_true, ite_false, h]
      norm_num [rawLabel, uncoveredLabel, hu, hb]
    · simp only [selectedEdge, hu, dite_false, hb, ite_true, h]
      norm_num [rawLabel, uncoveredLabel, hu, hb]

def uncoveredEdges [Fintype M] [Nontrivial V] (hm : m.IsMaximum) (hG : G.Connected)
    (b : m.Uncovered → Bool) : Set (V × V) := (m.pairEdges ∪ m.anchorEdges) ∪ Set.range (m.selectedEdge hm hG b)

theorem uncoveredEdges_adj [Fintype M] [Nontrivial V] (hm : m.IsMaximum) (hG : G.Connected)
    (b : m.Uncovered → Bool) : ∀ uv ∈ m.uncoveredEdges hm hG b, G.Adj uv.1 uv.2 := by
  rintro uv ((⟨i, rfl⟩ | ⟨i, j, h, rfl⟩) | ⟨u, rfl⟩)
  · exact m.edge i
  · exact h.1.symm
  · exact m.selectedEdge_adj hm hG b u

theorem uncoveredFace_nonempty [Fintype M] [Nontrivial V] (hm : m.IsMaximum) (hG : G.Connected)
    (root : V) (b : m.Uncovered → Bool) : (orientedEdgeFace G root (m.uncoveredEdges hm hG b)).Nonempty := by
  let f (v : V) := m.rawLabel b v - m.rawLabel b root
  have hdiff (u v : V) : f u - f v = m.rawLabel b u - m.rawLabel b v := by unfold f; ring
  refine ⟨f, ⟨by simp [f], ?_⟩, ?_⟩
  · intro u v he
    rw [hdiff]
    exact m.rawLabel_edge_bound hm b he
  · rintro uv ((⟨i, rfl⟩ | ⟨i, j, h, rfl⟩) | ⟨u, rfl⟩)
    · rw [hdiff]
      simp [rawLabel]
    · rw [hdiff]
      have hs := m.both_shifts_zero_on_anchor hm h
      simp [rawLabel, hs.1, hs.2]
    · rw [hdiff]
      exact m.selectedEdge_tight hm hG b u

theorem pair_edges_tight_of_mem_uncoveredFace [Fintype M] [Nontrivial V]
    (hm : m.IsMaximum) (hG : G.Connected) {root : V} {b : m.Uncovered → Bool} {f : V → ℝ}
    (hf : f ∈ orientedEdgeFace G root (m.uncoveredEdges hm hG b)) (i : M) :
    f (m.high i) - f (m.low i) = 1 :=
  hf.2 _ (Or.inl (Or.inl ⟨i, rfl⟩))

private theorem lows_eq_of_anchor [Fintype M] [Nontrivial V]
    (hm : m.IsMaximum) (hG : G.Connected) {root : V} {b : m.Uncovered → Bool} {f : V → ℝ}
    (hf : f ∈ orientedEdgeFace G root (m.uncoveredEdges hm hG b)) {u : m.Uncovered} (d : m.AnchorEnds u) :
    f (m.low d.start) = f (m.low d.finish) := by
  suffices ∀ k, Relation.ReflTransGen m.Arc d.start k → Relation.ReflTransGen m.Arc k d.finish →
      f (m.low d.start) = f (m.low k) from this _ d.path .refl
  intro k hpath
  induction hpath with
  | refl => intro _; rfl
  | @tail i j p e ih =>
    intro htail
    have he : m.onAnchoredPath i j := ⟨e, u, d.start, d.finish, d.start_adj, d.finish_adj, p, htail⟩
    have h1 : f (m.high i) - f (m.low j) = 1 := hf.2 _ (Or.inl (Or.inr ⟨i, j, he, rfl⟩))
    have h2 := m.pair_edges_tight_of_mem_uncoveredFace hm hG hf i
    exact (ih ((Relation.ReflTransGen.single e).trans htail)).trans (by linarith)

theorem uncoveredFaces_disjoint [Fintype M] [Nontrivial V]
    (hm : m.IsMaximum) (hG : G.Connected) {root : V} {b c : m.Uncovered → Bool} {f : V → ℝ}
    (hf : f ∈ orientedEdgeFace G root (m.uncoveredEdges hm hG b))
    (hg : f ∈ orientedEdgeFace G root (m.uncoveredEdges hm hG c)) : b = c := by
  classical
  funext u
  have ha := hf.2 (m.selectedEdge hm hG b u) (Or.inr ⟨u, rfl⟩)
  have hb := hg.2 (m.selectedEdge hm hG c u) (Or.inr ⟨u, rfl⟩)
  by_cases hu : m.Anchored u
  · let d := m.chooseAnchorEnds hu
    have he := m.lows_eq_of_anchor hm hG hf d
    have h := m.pair_edges_tight_of_mem_uncoveredFace hm hG hf d.finish
    simp only [d] at he h
    cases hbit : b u <;> cases hbit' : c u <;>
      simp [selectedEdge, hu, hbit, hbit'] at ha hb ⊢ <;> linarith
  · cases hbit : b u <;> cases hbit' : c u <;>
      simp [selectedEdge, hu, hbit, hbit'] at ha hb ⊢ <;> linarith

theorem exists_vertex_with_uncovered_choices [Fintype V] [Fintype M] [Nontrivial V]
    (hm : m.IsMaximum) (hG : G.Connected) (root : V) (b : m.Uncovered → Bool) :
    ∃ f ∈ orientedEdgeFace G root (m.uncoveredEdges hm hG b), f ∈ (polar G root).extremePoints ℝ :=
  exists_polar_vertex_of_nonempty_orientedEdgeFace hG root _ (m.uncoveredEdges_adj hm hG b)
    (m.uncoveredFace_nonempty hm hG root b)

end IndexedMatching
end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeMinimumBipartite.lean =====
section
/-! For bipartite graphs every edge is tight at a normalized polar
vertex. This is the parity input for the equality case. -/

namespace BraunBruegge

variable {V : Type*} [Fintype V]

theorem tightGraph_eq_of_bipartition {G : SimpleGraph V} {root : V}
    (color : V → Bool) (hcolor : ∀ ⦃u v⦄, G.Adj u v → color u ≠ color v)
    {f : V → ℝ} (hf : f ∈ (polar G root).extremePoints ℝ) : tightGraph G f = G := by
  classical
  obtain ⟨hmem, hconnected⟩ := mem_extreme_polar_iff.mp hf
  choose z hz using int_label_of_mem_extreme_polar hf
  let parity (v : V) : ℤ := (z v + (if color v then 1 else 0)) % 2
  have hzedge {u v : V} (h : (tightGraph G f).Adj u v) : z u - z v = 1 ∨ z u - z v = -1 := by
    have he : |f u - f v| = 1 := h.2
    rw [hz u, hz v] at he
    by_cases hp : (0 : ℝ) ≤ (z u : ℝ) - z v
    · left
      rw [abs_of_nonneg hp] at he
      exact_mod_cast he
    · right
      rw [abs_of_neg (lt_of_not_ge hp)] at he
      have he' : (z u : ℝ) - z v = -1 := by linarith
      exact_mod_cast he'
  have hstep {u v : V} (he : (tightGraph G f).Adj u v) : parity u = parity v := by
    have hne := hcolor he.1
    have hdiff := hzedge he
    cases hu : color u <;> cases hv : color v <;> simp [hu, hv, parity] at hne ⊢ <;> omega
  ext u v
  constructor
  · exact fun h => h.1
  · intro he
    have hs := eq_of_reachable (G := tightGraph G f) parity (fun _ _ h => hstep h) (hconnected u v)
    have hne := hcolor he
    have hneq : z u ≠ z v := by
      intro heq
      cases hu : color u <;> cases hv : color v <;> simp [hu, hv, parity, heq] at hne hs <;> omega
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hmem.2 he)
    rw [hz u, hz v] at hlo hhi
    have hlo' : (-1 : ℤ) ≤ z u - z v := by exact_mod_cast hlo
    have hhi' : z u - z v ≤ 1 := by exact_mod_cast hhi
    have hd : z u - z v = 1 ∨ z u - z v = -1 := by omega
    refine ⟨he, ?_⟩
    rw [hz u, hz v, ← Int.cast_sub]
    rcases hd with h | h <;> rw [h] <;> norm_num

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeMinimumCompleteBipartite.lean =====
section
/-! Exact normalized polar-vertex count for the actual complete bipartite
graph, with one vertex of the left part fixed at zero. -/

namespace BraunBruegge

variable {L R : Type*} [Fintype L] [Fintype R] [Nonempty R]

private abbrev complete := completeBipartiteGraph L R

omit [Fintype L] [Fintype R] [Nonempty R] in
private theorem cross_edge (l : L) (r : R) : (complete (L := L) (R := R)).Adj (.inl l) (.inr r) := by
  simp [complete, completeBipartiteGraph]

omit [Fintype L] [Fintype R] in
theorem complete_bipartite_connected (root : L) : (completeBipartiteGraph L R).Connected := by
  obtain ⟨r⟩ := (inferInstance : Nonempty R)
  have ha (x : L ⊕ R) : (complete (L := L) (R := R)).Reachable (.inl root) x := by
    cases x with
    | inl l => exact (cross_edge root r).reachable.trans (cross_edge l r).reachable.symm
    | inr s => exact (cross_edge root s).reachable
  have : Nonempty (L ⊕ R) := ⟨.inl root⟩
  exact { preconnected := fun u v => (ha u).symm.trans (ha v) }

private theorem complete_extreme_iff (root : L) (f : L ⊕ R → ℝ) :
    f ∈ (polar complete (.inl root)).extremePoints ℝ ↔
      f (.inl root) = 0 ∧ ∀ l : L, ∀ r : R, |f (.inl l) - f (.inr r)| = 1 := by
  constructor
  · intro h
    have he := tightGraph_eq_of_bipartition Sum.isLeft (f := f) (by
      intro u v h
      cases u <;> cases v <;> simp [complete, completeBipartiteGraph] at h ⊢) h
    refine ⟨h.1.1, fun l r => ?_⟩
    have ht : (tightGraph complete f).Adj (.inl l) (.inr r) := he.symm ▸ cross_edge l r
    exact ht.2
  · rintro ⟨h0, h⟩
    have ht : tightGraph complete f = complete := by
      ext u v
      constructor
      · exact fun he => he.1
      · intro he
        refine ⟨he, ?_⟩
        cases u <;> cases v <;> simp [complete, completeBipartiteGraph] at he
        · exact h _ _
        · rw [abs_sub_comm]
          exact h _ _
    apply mem_extreme_polar_iff.mpr
    refine ⟨⟨h0, ?_⟩, ht.symm ▸ complete_bipartite_connected root⟩
    intro u v huv
    have h' : (tightGraph complete f).Adj u v := ht.symm ▸ huv
    exact h'.2.le

private def mixed {R : Type*} (b : R → Bool) : Prop :=
  ∃ r₀, b r₀ = false ∧ ∃ r₁, b r₁ = true

private theorem flags_eq_of_not_mixed {R : Type*} {b : R → Bool} (h : ¬mixed b) (r s : R) : b r = b s := by
  cases hr : b r <;> cases hs : b s
  · rfl
  · exact (h ⟨r, hr, s, hs⟩).elim
  · exact (h ⟨s, hs, r, hr⟩).elim
  · rfl

private noncomputable def sign (b : Bool) : ℝ := if b then 1 else -1

private theorem sign_injective : Function.Injective sign := by
  intro x y h
  cases x <;> cases y <;> first | rfl | norm_num [sign] at h

private theorem sign_ne_zero (b : Bool) : sign b ≠ 0 := by cases b <;> norm_num [sign]

private theorem eq_sign_of_abs_eq {x : ℝ} (hx : |x| = 1) : x = sign (decide (0 < x)) := by
  by_cases hp : 0 < x
  · rw [abs_of_pos hp] at hx
    simp [sign, hx]
  · rw [abs_of_nonpos (le_of_not_gt hp)] at hx
    simp [sign, hp]
    linarith

private abbrev Parameters (L R : Type*) := (L → Bool) ⊕ {b : R → Bool // mixed b}

private noncomputable def label [DecidableEq L] (root : L) (p : Parameters L R) : L ⊕ R → ℝ :=
  match p with
  | .inl b => Sum.elim (fun l => if l ≠ root ∧ b l then 2 * sign (b root) else 0) (fun _ => sign (b root))
  | .inr b => Sum.elim (fun _ => 0) (fun r => sign (b.val r))

private theorem label_extreme [DecidableEq L] (root : L) (p : Parameters L R) :
    label root p ∈ (polar complete (.inl root)).extremePoints ℝ := by
  apply (complete_extreme_iff root _).mpr
  cases p with
  | inl b =>
    refine ⟨by simp [label], ?_⟩
    intro l r
    by_cases h : l ≠ root ∧ b l
    · cases he : b root <;> norm_num [label, h, he, sign]
    · cases he : b root <;> norm_num [label, h, he, sign]
  | inr b =>
    refine ⟨rfl, fun l r => ?_⟩
    cases he : b.val r <;> norm_num [label, he, sign]

omit [Fintype L] [Fintype R] in
private theorem label_injective [DecidableEq L] (root : L) : Function.Injective (label (R := R) root) := by
  obtain ⟨r⟩ := (inferInstance : Nonempty R)
  have impossible {b : L → Bool} {c : {x : R → Bool // mixed x}}
      (h : label root (.inl b) = label root (.inr c)) : False := by
    obtain ⟨r₀, h₀, r₁, h₁⟩ := c.property
    have e (s : R) : b root = c.val s := sign_injective (congrFun h (.inr s))
    have h0 := e r₀
    have h1 := e r₁
    simp only [h₀, h₁] at h0 h1
    rw [h0] at h1
    contradiction
  rintro (b | b) (c | c) h
  · have hh : b root = c root := sign_injective (congrFun h (.inr r))
    congr 1
    funext l
    by_cases hl : l = root
    · simpa [hl] using hh
    · have he : (if b l then 2 * sign (c root) else 0) =
          (if c l then 2 * sign (c root) else 0) := by
        simpa [label, hl, hh] using congrFun h (.inl l)
      cases hb : b l <;> cases hc : c l <;> simp [hb, hc, sign_ne_zero] at he ⊢
  · exact (impossible h).elim
  · exact (impossible h.symm).elim
  · apply congrArg Sum.inr
    apply Subtype.ext
    funext r
    exact sign_injective (congrFun h (.inr r))

private theorem label_surjective [DecidableEq L] (root : L) (f : L ⊕ R → ℝ)
    (hf : f ∈ (polar complete (.inl root)).extremePoints ℝ) :
    ∃ p : Parameters L R, label root p = f := by
  obtain ⟨r⟩ := (inferInstance : Nonempty R)
  obtain ⟨hroot, hcross⟩ := (complete_extreme_iff root f).mp hf
  let b (s : R) : Bool := decide (0 < f (.inr s))
  have hr (s : R) : f (.inr s) = sign (b s) := by
    have he := hcross root s
    rw [hroot, zero_sub, abs_neg] at he
    exact eq_sign_of_abs_eq he
  by_cases hm : mixed b
  · refine ⟨.inr ⟨b, hm⟩, ?_⟩
    obtain ⟨r₀, h₀, r₁, h₁⟩ := hm
    funext v
    cases v with
    | inr s => exact (hr s).symm
    | inl l =>
      have h0 := hcross l r₀
      have h1 := hcross l r₁
      rw [hr r₀, h₀] at h0
      rw [hr r₁, h₁] at h1
      simp only [sign, Bool.false_eq_true, ite_false, ite_true] at h0 h1
      change 0 = f (.inl l)
      linarith [(abs_le.mp h0.le).2, (abs_le.mp h1.le).1]
  · let c (l : L) : Bool := if l = root then b r else decide (f (.inl l) ≠ 0)
    have hc : c root = b r := by simp [c]
    refine ⟨.inl c, ?_⟩
    funext v
    cases v with
    | inr s =>
      change sign (c root) = f (.inr s)
      rw [hc, hr, flags_eq_of_not_mixed hm s r]
    | inl l =>
      by_cases hl : l = root
      · simp [label, hl, hroot]
      · have hx := hcross l r
        rw [hr] at hx
        have he : f (.inl l) = 0 ∨ f (.inl l) = 2 * sign (b r) := by
          have hh : f (.inl l) - sign (b r) = 1 ∨ f (.inl l) - sign (b r) = -1 := by
            by_cases h : 0 ≤ f (.inl l) - sign (b r)
            · left; rwa [abs_of_nonneg h] at hx
            · right; rw [abs_of_neg (lt_of_not_ge h)] at hx; linarith
          cases hb : b r <;> simp [hb, sign] at hh ⊢ <;>
            rcases hh with h | h <;> first | (left; linarith) | (right; linarith)
        rcases he with h0 | h2
        · simp [label, c, hl, h0]
        · simp [label, c, hl, h2, sign_ne_zero]

private noncomputable def constantFlagsEquiv (r : R) : {b : R → Bool // ¬mixed b} ≃ Bool where
  toFun b := b.val r
  invFun b := ⟨fun _ => b, by rintro ⟨_, h₀, _, h₁⟩; rw [h₀] at h₁; contradiction⟩
  left_inv b := Subtype.ext (funext fun s => flags_eq_of_not_mixed b.property r s)
  right_inv _ := rfl

private theorem card_mixed_add_two : Nat.card {b : R → Bool // mixed b} + 2 = 2 ^ Fintype.card R := by
  classical
  obtain ⟨r⟩ := (inferInstance : Nonempty R)
  have h := Nat.card_congr ((Equiv.sumCompl (mixed (R := R))).symm.trans
    (Equiv.sumCongr (Equiv.refl _) (constantFlagsEquiv r)))
  simpa [Nat.card_sum, Nat.card_eq_fintype_card, Fintype.card_fun] using h.symm

theorem finite_complete_bipartite_polar_vertices (root : L) :
    Finite ((polar (completeBipartiteGraph L R) (.inl root)).extremePoints ℝ) := by
  classical
  let f (p : Parameters L R) : ((polar complete (.inl root)).extremePoints ℝ) := ⟨label root p, label_extreme root p⟩
  exact Finite.of_surjective f fun q => by
    obtain ⟨p, hp⟩ := label_surjective root q.val q.property
    exact ⟨p, Subtype.ext hp⟩

/-- The complete bipartite polar has exactly `2^a + 2^b - 2` vertices. -/
theorem card_complete_bipartite_polar_vertices (root : L) :
    Nat.card ((polar (completeBipartiteGraph L R) (.inl root)).extremePoints ℝ) =
      2 ^ Fintype.card L + 2 ^ Fintype.card R - 2 := by
  classical
  let f (p : Parameters L R) : ((polar complete (.inl root)).extremePoints ℝ) := ⟨label root p, label_extreme root p⟩
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ h => label_injective root (congrArg Subtype.val h), ?_⟩
    intro q
    obtain ⟨p, hp⟩ := label_surjective root q.val q.property
    exact ⟨p, Subtype.ext hp⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  change Nat.card ((L → Bool) ⊕ {b : R → Bool // mixed b}) = _
  rw [Nat.card_sum]
  have h := card_mixed_add_two (R := R)
  have hL : Nat.card (L → Bool) = 2 ^ Fintype.card L := by simp [Nat.card_eq_fintype_card]
  omega

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeMinimumBipartiteFacets.lean =====
section
/-! Facet counts for complete bipartite graphs, and the basic bound from
distinct orientations of an arbitrary matching. -/

namespace BraunBruegge

theorem card_complete_bipartite_facets {L R : Type*} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] [Nonempty R] (root : L) :
    Nat.card {F // IsFacet (completeBipartiteGraph L R) F} = 2 ^ Fintype.card L + 2 ^ Fintype.card R - 2 := by
  have : Nontrivial (L ⊕ R) := by
    obtain ⟨r⟩ := (inferInstance : Nonempty R)
    exact ⟨⟨.inl root, .inr r, Sum.inl_ne_inr⟩⟩
  rw [← Nat.card_congr (polarVerticesEquivFacets (complete_bipartite_connected root) (.inl root))]
  exact card_complete_bipartite_polar_vertices root

theorem pow_card_matching_le_facets {V M : Type*} [Fintype V] [Fintype M] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) (root : V) (m : M ⊕ M ↪ V)
    (hm : ∀ i : M, G.Adj (m (.inl i)) (m (.inr i))) :
    2 ^ Fintype.card M ≤ Nat.card {F // IsFacet G F} := by
  rw [← Nat.card_congr (polarVerticesEquivFacets hG root)]
  exact pow_card_matching_le_polar_vertices hG root m hm

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeMinimumBipartiteComparison.lean =====
section
/-! Every connected bipartite graph has at least the facet count of its
complete bipartite supergraph. A missing cross-edge gives a new facet via
the distance potential. -/

namespace BraunBruegge

variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] [Nonempty R]

private abbrev K := completeBipartiteGraph L R

private def parityColor (v : L ⊕ R) : ℕ := if v.isLeft then 1 else 0

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] [Nonempty R] in
private theorem adjacent_color_ne {u v : L ⊕ R} (h : (K (L := L) (R := R)).Adj u v) :
    parityColor u ≠ parityColor v := by
  cases u <;> cases v <;> simp [K, completeBipartiteGraph, parityColor] at h ⊢

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] [Nonempty R] in
private theorem walk_color_parity {G : SimpleGraph (L ⊕ R)} (hK : G ≤ K) {u v : L ⊕ R}
    (p : G.Walk u v) : (p.length + parityColor u) % 2 = parityColor v := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.length_nil, zero_add]
    unfold parityColor
    split_ifs <;> decide
  | @cons u w v e p ih =>
    have hn := adjacent_color_ne (hK e)
    rw [SimpleGraph.Walk.length_cons]
    cases u <;> cases w <;> simp [parityColor] at hn ih ⊢ <;> omega

private noncomputable def distancePotential (G : SimpleGraph (L ⊕ R)) (a root : L ⊕ R) (v : L ⊕ R) : ℝ :=
  (G.dist a v : ℝ) - G.dist a root

omit [DecidableEq L] [DecidableEq R] [Nonempty R] in
private theorem distancePotential_vertex {G : SimpleGraph (L ⊕ R)} (hG : G.Connected) (hK : G ≤ K)
    (a root : L ⊕ R) : distancePotential G a root ∈ (polar G root).extremePoints ℝ := by
  have parity (v : L ⊕ R) : (G.dist a v + parityColor a) % 2 = parityColor v := by
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist a v
    exact hp ▸ walk_color_parity hK p
  have tight {u v : L ⊕ R} (e : G.Adj u v) :
      |distancePotential G a root u - distancePotential G a root v| = 1 := by
    have h₁ : G.dist a u ≤ G.dist a v + 1 := by
      simpa [(SimpleGraph.dist_eq_one_iff_adj).mpr e.symm] using
        (hG.dist_triangle (u := a) (v := v) (w := u))
    have h₂ : G.dist a v ≤ G.dist a u + 1 := by
      simpa [(SimpleGraph.dist_eq_one_iff_adj).mpr e] using
        (hG.dist_triangle (u := a) (v := u) (w := v))
    have hne : G.dist a u ≠ G.dist a v := by
      intro he
      have h := parity u
      rw [he, parity v] at h
      exact adjacent_color_ne (hK e) h.symm
    have hd : G.dist a u = G.dist a v + 1 ∨ G.dist a v = G.dist a u + 1 := by omega
    have he : distancePotential G a root u - distancePotential G a root v =
        (G.dist a u : ℝ) - (G.dist a v : ℝ) := by unfold distancePotential; ring
    rw [he]
    rcases hd with h | h
    · rw [h, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
      norm_num
    · rw [h, Nat.cast_add, Nat.cast_one]
      have eq : (G.dist a u : ℝ) - ((G.dist a u : ℝ) + 1) = -1 := by ring
      rw [eq, abs_neg, abs_one]
  have ht : tightGraph G (distancePotential G a root) = G := by
    ext u v
    exact ⟨fun h => h.1, fun e => ⟨e, tight e⟩⟩
  exact mem_extreme_polar_iff.mpr ⟨⟨by simp [distancePotential], fun _ _ h => (tight h).le⟩, ht.symm ▸ hG⟩

private def includeVertex {G : SimpleGraph (L ⊕ R)} (hG : G.Connected) (hK : G ≤ K) (root : L) :
    (polar (K (L := L) (R := R)) (.inl root)).extremePoints ℝ ↪ (polar G (.inl root)).extremePoints ℝ where
  toFun f := ⟨f.val, by
    have ht := tightGraph_eq_of_bipartition Sum.isLeft
      (by intro u v h; cases u <;> cases v <;> simp [K, completeBipartiteGraph] at h ⊢) f.property
    have h : ∀ ⦃u v⦄, G.Adj u v → |f.val u - f.val v| = 1 := by
      intro u v e
      have he : (tightGraph K f.val).Adj u v := ht.symm ▸ hK e
      exact he.2
    have eq : tightGraph G f.val = G := by
      ext u v
      exact ⟨fun he => he.1, fun e => ⟨e, h e⟩⟩
    exact mem_extreme_polar_iff.mpr ⟨⟨f.property.1.1, fun _ _ e => (h e).le⟩, eq.symm ▸ hG⟩⟩
  inj' := fun _ _ e => Subtype.ext (congrArg
    (fun q : (polar G (.inl root)).extremePoints ℝ => q.val) e)

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] in
private theorem nontrivial_sum (root : L) : Nontrivial (L ⊕ R) := by
  obtain ⟨r⟩ := (inferInstance : Nonempty R)
  exact ⟨⟨.inl root, .inr r, Sum.inl_ne_inr⟩⟩

theorem complete_bipartite_facets_le {G : SimpleGraph (L ⊕ R)} (hG : G.Connected) (hK : G ≤ K)
    (root : L) : 2 ^ Fintype.card L + 2 ^ Fintype.card R - 2 ≤ Nat.card {F // IsFacet G F} := by
  have := nontrivial_sum (R := R) root
  have := finite_polar_vertices hG (.inl root)
  rw [← card_complete_bipartite_polar_vertices (R := R) root,
    ← Nat.card_congr (polarVerticesEquivFacets hG (.inl root))]
  exact Nat.card_le_card_of_injective _ (includeVertex hG hK root).injective

theorem complete_bipartite_facets_lt {G : SimpleGraph (L ⊕ R)} (hG : G.Connected) (hK : G ≤ K)
    (hne : G ≠ K) (root : L) : 2 ^ Fintype.card L + 2 ^ Fintype.card R - 2 < Nat.card {F // IsFacet G F} := by
  classical
  have := nontrivial_sum (R := R) root
  have := finite_polar_vertices hG (.inl root)
  have := finite_complete_bipartite_polar_vertices (R := R) root
  have hmissing : ∃ u v, (K (L := L) (R := R)).Adj u v ∧ ¬G.Adj u v := by
    by_contra! h
    exact hne (le_antisymm hK h)
  obtain ⟨u, v, e, hm⟩ := hmissing
  let p : (polar G (.inl root)).extremePoints ℝ :=
    ⟨distancePotential G u (.inl root), distancePotential_vertex hG hK u (.inl root)⟩
  have hp (f : (polar (K (L := L) (R := R)) (.inl root)).extremePoints ℝ) :
      includeVertex hG hK root f ≠ p := by
    intro he
    have eq : f.val = distancePotential G u (.inl root) := congrArg Subtype.val he
    have hdist := hG.one_lt_dist_of_ne_of_not_adj e.ne hm
    have hbound := f.property.1.2 e.symm
    rw [eq] at hbound
    have hh : distancePotential G u (.inl root) v - distancePotential G u (.inl root) u =
        (G.dist u v : ℝ) := by simp [distancePotential]
    rw [hh, abs_of_nonneg (by positivity)] at hbound
    exact (not_le_of_gt hdist) (by exact_mod_cast hbound)
  let : Fintype ((polar (K (L := L) (R := R)) (.inl root)).extremePoints ℝ) := Fintype.ofFinite _
  let : Fintype ((polar G (.inl root)).extremePoints ℝ) := Fintype.ofFinite _
  have hcard := Fintype.card_lt_of_injective_of_notMem (includeVertex hG hK root)
    (includeVertex hG hK root).injective (b := p) (by rintro ⟨f, hf⟩; exact hp f hf)
  rw [← card_complete_bipartite_polar_vertices (R := R) root,
    ← Nat.card_congr (polarVerticesEquivFacets hG (.inl root))]
  simpa [Nat.card_eq_fintype_card] using hcard

private def balancedPowerSum (n : ℕ) : ℕ := 2 ^ (n / 2) + 2 ^ ((n + 1) / 2)

private theorem balanced_powers_sorted (a b : ℕ) (hab : a ≤ b) :
    balancedPowerSum (a + b) ≤ 2 ^ a + 2 ^ b ∧
      (balancedPowerSum (a + b) = 2 ^ a + 2 ^ b ↔ b ≤ a + 1) := by
  generalize hd : b - a = d
  induction d using Nat.strong_induction_on generalizing a b with
  | h d ih =>
    by_cases hclose : b ≤ a + 1
    · have ha : (a + b) / 2 = a := by omega
      have hb : (a + b + 1) / 2 = b := by omega
      simp [balancedPowerSum, ha, hb, hclose]
    · have hsorted : a + 1 ≤ b - 1 := by omega
      have hsmall : b - 1 - (a + 1) < d := by omega
      have hIH := (ih (b - 1 - (a + 1)) hsmall (a + 1) (b - 1) hsorted rfl).1
      rw [show a + 1 + (b - 1) = a + b by omega] at hIH
      have hpow : (2 : ℕ) ^ a < 2 ^ (b - 1) := Nat.pow_lt_pow_right (by decide) (by omega)
      have hleft : (2 : ℕ) ^ (a + 1) = 2 ^ a * 2 := by rw [pow_succ]
      have hright : (2 : ℕ) ^ b = 2 ^ (b - 1) * 2 := by
        nth_rw 1 [← Nat.sub_add_cancel (show 1 ≤ b by omega)]
        rw [pow_succ]
      have hlt : balancedPowerSum (a + b) < 2 ^ a + 2 ^ b := by omega
      exact ⟨hlt.le, by simp [hclose, hlt.ne]⟩

def balancedFacetMinimum (n : ℕ) : ℕ := balancedPowerSum n - 2

theorem balancedFacetMinimum_even (k : ℕ) : balancedFacetMinimum (2 * k) = 2 ^ (k + 1) - 2 := by
  rw [balancedFacetMinimum, balancedPowerSum, show 2 * k / 2 = k by omega,
    show (2 * k + 1) / 2 = k by omega, pow_succ]
  omega

theorem balancedFacetMinimum_odd (k : ℕ) : balancedFacetMinimum (2 * k + 1) = 3 * 2 ^ k - 2 := by
  rw [balancedFacetMinimum, balancedPowerSum, show (2 * k + 1) / 2 = k by omega,
    show (2 * k + 1 + 1) / 2 = k + 1 by omega, pow_succ]
  omega

theorem balanced_complete_bipartite_minimum {G : SimpleGraph (L ⊕ R)} (hG : G.Connected)
    (hK : G ≤ K) (root : L) :
    let a := Fintype.card L
    let b := Fintype.card R
    let minimum := balancedFacetMinimum (a + b)
    minimum ≤ Nat.card {F // IsFacet G F} ∧
      (minimum = Nat.card {F // IsFacet G F} ↔ G = K ∧ a ≤ b + 1 ∧ b ≤ a + 1) := by
  let a := Fintype.card L
  let b := Fintype.card R
  change balancedPowerSum (a + b) - 2 ≤ Nat.card {F // IsFacet G F} ∧
    (balancedPowerSum (a + b) - 2 = Nat.card {F // IsFacet G F} ↔ G = K ∧ a ≤ b + 1 ∧ b ≤ a + 1)
  have hpow : balancedPowerSum (a + b) ≤ 2 ^ a + 2 ^ b ∧
      (balancedPowerSum (a + b) = 2 ^ a + 2 ^ b ↔ a ≤ b + 1 ∧ b ≤ a + 1) := by
    by_cases h : a ≤ b
    · have ha : a ≤ b + 1 := by omega
      simpa only [ha, true_and] using balanced_powers_sorted a b h
    · have hb : b ≤ a + 1 := by omega
      have h' : b ≤ a := by omega
      simpa only [add_comm b a, add_comm ((2 : ℕ) ^ b) (2 ^ a), hb, and_true] using
        balanced_powers_sorted b a h'
  have hl : 2 ^ a + 2 ^ b - 2 ≤ Nat.card {F // IsFacet G F} := complete_bipartite_facets_le hG hK root
  have h2 : 2 ≤ balancedPowerSum (a + b) := by
    have ha : 0 < (2 : ℕ) ^ ((a + b) / 2) := by positivity
    have hb : 0 < (2 : ℕ) ^ ((a + b + 1) / 2) := by positivity
    unfold balancedPowerSum
    omega
  refine ⟨by omega, ?_⟩
  constructor
  · intro he
    have hg : G = K := by
      by_contra hg
      have hlt : 2 ^ a + 2 ^ b - 2 < Nat.card {F // IsFacet G F} :=
        complete_bipartite_facets_lt hG hK hg root
      omega
    exact ⟨hg, hpow.2.mp (by omega)⟩
  · rintro ⟨rfl, ha, hb⟩
    rw [hpow.2.mpr ⟨ha, hb⟩, card_complete_bipartite_facets root]

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeMinimumUncoveredCount.lean =====
section
/-! Each orientation and independent choice at uncovered vertices gives a distinct facet. -/

open Set

namespace BraunBruegge

variable {V M : Type*} {G : SimpleGraph V}

namespace IndexedMatching

variable (m : IndexedMatching G M)

def orient (d : M → Bool) : IndexedMatching G M where
  endpoints := (swapEnds d).toEmbedding.trans m.endpoints
  edge i := by
    change G.Adj (m.endpoints (swapEnds d (.inl i))) (m.endpoints (swapEnds d (.inr i)))
    cases he : d i
    · simpa [swapEnds, he] using (m.edge i).symm
    · simpa [swapEnds, he] using m.edge i

theorem unmatched_orient (d : M → Bool) (v : V) : (m.orient d).Unmatched v ↔ m.Unmatched v := by
  unfold Unmatched
  apply not_congr
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨swapEnds d i, rfl⟩
  · rintro ⟨i, rfl⟩
    refine ⟨(swapEnds d).symm i, ?_⟩
    change m.endpoints (swapEnds d ((swapEnds d).symm i)) = m.endpoints i
    rw [Equiv.apply_symm_apply]

def uncoveredOrientEquiv (d : M → Bool) : (m.orient d).Uncovered ≃ m.Uncovered where
  toFun u := ⟨u.val, (m.unmatched_orient d u.val).mp u.property⟩
  invFun u := ⟨u.val, (m.unmatched_orient d u.val).mpr u.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem orientations_eq_of_pair_tight {a b : M → Bool} {f : V → ℝ}
    (ha : ∀ i, f ((m.orient a).high i) - f ((m.orient a).low i) = 1)
    (hb : ∀ i, f ((m.orient b).high i) - f ((m.orient b).low i) = 1) : a = b := by
  funext i
  have h₁ := ha i
  have h₂ := hb i
  cases ea : a i <;> cases eb : b i <;>
    simp [high, low, orient, swapEnds, ea, eb] at h₁ h₂ ⊢ <;> linarith

theorem pow_card_matching_add_uncovered_le_facets [Fintype V] [DecidableEq V] [Fintype M] [Nontrivial V]
    (hm : m.IsMaximum) (hG : G.Connected) (root : V) :
    2 ^ (Fintype.card M + Nat.card m.Uncovered) ≤ Nat.card {F // IsFacet G F} := by
  classical
  rw [← Nat.card_congr (polarVerticesEquivFacets hG root)]
  let : Finite ((polar G root).extremePoints ℝ) := finite_polar_vertices hG root
  let : Fintype m.Uncovered := Fintype.ofFinite _
  let bits := (M → Bool) × (m.Uncovered → Bool)
  have h (c : bits) := (m.orient c.1).exists_vertex_with_uncovered_choices
    (show (m.orient c.1).IsMaximum from hm) hG root (c.2 ∘ m.uncoveredOrientEquiv c.1)
  let f (c : bits) : (polar G root).extremePoints ℝ := ⟨(h c).choose, (h c).choose_spec.2⟩
  have hi : Function.Injective f := by
    rintro ⟨a, b⟩ ⟨d, c⟩ he
    have he' : (h (a, b)).choose = (h (d, c)).choose := congrArg Subtype.val he
    have h₁ := (h (a, b)).choose_spec.1
    have h₂ := (h (d, c)).choose_spec.1
    rw [← he'] at h₂
    have hd : a = d := m.orientations_eq_of_pair_tight
      ((m.orient a).pair_edges_tight_of_mem_uncoveredFace hm hG h₁)
      ((m.orient d).pair_edges_tight_of_mem_uncoveredFace hm hG h₂)
    subst d
    have hc := (m.orient a).uncoveredFaces_disjoint hm hG h₁ h₂
    congr 1
    funext u
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun hc ((m.uncoveredOrientEquiv a).symm u)
  rw [pow_add, Nat.card_eq_fintype_card (α := m.Uncovered)]
  simpa [bits, Nat.card_eq_fintype_card (α := bits)] using Nat.card_le_card_of_injective f hi

theorem balancedFacetMinimum_lt_of_two_uncovered [Fintype V] [DecidableEq V] [Fintype M] [Nontrivial V]
    (hm : m.IsMaximum) (hG : G.Connected) (root : V) (hr : 2 ≤ Nat.card m.Uncovered) :
    balancedFacetMinimum (Fintype.card V) < Nat.card {F // IsFacet G F} := by
  have he := m.card_eq
  have hb := m.pow_card_matching_add_uncovered_le_facets hm hG root
  let k := Fintype.card V / 2
  have hk : Fintype.card V = 2 * k ∨ Fintype.card V = 2 * k + 1 := by omega
  rcases hk with hk | hk
  · rw [hk, balancedFacetMinimum_even]
    have hpow : (2 : ℕ) ^ (k + 1) ≤ 2 ^ (Fintype.card M + Nat.card m.Uncovered) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hp : 0 < (2 : ℕ) ^ (k + 1) := by positivity
    omega
  · rw [hk, balancedFacetMinimum_odd]
    have hpow : (2 : ℕ) ^ (k + 2) ≤ 2 ^ (Fintype.card M + Nat.card m.Uncovered) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add] at hpow
    norm_num at hpow
    have hp : 0 < (2 : ℕ) ^ k := by positivity
    omega

end IndexedMatching
end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeMinimumAlmostPerfectFaces.lean =====
section
/-! Affine variations inside matching faces give extra vertices when the pair
arcs do not connect all pairs in both directions. -/

open Set

namespace BraunBruegge

variable {V M : Type*} {G : SimpleGraph V}

theorem orientedEdgeFace_convex (G : SimpleGraph V) (root : V) (E : Set (V × V)) :
    Convex ℝ (orientedEdgeFace G root E) := by
  intro f hf g hg a b ha hb hab
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change a * f root + b * g root = 0
    rw [hf.1.1, hg.1.1, mul_zero, mul_zero, add_zero]
  · intro u v he
    have hf' := abs_le.mp (hf.1.2 he)
    have hg' := abs_le.mp (hg.1.2 he)
    apply abs_le.mpr
    change -1 ≤ a * f u + b * g u - (a * f v + b * g v) ∧
      a * f u + b * g u - (a * f v + b * g v) ≤ 1
    constructor <;> nlinarith [mul_nonneg ha (sub_nonneg.mpr hf'.1),
      mul_nonneg hb (sub_nonneg.mpr hg'.1), mul_nonneg ha (sub_nonneg.mpr hf'.2),
      mul_nonneg hb (sub_nonneg.mpr hg'.2)]
  · intro uv he
    change a * f uv.2 + b * g uv.2 - (a * f uv.1 + b * g uv.1) = 1
    calc
      _ = a * (f uv.2 - f uv.1) + b * (g uv.2 - g uv.1) := by ring
      _ = 1 := by rw [hf.2 uv he, hg.2 uv he, mul_one, mul_one, hab]

private theorem extreme_card_of_affineIndependent [Fintype V] {S : Set (V → ℝ)}
    (hC : IsCompact S) (hS : Convex ℝ S) (hN : S.Nonempty)
    (hF : (S.extremePoints ℝ).Finite) {ι : Type*} [Fintype ι] {p : ι → V → ℝ}
    (hp : ∀ i, p i ∈ S) (hI : AffineIndependent ℝ p) :
    Fintype.card ι ≤ Nat.card (S.extremePoints ℝ) := by
  classical
  let E := S.extremePoints ℝ
  let : Fintype E := hF.fintype
  let : Nonempty E := (hC.extremePoints_nonempty hN).to_subtype
  have hH : convexHull ℝ E = S :=
    (hF.isCompact_convexHull ℝ).isClosed.closure_eq ▸ closure_convexHull_extremePoints hC hS
  have hspan : vectorSpan ℝ (Set.range p) ≤ vectorSpan ℝ E := by
    rw [← direction_affineSpan ℝ (Set.range p), ← direction_affineSpan ℝ E,
      ← affineSpan_convexHull (𝕜 := ℝ) E, hH]
    apply AffineSubspace.direction_le (affineSpan_mono ℝ ?_)
    rintro _ ⟨i, rfl⟩
    exact hp i
  have h₁ := hI.card_le_finrank_succ
  have h₂ := finrank_vectorSpan_range_add_one_le ℝ ((↑) : E → V → ℝ)
  rw [Subtype.range_coe] at h₂
  rw [Nat.card_eq_fintype_card]
  exact h₁.trans ((Nat.add_le_add_right (Submodule.finrank_mono hspan) 1).trans h₂)

namespace IndexedMatching

variable (m : IndexedMatching G M)

def Strong : Prop := ∀ i j, Relation.ReflTransGen m.Arc i j

abbrev MatchFace (root : V) := orientedEdgeFace G root m.pairEdges

theorem matchFace_tight {root : V} {f : V → ℝ} (hf : f ∈ m.MatchFace root) (i : M) :
    f (m.high i) - f (m.low i) = 1 := hf.2 _ ⟨i, rfl⟩

theorem matchFace_extreme (root : V) :
    IsExtreme ℝ (polar G root) (m.MatchFace root) :=
  orientedEdgeFace_isExtreme G root m.pairEdges (by rintro _ ⟨i, rfl⟩; exact m.edge i)

private noncomputable def centered (root : V) (t : M → ℝ) (u : m.Uncovered → ℝ) : V → ℝ :=
  fun x => m.label t u x - m.label t u root

private theorem centered_mem_matchFace (root : V) (t : M → ℝ) (u : m.Uncovered → ℝ)
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1 / 4) (hu : ∀ v, 1 / 2 ≤ u v ∧ u v ≤ 3 / 4)
    (ha : ∀ i j, m.Arc i j → t i ≤ t j) : m.centered root t u ∈ m.MatchFace root := by
  have hd (x y : V) : m.centered root t u x - m.centered root t u y = m.label t u x - m.label t u y := by
    unfold centered
    ring
  refine ⟨⟨by simp [centered], ?_⟩, ?_⟩
  · intro x y he
    obtain ⟨i, rfl⟩ := m.endpointsEquiv.surjective x
    obtain ⟨j, rfl⟩ := m.endpointsEquiv.surjective y
    rcases i with i | p <;> rcases j with j | q
    · cases i with
      | inl i =>
        cases j with
        | inl j =>
          change |m.centered root t u (m.low i) - m.centered root t u (m.low j)| ≤ 1
          rw [hd, label_low, label_low]
          exact abs_le.mpr ⟨by linarith [(ht i).1, (ht j).2], by linarith [(ht i).2, (ht j).1]⟩
        | inr j =>
          change |m.centered root t u (m.low i) - m.centered root t u (m.high j)| ≤ 1
          rw [hd, label_low, label_high]
          exact abs_le.mpr ⟨by linarith [ha j i he.symm], by linarith [(ht i).2, (ht j).1]⟩
      | inr i =>
        cases j with
        | inl j =>
          change |m.centered root t u (m.high i) - m.centered root t u (m.low j)| ≤ 1
          rw [hd, label_high, label_low]
          exact abs_le.mpr ⟨by linarith [(ht i).1, (ht j).2], by linarith [ha i j he]⟩
        | inr j =>
          change |m.centered root t u (m.high i) - m.centered root t u (m.high j)| ≤ 1
          rw [hd, label_high, label_high]
          exact abs_le.mpr ⟨by linarith [(ht i).1, (ht j).2], by linarith [(ht i).2, (ht j).1]⟩
    · cases i with
      | inl i =>
        change |m.centered root t u (m.low i) - m.centered root t u q.val| ≤ 1
        rw [hd, label_low, label_uncovered]
        exact abs_le.mpr ⟨by linarith [(ht i).1, (hu q).2], by linarith [(ht i).2, (hu q).1]⟩
      | inr i =>
        change |m.centered root t u (m.high i) - m.centered root t u q.val| ≤ 1
        rw [hd, label_high, label_uncovered]
        exact abs_le.mpr ⟨by linarith [(ht i).1, (hu q).2], by linarith [(ht i).2, (hu q).1]⟩
    · cases j with
      | inl j =>
        change |m.centered root t u p.val - m.centered root t u (m.low j)| ≤ 1
        rw [hd, label_uncovered, label_low]
        exact abs_le.mpr ⟨by linarith [(hu p).1, (ht j).2], by linarith [(hu p).2, (ht j).1]⟩
      | inr j =>
        change |m.centered root t u p.val - m.centered root t u (m.high j)| ≤ 1
        rw [hd, label_uncovered, label_high]
        exact abs_le.mpr ⟨by linarith [(hu p).1, (ht j).2], by linarith [(hu p).2, (ht j).1]⟩
    · change |m.centered root t u p.val - m.centered root t u q.val| ≤ 1
      rw [hd, label_uncovered, label_uncovered]
      exact abs_le.mpr ⟨by linarith [(hu p).1, (hu q).2], by linarith [(hu p).2, (hu q).1]⟩
  · rintro _ ⟨i, rfl⟩
    rw [hd, label_high, label_low, add_sub_cancel_left]

private theorem matchFace_minimum_of_points [Fintype V] (hG : G.Connected) (root : V)
    {ι : Type*} [Fintype ι] [Nonempty ι] {p : ι → V → ℝ}
    (hp : ∀ i, p i ∈ m.MatchFace root) (hi : AffineIndependent ℝ p) :
    Fintype.card ι ≤ Nat.card ((m.MatchFace root).extremePoints ℝ) := by
  classical
  have he := m.matchFace_extreme root
  have hF : (polar G root).extremePoints ℝ |>.Finite := finite_polar_vertices hG root
  apply extreme_card_of_affineIndependent
    ((polar_isCompact hG root).of_isClosed_subset (orientedEdgeFace_isClosed G root _) he.subset)
    (orientedEdgeFace_convex G root _) ⟨p (Classical.choice ‹Nonempty ι›), hp _⟩
    (hF.subset he.extremePoints_subset_extremePoints) hp hi

private theorem centered_low_difference (root : V) (t : M → ℝ) (u : m.Uncovered → ℝ) (i j : M) :
    m.centered root t u (m.low i) - m.centered root t u (m.low j) = t i - t j := by
  simp only [centered, label_low]
  ring

private theorem centered_uncovered_difference (root : V) (t : M → ℝ) (u : m.Uncovered → ℝ)
    (v : m.Uncovered) (i : M) :
    m.centered root t u v.val - m.centered root t u (m.low i) = u v - t i := by
  simp only [centered, label_uncovered, label_low]
  ring

private theorem exists_nonconstant_quarter_shift (h : ¬m.Strong) :
    ∃ (t : M → ℝ) (i j : M), t i ≠ t j ∧ (∀ k, 0 ≤ t k ∧ t k ≤ 1 / 4) ∧
      (∀ k l, m.Arc k l → t k ≤ t l) := by
  classical
  unfold Strong at h
  push Not at h
  obtain ⟨i, j, hij⟩ := h
  let t (k : M) : ℝ := if Relation.ReflTransGen m.Arc i k then 1 / 4 else 0
  refine ⟨t, i, j, by norm_num [t, Relation.ReflTransGen.refl, hij], ?_, ?_⟩
  · intro k
    unfold t
    split_ifs <;> norm_num
  · intro k l e
    by_cases hk : Relation.ReflTransGen m.Arc i k
    · have hl := hk.tail e
      simp [t, hk, hl]
    · simp [t, hk]
      split_ifs <;> norm_num

noncomputable def matchFaceVertexLower (r : ℕ) : ℕ := by
  classical
  exact 1 + r + if m.Strong then 0 else 1

theorem matchFaceVertexLower_le_card [Fintype V] [Nonempty M] (hG : G.Connected) (root : V)
    (hr : Nat.card m.Uncovered ≤ 1) :
    m.matchFaceVertexLower (Nat.card m.Uncovered) ≤ Nat.card ((m.MatchFace root).extremePoints ℝ) := by
  classical
  let t₀ : M → ℝ := fun _ => 0
  let u₀ : m.Uncovered → ℝ := fun _ => 1 / 2
  let u₁ : m.Uncovered → ℝ := fun _ => 3 / 4
  let f := m.centered root t₀ u₀
  let g := m.centered root t₀ u₁
  have hf : f ∈ m.MatchFace root := m.centered_mem_matchFace root t₀ u₀
    (by intro i; norm_num [t₀]) (by intro v; norm_num [u₀]) (by intros; rfl)
  have hg : g ∈ m.MatchFace root := m.centered_mem_matchFace root t₀ u₁
    (by intro i; norm_num [t₀]) (by intro v; norm_num [u₁]) (by intros; rfl)
  have hfg (v : m.Uncovered) : f ≠ g := by
    intro e
    let i : M := Classical.choice ‹Nonempty M›
    have e₀ := m.centered_uncovered_difference root t₀ u₀ v i
    have e₁ := m.centered_uncovered_difference root t₀ u₁ v i
    change f v.val - f (m.low i) = u₀ v - t₀ i at e₀
    change g v.val - g (m.low i) = u₁ v - t₀ i at e₁
    rw [e] at e₀
    norm_num [u₀, u₁, t₀] at e₀ e₁
    linarith
  have hone : Nat.card m.Uncovered = 0 ∨ Nat.card m.Uncovered = 1 := by omega
  by_cases hs : m.Strong
  · rcases hone with h0 | h1
    · simp only [matchFaceVertexLower, h0, hs, ite_true, add_zero]
      let p : Fin 1 → V → ℝ := fun _ => f
      simpa using m.matchFace_minimum_of_points hG root (p := p) (fun _ => hf)
        (affineIndependent_of_subsingleton ℝ p)
    · have hu := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card m.Uncovered)).1
      obtain ⟨v⟩ := hu
      simpa only [Fintype.card_fin, matchFaceVertexLower, h1, hs, ite_true, ite_false] using m.matchFace_minimum_of_points hG root
        (p := ![f, g]) (by intro k; fin_cases k <;> first | exact hf | exact hg)
        (affineIndependent_of_ne ℝ (hfg v))
  · obtain ⟨t, i, j, hij, ht, ha⟩ := m.exists_nonconstant_quarter_shift hs
    let q := m.centered root t u₀
    have hq : q ∈ m.MatchFace root :=
      m.centered_mem_matchFace root t u₀ ht (by intro v; norm_num [u₀]) ha
    let L : (V → ℝ) →ₗ[ℝ] ℝ :=
      (LinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) (m.low i)) - LinearMap.proj (m.low j)
    have hfL : L f = 0 := by
      change f (m.low i) - f (m.low j) = 0
      rw [m.centered_low_difference root t₀ u₀]
      simp [t₀]
    have hgL : L g = 0 := by
      change g (m.low i) - g (m.low j) = 0
      rw [m.centered_low_difference root t₀ u₁]
      simp [t₀]
    have hqL : L q ≠ 0 := by
      change q (m.low i) - q (m.low j) ≠ 0
      rw [m.centered_low_difference root t u₀]
      exact sub_ne_zero.mpr hij
    rcases hone with h0 | h1
    · have he : f ≠ q := fun h => hqL (h ▸ hfL)
      simpa only [Fintype.card_fin, matchFaceVertexLower, h0, hs, ite_true, ite_false] using m.matchFace_minimum_of_points hG root
        (p := ![f, q]) (by intro k; fin_cases k <;> first | exact hf | exact hq)
        (affineIndependent_of_ne ℝ he)
    · obtain ⟨v⟩ := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card m.Uncovered)).1
      have hi : AffineIndependent ℝ ![f, g, q] :=
        affineIndependent_of_ne_of_mem_of_mem_of_notMem (s := L.ker.toAffineSubspace)
          (hfg v) (LinearMap.mem_ker.mpr hfL) (LinearMap.mem_ker.mpr hgL)
          (fun h => hqL (LinearMap.mem_ker.mp h))
      simpa only [Fintype.card_fin, matchFaceVertexLower, h1, hs, ite_true, ite_false] using m.matchFace_minimum_of_points hG root
        (p := ![f, g, q]) (by intro k; fin_cases k <;> first | exact hf | exact hg | exact hq) hi

end IndexedMatching
end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeMinimumCrossing.lean =====
section
/-! Strong connectivity of the matching arcs keeps the crossing graph of the
matched vertices connected after any one endpoint is deleted. -/

open Set

namespace BraunBruegge

variable {V M : Type*} {G : SimpleGraph V}

def crossingGraph (G : SimpleGraph V) (b : V → Bool) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ b u ≠ b v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

noncomputable def binaryValue (b : Bool) : ℝ := if b then 1 else 0

noncomputable def binaryPotential (root : V) (b : V → Bool) : V → ℝ :=
  fun v => binaryValue (b v) - binaryValue (b root)

theorem binaryPotential_diff (root : V) (b : V → Bool) (u v : V) :
    binaryPotential root b u - binaryPotential root b v = binaryValue (b u) - binaryValue (b v) := by
  unfold binaryPotential
  ring

theorem tightGraph_binaryPotential (G : SimpleGraph V) (root : V) (b : V → Bool) :
    tightGraph G (binaryPotential root b) = crossingGraph G b := by
  ext u v
  change (_ ∧ |_| = 1) ↔ _ ∧ b u ≠ b v
  rw [binaryPotential_diff]
  cases b u <;> cases b v <;> simp [binaryValue]

theorem binaryPotential_vertex [Fintype V] (root : V) (b : V → Bool)
    (h : (crossingGraph G b).Connected) : binaryPotential root b ∈ (polar G root).extremePoints ℝ := by
  apply mem_extreme_polar_iff.mpr
  refine ⟨⟨by simp [binaryPotential], ?_⟩, by rwa [tightGraph_binaryPotential]⟩
  intro u v _
  rw [binaryPotential_diff]
  cases hu : b u <;> cases hv : b v <;> norm_num [binaryValue, hu, hv]

theorem binaryPotential_injective_of_nonconstant {root : V} {a b : V → Bool}
    (ha : ∃ u v, a u ≠ a v) (h : binaryPotential root a = binaryPotential root b) : a = b := by
  obtain ⟨u, v, hn⟩ := ha
  have hd (x y : V) : binaryValue (a x) - binaryValue (a y) = binaryValue (b x) - binaryValue (b y) := by
    rw [← binaryPotential_diff root a, ← binaryPotential_diff root b, h]
  have he := hd u v
  have ha₀ : a u = b u := by
    revert he hn
    cases a u <;> cases a v <;> cases b u <;> cases b v <;> norm_num [binaryValue]
  funext x
  have hx := hd x u
  rw [ha₀, sub_left_inj] at hx
  revert hx
  cases a x <;> cases b x <;> norm_num [binaryValue]

namespace IndexedMatching

variable (m : IndexedMatching G M)

def endpointIndex : M ⊕ M → M := Sum.elim id id

def endpointSide : M ⊕ M → Bool := Sum.elim (fun _ => false) (fun _ => true)

def oppositeEndpoint : M ⊕ M → M ⊕ M := Sum.elim Sum.inr Sum.inl

@[simp] theorem oppositeEndpoint_index (t : M ⊕ M) : endpointIndex (oppositeEndpoint t) = endpointIndex t := by
  cases t <;> rfl

@[simp] theorem oppositeEndpoint_ne (t : M ⊕ M) : oppositeEndpoint t ≠ t := by
  cases t <;> simp [oppositeEndpoint]

def AgreesOutside (b : V → Bool) (s : M ⊕ M) : Prop :=
  ∀ t : M ⊕ M, t ≠ s → b (m.endpoints t) = endpointSide t

private theorem reaches_low_after_high_deleted {H : SimpleGraph V} {i j : M}
    (h : Relation.ReflTransGen m.Arc j i)
    (hp : ∀ k, k ≠ i → H.Adj (m.low k) (m.high k))
    (he : ∀ k l, k ≠ i → m.Arc k l → H.Adj (m.high k) (m.low l)) :
    H.Reachable (m.low j) (m.low i) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact SimpleGraph.Reachable.refl _
  | @head j k e _ ih =>
    by_cases hj : j = i
    · subst j
      exact SimpleGraph.Reachable.refl _
    · exact (hp j hj).reachable.trans ((he j k hj e).reachable.trans ih)

private theorem reaches_high_after_low_deleted {H : SimpleGraph V} {i j : M}
    (h : Relation.ReflTransGen m.Arc i j)
    (hp : ∀ k, k ≠ i → H.Adj (m.low k) (m.high k))
    (he : ∀ k l, l ≠ i → m.Arc k l → H.Adj (m.high k) (m.low l)) :
    H.Reachable (m.high i) (m.high j) := by
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail k l _ e ih =>
    by_cases hl : l = i
    · subst l
      exact SimpleGraph.Reachable.refl _
    · exact ih.trans ((he k l hl e).reachable.trans (hp l hl).reachable)

theorem reaches_opposite_of_agreesOutside (hs : m.Strong) {s : M ⊕ M} {b : V → Bool}
    (hb : m.AgreesOutside b s) (t : M ⊕ M) (ht : t ≠ s) :
    (crossingGraph G b).Reachable (m.endpoints t) (m.endpoints (oppositeEndpoint s)) := by
  cases s with
  | inl i =>
    have hh (k : M) : b (m.high k) = true := hb (.inr k) (by simp)
    have hl (k : M) (hk : k ≠ i) : b (m.low k) = false := hb (.inl k) (by simpa)
    have hp (k : M) (hk : k ≠ i) : (crossingGraph G b).Adj (m.low k) (m.high k) :=
      ⟨m.edge k, by rw [hl k hk, hh]; decide⟩
    have he (k l : M) (hl' : l ≠ i) (e : m.Arc k l) :
        (crossingGraph G b).Adj (m.high k) (m.low l) := ⟨e, by rw [hh, hl l hl']; decide⟩
    have h (j : M) := (m.reaches_high_after_low_deleted (hs i j) hp he).symm
    cases t with
    | inl j => exact (hp j (by simpa using ht)).reachable.trans (h j)
    | inr j => exact h j
  | inr i =>
    have hl (k : M) : b (m.low k) = false := hb (.inl k) (by simp)
    have hh (k : M) (hk : k ≠ i) : b (m.high k) = true := hb (.inr k) (by simpa)
    have hp (k : M) (hk : k ≠ i) : (crossingGraph G b).Adj (m.low k) (m.high k) :=
      ⟨m.edge k, by rw [hl, hh k hk]; decide⟩
    have he (k l : M) (hk : k ≠ i) (e : m.Arc k l) :
        (crossingGraph G b).Adj (m.high k) (m.low l) := ⟨e, by rw [hh k hk, hl]; decide⟩
    have h (j : M) := m.reaches_low_after_high_deleted (hs j i) hp he
    cases t with
    | inl j => exact h j
    | inr j => exact (hp j (by simpa using ht)).symm.reachable.trans (h j)

end IndexedMatching
end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeMinimumRecovery.lean =====
section
/-! A strong matching orientation in a nonbipartite graph has two ways to
flip one endpoint and still obtain a connected binary crossing graph. -/

open Set

namespace BraunBruegge

variable {V M : Type*} {G : SimpleGraph V}

namespace IndexedMatching

variable (m : IndexedMatching G M)

structure RecoveryColor (s : M ⊕ M) where
  color : V → Bool
  agrees : m.AgreesOutside color s
  flips : color (m.endpoints s) ≠ endpointSide s
  connected : (crossingGraph G color).Connected

private noncomputable def putColors (a : M ⊕ M → Bool) (b : m.Uncovered → Bool) : V → Bool :=
  Sum.elim a b ∘ m.endpointsEquiv.symm

@[simp] private theorem putColors_endpoint (a : M ⊕ M → Bool) (b : m.Uncovered → Bool)
    (t : M ⊕ M) : m.putColors a b (m.endpoints t) = a t := by
  rw [← m.endpointsEquiv_inl t]
  simp only [putColors, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]

@[simp] private theorem putColors_uncovered (a : M ⊕ M → Bool) (b : m.Uncovered → Bool)
    (u : m.Uncovered) : m.putColors a b u.val = b u := by
  rw [← m.endpointsEquiv_inr u]
  simp only [putColors, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]

private noncomputable def flippedSide (s : M ⊕ M) (t : M ⊕ M) : Bool := by
  classical
  exact if t = s then !endpointSide t else endpointSide t

private theorem agrees_putColors_flipped (s : M ⊕ M) (b : m.Uncovered → Bool) :
    m.AgreesOutside (m.putColors (flippedSide s) b) s := by
  intro t ht
  simp [flippedSide, ht]

private theorem flips_putColors_flipped (s : M ⊕ M) (b : m.Uncovered → Bool) :
    m.putColors (flippedSide s) b (m.endpoints s) ≠ endpointSide s := by
  rw [putColors_endpoint]
  cases h : endpointSide s <;> simp [flippedSide, h]

private theorem connected_of_reaches_survivor (hs : m.Strong) {s : M ⊕ M} {b : V → Bool}
    (hb : m.AgreesOutside b s)
    (he : (crossingGraph G b).Reachable (m.endpoints s) (m.endpoints (oppositeEndpoint s)))
    (hu : ∀ u : m.Uncovered, ∃ t, (crossingGraph G b).Adj u.val (m.endpoints t)) :
    (crossingGraph G b).Connected := by
  classical
  have hr (t : M ⊕ M) : (crossingGraph G b).Reachable (m.endpoints t) (m.endpoints (oppositeEndpoint s)) := by
    by_cases h : t = s
    · simpa only [h] using he
    · exact m.reaches_opposite_of_agreesOutside hs hb t h
  have hreach (v : V) : (crossingGraph G b).Reachable v (m.endpoints (oppositeEndpoint s)) := by
    obtain ⟨(t | u), rfl⟩ := m.endpointsEquiv.surjective v
    · exact hr t
    · obtain ⟨t, ht⟩ := hu u
      exact ht.reachable.trans (hr t)
  let : Nonempty V := ⟨m.endpoints s⟩
  exact ⟨fun v w => (hreach v).trans (hreach w).symm⟩

private noncomputable def matchedNeighbor [Fintype M] [Nontrivial V]
    (hm : m.IsMaximum) (hG : G.Connected) (u : m.Uncovered) : M ⊕ M :=
  (m.exists_matched_neighbor hm hG u).choose

private theorem matchedNeighbor_adj [Fintype M] [Nontrivial V]
    (hm : m.IsMaximum) (hG : G.Connected) (u : m.Uncovered) :
    G.Adj u.val (m.endpoints (m.matchedNeighbor hm hG u)) :=
  (m.exists_matched_neighbor hm hG u).choose_spec

private theorem recover_from_same_side_edge [Fintype M] [Nontrivial V]
    (hm : m.IsMaximum) (hG : G.Connected) (hs : m.Strong) {s t : M ⊕ M}
    (he : G.Adj (m.endpoints s) (m.endpoints t)) (hc : endpointSide s = endpointSide t) :
    Nonempty (m.RecoveryColor s) := by
  have hne : t ≠ s := fun h => he.ne (congrArg m.endpoints h.symm)
  let c (u : m.Uncovered) : Bool := !flippedSide s (m.matchedNeighbor hm hG u)
  let b := m.putColors (flippedSide s) c
  have ha : m.AgreesOutside b s := m.agrees_putColors_flipped s c
  have hf : b (m.endpoints s) ≠ endpointSide s := m.flips_putColors_flipped s c
  have ht : (crossingGraph G b).Adj (m.endpoints s) (m.endpoints t) :=
    ⟨he, by
      rw [ha t hne, ← hc]
      exact hf⟩
  refine ⟨⟨b, ha, hf, m.connected_of_reaches_survivor hs ha
    (ht.reachable.trans (m.reaches_opposite_of_agreesOutside hs ha t hne)) ?_⟩⟩
  intro u
  refine ⟨m.matchedNeighbor hm hG u, m.matchedNeighbor_adj hm hG u, ?_⟩
  change m.putColors (flippedSide s) c u.val ≠ m.putColors (flippedSide s) c (m.endpoints _)
  simp only [putColors_endpoint, putColors_uncovered, c]
  cases flippedSide s (m.matchedNeighbor hm hG u) <;> decide

private theorem exists_uncovered_both_sides [Fintype M] (hm : m.IsMaximum)
    (hG : ¬G.IsBipartite)
    (ha : ∀ s t : M ⊕ M, G.Adj (m.endpoints s) (m.endpoints t) → endpointSide s ≠ endpointSide t) :
    ∃ u : m.Uncovered, ∀ c : Bool, ∃ t : M ⊕ M, G.Adj u.val (m.endpoints t) ∧ endpointSide t = c := by
  classical
  by_contra! hn
  let c (u : m.Uncovered) : Bool := (hn u).choose
  have hc (u : m.Uncovered) (t : M ⊕ M) (he : G.Adj u.val (m.endpoints t)) : endpointSide t ≠ c u :=
    (hn u).choose_spec t he
  let b := m.putColors endpointSide c
  apply hG
  refine ⟨finTwoEquiv.symm ∘ b, fun {v w} e eq => ?_⟩
  have heb : b v = b w := finTwoEquiv.symm.injective eq
  obtain ⟨(s | u), rfl⟩ := m.endpointsEquiv.surjective v <;>
    obtain ⟨(t | z), rfl⟩ := m.endpointsEquiv.surjective w
  · exact ha s t e (by simpa [b] using heb)
  · exact hc z s e.symm (by simpa [b] using heb)
  · exact hc u t e (by simpa [b] using heb.symm)
  · exact unmatched_independent m hm u.property z.property e

private theorem recover_from_uncovered [Fintype M] [Nontrivial V]
    (hm : m.IsMaximum) (hG : G.Connected) (hs : m.Strong) (u : m.Uncovered) {s t : M ⊕ M}
    (h₁ : G.Adj u.val (m.endpoints s)) (h₂ : G.Adj u.val (m.endpoints t))
    (hc : endpointSide t ≠ endpointSide s) : Nonempty (m.RecoveryColor s) := by
  classical
  have hne : t ≠ s := fun e => hc (congrArg endpointSide e)
  let c (w : m.Uncovered) : Bool := if w = u then endpointSide s else !flippedSide s (m.matchedNeighbor hm hG w)
  let b := m.putColors (flippedSide s) c
  have ha : m.AgreesOutside b s := m.agrees_putColors_flipped s c
  have hf : b (m.endpoints s) ≠ endpointSide s := m.flips_putColors_flipped s c
  have hu : b u.val = endpointSide s := by simp [b, c]
  have hsu : (crossingGraph G b).Adj (m.endpoints s) u.val := ⟨h₁.symm, hu.symm ▸ hf⟩
  have hut : (crossingGraph G b).Adj u.val (m.endpoints t) := ⟨h₂, by
    rw [hu, ha t hne]
    exact hc.symm⟩
  have hreach := hsu.reachable.trans (hut.reachable.trans (m.reaches_opposite_of_agreesOutside hs ha t hne))
  refine ⟨⟨b, ha, hf, m.connected_of_reaches_survivor hs ha hreach ?_⟩⟩
  intro w
  by_cases hw : w = u
  · subst w
    exact ⟨t, hut⟩
  · refine ⟨m.matchedNeighbor hm hG w, m.matchedNeighbor_adj hm hG w, ?_⟩
    change m.putColors (flippedSide s) c w.val ≠ m.putColors (flippedSide s) c (m.endpoints _)
    simp only [putColors_endpoint, putColors_uncovered, c, hw, ite_false]
    cases flippedSide s (m.matchedNeighbor hm hG w) <;> decide

theorem exists_two_recovery_colors [Fintype M] [Nontrivial V]
    (hm : m.IsMaximum) (hG : G.Connected) (hn : ¬G.IsBipartite) (hs : m.Strong) :
    ∃ s t : M ⊕ M, s ≠ t ∧ Nonempty (m.RecoveryColor s) ∧ Nonempty (m.RecoveryColor t) := by
  classical
  by_cases he : ∃ s t : M ⊕ M, G.Adj (m.endpoints s) (m.endpoints t) ∧ endpointSide s = endpointSide t
  · obtain ⟨s, t, h, hc⟩ := he
    exact ⟨s, t, fun e => h.ne (congrArg m.endpoints e),
      m.recover_from_same_side_edge hm hG hs h hc, m.recover_from_same_side_edge hm hG hs h.symm hc.symm⟩
  · push Not at he
    obtain ⟨u, hu⟩ := m.exists_uncovered_both_sides hm hn he
    obtain ⟨s, h₁, e₁⟩ := hu false
    obtain ⟨t, h₂, e₂⟩ := hu true
    have hc : endpointSide s ≠ endpointSide t := by rw [e₁, e₂]; decide
    exact ⟨s, t, fun e => hc (congrArg endpointSide e),
      m.recover_from_uncovered hm hG hs u h₁ h₂ hc.symm, m.recover_from_uncovered hm hG hs u h₂ h₁ hc⟩

end IndexedMatching
end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeMinimumRecoveryCount.lean =====
section
/-! An outside vertex produced by a flip has a unique unsplit pair. Specifying
which endpoint of that pair was flipped determines the original orientation. -/

open Set

namespace BraunBruegge

variable {V M : Type*} {G : SimpleGraph V}

namespace IndexedMatching

variable (m : IndexedMatching G M)

abbrev StrongOrientation := {d : M → Bool // (m.orient d).Strong}

abbrev InsideVertex (root : V) :=
  {p : (polar G root).extremePoints ℝ // ∃ d : M → Bool, p.val ∈ (m.orient d).MatchFace root}

abbrev OutsideVertex (root : V) :=
  {p : (polar G root).extremePoints ℝ // ¬∃ d : M → Bool, p.val ∈ (m.orient d).MatchFace root}

private theorem eq_of_ne_bool {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

private theorem unsplit_iff {s : M ⊕ M} (q : m.RecoveryColor s) (i : M) :
    q.color (m.low i) = q.color (m.high i) ↔ i = endpointIndex s := by
  cases s with
  | inl j =>
    have hh : q.color (m.high i) = true := q.agrees (.inr i) (by simp)
    have hf : q.color (m.low j) = true := eq_of_ne_bool q.flips
    rw [hh]
    change _ ↔ i = j
    by_cases he : i = j
    · subst i
      simp [hf]
    · have hl : q.color (m.low i) = false := q.agrees (.inl i) (by simpa)
      simp [hl, he]
  | inr j =>
    have hl : q.color (m.low i) = false := q.agrees (.inl i) (by simp)
    have hf : q.color (m.high j) = false := eq_of_ne_bool q.flips
    rw [hl]
    change _ ↔ i = j
    by_cases he : i = j
    · subst i
      simp [hf]
    · have hh : q.color (m.high i) = true := q.agrees (.inr i) (by simpa)
      simp [hh, he]

private theorem unsplit_orient_iff (d : M → Bool) (b : V → Bool) (i : M) :
    b ((m.orient d).low i) = b ((m.orient d).high i) ↔ b (m.low i) = b (m.high i) := by
  cases he : d i
  · simpa [orient, low, high, swapEnds, he] using
      (eq_comm (a := b (m.endpoints (.inr i))) (b := b (m.endpoints (.inl i))))
  · simp [orient, low, high, swapEnds, he]

private theorem endpointIndex_swapEnds (d : M → Bool) (s : M ⊕ M) :
    endpointIndex (swapEnds d s) = endpointIndex s := by
  cases s with | inl i | inr i => cases he : d i <;> simp [swapEnds, he, endpointIndex]

private theorem endpoint_eq_of_side_and_index {s t : M ⊕ M}
    (hi : endpointIndex s = endpointIndex t) (hs : endpointSide s = endpointSide t) : s = t := by
  cases s <;> cases t <;> simp_all [endpointIndex, endpointSide]

private noncomputable def flipAt (v : V) (b : V → Bool) (w : V) : Bool := by
  classical
  exact if w = v then !b w else b w

private theorem flipAt_recovery (d : M → Bool) {s : M ⊕ M} (q : (m.orient d).RecoveryColor s)
    (i : M) : flipAt (m.endpoints (swapEnds d s)) q.color (m.low i) = !d i := by
  classical
  have h (t : M ⊕ M) : flipAt (m.endpoints (swapEnds d s)) q.color ((m.orient d).endpoints t) = endpointSide t := by
    by_cases hts : t = s
    · subst t
      have hf := eq_of_ne_bool q.flips
      change q.color (m.endpoints (swapEnds d s)) = !endpointSide s at hf
      change flipAt (m.endpoints (swapEnds d s)) q.color (m.endpoints (swapEnds d s)) = _
      simp [flipAt, hf]
    · have hn : (m.orient d).endpoints t ≠ m.endpoints (swapEnds d s) :=
        fun e => hts ((m.orient d).endpoints.injective e)
      exact (by simpa only [flipAt, hn, ite_false] using q.agrees t hts)
  cases he : d i
  · simpa [orient, swapEnds, he, low, endpointSide] using h (.inr i)
  · simpa [orient, swapEnds, he, low, endpointSide] using h (.inl i)

private theorem recovery_original_endpoint_eq {a b : M → Bool} {s t : M ⊕ M}
    (p : (m.orient a).RecoveryColor s) (q : (m.orient b).RecoveryColor t)
    (h : p.color = q.color) (he : endpointSide (swapEnds a s) = endpointSide (swapEnds b t)) :
    swapEnds a s = swapEnds b t := by
  apply endpoint_eq_of_side_and_index _ he
  rw [endpointIndex_swapEnds, endpointIndex_swapEnds]
  have hp := (m.orient a).unsplit_iff p (endpointIndex s)
  have hq := (m.orient b).unsplit_iff q (endpointIndex s)
  rw [m.unsplit_orient_iff a, h] at hp
  rw [m.unsplit_orient_iff b] at hq
  exact hq.mp (hp.mpr rfl)

private theorem recovery_orientation_eq {a b : M → Bool} {s t : M ⊕ M}
    (p : (m.orient a).RecoveryColor s) (q : (m.orient b).RecoveryColor t)
    (h : p.color = q.color) (he : swapEnds a s = swapEnds b t) : a = b := by
  funext i
  have hp := m.flipAt_recovery a p i
  have hq := m.flipAt_recovery b q i
  rw [h, he] at hp
  simpa using congrArg Bool.not (hp.symm.trans hq)

private theorem recovery_outside {d : M → Bool} {s : M ⊕ M} (q : (m.orient d).RecoveryColor s)
    (root : V) : ¬∃ a : M → Bool, binaryPotential root q.color ∈ (m.orient a).MatchFace root := by
  rintro ⟨a, ha⟩
  let i := endpointIndex s
  have hb := ((m.orient d).unsplit_iff q i).mpr rfl
  rw [m.unsplit_orient_iff d, ← m.unsplit_orient_iff a] at hb
  have h := (m.orient a).matchFace_tight ha i
  rw [binaryPotential_diff, hb, sub_self] at h
  norm_num at h

private theorem exists_indexed_recoveries [Fintype M] [Nontrivial V]
    (hm : m.IsMaximum) (hG : G.Connected) (hn : ¬G.IsBipartite) (hs : m.Strong) :
    ∃ s : Fin 2 ↪ M ⊕ M, ∀ k : Fin 2, Nonempty (m.RecoveryColor (s k)) := by
  obtain ⟨s, t, hst, hs₀, ht₀⟩ := m.exists_two_recovery_colors hm hG hn hs
  let f : Fin 2 ↪ M ⊕ M := ⟨![s, t], by
    intro i j e
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hst e).elim
    · exact (hst e.symm).elim
    · rfl⟩
  exact ⟨f, by intro k; fin_cases k <;> first | exact hs₀ | exact ht₀⟩

theorem strongOrientations_le_outside [Fintype V] [Fintype M] [Nontrivial V]
    (hm : m.IsMaximum) (hG : G.Connected) (hn : ¬G.IsBipartite) (root : V) :
    Nat.card m.StrongOrientation ≤ Nat.card (m.OutsideVertex root) := by
  classical
  let : Finite ((polar G root).extremePoints ℝ) := finite_polar_vertices hG root
  have h (d : m.StrongOrientation) := (m.orient d.val).exists_indexed_recoveries hm hG hn d.property
  let s (d : m.StrongOrientation) := (h d).choose
  let q (d : m.StrongOrientation) (k : Fin 2) : (m.orient d.val).RecoveryColor (s d k) :=
    Classical.choice ((h d).choose_spec k)
  let f (dk : m.StrongOrientation × Fin 2) : m.OutsideVertex root × Bool :=
    let r := q dk.1 dk.2
    (⟨⟨binaryPotential root r.color, binaryPotential_vertex root r.color r.connected⟩, m.recovery_outside r root⟩,
      endpointSide (swapEnds dk.1.val (s dk.1 dk.2)))
  have hi : Function.Injective f := by
    rintro ⟨a, i⟩ ⟨b, j⟩ e
    have hf : binaryPotential root (q a i).color = binaryPotential root (q b j).color :=
      congrArg (fun z => z.1.val.val) e
    obtain ⟨v, hv⟩ := (q a i).connected.preconnected.exists_adj_of_nontrivial root
    have hcolor := binaryPotential_injective_of_nonconstant ⟨root, v, hv.2⟩ hf
    have hside : endpointSide (swapEnds a.val (s a i)) = endpointSide (swapEnds b.val (s b j)) :=
      congrArg Prod.snd e
    have he := m.recovery_original_endpoint_eq (q a i) (q b j) hcolor hside
    have hd : a = b := Subtype.ext (m.recovery_orientation_eq (q a i) (q b j) hcolor he)
    subst b
    have hj : i = j := (s a).injective ((swapEnds a.val).injective he)
    subst j
    rfl
  have hc := Nat.card_le_card_of_injective f hi
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, show Nat.card Bool = 2 by simp] at hc
  omega

end IndexedMatching
end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeMinimumNonbipartite.lean =====
section
/-! Matching-face vertices and the vertices recovered by a single flip give
strictly more facets than the balanced minimum in a nonbipartite graph. -/

open Set

namespace BraunBruegge

variable {V M : Type*} {G : SimpleGraph V}

namespace IndexedMatching

variable (m : IndexedMatching G M)

private theorem sum_matchFaceVertexLower_le_inside [Fintype V] [Fintype M] [DecidableEq M] [Nonempty M]
    (hG : G.Connected) (root : V) (hr : Nat.card m.Uncovered ≤ 1) :
    (∑ d : M → Bool, (m.orient d).matchFaceVertexLower (Nat.card m.Uncovered)) ≤
      Nat.card (m.InsideVertex root) := by
  classical
  let P := (polar G root).extremePoints ℝ
  let : Finite P := finite_polar_vertices hG root
  let Q (d : M → Bool) := ((m.orient d).MatchFace root).extremePoints ℝ
  have hsub (d : M → Bool) : Q d ⊆ P := ((m.orient d).matchFace_extreme root).extremePoints_subset_extremePoints
  let finiteQ (d : M → Bool) : Finite (Q d) :=
    Finite.of_injective (Set.inclusion (hsub d)) (Set.inclusion_injective _)
  let fintypeQ (d : M → Bool) : Fintype (Q d) := @Fintype.ofFinite _ (finiteQ d)
  let number (d : M → Bool) := (m.orient d).matchFaceVertexLower (Nat.card m.Uncovered)
  have h (d : M → Bool) : number d ≤ @Fintype.card (Q d) (fintypeQ d) := by
    have hr' := Nat.card_congr (m.uncoveredOrientEquiv d)
    rw [← Nat.card_eq_fintype_card]
    change (m.orient d).matchFaceVertexLower (Nat.card m.Uncovered) ≤ Nat.card (Q d)
    rw [← hr']
    exact (m.orient d).matchFaceVertexLower_le_card hG root (hr'.symm ▸ hr)
  let pick (d : M → Bool) : Fin (number d) ↪ Q d := by
    let : Fintype (Q d) := fintypeQ d
    exact (Fin.castLEEmb (h d)).trans (Fintype.equivFin (Q d)).symm.toEmbedding
  let toInside (p : Σ d : M → Bool, Fin (number d)) : m.InsideVertex root :=
    let v := pick p.1 p.2
    ⟨⟨v.val, hsub p.1 v.property⟩, ⟨p.1, v.property.1⟩⟩
  have hi : Function.Injective toInside := by
    rintro ⟨d, i⟩ ⟨e, j⟩ he
    have hp : (pick d i).val = (pick e j).val := congrArg (fun v => v.val.val) he
    have hpe : (pick d i).val ∈ (m.orient e).MatchFace root := hp.symm ▸ (pick e j).property.1
    have hd : d = e := m.orientations_eq_of_pair_tight
      ((m.orient d).matchFace_tight (pick d i).property.1)
      ((m.orient e).matchFace_tight hpe)
    subst e
    have hje : i = j := (pick d).injective (Subtype.ext hp)
    subst j
    rfl
  have hc := Nat.card_le_card_of_injective toInside hi
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma] at hc
  simpa only [Fintype.card_fin, number] using hc

theorem almostPerfect_facet_lower [Fintype V] [DecidableEq V] [Nontrivial V] [Fintype M] [Nonempty M]
    (hm : m.IsMaximum) (hG : G.Connected) (hn : ¬G.IsBipartite) (root : V)
    (hr : Nat.card m.Uncovered ≤ 1) :
    (2 + Nat.card m.Uncovered) * 2 ^ Fintype.card M ≤ Nat.card {F // IsFacet G F} := by
  classical
  let n := Nat.card m.Uncovered
  let p (d : M → Bool) := (m.orient d).Strong
  let : Fintype m.StrongOrientation := Fintype.ofFinite _
  have hs : (∑ d : M → Bool, if p d then 1 else 0) = Nat.card m.StrongOrientation := by
    rw [Finset.sum_boole, Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype p).symm
  have hterm (d : M → Bool) :
      (m.orient d).matchFaceVertexLower n + (if p d then 1 else 0) = 2 + n := by
    by_cases he : p d <;> simp only [p, matchFaceVertexLower] at he ⊢ <;> simp [he] <;> omega
  have htotal : (∑ d : M → Bool, (m.orient d).matchFaceVertexLower n) + Nat.card m.StrongOrientation =
      (2 + n) * 2 ^ Fintype.card M := by
    rw [← hs, ← Finset.sum_add_distrib]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, smul_eq_mul]
    exact Nat.mul_comm _ _
  have hi := m.sum_matchFaceVertexLower_le_inside hG root hr
  have ho := m.strongOrientations_le_outside hm hG hn root
  let : Finite ((polar G root).extremePoints ℝ) := finite_polar_vertices hG root
  let q (v : (polar G root).extremePoints ℝ) := ∃ d : M → Bool, v.val ∈ (m.orient d).MatchFace root
  have hc := Nat.card_congr (Equiv.sumCompl q)
  change Nat.card (m.InsideVertex root ⊕ m.OutsideVertex root) = Nat.card ((polar G root).extremePoints ℝ) at hc
  rw [Nat.card_sum, Nat.card_congr (polarVerticesEquivFacets hG root)] at hc
  exact htotal.symm.trans_le ((Nat.add_le_add hi ho).trans_eq hc)

end IndexedMatching

theorem balancedFacetMinimum_lt_nonbipartite [Fintype V] [DecidableEq V] [Nontrivial V]
    (hG : G.Connected) (hn : ¬G.IsBipartite) (root : V) :
    balancedFacetMinimum (Fintype.card V) < Nat.card {F // IsFacet G F} := by
  obtain ⟨k, m, hm⟩ := exists_maximum_matching G
  by_cases hr : 2 ≤ Nat.card m.Uncovered
  · exact m.balancedFacetMinimum_lt_of_two_uncovered hm hG root hr
  have hcard := m.card_eq
  rw [Fintype.card_fin] at hcard
  have hnV := Fintype.one_lt_card (α := V)
  let : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have h := m.almostPerfect_facet_lower hm hG hn root (by omega)
  rw [Fintype.card_fin] at h
  have hu : Nat.card m.Uncovered = 0 ∨ Nat.card m.Uncovered = 1 := by omega
  rcases hu with hu | hu
  · rw [hu, add_zero] at h hcard
    rw [hcard, balancedFacetMinimum_even, pow_succ]
    have hp : 0 < (2 : ℕ) ^ k := by positivity
    omega
  · rw [hu] at h hcard
    rw [hcard, balancedFacetMinimum_odd]
    have hp : 0 < (2 : ℕ) ^ k := by positivity
    omega

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeMinimum.lean =====
section
/-! The global minimum and the unique isomorphism class of minimizers in
Braun–Bruegge, Conjecture 2(3)–(4). -/

open Set

namespace BraunBruegge

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private theorem polar_vertex_relabel [Fintype V] [Fintype W] (e : G ≃g H) {root : V} {f : V → ℝ}
    (hf : f ∈ (polar G root).extremePoints ℝ) : f ∘ e.symm ∈ (polar H (e root)).extremePoints ℝ := by
  obtain ⟨hp, ht⟩ := mem_extreme_polar_iff.mp hf
  refine mem_extreme_polar_iff.mpr ⟨⟨?_, ?_⟩, ?_⟩
  · simpa only [Function.comp_apply, RelIso.symm_apply_apply] using hp.1
  · intro u v he
    exact hp.2 (e.symm.map_rel_iff.mpr he)
  · let i : tightGraph G f ≃g tightGraph H (f ∘ e.symm) := {
      toEquiv := e.toEquiv
      map_rel_iff' := by
        intro u v
        change H.Adj (e u) (e v) ∧ |f (e.symm (e u)) - f (e.symm (e v))| = 1 ↔
          G.Adj u v ∧ |f u - f v| = 1
        rw [e.map_rel_iff, e.symm_apply_apply, e.symm_apply_apply] }
    exact i.connected_iff.mp ht

noncomputable def polarVerticesRelabel [Fintype V] [Fintype W] (e : G ≃g H) (root : V) :
    (polar G root).extremePoints ℝ ≃ (polar H (e root)).extremePoints ℝ where
  toFun f := ⟨f.val ∘ e.symm, polar_vertex_relabel e f.property⟩
  invFun f := ⟨f.val ∘ e, by
    simpa only [RelIso.symm_apply_apply, RelIso.symm_symm] using polar_vertex_relabel e.symm f.property⟩
  left_inv f := by
    apply Subtype.ext
    funext v
    simp [Function.comp_apply]
  right_inv f := by
    apply Subtype.ext
    funext v
    simp [Function.comp_apply]

theorem facet_card_relabel [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [Nontrivial V] [Nontrivial W] (e : G ≃g H) (hG : G.Connected) (root : V) :
    Nat.card {F // IsFacet G F} = Nat.card {F // IsFacet H F} := by
  rw [← Nat.card_congr (polarVerticesEquivFacets hG root),
    ← Nat.card_congr (polarVerticesEquivFacets (e.connected_iff.mp hG) (e root))]
  exact Nat.card_congr (polarVerticesRelabel e root)

def balancedCompleteBipartite (n : ℕ) : SimpleGraph (Fin (n / 2) ⊕ Fin ((n + 1) / 2)) :=
  completeBipartiteGraph _ _

theorem balancedCompleteBipartite_connected (n : ℕ) (hn : 2 ≤ n) : (balancedCompleteBipartite n).Connected := by
  let : Nonempty (Fin ((n + 1) / 2)) := ⟨⟨0, by omega⟩⟩
  exact complete_bipartite_connected ⟨0, by omega⟩

theorem card_balancedCompleteBipartite_facets (n : ℕ) (hn : 2 ≤ n) :
    Nat.card {F // IsFacet (balancedCompleteBipartite n) F} = balancedFacetMinimum n := by
  let : Nonempty (Fin ((n + 1) / 2)) := ⟨⟨0, by omega⟩⟩
  change Nat.card {F // IsFacet (completeBipartiteGraph (Fin (n / 2)) (Fin ((n + 1) / 2))) F} =
    2 ^ (n / 2) + 2 ^ ((n + 1) / 2) - 2
  simpa only [Fintype.card_fin] using
    (card_complete_bipartite_facets (R := Fin ((n + 1) / 2)) (⟨0, by omega⟩ : Fin (n / 2)))

private def completeBipartiteSwap (L R : Type*) : completeBipartiteGraph L R ≃g completeBipartiteGraph R L where
  toEquiv := Equiv.sumComm L R
  map_rel_iff' := by
    rintro (u | u) (v | v) <;> simp [completeBipartiteGraph]

private theorem bipartite_minimum_and_class [Fintype V] [DecidableEq V] [Nontrivial V]
    (hG : G.Connected) (hB : G.IsBipartite) (root : V) :
    balancedFacetMinimum (Fintype.card V) ≤ Nat.card {F // IsFacet G F} ∧
      (balancedFacetMinimum (Fintype.card V) = Nat.card {F // IsFacet G F} →
        Nonempty (G ≃g balancedCompleteBipartite (Fintype.card V))) := by
  classical
  obtain ⟨c, hc⟩ := hB
  let b : V → Bool := finTwoEquiv ∘ c
  let L := {v : V // b v = true}
  let R := {v : V // b v ≠ true}
  let E : L ⊕ R ≃ V := Equiv.sumCompl (fun v => b v = true)
  let K := G.comap E
  let iso : K ≃g G := SimpleGraph.Iso.comap E G
  have adj_ne {u v : V} (e : G.Adj u v) : b u ≠ b v := fun he => hc e (finTwoEquiv.injective he)
  obtain ⟨v, hv⟩ := hG.preconnected.exists_adj_of_nontrivial root
  have hl : Nonempty L := by
    cases h : b root
    · exact ⟨⟨v, by simpa [h] using (adj_ne hv).symm⟩⟩
    · exact ⟨⟨root, h⟩⟩
  let : Nonempty R := by
    cases h : b root
    · exact ⟨⟨root, by simp [h]⟩⟩
    · exact ⟨⟨v, h ▸ (adj_ne hv).symm⟩⟩
  obtain ⟨a⟩ := hl
  let : Fintype L := Fintype.ofFinite _
  let : Fintype R := Fintype.ofFinite _
  let : Nontrivial (L ⊕ R) := ⟨⟨.inl a, .inr (Classical.choice ‹Nonempty R›), Sum.inl_ne_inr⟩⟩
  have hK : K ≤ completeBipartiteGraph L R := by
    intro x y he
    have h := adj_ne (show G.Adj (E x) (E y) from he)
    cases x with
    | inl x =>
      cases y with
      | inl y => exact False.elim (h (x.property.trans y.property.symm))
      | inr y => simp [completeBipartiteGraph]
    | inr x =>
      cases y with
      | inl y => simp [completeBipartiteGraph]
      | inr y =>
        have hx : b x.val = false := Bool.eq_false_iff.mpr x.property
        have hy : b y.val = false := Bool.eq_false_iff.mpr y.property
        exact False.elim (h (hx.trans hy.symm))
  have h := balanced_complete_bipartite_minimum (iso.connected_iff.mpr hG) hK a
  dsimp only at h
  have hn : Fintype.card L + Fintype.card R = Fintype.card V := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr E
  have hcard := facet_card_relabel iso (iso.connected_iff.mpr hG) (.inl a)
  rw [hn, hcard] at h
  refine ⟨h.1, fun he => ?_⟩
  obtain ⟨hk, hab, hba⟩ := h.2.mp he
  have hsort : (Fintype.card L = Fintype.card V / 2 ∧ Fintype.card R = (Fintype.card V + 1) / 2) ∨
      (Fintype.card R = Fintype.card V / 2 ∧ Fintype.card L = (Fintype.card V + 1) / 2) := by omega
  have hk' : K = completeBipartiteGraph L R := hk
  have j : G ≃g completeBipartiteGraph L R := by
    rw [← hk']
    exact iso.symm
  rcases hsort with ⟨hl, hr⟩ | ⟨hr, hl⟩
  · exact ⟨j.trans (SimpleGraph.completeBipartiteGraphCongr (Fintype.equivFinOfCardEq hl) (Fintype.equivFinOfCardEq hr))⟩
  · exact ⟨(j.trans (completeBipartiteSwap L R)).trans
      (SimpleGraph.completeBipartiteGraphCongr (Fintype.equivFinOfCardEq hr) (Fintype.equivFinOfCardEq hl))⟩

/-- Every finite connected graph on at least two vertices has at least as
many facets as the balanced complete bipartite graph, with equality precisely
for that graph up to isomorphism. -/
theorem braun_bruegge_minimum_facets [Fintype V] [DecidableEq V]
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    balancedFacetMinimum (Fintype.card V) ≤ Nat.card {F // IsFacet G F} ∧
      (balancedFacetMinimum (Fintype.card V) = Nat.card {F // IsFacet G F} ↔
        Nonempty (G ≃g balancedCompleteBipartite (Fintype.card V))) := by
  classical
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let root : V := Classical.choice hG.nonempty
  have hforward : balancedFacetMinimum (Fintype.card V) ≤ Nat.card {F // IsFacet G F} ∧
      (balancedFacetMinimum (Fintype.card V) = Nat.card {F // IsFacet G F} →
        Nonempty (G ≃g balancedCompleteBipartite (Fintype.card V))) := by
    by_cases hB : G.IsBipartite
    · exact bipartite_minimum_and_class hG hB root
    · have h := balancedFacetMinimum_lt_nonbipartite hG hB root
      exact ⟨h.le, fun he => (h.ne he).elim⟩
  refine ⟨hforward.1, hforward.2, ?_⟩
  rintro ⟨e⟩
  let : Nontrivial (Fin (Fintype.card V / 2) ⊕ Fin ((Fintype.card V + 1) / 2)) :=
    ⟨⟨.inl ⟨0, by omega⟩, .inr ⟨0, by omega⟩, Sum.inl_ne_inr⟩⟩
  rw [facet_card_relabel e hG root, card_balancedCompleteBipartite_facets _ hn]

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicBridgePolar.lean =====
section
/-! A normalized polar vertex across a bridge is a pair of normalized
vertices on the two sides and a choice of sign for the bridge difference. -/

open Set
open scoped Sym2

namespace BraunBruegge

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private def leftPotential (f : V ⊕ W → ℝ) : V → ℝ := f ∘ Sum.inl

private def rightPotential (v : W) (f : V ⊕ W → ℝ) (x : W) : ℝ := f (.inr x) - f (.inr v)

private theorem rightPotential_diff (v : W) (f : V ⊕ W → ℝ) (a b : W) :
    rightPotential v f a - rightPotential v f b = f (.inr a) - f (.inr b) := by
  unfold rightPotential
  ring

private theorem mem_bridgeJoin_polar_iff (u : V) (v : W) {f : V ⊕ W → ℝ} :
    f ∈ polar (bridgeJoin G H u v) (.inl u) ↔ leftPotential f ∈ polar G u ∧
      rightPotential v f ∈ polar H v ∧ |f (.inr v) - f (.inl u)| ≤ 1 := by
  constructor
  · intro hf
    refine ⟨⟨hf.1, fun _ _ e => hf.2 (show (bridgeJoin G H u v).Adj (.inl _) (.inl _) from e)⟩, ⟨by simp [rightPotential], ?_⟩, ?_⟩
    · intro a b e
      rw [rightPotential_diff]
      exact hf.2 (show (bridgeJoin G H u v).Adj (.inr a) (.inr b) from e)
    · exact hf.2 (show (bridgeJoin G H u v).Adj (.inr v) (.inl u) from ⟨rfl, rfl, trivial⟩)
  · rintro ⟨hG, hH, hgap⟩
    refine ⟨hG.1, ?_⟩
    rintro (a | a) (b | b) e
    · exact hG.2 e
    · obtain ⟨rfl, rfl, _⟩ := e
      rwa [abs_sub_comm]
    · obtain ⟨rfl, rfl, _⟩ := e
      exact hgap
    · have h := hH.2 (show H.Adj a b from e)
      rwa [rightPotential_diff] at h

private theorem tightGraph_bridgeJoin (G : SimpleGraph V) (H : SimpleGraph W) (u : V) (v : W) (f : V ⊕ W → ℝ) :
    tightGraph (bridgeJoin G H u v) f = bridgeJoin
      (tightGraph G (leftPotential f)) (tightGraph H (rightPotential v f)) u v
        (|f (.inr v) - f (.inl u)| = 1) := by
  ext a b
  rcases a with a | a <;> rcases b with b | b
  · rfl
  · change ((a = u ∧ b = v ∧ True) ∧ |f (.inl a) - f (.inr b)| = 1) ↔
      a = u ∧ b = v ∧ |f (.inr v) - f (.inl u)| = 1
    constructor
    · rintro ⟨⟨rfl, rfl, _⟩, h⟩
      exact ⟨rfl, rfl, by rwa [abs_sub_comm]⟩
    · rintro ⟨rfl, rfl, h⟩
      exact ⟨⟨rfl, rfl, trivial⟩, by rwa [abs_sub_comm]⟩
  · change ((b = u ∧ a = v ∧ True) ∧ |f (.inr a) - f (.inl b)| = 1) ↔
      b = u ∧ a = v ∧ |f (.inr v) - f (.inl u)| = 1
    constructor
    · rintro ⟨⟨rfl, rfl, _⟩, h⟩
      exact ⟨rfl, rfl, h⟩
    · rintro ⟨rfl, rfl, h⟩
      exact ⟨⟨rfl, rfl, trivial⟩, h⟩
  · change (H.Adj a b ∧ |f (.inr a) - f (.inr b)| = 1) ↔
      H.Adj a b ∧ |rightPotential v f a - rightPotential v f b| = 1
    rw [rightPotential_diff]

private theorem mem_extreme_bridgeJoin_iff [Fintype V] [Fintype W] (u : V) (v : W) {f : V ⊕ W → ℝ} :
    f ∈ (polar (bridgeJoin G H u v) (.inl u)).extremePoints ℝ ↔
      leftPotential f ∈ (polar G u).extremePoints ℝ ∧ rightPotential v f ∈ (polar H v).extremePoints ℝ ∧
      |f (.inr v) - f (.inl u)| = 1 := by
  rw [mem_extreme_polar_iff, mem_extreme_polar_iff, mem_extreme_polar_iff, mem_bridgeJoin_polar_iff,
    tightGraph_bridgeJoin, bridgeJoin_connected_iff]
  constructor
  · rintro ⟨⟨hg, hh, _⟩, cg, ch, h⟩
    exact ⟨⟨hg, cg⟩, ⟨hh, ch⟩, h⟩
  · rintro ⟨⟨hg, cg⟩, ⟨hh, ch⟩, h⟩
    exact ⟨⟨hg, hh, h.le⟩, cg, ch, h⟩

private def pasteBridge (g : V → ℝ) (h : W → ℝ) (shift : ℝ) : V ⊕ W → ℝ :=
  Sum.elim g (fun x => h x + shift)

private theorem pasteBridge_right (v : W) (g : V → ℝ) (h : W → ℝ) (shift : ℝ) (hn : h v = 0) :
    rightPotential v (pasteBridge g h shift) = h := by
  funext x
  simp [rightPotential, pasteBridge, hn]

noncomputable def bridgeJoinPolarEquiv [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) (u : V) (v : W) :
    (polar (bridgeJoin G H u v) (.inl u)).extremePoints ℝ ≃
      (polar G u).extremePoints ℝ × (polar H v).extremePoints ℝ × {s : ℝ // |s| = 1} where
  toFun f :=
    (⟨leftPotential f.val, ((mem_extreme_bridgeJoin_iff u v).mp f.property).1⟩,
      ⟨rightPotential v f.val, ((mem_extreme_bridgeJoin_iff u v).mp f.property).2.1⟩,
      ⟨f.val (.inr v), by
        simpa only [f.property.1.1, sub_zero] using ((mem_extreme_bridgeJoin_iff u v).mp f.property).2.2⟩)
  invFun w := by
    let f := pasteBridge w.1.val w.2.1.val w.2.2.val
    have hL : leftPotential f = w.1.val := rfl
    have hR := pasteBridge_right v w.1.val w.2.1.val w.2.2.val w.2.1.property.1.1
    refine ⟨f, (mem_extreme_bridgeJoin_iff u v).mpr ⟨hL.symm ▸ w.1.property, hR.symm ▸ w.2.1.property, ?_⟩⟩
    change |w.2.1.val v + w.2.2.val - w.1.val u| = 1
    rw [w.2.1.property.1.1, w.1.property.1.1, zero_add, sub_zero]
    exact w.2.2.property
  left_inv f := by
    apply Subtype.ext
    funext x
    rcases x with x | x
    · rfl
    · change f.val (.inr x) - f.val (.inr v) + f.val (.inr v) = f.val (.inr x)
      exact sub_add_cancel _ _
  right_inv w := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · exact Subtype.ext (pasteBridge_right v w.1.val w.2.1.val w.2.2.val w.2.1.property.1.1)
    · apply Subtype.ext
      change w.2.1.val v + w.2.2.val = w.2.2.val
      rw [w.2.1.property.1.1, zero_add]

private theorem bridgeSign_card : Nat.card {s : ℝ // |s| = 1} = 2 := by
  let f : Bool → {s : ℝ // |s| = 1} := fun b => ⟨if b then 1 else -1, by cases b <;> norm_num⟩
  have hB : Function.Bijective f := by
    constructor
    · intro a b h
      have e := congrArg Subtype.val h
      revert e
      cases a <;> cases b <;> norm_num [f]
    · intro x
      rcases (abs_eq (by norm_num : 0 ≤ (1 : ℝ))).mp x.property with h | h
      · exact ⟨true, Subtype.ext h.symm⟩
      · exact ⟨false, Subtype.ext h.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hB)]
  simp

theorem bridgeJoin_polar_vertex_card [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) (u : V) (v : W) :
    Nat.card ((polar (bridgeJoin G H u v) (.inl u)).extremePoints ℝ) =
      2 * Nat.card ((polar G u).extremePoints ℝ) * Nat.card ((polar H v).extremePoints ℝ) := by
  rw [Nat.card_congr (bridgeJoinPolarEquiv G H u v), Nat.card_prod, Nat.card_prod, bridgeSign_card]
  ac_rfl

theorem bridgeDeletion_polar_vertex_card [Fintype V] {u v : V} (hG : G.Connected) (he : G.Adj u v)
    (hb : G.IsBridge s(u, v)) :
    Nat.card ((polar G u).extremePoints ℝ) =
      2 * Nat.card ((polar (bridgeLeft G u v).toSimpleGraph (bridgeLeftRoot G u v)).extremePoints ℝ) *
        Nat.card ((polar (bridgeRight G u v).toSimpleGraph (bridgeRightRoot G u v)).extremePoints ℝ) := by
  classical
  let e := bridgePartitionGraphIso hG he hb
  have h := Nat.card_congr (polarVerticesRelabel e (.inl (bridgeLeftRoot G u v)))
  change Nat.card ((polar (bridgeJoin _ _ _ _) (.inl (bridgeLeftRoot G u v))).extremePoints ℝ) =
    Nat.card ((polar G u).extremePoints ℝ) at h
  rw [← h]
  exact bridgeJoin_polar_vertex_card _ _ _ _

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicBridgeCounts.lean =====
section
/-! Cardinalities of vertices, edges and normalized polar vertices across
a bridge. These identities apply even when a side is a single vertex. -/

open Set
open scoped Sym2

namespace BraunBruegge

variable {V W : Type*}

private theorem stepMaps_disjoint_left_right (e : Sym2 V) (f : Sym2 W) :
    e.map (Sum.inl : V → V ⊕ W) ≠ f.map Sum.inr := by
  obtain ⟨x, y⟩ := e
  obtain ⟨a, b⟩ := f
  simp

private theorem stepMaps_disjoint_left_bridge (e : Sym2 V) (u : V) (v : W) :
    e.map (Sum.inl : V → V ⊕ W) ≠ s(.inl u, .inr v) := by
  obtain ⟨x, y⟩ := e
  simp

private theorem stepMaps_disjoint_right_bridge (e : Sym2 W) (u : V) (v : W) :
    e.map (Sum.inr : W → V ⊕ W) ≠ s(.inl u, .inr v) := by
  obtain ⟨x, y⟩ := e
  simp

noncomputable def bridgeJoinEdgesEquiv (G : SimpleGraph V) (H : SimpleGraph W) (u : V) (v : W) :
    (G.edgeSet ⊕ H.edgeSet) ⊕ Unit ≃ (bridgeJoin G H u v).edgeSet := by
  let J := bridgeJoin G H u v
  let l : G →g J := ⟨Sum.inl, fun e => e⟩
  let r : H →g J := ⟨Sum.inr, fun e => e⟩
  let e : J.edgeSet := ⟨s(.inl u, .inr v), show J.Adj (.inl u) (.inr v) from ⟨rfl, rfl, trivial⟩⟩
  let f : (G.edgeSet ⊕ H.edgeSet) ⊕ Unit → J.edgeSet :=
    Sum.elim (Sum.elim l.mapEdgeSet r.mapEdgeSet) (fun _ => e)
  apply Equiv.ofBijective f
  constructor
  · rintro ((a | a) | ⟨⟩) ((b | b) | ⟨⟩) h
    · have h' : a.val.map Sum.inl = b.val.map (Sum.inl : V → V ⊕ W) := congrArg Subtype.val h
      exact congrArg (fun x => Sum.inl (Sum.inl x)) (Subtype.ext (Sym2.map.injective Sum.inl_injective h'))
    · exact (stepMaps_disjoint_left_right a.val b.val (congrArg Subtype.val h)).elim
    · exact (stepMaps_disjoint_left_bridge a.val u v (congrArg Subtype.val h)).elim
    · exact (stepMaps_disjoint_left_right b.val a.val (congrArg Subtype.val h.symm)).elim
    · have h' : a.val.map Sum.inr = b.val.map (Sum.inr : W → V ⊕ W) := congrArg Subtype.val h
      exact congrArg (fun x => Sum.inl (Sum.inr x)) (Subtype.ext (Sym2.map.injective Sum.inr_injective h'))
    · exact (stepMaps_disjoint_right_bridge a.val u v (congrArg Subtype.val h)).elim
    · exact (stepMaps_disjoint_left_bridge b.val u v (congrArg Subtype.val h.symm)).elim
    · exact (stepMaps_disjoint_right_bridge b.val u v (congrArg Subtype.val h.symm)).elim
    · rfl
  · rintro ⟨pair, hp⟩
    induction pair using Sym2.inductionOn with
    | hf x y =>
      have hx : J.Adj x y := hp
      rcases x with x | x <;> rcases y with y | y
      · exact ⟨.inl (.inl ⟨s(x, y), hx⟩), rfl⟩
      · obtain ⟨rfl, rfl, _⟩ := hx
        exact ⟨.inr (), rfl⟩
      · obtain ⟨rfl, rfl, _⟩ := hx
        exact ⟨.inr (), Subtype.ext Sym2.eq_swap⟩
      · exact ⟨.inl (.inr ⟨s(x, y), hx⟩), rfl⟩

theorem bridgeJoin_edge_card [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) (u : V) (v : W) :
    Nat.card (bridgeJoin G H u v).edgeSet = Nat.card G.edgeSet + Nat.card H.edgeSet + 1 := by
  rw [← Nat.card_congr (bridgeJoinEdgesEquiv G H u v), Nat.card_sum, Nat.card_sum]
  simp

theorem bridgeDeletion_cardinalities [Fintype V] {G : SimpleGraph V} {u v : V} (hG : G.Connected) (he : G.Adj u v)
    (hb : G.IsBridge s(u, v)) :
    Nat.card V = Nat.card (bridgeLeft G u v) + Nat.card (bridgeRight G u v) ∧
      Nat.card G.edgeSet = Nat.card (bridgeLeft G u v).toSimpleGraph.edgeSet +
        Nat.card (bridgeRight G u v).toSimpleGraph.edgeSet + 1 := by
  classical
  let e := bridgePartitionGraphIso hG he hb
  constructor
  · rw [← Nat.card_congr e.toEquiv, Nat.card_sum]
  · rw [← Nat.card_congr e.mapEdgeSet]
    exact bridgeJoin_edge_card _ _ _ _

private def normalizeAt (v : V) (f : V → ℝ) : V → ℝ := fun x => f x - f v

private theorem normalizeAt_diff (v : V) (f : V → ℝ) (a b : V) :
    normalizeAt v f a - normalizeAt v f b = f a - f b := by
  unfold normalizeAt
  ring

private theorem normalizeAt_mem_extreme [Fintype V] {G : SimpleGraph V} {u : V} (v : V) {f : V → ℝ}
    (h : f ∈ (polar G u).extremePoints ℝ) : normalizeAt v f ∈ (polar G v).extremePoints ℝ := by
  obtain ⟨hp, hc⟩ := mem_extreme_polar_iff.mp h
  apply mem_extreme_polar_iff.mpr
  refine ⟨⟨by simp [normalizeAt], ?_⟩, ?_⟩
  · intro a b he
    rw [normalizeAt_diff]
    exact hp.2 he
  · have ht : tightGraph G (normalizeAt v f) = tightGraph G f := by
      ext a b
      change (G.Adj a b ∧ |normalizeAt v f a - normalizeAt v f b| = 1) ↔ G.Adj a b ∧ |f a - f b| = 1
      rw [normalizeAt_diff]
    rwa [ht]

noncomputable def polarVerticesChangeRoot [Fintype V] (G : SimpleGraph V) (u v : V) :
    (polar G u).extremePoints ℝ ≃ (polar G v).extremePoints ℝ where
  toFun f := ⟨normalizeAt v f.val, normalizeAt_mem_extreme v f.property⟩
  invFun f := ⟨normalizeAt u f.val, normalizeAt_mem_extreme u f.property⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    change (f.val x - f.val v) - (f.val u - f.val v) = f.val x
    rw [f.property.1.1]
    ring
  right_inv f := by
    apply Subtype.ext
    funext x
    change (f.val x - f.val u) - (f.val v - f.val u) = f.val x
    rw [f.property.1.1]
    ring

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicTree.lean =====
section
/-! A tree contributes one independent sign for every edge. The normalized
polar convention assigns cardinal one to a tree with only one vertex. -/

open scoped Sym2

namespace BraunBruegge

universe u

variable {V : Type u}

theorem singleton_polar_vertex_card [Fintype V] [Subsingleton V] (G : SimpleGraph V) (r : V) :
    Nat.card ((polar G r).extremePoints ℝ) = 1 := by
  have hzero : (0 : V → ℝ) ∈ (polar G r).extremePoints ℝ := by
    let _ : Nonempty V := ⟨r⟩
    apply mem_extreme_polar_iff.mpr
    exact ⟨⟨rfl, fun {a b} e => (e.ne (Subsingleton.elim a b)).elim⟩,
      ⟨SimpleGraph.Preconnected.of_subsingleton⟩⟩
  let z : (polar G r).extremePoints ℝ := ⟨0, hzero⟩
  let e : (polar G r).extremePoints ℝ ≃ Unit :=
    ⟨fun _ => (), fun _ => z, fun f => by
      apply Subtype.ext
      funext x
      have hxr : x = r := Subsingleton.elim _ _
      rw [hxr]
      exact f.property.1.1.symm, fun _ => rfl⟩
  rw [Nat.card_congr e]
  simp

private theorem vertex_card_add_one_of_tree [Finite V] {G : SimpleGraph V} (hG : G.IsTree) :
    Nat.card V = Nat.card G.edgeSet + 1 :=
  (SimpleGraph.isTree_iff_connected_and_card.mp hG).2.symm

/-- A tree has exactly one independent binary choice per edge in its normalized polar. -/
theorem tree_polar_vertex_card [Fintype V] {G : SimpleGraph V} (hG : G.IsTree) (r : V) :
    Nat.card ((polar G r).extremePoints ℝ) = 2 ^ Nat.card G.edgeSet := by
  classical
  suffices h : ∀ n : ℕ, ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) (w : W),
      Nat.card W = n → H.IsTree →
        Nat.card ((polar H w).extremePoints ℝ) = 2 ^ Nat.card H.edgeSet from h _ V G r rfl hG
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ H w hCard hTree
    rcases subsingleton_or_nontrivial W with hSub | hNontrivial
    · have hOne : Nat.card W = 1 := by
        let _ : Unique W := ⟨⟨w⟩, fun _ => Subsingleton.elim _ _⟩
        simp
      have hZero : Nat.card H.edgeSet = 0 := by
        have := vertex_card_add_one_of_tree hTree
        omega
      rw [singleton_polar_vertex_card, hZero, pow_zero]
    · obtain ⟨b, he⟩ := hTree.connected.preconnected.exists_adj_of_nontrivial w
      have hb := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hTree.isAcyclic he
      let L := bridgeLeft H w b
      let R := bridgeRight H w b
      have hL : L.toSimpleGraph.IsTree := (hTree.isAcyclic.anti
        (SimpleGraph.deleteEdges_le _)).isTree_connectedComponent L
      have hR : R.toSimpleGraph.IsTree := (hTree.isAcyclic.anti
        (SimpleGraph.deleteEdges_le _)).isTree_connectedComponent R
      obtain ⟨hV, hE⟩ := bridgeDeletion_cardinalities hTree.connected he hb
      change Nat.card W = Nat.card L + Nat.card R at hV
      change Nat.card H.edgeSet = Nat.card L.toSimpleGraph.edgeSet + Nat.card R.toSimpleGraph.edgeSet + 1 at hE
      let _ : Nonempty L := ⟨bridgeLeftRoot H w b⟩
      let _ : Nonempty R := ⟨bridgeRightRoot H w b⟩
      have hLpos := Nat.card_pos (α := L)
      have hRpos := Nat.card_pos (α := R)
      have hLn : Nat.card L < n := by omega
      have hRn : Nat.card R < n := by omega
      rw [bridgeDeletion_polar_vertex_card hTree.connected he hb,
        ih (Nat.card L) hLn L L.toSimpleGraph (bridgeLeftRoot H w b) rfl hL,
        ih (Nat.card R) hRn R R.toSimpleGraph (bridgeRightRoot H w b) rfl hR,
        hE, pow_add, pow_add, pow_one]
      ac_rfl

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicUnicyclic.lean =====
section
/-! In a connected unicyclic graph, the single cycle gives the cycle facet
count and each remaining edge contributes a factor of two. -/

open scoped Sym2

namespace BraunBruegge

universe u

variable {V : Type u}

private theorem cycle_polar_eq_number (m : ℕ) (hm : 3 ≤ m) (r : Fin m) :
    Nat.card ((polar (SimpleGraph.cycleGraph m) r).extremePoints ℝ) = cycleFacetNumber m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  rw [Nat.card_congr (polarVerticesEquivFacets SimpleGraph.connected_cycleGraph_add_one r)]
  exact cycle_facets_eq_number _ hm

private theorem bridge_factor_combine (a b c : ℕ) :
    2 * (2 ^ a * c) * 2 ^ b = 2 ^ (a + b + 1) * c := by
  rw [pow_add, pow_add, pow_one]
  ac_rfl

/-- The exact number of normalized polar vertices for a connected graph
whose number of edges equals its number of vertices. -/
theorem unicyclic_polar_vertex_card [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (hRank : Nat.card G.edgeSet = Nat.card V) (r : V) :
    ∃ m b : ℕ, 3 ≤ m ∧ Nat.card V = m + b ∧
      Nat.card ((polar G r).extremePoints ℝ) = 2 ^ b * cycleFacetNumber m := by
  classical
  suffices h : ∀ n : ℕ, ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) (w : W),
      Nat.card W = n → H.Connected → Nat.card H.edgeSet = Nat.card W →
      ∃ m b : ℕ, 3 ≤ m ∧ Nat.card W = m + b ∧
        Nat.card ((polar H w).extremePoints ℝ) = 2 ^ b * cycleFacetNumber m from h _ V G r rfl hG hRank
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ H w hCard hConn hRank
    by_cases hNoBridge : ∀ e ∈ H.edgeSet, ¬H.IsBridge e
    · obtain ⟨k, ⟨iso⟩⟩ := bridgeless_unicyclic_is_cycle hConn hRank hNoBridge
      refine ⟨k + 3, 0, by omega, by simpa using (Nat.card_congr iso.symm.toEquiv), ?_⟩
      rw [pow_zero, one_mul, Nat.card_congr (polarVerticesRelabel iso.symm w)]
      exact cycle_polar_eq_number _ (by omega) _
    · obtain ⟨e, he, hb⟩ := by simpa only [not_forall, not_not] using hNoBridge
      induction e using Sym2.inductionOn with
      | hf a b =>
        let L := bridgeLeft H a b
        let R := bridgeRight H a b
        let lr := bridgeLeftRoot H a b
        let rr := bridgeRightRoot H a b
        have hAdj : H.Adj a b := he
        obtain ⟨hV, hE⟩ := bridgeDeletion_cardinalities hConn hAdj hb
        change Nat.card W = Nat.card L + Nat.card R at hV
        change Nat.card H.edgeSet = Nat.card L.toSimpleGraph.edgeSet + Nat.card R.toSimpleGraph.edgeSet + 1 at hE
        have hLC := L.connected_toSimpleGraph
        have hRC := R.connected_toSimpleGraph
        have hLle := hLC.card_vert_le_card_edgeSet_add_one
        have hRle := hRC.card_vert_le_card_edgeSet_add_one
        let _ : Nonempty L := ⟨lr⟩
        let _ : Nonempty R := ⟨rr⟩
        have hLpos := Nat.card_pos (α := L)
        have hRpos := Nat.card_pos (α := R)
        have hLn : Nat.card L < n := by omega
        have hRn : Nat.card R < n := by omega
        have hFac := bridgeDeletion_polar_vertex_card hConn hAdj hb
        rw [Nat.card_congr (polarVerticesChangeRoot H w a)]
        change Nat.card ((polar H a).extremePoints ℝ) = _ at hFac
        by_cases hLeft : Nat.card L.toSimpleGraph.edgeSet = Nat.card L
        · have hRT : R.toSimpleGraph.IsTree :=
            SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hRC, by omega⟩
          obtain ⟨m, d, hm, hd, hp⟩ := ih (Nat.card L) hLn L L.toSimpleGraph lr rfl hLC hLeft
          refine ⟨m, d + Nat.card R.toSimpleGraph.edgeSet + 1, hm, by omega, ?_⟩
          rw [hFac, hp, tree_polar_vertex_card hRT rr, bridge_factor_combine]
        · have hLT : L.toSimpleGraph.IsTree :=
            SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hLC, by omega⟩
          have hRight : Nat.card R.toSimpleGraph.edgeSet = Nat.card R := by omega
          obtain ⟨m, d, hm, hd, hp⟩ := ih (Nat.card R) hRn R R.toSimpleGraph rr rfl hRC hRight
          refine ⟨m, d + Nat.card L.toSimpleGraph.edgeSet + 1, hm, by omega, ?_⟩
          rw [hFac, hp, tree_polar_vertex_card hLT lr, mul_right_comm, bridge_factor_combine]

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicBridgeReduction.lean =====
section
/-! To bound all connected bicyclic graphs it suffices to bound the
bridgeless cores. A bridge either separates the cycles or cuts off a tree. -/

open scoped Sym2

namespace BraunBruegge

universe u

variable {V : Type u}

theorem bicyclic_vertex_card_ge_four [Fintype V] {G : SimpleGraph V}
    (hRank : Nat.card G.edgeSet = Nat.card V + 1) : 4 ≤ Nat.card V := by
  classical
  have hle := SimpleGraph.card_edgeFinset_le_card_choose_two (G := G)
  rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hRank] at hle
  by_contra! hn
  interval_cases Nat.card V <;> norm_num [Nat.choose] at hle

private theorem bicyclic_bridge_tree_factor (a b : ℕ) :
    2 * a * 2 ^ b = 2 ^ (b + 1) * a := by
  rw [pow_succ]
  ac_rfl

private theorem bicyclic_bridge_two_cycles_factor (a b x y : ℕ) :
    2 * (2 ^ a * x) * (2 ^ b * y) = 2 ^ (a + b + 1) * (x * y) := by
  rw [pow_add, pow_add, pow_one]
  ac_rfl

/-- The sharp bicyclic bound follows from the bound for bridgeless bicyclic graphs. -/
theorem bicyclic_polar_bound_of_bridgeless [Fintype V] {G : SimpleGraph V}
    (core : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) (w : W),
      H.Connected → Nat.card H.edgeSet = Nat.card W + 1 →
      (∀ e ∈ H.edgeSet, ¬H.IsBridge e) →
      Nat.card ((polar H w).extremePoints ℝ) ≤ wedgeBenchmark (Nat.card H.edgeSet))
    (hG : G.Connected) (hRank : Nat.card G.edgeSet = Nat.card V + 1) (r : V) :
    Nat.card ((polar G r).extremePoints ℝ) ≤ wedgeBenchmark (Nat.card G.edgeSet) := by
  classical
  suffices h : ∀ n : ℕ, ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) (w : W),
      Nat.card W = n → H.Connected → Nat.card H.edgeSet = Nat.card W + 1 →
      Nat.card ((polar H w).extremePoints ℝ) ≤ wedgeBenchmark (Nat.card H.edgeSet) from
    h _ V G r rfl hG hRank
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ H w hCard hConn hRank
    by_cases hNoBridge : ∀ e ∈ H.edgeSet, ¬H.IsBridge e
    · exact core W H w hConn hRank hNoBridge
    · obtain ⟨e, he, hb⟩ := by simpa only [not_forall, not_not] using hNoBridge
      induction e using Sym2.inductionOn with
      | hf a b =>
        let L := bridgeLeft H a b
        let R := bridgeRight H a b
        let lr := bridgeLeftRoot H a b
        let rr := bridgeRightRoot H a b
        have hAdj : H.Adj a b := he
        obtain ⟨hV, hE⟩ := bridgeDeletion_cardinalities hConn hAdj hb
        change Nat.card W = Nat.card L + Nat.card R at hV
        change Nat.card H.edgeSet = Nat.card L.toSimpleGraph.edgeSet + Nat.card R.toSimpleGraph.edgeSet + 1 at hE
        have hLC := L.connected_toSimpleGraph
        have hRC := R.connected_toSimpleGraph
        have hLle := hLC.card_vert_le_card_edgeSet_add_one
        have hRle := hRC.card_vert_le_card_edgeSet_add_one
        let _ : Nonempty L := ⟨lr⟩
        let _ : Nonempty R := ⟨rr⟩
        have hLpos := Nat.card_pos (α := L)
        have hRpos := Nat.card_pos (α := R)
        have hLn : Nat.card L < n := by omega
        have hRn : Nat.card R < n := by omega
        rw [Nat.card_congr (polarVerticesChangeRoot H w a), bridgeDeletion_polar_vertex_card hConn hAdj hb]
        by_cases hLeft : Nat.card L.toSimpleGraph.edgeSet + 1 = Nat.card L
        · have hLT : L.toSimpleGraph.IsTree := SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hLC, hLeft⟩
          have hRight : Nat.card R.toSimpleGraph.edgeSet = Nat.card R + 1 := by omega
          have hRfive : 5 ≤ Nat.card R.toSimpleGraph.edgeSet := by
            have := bicyclic_vertex_card_ge_four hRight
            omega
          have hR := ih (Nat.card R) hRn R R.toSimpleGraph rr rfl hRC hRight
          rw [tree_polar_vertex_card hLT lr, mul_right_comm, bicyclic_bridge_tree_factor]
          refine (Nat.mul_le_mul_left _ hR).trans ?_
          rw [show Nat.card H.edgeSet = Nat.card R.toSimpleGraph.edgeSet + (Nat.card L.toSimpleGraph.edgeSet + 1) by omega]
          exact wedgeBenchmark_bridge_le _ _ hRfive
        · by_cases hRight : Nat.card R.toSimpleGraph.edgeSet + 1 = Nat.card R
          · have hRT : R.toSimpleGraph.IsTree := SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hRC, hRight⟩
            have hLeft' : Nat.card L.toSimpleGraph.edgeSet = Nat.card L + 1 := by omega
            have hLfive : 5 ≤ Nat.card L.toSimpleGraph.edgeSet := by
              have := bicyclic_vertex_card_ge_four hLeft'
              omega
            have hL := ih (Nat.card L) hLn L L.toSimpleGraph lr rfl hLC hLeft'
            rw [tree_polar_vertex_card hRT rr, bicyclic_bridge_tree_factor]
            refine (Nat.mul_le_mul_left _ hL).trans ?_
            rw [hE, Nat.add_assoc]
            exact wedgeBenchmark_bridge_le _ _ hLfive
          · have hLeft' : Nat.card L.toSimpleGraph.edgeSet = Nat.card L := by omega
            have hRight' : Nat.card R.toSimpleGraph.edgeSet = Nat.card R := by omega
            obtain ⟨x, p, hx, hp, hLp⟩ := unicyclic_polar_vertex_card hLC hLeft' lr
            obtain ⟨y, q, hy, hq, hRp⟩ := unicyclic_polar_vertex_card hRC hRight' rr
            rw [hLp, hRp, bicyclic_bridge_two_cycles_factor]
            rw [show Nat.card H.edgeSet = x + y + (p + q + 1) by omega]
            simpa only [mul_assoc] using cycleProducts_le_wedgeBenchmark x y (p + q + 1) hx hy

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicEar.lean =====
section
/-! A proper embedded subgraph of a connected bridgeless graph has an ear:
an edge between existing vertices or a path whose interior is outside
the given vertex set. The path may return to its starting vertex. -/

open scoped Sym2

namespace BraunBruegge

variable {V W : Type*}

/-- An ear joining two vertices of an embedded graph. A closed ear has at
least three edges, and a one-edge ear is an edge outside the embedded graph. -/
structure GraphEar (G C : SimpleGraph V) (S : Set V) where
  start : V
  finish : V
  start_mem : start ∈ S
  finish_mem : finish ∈ S
  length : ℕ
  positive : 0 < length
  vertex : ℕ → V
  vertex_zero : vertex 0 = start
  vertex_last : vertex length = finish
  step_adj : ∀ ⦃i⦄, i < length → G.Adj (vertex i) (vertex (i + 1))
  interior_outside : ∀ ⦃i⦄, 0 < i → i < length → vertex i ∉ S
  interior_injective : Set.InjOn vertex {i | 0 < i ∧ i < length}
  closed_length : start = finish → 3 ≤ length
  single_edge_new : length = 1 → ¬C.Adj start finish

/-- Find an ear of a proper embedded graph by following the first return
after crossing its vertex boundary. If it is spanning, use a missing edge. -/
theorem exists_graph_ear [Nonempty W] {A : SimpleGraph W} {G : SimpleGraph V}
    (f : W ↪ V) (hG : G.Connected) (hle : A.map f ≤ G) (hne : A.map f ≠ G)
    (hNoBridge : ∀ e ∈ G.edgeSet, ¬G.IsBridge e) :
    Nonempty (GraphEar G (A.map f) (Set.range f)) := by
  classical
  let S := Set.range f
  change Nonempty (GraphEar G (A.map f) S)
  by_cases hSpan : S = Set.univ
  · obtain ⟨e, he, hnew⟩ := Set.exists_of_ssubset
      (SimpleGraph.edgeSet_strict_mono (lt_of_le_of_ne hle hne))
    induction e using Sym2.inductionOn with
    | hf a b =>
      have hab : G.Adj a b := he
      refine ⟨{
        start := a
        finish := b
        start_mem := by simp [hSpan]
        finish_mem := by simp [hSpan]
        length := 1
        positive := by omega
        vertex := fun i => if i = 0 then a else b
        vertex_zero := by simp
        vertex_last := by simp
        step_adj := fun {i} hi => by
          have hi' : i = 0 := by omega
          simpa [hi'] using hab
        interior_outside := fun {i} hi hlt => by omega
        interior_injective := fun _ ha _ _ => (Nat.not_lt_of_ge ha.1 ha.2).elim
        closed_length := fun ha => (hab.ne ha).elim
        single_edge_new := fun _ h => hnew h }⟩
  · obtain ⟨x, hx⟩ : ∃ x, x ∉ S := by simpa [Set.eq_univ_iff_forall] using hSpan
    let t := f (Classical.choice (inferInstance : Nonempty W))
    have ht : t ∈ S := Set.mem_range_self _
    obtain ⟨p⟩ := hG.preconnected t x
    obtain ⟨d, _, hd, hOut⟩ := p.exists_boundary_dart S ht hx
    have hAdj : G.Adj d.fst d.snd := d.adj
    have hDelete := hG.preconnected.connected_deleteEdges_of_not_isBridge
      (hNoBridge s(d.fst, d.snd) hAdj)
    obtain ⟨q, hq⟩ := hDelete.exists_isPath d.snd d.fst
    have hFound : ∃ k, q.getVert k ∈ S ∧ k ≤ q.length :=
      ⟨q.length, q.getVert_length.symm ▸ hd, le_rfl⟩
    let k := Nat.find hFound
    have hk := Nat.find_spec hFound
    have hkBound : k ≤ q.length := hk.2
    have hkPos : 0 < k := by
      by_contra! hz
      have hz' : k = 0 := by omega
      have hmem : q.getVert k ∈ S := hk.1
      rw [hz', q.getVert_zero] at hmem
      exact hOut hmem
    have hBefore (i : ℕ) (hi : i < k) : q.getVert i ∉ S := fun h =>
      Nat.find_min hFound hi ⟨h, hi.le.trans hkBound⟩
    let v (i : ℕ) := if i = 0 then d.fst else q.getVert (i - 1)
    refine ⟨{
      start := d.fst
      finish := q.getVert k
      start_mem := hd
      finish_mem := hk.1
      length := k + 1
      positive := by omega
      vertex := v
      vertex_zero := by simp [v]
      vertex_last := by simp [v]
      step_adj := ?_
      interior_outside := ?_
      interior_injective := ?_
      closed_length := ?_
      single_edge_new := by omega }⟩
    · intro i hi
      rcases i with _ | i
      · simp [v]
      · have hlt : i < q.length := by omega
        simpa [v, Nat.succ_eq_add_one, Nat.add_assoc] using
          (SimpleGraph.deleteEdges_adj.mp (q.adj_getVert_succ hlt)).1
    · intro i hi hlt
      simpa [v, hi.ne'] using hBefore (i - 1) (by omega)
    · intro i hi j hj h
      change 0 < i ∧ i < k + 1 at hi
      change 0 < j ∧ j < k + 1 at hj
      have hh : q.getVert (i - 1) = q.getVert (j - 1) := by
        simpa [v, hi.1.ne', hj.1.ne'] using h
      have hij := hq.getVert_injOn (x₁ := i - 1) (x₂ := j - 1)
        (show i - 1 ≤ q.length by omega) (show j - 1 ≤ q.length by omega) hh
      omega
    · intro hc
      by_contra! hs
      have hkOne : k = 1 := by omega
      have hstep : 0 < q.length := by omega
      have hside := (SimpleGraph.deleteEdges_adj.mp (q.adj_getVert_succ hstep)).2
      have hEnd : q.getVert 1 = d.fst := hkOne ▸ hc.symm
      rw [q.getVert_zero, hEnd, Sym2.eq_swap] at hside
      exact hside (Set.mem_singleton _)

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicThetaGraph.lean =====
section
/-! The theta graph has two shared endpoints and three disjoint interiors.
The path lengths specify the vertices and all the edges. -/

open Set

namespace BraunBruegge

abbrev ThetaVertex (length : Fin 3 → ℕ) := Bool ⊕ (Σ p : Fin 3, Fin (length p - 1))

variable {length : Fin 3 → ℕ}

def thetaStart : ThetaVertex length := .inl false

def thetaFinish : ThetaVertex length := .inl true

def thetaPosition (p : Fin 3) (i : Fin (length p + 1)) : ThetaVertex length :=
  if h₀ : i.val = 0 then thetaStart else
    if h₁ : i.val = length p then thetaFinish else .inr ⟨p, ⟨i.val - 1, by
      have hi := i.isLt
      omega⟩⟩

def thetaLast (p : Fin 3) : Fin (length p + 1) := ⟨length p, by omega⟩

def thetaInterior (p : Fin 3) (i : Fin (length p - 1)) : Fin (length p + 1) :=
  ⟨i.val + 1, by have hi := i.isLt; omega⟩

@[simp] theorem thetaPosition_zero (p : Fin 3) : thetaPosition (length := length) p 0 = thetaStart := by
  simp [thetaPosition]

theorem thetaPosition_last (positive : ∀ p, 0 < length p) (p : Fin 3) :
    thetaPosition p (thetaLast (length := length) p) = thetaFinish := by
  simp [thetaPosition, thetaLast, (positive p).ne']

@[simp] theorem thetaPosition_interior (p : Fin 3) (i : Fin (length p - 1)) :
    thetaPosition p (thetaInterior p i) = (.inr ⟨p, i⟩ : ThetaVertex length) := by
  have he : i.val + 1 ≠ length p := by have hi := i.isLt; omega
  simp [thetaPosition, thetaInterior, he]

theorem thetaPosition_injective (p : Fin 3) : Function.Injective (thetaPosition (length := length) p) := by
  intro i j he
  apply Fin.ext
  unfold thetaPosition at he
  split_ifs at he with hi₀ hi₁ hj₀ hj₁ <;> simp [thetaStart, thetaFinish] at he ⊢ <;> omega

theorem thetaPosition_surjective (positive : ∀ p, 0 < length p) (v : ThetaVertex length) :
    ∃ p i, thetaPosition p i = v := by
  rcases v with (_ | _) | ⟨p, j⟩
  · exact ⟨0, 0, thetaPosition_zero 0⟩
  · exact ⟨0, thetaLast 0, thetaPosition_last positive 0⟩
  · exact ⟨p, thetaInterior p j, thetaPosition_interior p j⟩

def thetaLabels {α : Type*} (start finish : α) (values : (p : Fin 3) → Fin (length p + 1) → α) :
    ThetaVertex length → α := Sum.elim (fun b => if b then finish else start)
      (fun w => values w.1 (thetaInterior w.1 w.2))

theorem thetaLabels_position {α : Type*} {start finish : α}
    {values : (p : Fin 3) → Fin (length p + 1) → α}
    (h₀ : ∀ p, values p 0 = start) (h₁ : ∀ p, values p (thetaLast p) = finish)
    (p : Fin 3) (i : Fin (length p + 1)) : thetaLabels start finish values (thetaPosition p i) = values p i := by
  unfold thetaPosition
  split_ifs with hs hf
  · have he : i = 0 := Fin.ext hs
    rw [he, h₀]
    rfl
  · have he : i = thetaLast (length := length) p := Fin.ext hf
    rw [he, h₁]
    rfl
  · let j : Fin (length p - 1) := ⟨i.val - 1, by have hi := i.isLt; omega⟩
    change values p (thetaInterior p j) = values p i
    congr 1
    apply Fin.ext
    change i.val - 1 + 1 = i.val
    omega

def thetaGraph (length : Fin 3 → ℕ) : SimpleGraph (ThetaVertex length) where
  Adj u v := u ≠ v ∧ ∃ (p : Fin 3) (i : Fin (length p)),
    (thetaPosition p i.castSucc = u ∧ thetaPosition p i.succ = v) ∨
    (thetaPosition p i.castSucc = v ∧ thetaPosition p i.succ = u)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by
    obtain ⟨p, i, h⟩ := h.2
    exact ⟨p, i, h.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem theta_step_adj (p : Fin 3) (i : Fin (length p)) :
    (thetaGraph length).Adj (thetaPosition p i.castSucc) (thetaPosition p i.succ) := by
  refine ⟨?_, ⟨p, i, Or.inl ⟨rfl, rfl⟩⟩⟩
  intro h
  have he := congrArg Fin.val (thetaPosition_injective p h)
  simp at he

theorem theta_path_reachable {G : SimpleGraph (ThetaVertex length)} (p : Fin 3)
    (i j : Fin (length p + 1)) (hij : i.val ≤ j.val)
    (adj : ∀ k : Fin (length p), i.val ≤ k.val → k.val < j.val →
      G.Adj (thetaPosition p k.castSucc) (thetaPosition p k.succ)) :
    G.Reachable (thetaPosition p i) (thetaPosition p j) := by
  have h : ∀ (b : ℕ) (hb₀ : i.val ≤ b) (hb₁ : b ≤ j.val),
      G.Reachable (thetaPosition p i) (thetaPosition p ⟨b, by omega⟩) := by
    intro b hb₀
    induction hb₀ with
    | refl => intro _; exact SimpleGraph.Reachable.refl _
    | @step b hb₀ ih =>
      intro hb₁
      have hlt : b < j.val := by omega
      exact (ih (by omega)).trans (adj ⟨b, by omega⟩ hb₀ hlt).reachable
  exact h j.val hij le_rfl

theorem thetaGraph_connected (positive : ∀ p, 0 < length p) : (thetaGraph length).Connected := by
  have h (v : ThetaVertex length) : (thetaGraph length).Reachable thetaStart v := by
    obtain ⟨p, i, rfl⟩ := thetaPosition_surjective positive v
    rw [← thetaPosition_zero p]
    exact theta_path_reachable p 0 i (Nat.zero_le _) (fun k _ _ => theta_step_adj p k)
  exact ⟨fun u v => (h u).symm.trans (h v)⟩

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicThetaEmbedding.lean =====
section
/-! Three internally disjoint paths with common endpoints give an embedding
of the explicit theta graph. -/

namespace BraunBruegge

variable {V : Type*}

/-- A family of three vertex sequences realizing the theta graph. -/
structure ThetaPathWords (G : SimpleGraph V) (length : Fin 3 → ℕ) where
  start : V
  finish : V
  endpoints_ne : start ≠ finish
  label : Fin 3 → ℕ → V
  label_zero : ∀ p, label p 0 = start
  label_last : ∀ p, label p (length p) = finish
  step_adj : ∀ p ⦃i⦄, i < length p → G.Adj (label p i) (label p (i + 1))
  interior_ne_endpoints : ∀ p ⦃i⦄, 0 < i → i < length p → label p i ≠ start ∧ label p i ≠ finish
  interior_injective : ∀ ⦃p q i j⦄, 0 < i → i < length p → 0 < j → j < length q →
    label p i = label q j → p = q ∧ i = j

variable {G : SimpleGraph V} {length : Fin 3 → ℕ}

private def ThetaPathWords.onVertex (words : ThetaPathWords G length) : ThetaVertex length → V :=
  thetaLabels words.start words.finish fun p i => words.label p i.val

def ThetaPathWords.embedding (words : ThetaPathWords G length) : ThetaVertex length ↪ V where
  toFun := words.onVertex
  inj' := by
    have interior (p : Fin 3) (i : Fin (length p - 1)) :
        words.label p (i.val + 1) ≠ words.start ∧ words.label p (i.val + 1) ≠ words.finish := by
      have hi := i.isLt
      exact words.interior_ne_endpoints p (by omega) (by omega)
    rintro ((_ | _) | ⟨p, i⟩) ((_ | _) | ⟨q, j⟩) h
    · rfl
    · exact (words.endpoints_ne h).elim
    · exact ((interior q j).1 h.symm).elim
    · exact (words.endpoints_ne h.symm).elim
    · rfl
    · exact ((interior q j).2 h.symm).elim
    · exact ((interior p i).1 h).elim
    · exact ((interior p i).2 h).elim
    · have hi : i.val + 1 < length p := by have := i.isLt; omega
      have hj : j.val + 1 < length q := by have := j.isLt; omega
      obtain ⟨rfl, he⟩ := words.interior_injective (by omega) hi (by omega) hj h
      have hij : i = j := Fin.ext (by omega)
      subst j
      rfl

theorem ThetaPathWords.embedding_position (words : ThetaPathWords G length)
    (p : Fin 3) (i : Fin (length p + 1)) : words.embedding (thetaPosition p i) = words.label p i.val := by
  exact thetaLabels_position (values := fun p j => words.label p j.val)
    words.label_zero words.label_last p i

theorem ThetaPathWords.embedding_le (words : ThetaPathWords G length) :
    (thetaGraph length).map words.embedding ≤ G := by
  intro a b hab
  obtain ⟨v, w, hvw, rfl, rfl⟩ := (SimpleGraph.map_adj words.embedding _ a b).mp hab
  have hstep (p : Fin 3) (i : Fin (length p)) :
      G.Adj (words.embedding (thetaPosition p i.castSucc)) (words.embedding (thetaPosition p i.succ)) := by
    rw [words.embedding_position, words.embedding_position]
    exact words.step_adj p i.isLt
  obtain ⟨p, i, hi⟩ := hvw.2
  rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hstep p i
  · exact (hstep p i).symm

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicFiniteArithmetic.lean =====
section
/-! Executable integer arithmetic for the finite mixed-parity theta comparison.
The evaluator advances binomial coefficients along the common-total range. -/

namespace BraunBruegge

def nextBinomial (n k value : ℕ) : ℕ := value * (n - k) / (k + 1)

def binomialProductLoop (a b c : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, x, y, z => x * y * z
  | remaining + 1, i, j, k, x, y, z => x * y * z +
      binomialProductLoop a b c remaining (i + 1) (j + 1) (k + 1)
        (nextBinomial a i x) (nextBinomial b j y) (nextBinomial c k z)

def computedSignProduct (a b c : ℕ) : ℕ :=
  let m := min a (min b c)
  let i := (a - m) / 2
  let j := (b - m) / 2
  let k := (c - m) / 2
  binomialProductLoop a b c m i j k (a.fast_choose i) (b.fast_choose j) (c.fast_choose k)

def computedMixedFacetCount (a b c : ℕ) : ℕ :=
  a * b * computedSignProduct (a - 1) (b - 1) c + c * computedSignProduct a b (c - 1)

private def computedOddCycle (n : ℕ) : ℕ := n * (n - 1).fast_choose ((n - 1) / 2)

def computedWedgeCount (l : ℕ) : ℕ :=
  let s := l - l % 2
  let a := 2 * ((s - 2) / 4) + 1
  2 ^ (l - s) * computedOddCycle a * computedOddCycle (s - a)

def checkMixedAtTotal (l : ℕ) : Bool :=
  let cap := computedWedgeCount l
  (List.range ((l - 1) / 2)).all fun i =>
    let a := i + 1
    (List.range (l - 2 * a)).all fun j =>
      let b := a + j
      let c := l - a - b
      if a % 2 = b % 2 ∧ a % 2 ≠ c % 2 then decide (computedMixedFacetCount a b c ≤ cap) else true

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicThetaGeometry.lean =====
section
/-! A spanning subgraph of a theta is connected exactly when every path
has at most one missing step and some path contains all of its steps. -/

namespace BraunBruegge

variable {length : Fin 3 → ℕ}

abbrev ThetaStepPresent (T : SimpleGraph (ThetaVertex length)) (p : Fin 3) (i : Fin (length p)) : Prop :=
  T.Adj (thetaPosition p i.castSucc) (thetaPosition p i.succ)

private theorem thetaLabels_preserve_edges {T : SimpleGraph (ThetaVertex length)} (hT : T ≤ thetaGraph length)
    {α : Type*} {start finish : α} {values : (p : Fin 3) → Fin (length p + 1) → α}
    (h₀ : ∀ p, values p 0 = start) (h₁ : ∀ p, values p (thetaLast p) = finish)
    (hStep : ∀ p i, ThetaStepPresent T p i → values p i.castSucc = values p i.succ)
    {u v : ThetaVertex length} (e : T.Adj u v) : thetaLabels start finish values u = thetaLabels start finish values v := by
  obtain ⟨p, i, he | he⟩ := (hT e).2
  · obtain ⟨rfl, rfl⟩ := he
    rw [thetaLabels_position h₀ h₁, thetaLabels_position h₀ h₁]
    exact hStep p i e
  · obtain ⟨rfl, rfl⟩ := he
    rw [thetaLabels_position h₀ h₁, thetaLabels_position h₀ h₁]
    exact (hStep p i e.symm).symm

private theorem theta_cannot_miss_two_ordered_steps {T : SimpleGraph (ThetaVertex length)}
    (hT : T ≤ thetaGraph length) (hC : T.Connected) (p : Fin 3) (i j : Fin (length p))
    (hij : i.val < j.val) (hi : ¬ThetaStepPresent T p i) (hj : ¬ThetaStepPresent T p j) : False := by
  let values (q : Fin 3) (k : Fin (length q + 1)) : Bool :=
    decide (q = p ∧ i.val < k.val ∧ k.val ≤ j.val)
  have h₀ (q : Fin 3) : values q 0 = false := by simp [values]
  have h₁ (q : Fin 3) : values q (thetaLast q) = false := by
    by_cases hq : q = p
    · subst q
      simp [values, thetaLast, not_le.mpr j.isLt]
    · simp [values, hq]
  have hstep (q : Fin 3) (k : Fin (length q)) (hk : ThetaStepPresent T q k) :
      values q k.castSucc = values q k.succ := by
    by_cases hq : q = p
    · subst q
      have hki : k.val ≠ i.val := fun e => hi ((Fin.ext e : k = i) ▸ hk)
      have hkj : k.val ≠ j.val := fun e => hj ((Fin.ext e : k = j) ▸ hk)
      apply Bool.eq_iff_iff.mpr
      simp only [values, true_and, decide_eq_true_eq, Fin.val_castSucc, Fin.val_succ]
      omega
    · simp [values, hq]
  let b := thetaLabels false false values
  have hb := eq_of_reachable b (fun _ _ e => thetaLabels_preserve_edges hT h₀ h₁ hstep e)
    (hC thetaStart (thetaPosition p i.succ))
  have hv : values p i.succ = true := by
    simp only [values, true_and, decide_eq_true_eq, Fin.val_succ]
    omega
  change false = b (thetaPosition p i.succ) at hb
  rw [show b (thetaPosition p i.succ) = values p i.succ from thetaLabels_position h₀ h₁ p _, hv] at hb
  cases hb

private theorem theta_exists_full_path {T : SimpleGraph (ThetaVertex length)}
    (hT : T ≤ thetaGraph length) (hC : T.Connected) : ∃ p, ∀ i, ThetaStepPresent T p i := by
  classical
  by_contra! h
  choose gap hgap using h
  let values (p : Fin 3) (i : Fin (length p + 1)) : Bool := decide ((gap p).val < i.val)
  have h₀ (p : Fin 3) : values p 0 = false := by simp [values]
  have h₁ (p : Fin 3) : values p (thetaLast p) = true := by simp [values, thetaLast, (gap p).isLt]
  have hstep (p : Fin 3) (i : Fin (length p)) (hi : ThetaStepPresent T p i) :
      values p i.castSucc = values p i.succ := by
    have hne : i.val ≠ (gap p).val := fun h => hgap p ((Fin.ext h : i = gap p) ▸ hi)
    apply Bool.eq_iff_iff.mpr
    simp only [values, decide_eq_true_eq, Fin.val_castSucc, Fin.val_succ]
    omega
  let b := thetaLabels false true values
  have hb := eq_of_reachable b (fun _ _ e => thetaLabels_preserve_edges hT h₀ h₁ hstep e)
    (hC thetaStart thetaFinish)
  change false = true at hb
  cases hb

theorem theta_spanning_connected_iff {T : SimpleGraph (ThetaVertex length)} (hT : T ≤ thetaGraph length)
    (positive : ∀ p, 0 < length p) : T.Connected ↔
      (∀ p i j, ¬ThetaStepPresent T p i → ¬ThetaStepPresent T p j → i = j) ∧
      (∃ p, ∀ i, ThetaStepPresent T p i) := by
  constructor
  · intro hC
    refine ⟨?_, theta_exists_full_path hT hC⟩
    intro p i j hi hj
    by_contra hne
    rcases lt_or_gt_of_ne (fun h : i.val = j.val => hne (Fin.ext h)) with h | h
    · exact theta_cannot_miss_two_ordered_steps hT hC p i j h hi hj
    · exact theta_cannot_miss_two_ordered_steps hT hC p j i h hj hi
  · rintro ⟨hgap, p, hp⟩
    have hjoin : T.Reachable thetaStart thetaFinish := by
      rw [← thetaPosition_zero p, ← thetaPosition_last positive p]
      exact theta_path_reachable p 0 (thetaLast p) (Nat.zero_le _) (fun k _ _ => hp k)
    have hr (v : ThetaVertex length) : T.Reachable thetaStart v := by
      obtain ⟨q, i, rfl⟩ := thetaPosition_surjective positive v
      by_cases hbefore : ∀ k : Fin (length q), k.val < i.val → ThetaStepPresent T q k
      · rw [← thetaPosition_zero q]
        exact theta_path_reachable q 0 i (Nat.zero_le _) (fun k _ hk => hbefore k hk)
      · push Not at hbefore
        obtain ⟨j, hj, hmissing⟩ := hbefore
        have hafter (k : Fin (length q)) (hk : i.val ≤ k.val) : ThetaStepPresent T q k := by
          by_contra he
          have h := congrArg Fin.val (hgap q j k hmissing he)
          omega
        have he : i.val ≤ (thetaLast (length := length) q).val := by
          have hi := i.isLt
          change i.val ≤ length q
          omega
        have hreach := theta_path_reachable q i (thetaLast q) he (fun k hk _ => hafter k hk)
        rw [thetaPosition_last positive q] at hreach
        exact hjoin.trans hreach.symm
    exact ⟨fun u v => (hr u).symm.trans (hr v)⟩

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicThetaSteps.lean =====
section
/-! The normalized polar vertices of a theta are precisely three integer
step words with common total, with at most one slack step on each path and
some path fully tight. -/

open Finset Set

namespace BraunBruegge

variable {length : Fin 3 → ℕ}

@[ext]
structure ThetaSteps (length : Fin 3 → ℕ) where
  step : (p : Fin 3) → Fin (length p) → ℤ
  bound : ∀ p i, |step p i| ≤ 1
  common_total : ∀ p, ∑ i, step p i = ∑ i, step 0 i
  one_slack : ∀ p i j, step p i = 0 → step p j = 0 → i = j
  full_path : ∃ p, ∀ i, step p i ≠ 0

private theorem abs_int_cast_eq_one_iff {z : ℤ} (h : |z| ≤ 1) : |(z : ℝ)| = 1 ↔ z ≠ 0 := by
  have hz := abs_le.mp h
  rcases (show z = -1 ∨ z = 0 ∨ z = 1 by omega) with rfl | rfl | rfl <;> norm_num

private def thetaPrefix (d : ThetaSteps length) (p : Fin 3) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range k, if h : i < length p then d.step p ⟨i, h⟩ else 0

@[simp] private theorem thetaPrefix_zero (d : ThetaSteps length) (p : Fin 3) : thetaPrefix d p 0 = 0 := by
  simp [thetaPrefix]

private theorem thetaPrefix_full (d : ThetaSteps length) (p : Fin 3) :
    thetaPrefix d p (length p) = ∑ i, d.step 0 i := by
  rw [thetaPrefix, ← Finset.sum_fin_eq_sum_range (d.step p), d.common_total]

private theorem thetaPrefix_step (d : ThetaSteps length) (p : Fin 3) (i : Fin (length p)) :
    thetaPrefix d p i.succ.val - thetaPrefix d p i.castSucc.val = d.step p i := by
  simp [thetaPrefix, Finset.sum_range_succ, i.isLt]

private noncomputable def ThetaSteps.potential (d : ThetaSteps length) (v : ThetaVertex length) : ℝ :=
  (thetaLabels (0 : ℤ) (∑ i, d.step 0 i) (fun p i => thetaPrefix d p i.val) v : ℤ)

private theorem ThetaSteps.potential_diff (d : ThetaSteps length) (p : Fin 3) (i : Fin (length p)) :
    d.potential (thetaPosition p i.succ) - d.potential (thetaPosition p i.castSucc) = d.step p i := by
  have h₀ (q : Fin 3) : thetaPrefix d q (0 : Fin (length q + 1)).val = 0 := thetaPrefix_zero d q
  have h₁ (q : Fin 3) : thetaPrefix d q (thetaLast (length := length) q).val = ∑ j, d.step 0 j := thetaPrefix_full d q
  unfold potential
  rw [thetaLabels_position h₀ h₁, thetaLabels_position h₀ h₁]
  exact_mod_cast thetaPrefix_step d p i

private theorem ThetaSteps.potential_vertex (d : ThetaSteps length) (positive : ∀ p, 0 < length p) :
    d.potential ∈ (polar (thetaGraph length) thetaStart).extremePoints ℝ := by
  apply mem_extreme_polar_iff.mpr
  refine ⟨⟨by simp [potential, thetaLabels, thetaStart], ?_⟩, ?_⟩
  · intro u v he
    obtain ⟨p, i, e | e⟩ := he.2
    · obtain ⟨rfl, rfl⟩ := e
      rw [abs_sub_comm, d.potential_diff]
      exact_mod_cast d.bound p i
    · obtain ⟨rfl, rfl⟩ := e
      rw [d.potential_diff]
      exact_mod_cast d.bound p i
  · let T := tightGraph (thetaGraph length) d.potential
    have hT : T ≤ thetaGraph length := fun _ _ e => e.1
    have hstep (p : Fin 3) (i : Fin (length p)) : ThetaStepPresent T p i ↔ d.step p i ≠ 0 := by
      change ((thetaGraph length).Adj _ _ ∧ |d.potential _ - d.potential _| = 1) ↔ _
      rw [abs_sub_comm, d.potential_diff, abs_int_cast_eq_one_iff (d.bound p i)]
      exact and_iff_right (theta_step_adj p i)
    apply (theta_spanning_connected_iff hT positive).mpr
    refine ⟨?_, ?_⟩
    · intro p i j hi hj
      exact d.one_slack p i j (by simpa [hstep] using hi) (by simpa [hstep] using hj)
    · obtain ⟨p, hp⟩ := d.full_path
      exact ⟨p, fun i => (hstep p i).mpr (hp i)⟩

private abbrev ThetaPolarVertices (length : Fin 3 → ℕ) :=
  (polar (thetaGraph length) thetaStart).extremePoints ℝ

private noncomputable def thetaIntLabel (f : ThetaPolarVertices length) (v : ThetaVertex length) : ℤ :=
  (int_label_of_mem_extreme_polar f.property v).choose

private theorem thetaIntLabel_spec (f : ThetaPolarVertices length) (v : ThetaVertex length) :
    (thetaIntLabel f v : ℝ) = f.val v := (int_label_of_mem_extreme_polar f.property v).choose_spec.symm

private noncomputable def thetaDifference (f : ThetaPolarVertices length) (p : Fin 3) (i : Fin (length p)) : ℤ :=
  thetaIntLabel f (thetaPosition p i.succ) - thetaIntLabel f (thetaPosition p i.castSucc)

private theorem thetaDifference_cast (f : ThetaPolarVertices length) (p : Fin 3) (i : Fin (length p)) :
    (thetaDifference f p i : ℝ) = f.val (thetaPosition p i.succ) - f.val (thetaPosition p i.castSucc) := by
  simp [thetaDifference, thetaIntLabel_spec]

private theorem thetaDifference_bound (f : ThetaPolarVertices length) (p : Fin 3) (i : Fin (length p)) :
    |thetaDifference f p i| ≤ 1 := by
  have he := f.property.1.2 (theta_step_adj p i).symm
  rw [← thetaDifference_cast f p i] at he
  exact_mod_cast he

private theorem thetaDifference_total (f : ThetaPolarVertices length) (positive : ∀ p, 0 < length p) (p : Fin 3) :
    ∑ i, thetaDifference f p i = thetaIntLabel f thetaFinish - thetaIntLabel f thetaStart := by
  let g (k : Fin (length p + 1)) := thetaIntLabel f (thetaPosition p k)
  have h₀ : g 0 = thetaIntLabel f thetaStart := by simp [g]
  have h₁ : g (Fin.last (length p)) = thetaIntLabel f thetaFinish := thetaPosition_last positive p ▸ rfl
  have hs := Fin.sum_univ_succ g
  have ht := Fin.sum_univ_castSucc g
  rw [h₀] at hs
  rw [h₁] at ht
  change (∑ i : Fin (length p), (g i.succ - g i.castSucc)) = _
  rw [Finset.sum_sub_distrib]
  omega

private theorem thetaDifference_present_iff (f : ThetaPolarVertices length) (p : Fin 3) (i : Fin (length p)) :
    ThetaStepPresent (tightGraph (thetaGraph length) f.val) p i ↔ thetaDifference f p i ≠ 0 := by
  change ((thetaGraph length).Adj _ _ ∧ |f.val _ - f.val _| = 1) ↔ _
  rw [abs_sub_comm, ← thetaDifference_cast f p i, abs_int_cast_eq_one_iff (thetaDifference_bound f p i)]
  exact and_iff_right (theta_step_adj p i)

private noncomputable def thetaVertexSteps (f : ThetaPolarVertices length) (positive : ∀ p, 0 < length p) :
    ThetaSteps length := by
  let T := tightGraph (thetaGraph length) f.val
  have hT : T ≤ thetaGraph length := fun _ _ e => e.1
  have h := (theta_spanning_connected_iff hT positive).mp (mem_extreme_polar_iff.mp f.property).2
  refine ⟨thetaDifference f, thetaDifference_bound f, ?_, ?_, ?_⟩
  · intro p
    rw [thetaDifference_total f positive p, thetaDifference_total f positive 0]
  · intro p i j hi hj
    exact h.1 p i j (fun e => (thetaDifference_present_iff f p i).mp e hi)
      (fun e => (thetaDifference_present_iff f p j).mp e hj)
  · obtain ⟨p, hp⟩ := h.2
    exact ⟨p, fun i => (thetaDifference_present_iff f p i).mp (hp i)⟩

noncomputable def thetaPolarVerticesEquivSteps (positive : ∀ p, 0 < length p) :
    ThetaPolarVertices length ≃ ThetaSteps length := by
  apply Equiv.ofBijective (fun f => thetaVertexSteps f positive)
  refine ⟨?_, ?_⟩
  · intro f g he
    have hd (p : Fin 3) (i : Fin (length p)) : thetaDifference f p i = thetaDifference g p i :=
      congrArg (fun d : ThetaSteps length => d.step p i) he
    have hadj {u v : ThetaVertex length} (h : (thetaGraph length).Adj u v) :
        f.val u - g.val u = f.val v - g.val v := by
      obtain ⟨p, i, er⟩ := h.2
      have hu : (thetaDifference f p i : ℝ) = thetaDifference g p i := by rw [hd]
      rw [thetaDifference_cast, thetaDifference_cast] at hu
      rcases er with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
    apply Subtype.ext
    funext v
    have h := eq_of_reachable (fun w => f.val w - g.val w) (fun _ _ e => hadj e)
      (thetaGraph_connected positive thetaStart v)
    rw [f.property.1.1, g.property.1.1, sub_self] at h
    linarith
  · intro d
    let f : ThetaPolarVertices length := ⟨d.potential, d.potential_vertex positive⟩
    refine ⟨f, ThetaSteps.ext ?_⟩
    funext p i
    change thetaDifference f p i = d.step p i
    apply Int.cast_inj (α := ℝ).mp
    rw [thetaDifference_cast]
    exact d.potential_diff p i

theorem theta_facet_card_eq_steps (positive : ∀ p, 0 < length p) :
    Nat.card {F // IsFacet (thetaGraph length) F} = Nat.card (ThetaSteps length) := by
  let : Nontrivial (ThetaVertex length) := ⟨⟨thetaStart, thetaFinish, by simp [thetaStart, thetaFinish]⟩⟩
  rw [← Nat.card_congr (polarVerticesEquivFacets (thetaGraph_connected positive) thetaStart)]
  exact Nat.card_congr (thetaPolarVerticesEquivSteps positive)

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicPathWords.lean =====
section
/-! A unit step word of a prescribed total either has all signs or has a
single zero at a specified position. These two types have uniform counts. -/

open Finset

namespace BraunBruegge

variable {m : ℕ} {r : ℤ}

@[ext]
structure UnitStepWord (m : ℕ) (r : ℤ) where
  step : Fin m → ℤ
  bound : ∀ i, |step i| ≤ 1
  total : ∑ i, step i = r
  one_slack : ∀ i j, step i = 0 → step j = 0 → i = j

def UnitStepWord.Full (w : UnitStepWord m r) : Prop := ∀ i, w.step i ≠ 0

abbrev TraceWithGap (m : ℕ) (r : ℤ) := Σ i : Fin m, SignsWithTotal {j : Fin m // j ≠ i} r

private def fullOfSigns (b : SignsWithTotal (Fin m) r) : UnitStepWord m r :=
  ⟨fun i => stepSign (b.val i), fun _ => (abs_stepSign _).le, b.property,
    fun i _ hz _ => (stepSign_ne_zero (b.val i) hz).elim⟩

noncomputable def fullWordEquiv (m : ℕ) (r : ℤ) :
    SignsWithTotal (Fin m) r ≃ {w : UnitStepWord m r // w.Full} := by
  let f (b : SignsWithTotal (Fin m) r) : {w : UnitStepWord m r // w.Full} :=
    ⟨fullOfSigns b, fun _ => stepSign_ne_zero _⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b he
    apply Subtype.ext
    funext i
    exact stepSign_injective (congrArg (fun w => w.val.step i) he)
  · intro w
    let b (i : Fin m) : Bool := decide (w.val.step i = 1)
    have hb (i : Fin m) : stepSign (b i) = w.val.step i :=
      stepSign_test_of_unit_of_ne_zero (w.val.bound i) (w.property i)
    let s : SignsWithTotal (Fin m) r := ⟨b, by simp_rw [hb]; exact w.val.total⟩
    exact ⟨s, Subtype.ext (UnitStepWord.ext (funext hb))⟩

private def stepOfGap (b : TraceWithGap m r) (i : Fin m) : ℤ :=
  if h : i = b.1 then 0 else stepSign (b.2.val ⟨i, h⟩)

@[simp] private theorem stepOfGap_zero (b : TraceWithGap m r) : stepOfGap b b.1 = 0 := by
  simp [stepOfGap]

private theorem stepOfGap_eq (b : TraceWithGap m r) (i : {i : Fin m // i ≠ b.1}) :
    stepOfGap b i.val = stepSign (b.2.val i) := by simp [stepOfGap, i.property]

private theorem stepOfGap_zero_iff (b : TraceWithGap m r) (i : Fin m) : stepOfGap b i = 0 ↔ i = b.1 := by
  by_cases h : i = b.1 <;> simp [stepOfGap, h]

private def wordOfGap (b : TraceWithGap m r) : UnitStepWord m r where
  step := stepOfGap b
  bound i := by
    by_cases h : i = b.1
    · simp [h]
    · rw [stepOfGap_eq b ⟨i, h⟩, abs_stepSign]
  total := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ b.1, stepOfGap_zero, zero_add]
    simp_rw [stepOfGap_eq]
    exact b.2.property
  one_slack i j hi hj := ((stepOfGap_zero_iff b i).mp hi).trans ((stepOfGap_zero_iff b j).mp hj).symm

noncomputable def gapWordEquiv (m : ℕ) (r : ℤ) :
    TraceWithGap m r ≃ {w : UnitStepWord m r // ¬w.Full} := by
  classical
  let f (b : TraceWithGap m r) : {w : UnitStepWord m r // ¬w.Full} :=
    ⟨wordOfGap b, fun h => h b.1 (stepOfGap_zero b)⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨i, a⟩ ⟨j, b⟩ he
    have hz : stepOfGap ⟨i, a⟩ i = stepOfGap ⟨j, b⟩ i := congrArg (fun w => w.val.step i) he
    rw [stepOfGap_zero] at hz
    have e : i = j := (stepOfGap_zero_iff ⟨j, b⟩ i).mp hz.symm
    subst j
    have hab : a = b := by
      apply Subtype.ext
      funext k
      have hk : stepOfGap ⟨i, a⟩ k.val = stepOfGap ⟨i, b⟩ k.val := congrArg (fun w => w.val.step k.val) he
      rw [stepOfGap_eq ⟨i, a⟩ k, stepOfGap_eq ⟨i, b⟩ k] at hk
      exact stepSign_injective hk
    subst b
    rfl
  · intro w
    have h := w.property
    unfold UnitStepWord.Full at h
    push Not at h
    obtain ⟨i, hi⟩ := h
    let b (j : {j : Fin m // j ≠ i}) : Bool := decide (w.val.step j.val = 1)
    have hb (j : {j : Fin m // j ≠ i}) : stepSign (b j) = w.val.step j.val :=
      stepSign_test_of_unit_of_ne_zero (w.val.bound j.val) (fun h => j.property (w.val.one_slack j.val i h hi))
    have ht := w.val.total
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i, hi, zero_add] at ht
    let s : SignsWithTotal {j : Fin m // j ≠ i} r := ⟨b, by simp_rw [hb]; exact ht⟩
    refine ⟨⟨i, s⟩, Subtype.ext (UnitStepWord.ext ?_)⟩
    funext j
    change stepOfGap ⟨i, s⟩ j = w.val.step j
    by_cases e : j = i
    · subst j
      exact (stepOfGap_zero ⟨i, s⟩).trans hi.symm
    · exact (stepOfGap_eq ⟨i, s⟩ ⟨j, e⟩).trans (hb ⟨j, e⟩)

theorem card_fin_except (i : Fin m) : Fintype.card {j : Fin m // j ≠ i} = m - 1 := by
  rw [Fintype.card_subtype_compl (fun j => j = i), Fintype.card_subtype_eq, Fintype.card_fin]

theorem card_fullWords (m : ℕ) (r : ℤ) : Nat.card {w : UnitStepWord m r // w.Full} = binomialSignCount m r := by
  rw [← Nat.card_congr (fullWordEquiv m r), card_signsWithTotal, Fintype.card_fin]

theorem card_gapWords (m : ℕ) (r : ℤ) :
    Nat.card {w : UnitStepWord m r // ¬w.Full} = m * binomialSignCount (m - 1) r := by
  classical
  rw [← Nat.card_congr (gapWordEquiv m r)]
  change Nat.card (Σ i : Fin m, SignsWithTotal {j : Fin m // j ≠ i} r) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [← Nat.card_eq_fintype_card, card_signsWithTotal, card_fin_except]
  simp

theorem fullWord_total_parity (w : UnitStepWord m r) (h : w.Full) : r % 2 = (m : ℤ) % 2 := by
  simpa only [Fintype.card_fin] using signsWithTotal_parity ((fullWordEquiv m r).symm ⟨w, h⟩)

theorem gapWord_total_parity (w : UnitStepWord m r) (h : ¬w.Full) : r % 2 = ((m - 1 : ℕ) : ℤ) % 2 := by
  let b := (gapWordEquiv m r).symm ⟨w, h⟩
  simpa only [card_fin_except] using signsWithTotal_parity b.2

theorem UnitStepWord.full_iff_total_parity (w : UnitStepWord m r) (hm : 0 < m) :
    w.Full ↔ r % 2 = (m : ℤ) % 2 := by
  refine ⟨fullWord_total_parity w, fun h => ?_⟩
  by_contra hw
  have hg := gapWord_total_parity w hw
  rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hg
  omega

theorem UnitStepWord.abs_total_le_length (w : UnitStepWord m r) : |r| ≤ m := by
  rw [← w.total]
  calc
    |∑ i, w.step i| ≤ ∑ i, |w.step i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin m, (1 : ℤ) := Finset.sum_le_sum (fun i _ => w.bound i)
    _ = m := by simp

instance (m : ℕ) (r : ℤ) : Finite (UnitStepWord m r) := by
  let E := Set.Icc (-1 : ℤ) 1
  let : Finite E := Set.finite_Icc _ _
  let f (w : UnitStepWord m r) (i : Fin m) : E := ⟨w.step i, abs_le.mp (w.bound i)⟩
  apply Finite.of_injective f
  intro x y e
  apply UnitStepWord.ext
  funext i
  exact congrArg Subtype.val (congrFun e i)

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicThetaFibers.lean =====
section
/-! Splitting the facet count according to the common path total gives a
finite sum over fibers of path words. -/

open Finset

namespace BraunBruegge

variable {length : Fin 3 → ℕ}

noncomputable abbrev ThetaTotal (m : ℕ) := (Finset.Icc (-(m : ℤ)) (m : ℤ) : Finset ℤ)

@[ext]
structure ThetaFiber (length : Fin 3 → ℕ) (r : ℤ) where
  path : (p : Fin 3) → UnitStepWord (length p) r
  full : ∃ p, (path p).Full

instance (length : Fin 3 → ℕ) (r : ℤ) : Finite (ThetaFiber length r) :=
  Finite.of_injective ThetaFiber.path (fun _ _ e => ThetaFiber.ext e)

private def ThetaSteps.total (d : ThetaSteps length) : ℤ := ∑ i, d.step 0 i

private def ThetaSteps.fiber (d : ThetaSteps length) : ThetaFiber length d.total where
  path p := ⟨d.step p, d.bound p, d.common_total p, d.one_slack p⟩
  full := d.full_path

private theorem ThetaSteps.total_in_range (d : ThetaSteps length) :
    d.total ∈ (Finset.Icc (-(length 0 : ℤ)) (length 0 : ℤ)) :=
  Finset.mem_Icc.mpr (abs_le.mp (d.fiber.path 0).abs_total_le_length)

private def ThetaFiber.toSteps {r : ℤ} (d : ThetaFiber length r) : ThetaSteps length where
  step p := (d.path p).step
  bound p := (d.path p).bound
  common_total p := (d.path p).total.trans (d.path 0).total.symm
  one_slack p := (d.path p).one_slack
  full_path := d.full

noncomputable def thetaFibersEquivSteps (length : Fin 3 → ℕ) :
    (Σ r : ThetaTotal (length 0), ThetaFiber length r.val) ≃ ThetaSteps length := by
  let f (p : Σ r : ThetaTotal (length 0), ThetaFiber length r.val) := p.2.toSteps
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨r, d⟩ ⟨s, e⟩ he
    have ht : ∑ i, (d.path 0).step i = ∑ i, (e.path 0).step i := congrArg ThetaSteps.total he
    have hrs : r = s := Subtype.ext ((d.path 0).total.symm.trans (ht.trans (e.path 0).total))
    subst s
    have hde : d = e := by
      apply ThetaFiber.ext
      funext q
      exact UnitStepWord.ext (congrArg (fun p : ThetaSteps length => p.step q) he)
    subst e
    rfl
  · intro d
    exact ⟨⟨⟨d.total, d.total_in_range⟩, d.fiber⟩, ThetaSteps.ext rfl⟩

theorem theta_facet_card_eq_total_fibers (positive : ∀ p, 0 < length p) :
    Nat.card {F // IsFacet (thetaGraph length) F} =
      ∑ r : ThetaTotal (length 0), Nat.card (ThetaFiber length r.val) := by
  classical
  rw [theta_facet_card_eq_steps positive, ← Nat.card_congr (thetaFibersEquivSteps length)]
  let : ∀ r : ThetaTotal (length 0), Fintype (ThetaFiber length r.val) := fun _ => Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Nat.card_eq_fintype_card]

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicThetaCount.lean =====
section
/-! The exact common-parity and mixed-parity binomial sums count the
facets of the literal three-path theta graph. -/

open Finset

namespace BraunBruegge

abbrev thetaLengths (a b c : ℕ) : Fin 3 → ℕ := ![a, b, c]

variable {a b c : ℕ} {r : ℤ}

private abbrev FullWord (m : ℕ) (r : ℤ) := {w : UnitStepWord m r // w.Full}
private abbrev GapWord (m : ℕ) (r : ℤ) := {w : UnitStepWord m r // ¬w.Full}

private abbrev TripleWords (a b c : ℕ) (r : ℤ) :=
  {w : UnitStepWord a r × UnitStepWord b r × UnitStepWord c r //
    w.1.Full ∨ w.2.1.Full ∨ w.2.2.Full}

private def assembleTriple (x : UnitStepWord a r) (y : UnitStepWord b r) (z : UnitStepWord c r) :
    (p : Fin 3) → UnitStepWord (thetaLengths a b c p) r := by
  intro p
  refine Fin.cases x (fun i => ?_) p
  refine Fin.cases y (fun j => ?_) i
  exact Fin.cases z (fun i => i.elim0) j

private def thetaTripleEquiv (a b c : ℕ) (r : ℤ) : ThetaFiber (thetaLengths a b c) r ≃ TripleWords a b c r where
  toFun f := ⟨(f.path 0, f.path 1, f.path 2), by
    obtain ⟨p, hp⟩ := f.full
    fin_cases p
    · exact Or.inl hp
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr hp)⟩
  invFun w := ⟨assembleTriple w.val.1 w.val.2.1 w.val.2.2, by
    rcases w.property with hx | hy | hz
    · exact ⟨0, hx⟩
    · exact ⟨1, hy⟩
    · exact ⟨2, hz⟩⟩
  left_inv f := by
    apply ThetaFiber.ext
    funext p
    fin_cases p <;> rfl
  right_inv w := rfl

private theorem word_full_iff_of_same_parity {m n : ℕ} (u : UnitStepWord m r) (v : UnitStepWord n r)
    (hm : 0 < m) (hn : 0 < n) (h : (m : ℤ) % 2 = (n : ℤ) % 2) : u.Full ↔ v.Full := by
  rw [u.full_iff_total_parity hm, v.full_iff_total_parity hn, h]

private def tripleSameParityEquiv (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : (a : ℤ) % 2 = (b : ℤ) % 2) (hac : (a : ℤ) % 2 = (c : ℤ) % 2) :
    TripleWords a b c r ≃ FullWord a r × FullWord b r × FullWord c r where
  toFun w := by
    let x := w.val.1
    let y := w.val.2.1
    let z := w.val.2.2
    have e₁ := word_full_iff_of_same_parity x y ha hb hab
    have e₂ := word_full_iff_of_same_parity x z ha hc hac
    have hx : x.Full := by
      rcases w.property with h | h | h
      · exact h
      · exact e₁.mpr h
      · exact e₂.mpr h
    exact (⟨x, hx⟩, ⟨y, e₁.mp hx⟩, ⟨z, e₂.mp hx⟩)
  invFun w := ⟨(w.1.val, w.2.1.val, w.2.2.val), Or.inl w.1.property⟩
  left_inv w := rfl
  right_inv w := rfl

private abbrev MixedWords (a b c : ℕ) (r : ℤ) :=
  (FullWord a r × FullWord b r × GapWord c r) ⊕
    (GapWord a r × GapWord b r × FullWord c r)

private noncomputable def tripleMixedTo (ha : 0 < a) (hb : 0 < b)
    (hab : (a : ℤ) % 2 = (b : ℤ) % 2) (hac : (a : ℤ) % 2 ≠ (c : ℤ) % 2)
    (w : TripleWords a b c r) : MixedWords a b c r := by
  classical
  let x := w.val.1
  let y := w.val.2.1
  let z := w.val.2.2
  have e := word_full_iff_of_same_parity x y ha hb hab
  exact if hx : x.Full then
    .inl (⟨x, hx⟩, ⟨y, e.mp hx⟩, ⟨z, fun hz => hac ((fullWord_total_parity x hx).symm.trans (fullWord_total_parity z hz))⟩)
  else
    .inr (⟨x, hx⟩, ⟨y, fun hy => hx (e.mpr hy)⟩, ⟨z, by
      rcases w.property with h | h | h
      · exact (hx h).elim
      · exact (hx (e.mpr h)).elim
      · exact h⟩)

private def tripleMixedFrom : MixedWords a b c r → TripleWords a b c r
  | .inl w => ⟨(w.1.val, w.2.1.val, w.2.2.val), Or.inl w.1.property⟩
  | .inr w => ⟨(w.1.val, w.2.1.val, w.2.2.val), Or.inr (Or.inr w.2.2.property)⟩

private noncomputable def tripleMixedEquiv (ha : 0 < a) (hb : 0 < b)
    (hab : (a : ℤ) % 2 = (b : ℤ) % 2) (hac : (a : ℤ) % 2 ≠ (c : ℤ) % 2) :
    TripleWords a b c r ≃ MixedWords a b c r where
  toFun := tripleMixedTo ha hb hab hac
  invFun := tripleMixedFrom
  left_inv w := by
    by_cases h : w.val.1.Full <;> simp [tripleMixedTo, h, tripleMixedFrom]
  right_inv w := by
    rcases w with w | w
    · simp [tripleMixedFrom, tripleMixedTo, w.1.property]
    · simp [tripleMixedFrom, tripleMixedTo, w.1.property]

private theorem positive_thetaLengths (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∀ p, 0 < thetaLengths a b c p := by
  intro p
  fin_cases p <;> assumption

theorem theta_facet_card_same_parity (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : (a : ℤ) % 2 = (b : ℤ) % 2) (hac : (a : ℤ) % 2 = (c : ℤ) % 2) :
    Nat.card {F // IsFacet (thetaGraph (thetaLengths a b c)) F} =
      ∑ r : ThetaTotal a, binomialSignCount a r.val * binomialSignCount b r.val * binomialSignCount c r.val := by
  classical
  rw [theta_facet_card_eq_total_fibers (positive_thetaLengths ha hb hc)]
  apply Finset.sum_congr rfl
  intro r _
  rw [Nat.card_congr ((thetaTripleEquiv a b c r.val).trans (tripleSameParityEquiv ha hb hc hab hac))]
  simp [Nat.card_prod, card_fullWords, mul_assoc]

theorem theta_facet_card_mixed_parity (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : (a : ℤ) % 2 = (b : ℤ) % 2) (hac : (a : ℤ) % 2 ≠ (c : ℤ) % 2) :
    Nat.card {F // IsFacet (thetaGraph (thetaLengths a b c)) F} =
      a * b * (∑ r : ThetaTotal a, binomialSignCount (a - 1) r.val * binomialSignCount (b - 1) r.val * binomialSignCount c r.val) +
      c * (∑ r : ThetaTotal a, binomialSignCount a r.val * binomialSignCount b r.val * binomialSignCount (c - 1) r.val) := by
  classical
  rw [theta_facet_card_eq_total_fibers (positive_thetaLengths ha hb hc), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [Nat.card_congr ((thetaTripleEquiv a b c r.val).trans (tripleMixedEquiv ha hb hab hac))]
  simp only [MixedWords, Nat.card_sum, Nat.card_prod, card_fullWords, card_gapWords]
  ring

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicNormalizedCounts.lean =====
section
/-! The normalized theta count is a sum of products of sign masses.
Summing out one total bounds the product by the other two maxima. -/

open Finset Real

namespace BraunBruegge

theorem sum_binomialSignCount_le (m : ℕ) (s : Finset ℤ) :
    ∑ r ∈ s, binomialSignCount m r ≤ 2 ^ m := by
  classical
  let f (p : Σ r : s, SignsWithTotal (Fin m) r.val) : Fin m → Bool := p.2.val
  have hi : Function.Injective f := by
    rintro ⟨r, x⟩ ⟨t, y⟩ h
    have e : x.val = y.val := h
    have he : r = t := Subtype.ext (x.property.symm.trans (e.symm ▸ y.property))
    subst t
    have hxy : x = y := Subtype.ext e
    subst y
    rfl
  have hc := Fintype.card_le_of_injective f hi
  rw [Fintype.card_sigma, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hc
  have he (r : s) : Fintype.card (SignsWithTotal (Fin m) r.val) = binomialSignCount m r.val := by
    rw [← Nat.card_eq_fintype_card, card_signsWithTotal, Fintype.card_fin]
  simp_rw [he] at hc
  rwa [Finset.sum_coe_sort] at hc

theorem sum_normalizedSignMass_le_one (m : ℕ) (s : Finset ℤ) :
    ∑ r ∈ s, normalizedSignMass m r ≤ 1 := by
  unfold normalizedSignMass
  rw [← Finset.sum_div, div_le_one (by positivity), ← Nat.cast_sum]
  exact_mod_cast sum_binomialSignCount_le m s

noncomputable def normalizedCommonSum (s : Finset ℤ) (a b c : ℕ) : ℝ :=
  ∑ r ∈ s, normalizedSignMass a r * normalizedSignMass b r * normalizedSignMass c r

theorem normalizedCommonSum_nonneg (s : Finset ℤ) (a b c : ℕ) : 0 ≤ normalizedCommonSum s a b c := by
  apply Finset.sum_nonneg
  intro r _
  exact mul_nonneg (mul_nonneg (normalizedSignMass_nonneg a r) (normalizedSignMass_nonneg b r))
    (normalizedSignMass_nonneg c r)

theorem normalizedCommonSum_rotate (s : Finset ℤ) (a b c : ℕ) :
    normalizedCommonSum s a b c = normalizedCommonSum s b c a := by
  unfold normalizedCommonSum
  apply Finset.sum_congr rfl
  intro r _
  ring

theorem normalizedCommonSum_le_two_centers (s : Finset ℤ) (a b c : ℕ) :
    normalizedCommonSum s a b c ≤ centralSignMass a * centralSignMass b := by
  calc
    _ ≤ ∑ r ∈ s, (centralSignMass a * centralSignMass b) * normalizedSignMass c r := by
      apply Finset.sum_le_sum
      intro r _
      have ha := normalizedSignMass_le_center a r
      have hb := normalizedSignMass_le_center b r
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul ha hb (normalizedSignMass_nonneg b r) (centralSignMass_nonneg a))
        (normalizedSignMass_nonneg c r)
    _ = (centralSignMass a * centralSignMass b) * ∑ r ∈ s, normalizedSignMass c r := by rw [Finset.mul_sum]
    _ ≤ _ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (sum_normalizedSignMass_le_one c s)
        (mul_nonneg (centralSignMass_nonneg a) (centralSignMass_nonneg b))

def signProductCount (s : Finset ℤ) (a b c : ℕ) : ℕ :=
  ∑ r ∈ s, binomialSignCount a r * binomialSignCount b r * binomialSignCount c r

private theorem normalizedSignMass_mul_pow (m : ℕ) (r : ℤ) :
    normalizedSignMass m r * 2 ^ m = (binomialSignCount m r : ℝ) :=
  (div_mul_cancel₀ _ (by positivity))

theorem cast_signProductCount (s : Finset ℤ) (a b c : ℕ) :
    (signProductCount s a b c : ℝ) = (2 : ℝ) ^ (a + b + c) * normalizedCommonSum s a b c := by
  unfold signProductCount normalizedCommonSum
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [← normalizedSignMass_mul_pow a r, ← normalizedSignMass_mul_pow b r,
    ← normalizedSignMass_mul_pow c r, pow_add, pow_add]
  ring

noncomputable def normalizedThetaFacets (a b c : ℕ) : ℝ :=
  2 * π / (2 : ℝ) ^ (a + b + c) * (Nat.card {F // IsFacet (thetaGraph (thetaLengths a b c)) F} : ℝ)

noncomputable def normalizedMixedTwoSlack (a b c : ℕ) : ℝ :=
  (2 * π * a * b / 4) * normalizedCommonSum (ThetaTotal a) (a - 1) (b - 1) c

noncomputable def normalizedMixedOneSlack (a b c : ℕ) : ℝ :=
  (2 * π * c / 2) * normalizedCommonSum (ThetaTotal a) a b (c - 1)

private theorem ratio_pow_add (n k : ℕ) : (2 : ℝ) ^ n / 2 ^ (n + k) = 1 / 2 ^ k := by
  rw [pow_add]
  field_simp

theorem normalizedThetaFacets_mixed (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : (a : ℤ) % 2 = (b : ℤ) % 2) (hac : (a : ℤ) % 2 ≠ (c : ℤ) % 2) :
    normalizedThetaFacets a b c = normalizedMixedTwoSlack a b c + normalizedMixedOneSlack a b c := by
  have h : Nat.card {F // IsFacet (thetaGraph (thetaLengths a b c)) F} =
      a * b * signProductCount (ThetaTotal a) (a - 1) (b - 1) c +
        c * signProductCount (ThetaTotal a) a b (c - 1) := by
    have he := theta_facet_card_mixed_parity a b c ha hb hc hab hac
    rw [Finset.sum_coe_sort (ThetaTotal a) (fun r => binomialSignCount (a - 1) r *
      binomialSignCount (b - 1) r * binomialSignCount c r),
      Finset.sum_coe_sort (ThetaTotal a) (fun r => binomialSignCount a r *
        binomialSignCount b r * binomialSignCount (c - 1) r)] at he
    exact he
  rw [normalizedThetaFacets, h]
  push_cast
  rw [cast_signProductCount, cast_signProductCount]
  have h₂ : (2 : ℝ) ^ (a - 1 + (b - 1) + c) / 2 ^ (a + b + c) = 1 / 4 := by
    simpa only [show a - 1 + (b - 1) + c + 2 = a + b + c by omega, show (2 : ℝ) ^ 2 = 4 by norm_num] using ratio_pow_add (a - 1 + (b - 1) + c) 2
  have h₁ : (2 : ℝ) ^ (a + b + (c - 1)) / 2 ^ (a + b + c) = 1 / 2 := by
    simpa only [show a + b + (c - 1) + 1 = a + b + c by omega, pow_one] using ratio_pow_add (a + b + (c - 1)) 1
  calc
    _ = (2 * π * a * b * ((2 : ℝ) ^ (a - 1 + (b - 1) + c) / 2 ^ (a + b + c))) *
          normalizedCommonSum (ThetaTotal a) (a - 1) (b - 1) c +
        (2 * π * c * ((2 : ℝ) ^ (a + b + (c - 1)) / 2 ^ (a + b + c))) *
          normalizedCommonSum (ThetaTotal a) a b (c - 1) := by ring
    _ = _ := by rw [h₂, h₁]; unfold normalizedMixedTwoSlack normalizedMixedOneSlack; ring

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicFiniteCorrect.lean =====
section
/-! Correctness of the integer recurrence used for the finite comparison.
The common-total sum is supported on the shortest sign word's parity range. -/

open Finset

namespace BraunBruegge

private theorem nextBinomial_eq (n k : ℕ) : nextBinomial n k (n.choose k) = n.choose (k + 1) := by
  unfold nextBinomial
  rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega)]

private theorem binomialProductLoop_eq_sum (a b c steps i j k : ℕ) :
    binomialProductLoop a b c steps i j k (a.choose i) (b.choose j) (c.choose k) =
      ∑ u ∈ range (steps + 1), a.choose (i + u) * b.choose (j + u) * c.choose (k + u) := by
  induction steps generalizing i j k with
  | zero => simp [binomialProductLoop]
  | succ steps ih =>
    rw [binomialProductLoop, nextBinomial_eq, nextBinomial_eq, nextBinomial_eq, ih]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]
    ac_rfl

private theorem nonzero_signCount_bounds {n : ℕ} {r : ℤ} (h : binomialSignCount n r ≠ 0) :
    |r| ≤ (n : ℤ) ∧ r % 2 = (n : ℤ) % 2 := by
  have hm : Nat.card (SignsWithTotal (Fin n) r) ≠ 0 := by
    rw [card_signsWithTotal, Fintype.card_fin]
    exact h
  obtain ⟨b⟩ := (Nat.card_ne_zero.mp hm).1
  exact ⟨((fullWordEquiv n r) b).val.abs_total_le_length,
    by simpa only [Fintype.card_fin] using signsWithTotal_parity b⟩

private def commonTotalIndex (m : ℕ) : ℕ ↪ ℤ where
  toFun i := 2 * (i : ℤ) - m
  inj' := by intro i j e; change 2 * (i : ℤ) - m = 2 * (j : ℤ) - m at e; omega

private theorem signCount_on_commonTotalIndex (m n i : ℕ) (h : m ≤ n) (hp : m % 2 = n % 2) :
    binomialSignCount n (commonTotalIndex m i) = n.choose ((n - m) / 2 + i) := by
  have hn : 2 * ((n - m) / 2) + m = n := by omega
  have hn' : 2 * (((n - m) / 2 : ℕ) : ℤ) + (m : ℤ) = (n : ℤ) := by exact_mod_cast hn
  have hp' : commonTotalIndex m i = 2 * ((((n - m) / 2 + i) : ℕ) : ℤ) - (Fintype.card (Fin n) : ℤ) := by
    simp only [Fintype.card_fin, Nat.cast_add]
    change 2 * (i : ℤ) - m = _
    omega
  have hCount := card_signsWithTotal_of_eq ((n - m) / 2 + i) (commonTotalIndex m i) hp'
  simpa only [card_signsWithTotal, Fintype.card_fin] using hCount

theorem computedSignProduct_eq (bound a b c : ℕ) (hbound : min a (min b c) ≤ bound)
    (hab : a % 2 = b % 2) (hac : a % 2 = c % 2) :
    computedSignProduct a b c = signProductCount (ThetaTotal bound) a b c := by
  classical
  let m := min a (min b c)
  have hmA : m ≤ a := min_le_left _ _
  have hmB : m ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hmC : m ≤ c := (min_le_right _ _).trans (min_le_right _ _)
  have hp : m % 2 = a % 2 := by
    dsimp [m]
    simp only [min_def]
    split_ifs <;> omega
  let D := (range (m + 1)).map (commonTotalIndex m)
  have hD : D ⊆ ThetaTotal bound := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hr
    have hi' := Finset.mem_range.mp hi
    have hm : m ≤ bound := hbound
    apply Finset.mem_Icc.mpr
    change -(bound : ℤ) ≤ 2 * (i : ℤ) - m ∧ 2 * (i : ℤ) - m ≤ bound
    omega
  have hzero (r : ℤ) (_ : r ∈ ThetaTotal bound) (hr : r ∉ D) :
      binomialSignCount a r * binomialSignCount b r * binomialSignCount c r = 0 := by
    by_contra h
    have ha' : binomialSignCount a r ≠ 0 := fun e => h (by simp [e])
    have hb' : binomialSignCount b r ≠ 0 := fun e => h (by simp [e])
    have hc' : binomialSignCount c r ≠ 0 := fun e => h (by simp [e])
    have ha := nonzero_signCount_bounds ha'
    have hb := nonzero_signCount_bounds hb'
    have hc := nonzero_signCount_bounds hc'
    have habs : |r| ≤ (m : ℤ) := by
      change |r| ≤ ((min a (min b c)) : ℕ)
      rw [Nat.cast_min, Nat.cast_min]
      exact le_min ha.1 (le_min hb.1 hc.1)
    have hpar : r % 2 = (m : ℤ) % 2 := by omega
    let j := ((r + (m : ℤ)) / 2).toNat
    have hbnd := abs_le.mp habs
    have hj : j ∈ range (m + 1) := Finset.mem_range.mpr (by dsimp [j]; omega)
    have hre : commonTotalIndex m j = r := by change 2 * (j : ℤ) - m = r; dsimp [j]; omega
    exact hr (Finset.mem_map.mpr ⟨j, hj, hre⟩)
  unfold signProductCount
  rw [← Finset.sum_subset hD hzero, Finset.sum_map]
  unfold computedSignProduct
  simp only [← Nat.choose_eq_fast_choose]
  rw [binomialProductLoop_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [signCount_on_commonTotalIndex m a i hmA hp,
    signCount_on_commonTotalIndex m b i hmB (hp.trans hab), signCount_on_commonTotalIndex m c i hmC (hp.trans hac)]

private theorem binomialProductLoop_swap (a b c steps i j k x y z : ℕ) :
    binomialProductLoop a b c steps i j k x y z = binomialProductLoop b a c steps j i k y x z := by
  induction steps generalizing i j k x y z with
  | zero => simp [binomialProductLoop, Nat.mul_comm x y]
  | succ steps ih => simp only [binomialProductLoop, ih, Nat.mul_comm x y]

private theorem computedSignProduct_swap (a b c : ℕ) : computedSignProduct a b c = computedSignProduct b a c := by
  unfold computedSignProduct
  simp only [min_left_comm b a]
  exact binomialProductLoop_swap a b c _ _ _ _ _ _ _

theorem computedMixedFacetCount_swap (a b c : ℕ) :
    computedMixedFacetCount a b c = computedMixedFacetCount b a c := by
  unfold computedMixedFacetCount
  rw [computedSignProduct_swap (a - 1), computedSignProduct_swap a, Nat.mul_comm a b]

theorem computedMixedFacetCount_eq (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : (a : ℤ) % 2 = (b : ℤ) % 2) (hac : (a : ℤ) % 2 ≠ (c : ℤ) % 2) :
    computedMixedFacetCount a b c = Nat.card {F // IsFacet (thetaGraph (thetaLengths a b c)) F} := by
  rw [theta_facet_card_mixed_parity a b c ha hb hc hab hac]
  rw [Finset.sum_coe_sort (ThetaTotal a) (fun r => binomialSignCount (a - 1) r *
    binomialSignCount (b - 1) r * binomialSignCount c r),
    Finset.sum_coe_sort (ThetaTotal a) (fun r => binomialSignCount a r *
      binomialSignCount b r * binomialSignCount (c - 1) r)]
  unfold computedMixedFacetCount
  rw [computedSignProduct_eq a (a - 1) (b - 1) c ((min_le_left _ _).trans (Nat.sub_le _ _)) (by omega) (by omega),
    computedSignProduct_eq a a b (c - 1) (min_le_left _ _) (by omega) (by omega)]
  rfl

theorem computedWedgeCount_eq (l : ℕ) : computedWedgeCount l = wedgeBenchmark l := by
  let x := wedgeLeftLength l
  let y := wedgeRightLength l
  change 2 ^ (l - wedgeEffectiveLength l) * (x * (x - 1).fast_choose ((x - 1) / 2)) *
      (y * (y - 1).fast_choose ((y - 1) / 2)) = _
  simp only [← Nat.choose_eq_fast_choose, wedgeBenchmark, oddCycleFacetNumber, x, y]

private theorem checkMixedAtTotal_sound_ordered (l a b : ℕ) (h : checkMixedAtTotal l = true)
    (ha : 0 < a) (hab : a ≤ b) (hsum : a + b < l) (hp : a % 2 = b % 2)
    (hpc : a % 2 ≠ (l - a - b) % 2) :
    computedMixedFacetCount a b (l - a - b) ≤ computedWedgeCount l := by
  have hi : a - 1 ∈ List.range ((l - 1) / 2) := List.mem_range.mpr (by omega)
  have hj : b - a ∈ List.range (l - 2 * a) := List.mem_range.mpr (by omega)
  unfold checkMixedAtTotal at h
  have h₁ := List.all_eq_true.mp h (a - 1) hi
  rw [Nat.sub_add_cancel (show 1 ≤ a by omega)] at h₁
  have h₂ := List.all_eq_true.mp h₁ (b - a) hj
  rw [Nat.add_sub_of_le hab] at h₂
  change (if a % 2 = b % 2 ∧ a % 2 ≠ (l - a - b) % 2 then
    decide (computedMixedFacetCount a b (l - a - b) ≤ computedWedgeCount l) else true) = true at h₂
  have he : a % 2 = b % 2 ∧ a % 2 ≠ (l - a - b) % 2 := ⟨hp, hpc⟩
  split at h₂
  · exact of_decide_eq_true h₂
  · rename_i hn
    exact (hn he).elim

theorem checkMixedAtTotal_sound (l a b : ℕ) (h : checkMixedAtTotal l = true)
    (ha : 0 < a) (hb : 0 < b) (hsum : a + b < l) (hp : a % 2 = b % 2) (hpc : a % 2 ≠ (l - a - b) % 2) :
    computedMixedFacetCount a b (l - a - b) ≤ computedWedgeCount l := by
  by_cases hab : a ≤ b
  · exact checkMixedAtTotal_sound_ordered l a b h ha hab hsum hp hpc
  · have he : l - b - a = l - a - b := by omega
    have hcp : b % 2 ≠ (l - b - a) % 2 := by rw [he, ← hp]; exact hpc
    have e := checkMixedAtTotal_sound_ordered l b a h hb (by omega) (by omega) hp.symm hcp
    rw [he, computedMixedFacetCount_swap b a] at e
    exact e

end BraunBruegge
end

-- ===== New for Prove2Me: a fast check of the finite rows =====
section
/-! The repository checks each total length `5 ≤ l ≤ 143` by evaluating the exact count
`computedMixedFacetCount a b c` for every admissible triple (139 separate kernel checks).
Here the same rows are checked against the cheaper upper bound `cheapMixed a b c`: in each
of the two common-total sums one factor is summed over all binomial coefficients (at most
`2 ^ n`) and the other two are bounded by central binomial coefficients. The central
binomial coefficients for `n < 144` are stored in the base-`2^150` digits of `midTab`,
checked once against `Nat.fast_choose`. All rows are checked by `decide +kernel` in three
groups, and `checkMixed_of_cheap` recovers the repository's `checkMixedAtTotal l = true`. -/

open Finset

namespace BraunBruegge

/-- `C(n, ⌊n/2⌋)` for `n < 144`, as base-`2^150` digits. -/
def midTab : ℕ := 0x21fbe8fb8e86f6b8491d5975c8e39c14e1880044717f4b30f32bf79fc88934d33ec43137000088e2fe9661e657ef3f911269a67d88626e000113b70d7ec8d1c5168aedbbc8170f008c280002276e1afd91a38a2d15db77902e1e011850000456cb60baa473cad45f98f0d8c408df36800008ad96c17548e795a8bf31e1b18811be6d0000117b9c177e08989f7d11106761eae25864000022f7382efc11313efa2220cec3d5c4b0c8000046730cb21a359a36d3f1532b05d4a1278000008ce61964346b346da7e2a6560ba9424f0000011bea9b1ac22ac9e2bc28f2c85517782400000237d53635845593c57851e590aa2ef0480000047855bd5e2be90a88179b45d7530e78c0000008f0ab7abc57d215102f368baea61cf18000001204d2abf6a51889b574fcd2169442460000002409a557ed4a31136ae9f9a42d28848c00000048a493d789a7b189e9a741cbf2357400000000914927af134f6313d34e8397e46ae80000000124e56687dd33800f645cbf906c3be00000000249cacd0fba67001ec8b97f20d877c0000000049d1c0585b21caf125c849418996600000000093a380b0b64395e24b909283132cc00000000129b7b975453a01d0cb27c401f81f0000000002536f72ea8a7403a1964f8803f03e0000000004b0e0c557f2a970bc3599f20c3ee0000000000961c18aafe552e1786b33e4187dc00000000012ec915502865cc8fba5e9c35699000000000025d922aa050cb991f74bd386ad3200000000004c5ac70b4f3228746232923e7170000000000098b58e169e6450e8c465247ce2e00000000001341f080963d5bc2bbe1b5e02c7800000000002683e1012c7ab78577c36bc058f000000000004db969cfa141725972d678944e0000000000009b72d39f4282e4b2e5acf1289c00000000000139bfd5670511953a1ab8a75450000000000002737faace0a232a7435714ea8a0000000000004f2b9f1ec7dbc38fdbad6609500000000000009e573e3d8fb7871fb75acc12a00000000000013fb2960c249bffc141709e78800000000000027f652c184937ff8282e13cf1000000000000050b34b2858c67244aa9dabbb00000000000000a1669650b18ce489553b57760000000000000145ff5d3b1070380dc8085568000000000000028bfeba7620e0701b9010aad00000000000000525296400be89ef68d04b0b800000000000000a4a52c8017d13ded1a096170000000000000014caf671d380b16338bb3f1c000000000000002995ece3a70162c671767e3800000000000000540bf9b68a1dbf8bacb9960000000000000000a817f36d143b7f1759732c000000000000000153cd51efc5cd9b10ebe0900000000000000002a79aa3df8b9b3621d7c12000000000000000055e24fc942df9217f819d00000000000000000abc49f9285bf242ff033a000000000000000015b65653f59490cc88120800000000000000002b6caca7eb292199102410000000000000000057d8e7946eda907952ad000000000000000000afb1cf28ddb520f2a55a0000000000000000016385eb79d8b9d0394e98000000000000000002c70bd6f3b173a0729d300000000000000000059f39e46eccf660854a8000000000000000000b3e73c8dd99ecc10a9500000000000000000016c3fa3b095d938087340000000000000000002d87f47612bb27010e680000000000000000005c36ff5059c8d09daf00000000000000000000b86dfea0b391a13b5e0000000000000000000175a653a9513457466800000000000000000002eb4ca752a268ae8cd000000000000000000005ea86df0ddf55dca2800000000000000000000bd50dbe1bbeabb9450000000000000000000017fd185ad99097c4c4000000000000000000002ffa30b5b3212f898800000000000000000000614e5b9492f7967f8000000000000000000000c29cb72925ef2cff00000000000000000000018add8278972bc6e4000000000000000000000315bb04f12e578dc800000000000000000000064308fe91ae4e60c0000000000000000000000c8611fd235c9cc18000000000000000000000196ec9f24fb04246000000000000000000000032dd93e49f60848c0000000000000000000000675889f102cc3a000000000000000000000000ceb113e2059874000000000000000000000001a42902a5af0bf00000000000000000000000034852054b5e17e0000000000000000000000006ad20503127830000000000000000000000000d5a40a0624f060000000000000000000000001b2c718e4154780000000000000000000000003658e31c82a8f00000000000000000000000006eabb28dd6df00000000000000000000000000dd57651badbe00000000000000000000000001c30907fe70880000000000000000000000000386120ffce110000000000000000000000000072f8434ae57800000000000000000000000000e5f08695caf000000000000000000000000001d543af65f1c000000000000000000000000003aa875ecbe380000000000000000000000000077cfeb6bbb0000000000000000000000000000ef9fd6d7760000000000000000000000000001e9e61241080000000000000000000000000003d3cc2482100000000000000000000000000007d52ab5e080000000000000000000000000000faa556bc1000000000000000000000000000020184b1b3400000000000000000000000000004030963668000000000000000000000000000083abdecb8000000000000000000000000000010757bd970000000000000000000000000000021ceb934400000000000000000000000000000439d72688000000000000000000000000000008b18014c000000000000000000000000000001163002980000000000000000000000000000023d3c24600000000000000000000000000000047a7848c00000000000000000000000000000093ee7d0000000000000000000000000000000127dcfa0000000000000000000000000000000264217800000000000000000000000000000004c842f000000000000000000000000000000009eb358000000000000000000000000000000013d66b0000000000000000000000000000000029431c0000000000000000000000000000000052863800000000000000000000000000000000ac39800000000000000000000000000000000158730000000000000000000000000000000002d1b40000000000000000000000000000000005a368000000000000000000000000000000000bdec00000000000000000000000000000000017bd800000000000000000000000000000000032460000000000000000000000000000000000648c0000000000000000000000000000000000d6800000000000000000000000000000000001ad0000000000000000000000000000000000039c0000000000000000000000000000000000073800000000000000000000000000000000000fc000000000000000000000000000000000001f800000000000000000000000000000000000460000000000000000000000000000000000008c00000000000000000000000000000000000140000000000000000000000000000000000002800000000000000000000000000000000000060000000000000000000000000000000000000c0000000000000000000000000000000000002000000000000000000000000000000000000040000000000000000000000000000000000001

/-- The `n`-th digit of `midTab`. -/
def midAt (n : ℕ) : ℕ := midTab / Nat.pow 2 (150 * n) % Nat.pow 2 150

/-- `midTabOK N` checks the first `N` digits of `midTab`. -/
def midTabOK : ℕ → Bool
  | 0 => true
  | n + 1 => midTabOK n && Nat.beq (midAt n) (n.fast_choose (n / 2))

theorem midTabOK_sound {N : ℕ} (h : midTabOK N = true) {n : ℕ} (hn : n < N) :
    midAt n = n.choose (n / 2) := by
  induction N with
  | zero => omega
  | succ N ih =>
    simp only [midTabOK, Bool.and_eq_true, Nat.beq_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn | rfl
    · exact ih h.1 hn
    · rw [h.2, Nat.choose_eq_fast_choose]

theorem midTab_checked : midTabOK 144 = true := by decide +kernel

theorem midAt_eq {n : ℕ} (hn : n < 144) : midAt n = n.choose (n / 2) :=
  midTabOK_sound midTab_checked hn

/-- An upper bound for `computedSignProduct x y z` (see `computedSignProduct_le_cheap`). -/
def cheapSign (x y z : ℕ) : ℕ :=
  if Nat.ble x z && Nat.ble y z then
    (if Nat.ble x y then midAt y * midAt z * Nat.pow 2 x else midAt x * midAt z * Nat.pow 2 y)
  else if Nat.ble x y then midAt x * midAt y * Nat.pow 2 z else midAt x * midAt z * Nat.pow 2 y

def cheapMixed (a b c : ℕ) : ℕ :=
  a * b * cheapSign (a - 1) (b - 1) c + c * cheapSign a b (c - 1)

def checkCheapRow (l : ℕ) : Bool :=
  let cap := computedWedgeCount l
  (List.range ((l - 1) / 2)).all fun i =>
    let a := i + 1
    a % 2 == l % 2 || (List.range ((l - 2 * a + 1) / 2)).all fun t =>
      let b := a + 2 * t
      Nat.ble (cheapMixed a b (l - a - b)) cap

def checkCheapRows (lo n : ℕ) : Bool := (List.range n).all fun i => checkCheapRow (lo + i)

theorem sum_choose_shift_le (c k r : ℕ) : ∑ u ∈ range r, c.choose (k + u) ≤ 2 ^ c := by
  rw [← Nat.sum_range_choose c]
  have he : ∑ u ∈ range r, c.choose (k + u) =
      ∑ s ∈ (range r).map (addLeftEmbedding k), c.choose s := by
    rw [Finset.sum_map]; rfl
  rw [he]
  apply Finset.sum_le_sum_of_ne_zero
  intro s _ hs
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by
    by_contra h
    exact hs (Nat.choose_eq_zero_of_lt (by omega))))

theorem triple_sum_le {r X Y Z : ℕ} {A B C : ℕ → ℕ} (hA : ∀ u, A u ≤ X) (hB : ∀ u, B u ≤ Y)
    (hC : ∑ u ∈ range r, C u ≤ Z) : ∑ u ∈ range r, A u * B u * C u ≤ X * Y * Z := by
  calc
    ∑ u ∈ range r, A u * B u * C u ≤ ∑ u ∈ range r, X * Y * C u :=
      Finset.sum_le_sum fun u _ => Nat.mul_le_mul_right _ (Nat.mul_le_mul (hA u) (hB u))
    _ = X * Y * ∑ u ∈ range r, C u := by rw [Finset.mul_sum]
    _ ≤ X * Y * Z := Nat.mul_le_mul_left _ hC

theorem computedSignProduct_eq_sum (a b c : ℕ) :
    computedSignProduct a b c = ∑ u ∈ range (min a (min b c) + 1),
      a.choose ((a - min a (min b c)) / 2 + u) * b.choose ((b - min a (min b c)) / 2 + u) *
        c.choose ((c - min a (min b c)) / 2 + u) := by
  unfold computedSignProduct
  simp only [← Nat.choose_eq_fast_choose]
  exact binomialProductLoop_eq_sum _ _ _ _ _ _ _

theorem computedSignProduct_le_cheap {x y z : ℕ} (hx : x < 144) (hy : y < 144) (hz : z < 144) :
    computedSignProduct x y z ≤ cheapSign x y z := by
  rw [computedSignProduct_eq_sum]
  set m := min x (min y z)
  set r := m + 1
  have fx (u : ℕ) := Nat.choose_le_middle ((x - m) / 2 + u) x
  have fy (u : ℕ) := Nat.choose_le_middle ((y - m) / 2 + u) y
  have fz (u : ℕ) := Nat.choose_le_middle ((z - m) / 2 + u) z
  have sx := sum_choose_shift_le x ((x - m) / 2) r
  have sy := sum_choose_shift_le y ((y - m) / 2) r
  have sz := sum_choose_shift_le z ((z - m) / 2) r
  -- the three ways of choosing the summed factor
  have hxy : ∑ u ∈ range r, x.choose ((x - m) / 2 + u) * y.choose ((y - m) / 2 + u) *
      z.choose ((z - m) / 2 + u) ≤ midAt x * midAt y * 2 ^ z := by
    rw [midAt_eq hx, midAt_eq hy]; exact triple_sum_le fx fy sz
  have hxz : ∑ u ∈ range r, x.choose ((x - m) / 2 + u) * y.choose ((y - m) / 2 + u) *
      z.choose ((z - m) / 2 + u) ≤ midAt x * midAt z * 2 ^ y := by
    rw [midAt_eq hx, midAt_eq hz]
    calc _ = ∑ u ∈ range r, x.choose ((x - m) / 2 + u) * z.choose ((z - m) / 2 + u) *
          y.choose ((y - m) / 2 + u) := Finset.sum_congr rfl fun u _ => by ring
      _ ≤ _ := triple_sum_le fx fz sy
  have hyz : ∑ u ∈ range r, x.choose ((x - m) / 2 + u) * y.choose ((y - m) / 2 + u) *
      z.choose ((z - m) / 2 + u) ≤ midAt y * midAt z * 2 ^ x := by
    rw [midAt_eq hy, midAt_eq hz]
    calc _ = ∑ u ∈ range r, y.choose ((y - m) / 2 + u) * z.choose ((z - m) / 2 + u) *
          x.choose ((x - m) / 2 + u) := Finset.sum_congr rfl fun u _ => by ring
      _ ≤ _ := triple_sum_le fy fz sx
  unfold cheapSign
  simp only [Nat.pow_eq]
  split_ifs
  · exact hyz
  · exact hxz
  · exact hxy
  · exact hxz

theorem computedMixedFacetCount_le_cheap {a b c : ℕ} (ha : a < 144) (hb : b < 144) (hc : c < 144) :
    computedMixedFacetCount a b c ≤ cheapMixed a b c := by
  unfold computedMixedFacetCount cheapMixed
  exact Nat.add_le_add
    (Nat.mul_le_mul_left _ (computedSignProduct_le_cheap (by omega) (by omega) hc))
    (Nat.mul_le_mul_left _ (computedSignProduct_le_cheap ha hb (by omega)))

theorem checkCheapRow_sound {l a b : ℕ} (h : checkCheapRow l = true) (ha : 0 < a) (hab : a ≤ b)
    (hsum : a + b < l) (hp : a % 2 = b % 2) (hpc : a % 2 ≠ (l - a - b) % 2) :
    cheapMixed a b (l - a - b) ≤ computedWedgeCount l := by
  unfold checkCheapRow at h
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] at h
  have h1 := h (a - 1) (by omega)
  rw [show a - 1 + 1 = a by omega] at h1
  rcases h1 with h1 | h1
  · exfalso; omega
  · have h2 := h1 ((b - a) / 2) (by omega)
    rwa [show a + 2 * ((b - a) / 2) = b by omega] at h2

theorem checkMixed_of_cheap {l : ℕ} (hl : l ≤ 143) (h : checkCheapRow l = true) :
    checkMixedAtTotal l = true := by
  unfold checkMixedAtTotal
  simp only [List.all_eq_true, List.mem_range]
  intro i hi j hj
  split_ifs with hp
  · apply decide_eq_true
    exact le_trans (computedMixedFacetCount_le_cheap (by omega) (by omega) (by omega))
      (checkCheapRow_sound h (by omega) (by omega) (by omega) hp.1 hp.2)
  · rfl

theorem checkCheapRows_sound {lo n l : ℕ} (h : checkCheapRows lo n = true) (h1 : lo ≤ l)
    (h2 : l < lo + n) : checkCheapRow l = true := by
  unfold checkCheapRows at h
  simp only [List.all_eq_true, List.mem_range] at h
  have := h (l - lo) (by omega)
  rwa [show lo + (l - lo) = l by omega] at this

set_option maxRecDepth 20000 in
theorem cheapRows_a : checkCheapRows 5 95 = true := by decide +kernel

set_option maxRecDepth 20000 in
theorem cheapRows_b : checkCheapRows 100 25 = true := by decide +kernel

set_option maxRecDepth 20000 in
theorem cheapRows_c : checkCheapRows 125 19 = true := by decide +kernel

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicFiniteRows.lean =====
section
/-! The checked rows cover every total length in the finite base. (Proof replaced for
Prove2Me: the rows are checked through `checkCheapRows` above.) -/

namespace BraunBruegge

theorem mixedRows_checked (l : ℕ) (lo : 5 ≤ l) (hi : l ≤ 143) : checkMixedAtTotal l = true := by
  apply checkMixed_of_cheap hi
  by_cases h1 : l < 100
  · exact checkCheapRows_sound cheapRows_a lo (by omega)
  by_cases h2 : l < 125
  · exact checkCheapRows_sound cheapRows_b (by omega) (by omega)
  · exact checkCheapRows_sound cheapRows_c (by omega) (by omega)

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicMixedBounds.lean =====
section
/-! Uniform squared bounds for the two normalized terms in the
mixed-parity theta facet count. -/

open Real

namespace BraunBruegge

theorem centerProduct_sq_le (a b : ℕ) :
    ((π / 2) * centralSignMass a * centralSignMass b) ^ 2 ≤
      1 / (((a : ℝ) + 1 / 2) * ((b : ℝ) + 1 / 2)) := by
  have hx := centralSignMass_sq_upper a
  have hy := centralSignMass_sq_upper b
  have hm := mul_le_mul hx hy (by positivity) (by positivity : 0 ≤ 2 / π)
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = (π / 2) ^ 2 * ((centralSignMass a ^ 2 * ((a : ℝ) + 1 / 2)) *
        (centralSignMass b ^ 2 * ((b : ℝ) + 1 / 2))) := by ring
    _ ≤ (π / 2) ^ 2 * ((2 / π) * (2 / π)) := mul_le_mul_of_nonneg_left hm (sq_nonneg _)
    _ = _ := by field_simp

theorem scaledCommonSum_sq_le (s : Finset ℤ) (a b c : ℕ) (t : ℝ) :
    ((π / 2) * t * normalizedCommonSum s a b c) ^ 2 ≤
      t ^ 2 / (((a : ℝ) + 1 / 2) * ((b : ℝ) + 1 / 2)) := by
  have hf := normalizedCommonSum_le_two_centers s a b c
  have h : (π / 2) * normalizedCommonSum s a b c ≤
      (π / 2) * centralSignMass a * centralSignMass b := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hf (by positivity)
  have h₁ : 0 ≤ (π / 2) * normalizedCommonSum s a b c :=
    mul_nonneg (by positivity) (normalizedCommonSum_nonneg s a b c)
  have h₂ : 0 ≤ (π / 2) * centralSignMass a * centralSignMass b := h₁.trans h
  have hsq := ((sq_le_sq₀ h₁ h₂).mpr h).trans (centerProduct_sq_le a b)
  calc
    _ = t ^ 2 * ((π / 2) * normalizedCommonSum s a b c) ^ 2 := by ring
    _ ≤ t ^ 2 * (1 / (((a : ℝ) + 1 / 2) * ((b : ℝ) + 1 / 2))) :=
      mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = _ := by ring

theorem normalizedMixedTwoSlack_sq_le (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) :
    normalizedMixedTwoSlack a b c ^ 2 ≤
      ((a : ℝ) ^ 2 / ((a : ℝ) - 1 / 2)) * ((b : ℝ) ^ 2 / ((b : ℝ) - 1 / 2)) := by
  have h := scaledCommonSum_sq_le (ThetaTotal a) (a - 1) (b - 1) c ((a : ℝ) * b)
  rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one] at h
  unfold normalizedMixedTwoSlack
  convert h using 1
  · ring
  · rw [div_mul_div_comm]
    congr 1 <;> ring

theorem normalizedMixedOneSlack_sq_le_ab (a b c : ℕ) :
    normalizedMixedOneSlack a b c ^ 2 ≤ (2 * (c : ℝ)) ^ 2 / (((a : ℝ) + 1 / 2) * ((b : ℝ) + 1 / 2)) := by
  have h := scaledCommonSum_sq_le (ThetaTotal a) a b (c - 1) (2 * (c : ℝ))
  unfold normalizedMixedOneSlack
  convert h using 1
  ring

theorem normalizedMixedOneSlack_sq_le_ac (a b c : ℕ) (hc : 0 < c) :
    normalizedMixedOneSlack a b c ^ 2 ≤ (2 * (c : ℝ)) ^ 2 / (((c : ℝ) - 1 / 2) * ((a : ℝ) + 1 / 2)) := by
  have h := scaledCommonSum_sq_le (ThetaTotal a) (c - 1) a b (2 * (c : ℝ))
  rw [normalizedCommonSum_rotate, Nat.cast_sub (by omega : 1 ≤ c), Nat.cast_one] at h
  unfold normalizedMixedOneSlack
  convert h using 1
  · ring
  · congr 1; ring

private theorem one_le_cast_of_pos {a : ℕ} (ha : 0 < a) : (1 : ℝ) ≤ a := by exact_mod_cast ha

private theorem div_square_general {a : ℕ} (ha : 0 < a) :
    (a : ℝ) ^ 2 / ((a : ℝ) - 1 / 2) ≤ (a : ℝ) + 1 := by
  have h := one_le_cast_of_pos ha
  apply (div_le_iff₀ (by linarith)).mpr
  nlinarith

theorem normalizedMixedTwoSlack_sq_general (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) :
    normalizedMixedTwoSlack a b c ^ 2 ≤ ((a : ℝ) + 1) * ((b : ℝ) + 1) := by
  have hb' := one_le_cast_of_pos hb
  exact (normalizedMixedTwoSlack_sq_le a b c ha hb).trans
    (mul_le_mul (div_square_general ha) (div_square_general hb)
      (div_nonneg (sq_nonneg _) (by linarith)) (by positivity))

theorem normalizedMixedOneSlack_sq_general (a b c : ℕ) (ha : 0 < a) (hc : 0 < c) :
    normalizedMixedOneSlack a b c ^ 2 ≤ (16 / 3 : ℝ) * c := by
  have ha' := one_le_cast_of_pos ha
  have hc' := one_le_cast_of_pos hc
  have hden : (c : ℝ) / 2 * (3 / 2) ≤ ((c : ℝ) - 1 / 2) * ((a : ℝ) + 1 / 2) :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  calc
    _ ≤ (2 * (c : ℝ)) ^ 2 / (((c : ℝ) - 1 / 2) * ((a : ℝ) + 1 / 2)) :=
      normalizedMixedOneSlack_sq_le_ac a b c hc
    _ ≤ (2 * (c : ℝ)) ^ 2 / ((c : ℝ) / 2 * (3 / 2)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) hden
    _ = _ := by field_simp; ring

theorem normalizedMixedOneSlack_le_of_min (a b c : ℕ) (d : ℝ) (hd : 0 < d)
    (ha : d ≤ (a : ℝ) + 1 / 2) (hb : d ≤ (b : ℝ) + 1 / 2) :
    normalizedMixedOneSlack a b c ≤ 2 * (c : ℝ) / d := by
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ (2 * (c : ℝ)) ^ 2 / (((a : ℝ) + 1 / 2) * ((b : ℝ) + 1 / 2)) := normalizedMixedOneSlack_sq_le_ab a b c
    _ ≤ (2 * (c : ℝ)) ^ 2 / d ^ 2 := by
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      exact (sq d).trans_le (mul_le_mul ha hb hd.le (by positivity))
    _ = _ := by rw [div_pow]

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicUnitPath.lean =====
section
/-! For a unit exceptional path and two even paths the normalized formula
collapses to a product of central binomial masses. -/

open Finset Real

namespace BraunBruegge

private theorem stepSign_complement (b : Bool) : stepSign (!b) = -stepSign b := by
  cases b <;> decide

theorem normalizedSignMass_neg (m : ℕ) (r : ℤ) : normalizedSignMass m (-r) = normalizedSignMass m r := by
  let e : SignsWithTotal (Fin m) r ≃ SignsWithTotal (Fin m) (-r) := {
    toFun := fun b => ⟨fun i => !b.val i, by
      simp only [stepSign_complement, Finset.sum_neg_distrib, b.property]⟩
    invFun := fun b => ⟨fun i => !b.val i, by
      simp only [stepSign_complement, Finset.sum_neg_distrib, b.property, neg_neg]⟩
    left_inv := fun b => Subtype.ext (funext fun i => Bool.not_not (b.val i))
    right_inv := fun b => Subtype.ext (funext fun i => Bool.not_not (b.val i)) }
  have h := Nat.card_congr e
  rw [card_signsWithTotal, card_signsWithTotal, Fintype.card_fin] at h
  simp [normalizedSignMass, h]

theorem normalizedSignMass_at_zero_of_even (m : ℕ) (hm : Even m) :
    normalizedSignMass m 0 = centralSignMass m := by
  have h := card_signsWithTotal_zero_of_even (I := Fin m) (by simpa using hm)
  rw [card_signsWithTotal, Fintype.card_fin] at h
  simp [normalizedSignMass, centralSignMass, h]

theorem normalizedSignMass_at_one_of_odd (m : ℕ) (hm : Odd m) :
    normalizedSignMass m 1 = centralSignMass m := by
  have he : (-1 : ℤ) = 2 * ((m / 2 : ℕ) : ℤ) - Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    obtain ⟨j, hj⟩ := hm
    omega
  have h := card_signsWithTotal_of_eq (I := Fin m) (m / 2) (-1) he
  rw [card_signsWithTotal, Fintype.card_fin] at h
  have e : normalizedSignMass m (-1) = centralSignMass m := by simp [normalizedSignMass, centralSignMass, h]
  simpa [normalizedSignMass_neg] using e

theorem centralSignMass_pred_of_even (m : ℕ) (hm : 0 < m) (he : Even m) :
    centralSignMass (m - 1) = centralSignMass m := by
  obtain ⟨j, hj⟩ := he
  have h : m - 1 = 2 * (j - 1) + 1 := by omega
  have h' : m = 2 * (j - 1) + 2 := by omega
  rw [h, h']
  exact center_odd_eq_next (j - 1)

private theorem normalizedSignMass_length_zero (r : ℤ) : normalizedSignMass 0 r = if r = 0 then 1 else 0 := by
  by_cases h : r = 0
  · subst r
    norm_num [normalizedSignMass, binomialSignCount]
  · unfold normalizedSignMass binomialSignCount
    simp only [h, ite_false]
    split_ifs with e
    · have hk : 0 < ((r + (0 : ℕ)) / 2).toNat := by omega
      rw [Nat.choose_eq_zero_of_lt hk]
      norm_num
    · norm_num

private theorem normalizedSignMass_length_one (r : ℤ) :
    normalizedSignMass 1 r = if r = -1 ∨ r = 1 then (1 : ℝ) / 2 else 0 := by
  by_cases h : r = -1 ∨ r = 1
  · obtain rfl | rfl := h <;> norm_num [normalizedSignMass, binomialSignCount]
  · unfold normalizedSignMass binomialSignCount
    simp only [h, ite_false]
    split_ifs with e
    · have hk : 1 < ((r + (1 : ℕ)) / 2).toNat := by omega
      rw [Nat.choose_eq_zero_of_lt hk]
      norm_num
    · norm_num

private theorem normalizedCommonSum_last_zero (s : Finset ℤ) (hs : (0 : ℤ) ∈ s) (a b : ℕ) :
    normalizedCommonSum s a b 0 = normalizedSignMass a 0 * normalizedSignMass b 0 := by
  unfold normalizedCommonSum
  have h (r : ℤ) : normalizedSignMass a r * normalizedSignMass b r * normalizedSignMass 0 r =
      if r = 0 then normalizedSignMass a 0 * normalizedSignMass b 0 else 0 := by
    by_cases hr : r = 0 <;> simp [hr, normalizedSignMass_length_zero]
  simp_rw [h]
  simp [hs]

private theorem normalizedCommonSum_last_one (s : Finset ℤ) (h₀ : (-1 : ℤ) ∈ s) (h₁ : (1 : ℤ) ∈ s) (a b : ℕ) :
    normalizedCommonSum s a b 1 = normalizedSignMass a 1 * normalizedSignMass b 1 := by
  unfold normalizedCommonSum
  let hmass := normalizedSignMass a 1 * normalizedSignMass b 1 / 2
  have h (r : ℤ) : normalizedSignMass a r * normalizedSignMass b r * normalizedSignMass 1 r =
      (if r = -1 then hmass else 0) + (if r = 1 then hmass else 0) := by
    by_cases hr : r = -1
    · subst r
      norm_num [normalizedSignMass_length_one, normalizedSignMass_neg, hmass]
      ring
    · by_cases hr' : r = 1
      · subst r
        norm_num [normalizedSignMass_length_one, hmass]
        ring
      · simp [normalizedSignMass_length_one, hr, hr']
  simp_rw [h, Finset.sum_add_distrib]
  simp [h₀, h₁, hmass]

theorem normalizedMixed_unit_path (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hea : Even a) (heb : Even b) :
    normalizedMixedTwoSlack a b 1 + normalizedMixedOneSlack a b 1 =
      (π / 2) * ((a : ℝ) * b + 2) * centralSignMass a * centralSignMass b := by
  have ha' : Odd (a - 1) := by
    obtain ⟨j, hj⟩ := hea
    exact ⟨j - 1, by omega⟩
  have hb' : Odd (b - 1) := by
    obtain ⟨j, hj⟩ := heb
    exact ⟨j - 1, by omega⟩
  have hminus : (-1 : ℤ) ∈ ThetaTotal a := Finset.mem_Icc.mpr (by omega)
  have hplus : (1 : ℤ) ∈ ThetaTotal a := Finset.mem_Icc.mpr (by omega)
  have hzero : (0 : ℤ) ∈ ThetaTotal a := Finset.mem_Icc.mpr (by omega)
  unfold normalizedMixedTwoSlack normalizedMixedOneSlack
  norm_num only [Nat.sub_self, Nat.cast_one, mul_one]
  rw [normalizedCommonSum_last_one _ hminus hplus, normalizedCommonSum_last_zero _ hzero,
    normalizedSignMass_at_one_of_odd _ ha', normalizedSignMass_at_one_of_odd _ hb',
    normalizedSignMass_at_zero_of_even _ hea, normalizedSignMass_at_zero_of_even _ heb,
    centralSignMass_pred_of_even a ha hea, centralSignMass_pred_of_even b hb heb]
  ring

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicMixedLarge.lean =====
section
/-! For total length at least 144 the mixed-parity theta facet count is
strictly below the balanced odd-cycle wedge benchmark. -/

open Real

namespace BraunBruegge

theorem half_sum_bound_of_sq {u x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : u ^ 2 ≤ x * y) :
    u ≤ (x + y) / 2 :=
  le_of_sq_le_sq (h.trans (by nlinarith [sq_nonneg (x - y)])) (by linarith)

private theorem normalizedMixedTwoSlack_le_of_ge_three (a b c : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) :
    normalizedMixedTwoSlack a b c ≤ ((a : ℝ) + b) / 2 + 3 / 5 := by
  have hbound (m : ℕ) (hm : 3 ≤ m) : (m : ℝ) ^ 2 / ((m : ℝ) - 1 / 2) ≤ (m : ℝ) + 3 / 5 := by
    have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith
  have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have h := (normalizedMixedTwoSlack_sq_le a b c (by omega) (by omega)).trans
    (mul_le_mul (hbound a ha) (hbound b hb)
      (div_nonneg (sq_nonneg _) (by linarith)) (by positivity))
  have e := half_sum_bound_of_sq (by positivity : 0 ≤ (a : ℝ) + 3 / 5) (by positivity) h
  linarith only [e]

private theorem scaledCenter_sq_le (a b : ℕ) (t : ℝ) :
    (t * ((π / 2) * centralSignMass a * centralSignMass b)) ^ 2 ≤
      t ^ 2 / (((a : ℝ) + 1 / 2) * ((b : ℝ) + 1 / 2)) := by
  calc
    _ = t ^ 2 * ((π / 2) * centralSignMass a * centralSignMass b) ^ 2 := by ring
    _ ≤ t ^ 2 * (1 / (((a : ℝ) + 1 / 2) * ((b : ℝ) + 1 / 2))) :=
      mul_le_mul_of_nonneg_left (centerProduct_sq_le a b) (sq_nonneg _)
    _ = _ := by ring

private theorem scaledCenter_ab_sq_le (a b : ℕ) :
    (((a : ℝ) * b) * ((π / 2) * centralSignMass a * centralSignMass b)) ^ 2 ≤
      ((a : ℝ) ^ 2 / ((a : ℝ) + 1 / 2)) * ((b : ℝ) ^ 2 / ((b : ℝ) + 1 / 2)) := by
  rw [div_mul_div_comm, ← mul_pow]
  exact scaledCenter_sq_le a b ((a : ℝ) * b)

private theorem normalizedMixedTwoSlack_le_of_even (a b c : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hea : Even a) (heb : Even b) : normalizedMixedTwoSlack a b c ≤ ((a : ℝ) + b) / 2 := by
  have hm := normalizedCommonSum_le_two_centers (ThetaTotal a) (a - 1) (b - 1) c
  rw [centralSignMass_pred_of_even a ha hea, centralSignMass_pred_of_even b hb heb] at hm
  have h : normalizedMixedTwoSlack a b c ≤ ((a : ℝ) * b) * ((π / 2) * centralSignMass a * centralSignMass b) := by
    unfold normalizedMixedTwoSlack
    calc
      _ ≤ (2 * π * (a : ℝ) * b / 4) * (centralSignMass a * centralSignMass b) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := by ring
  have hdiv (m : ℕ) : (m : ℝ) ^ 2 / ((m : ℝ) + 1 / 2) ≤ m := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  apply h.trans
  apply half_sum_bound_of_sq (by positivity : 0 ≤ (a : ℝ)) (by positivity : 0 ≤ (b : ℝ))
  exact (scaledCenter_ab_sq_le a b).trans (mul_le_mul (hdiv a) (hdiv b) (by positivity) (by positivity))

private theorem normalizedMixed_unit_path_le (a b : ℕ) (ha : 10 ≤ a) (hb : 10 ≤ b) (hea : Even a) (heb : Even b) :
    normalizedMixedTwoSlack a b 1 + normalizedMixedOneSlack a b 1 ≤ ((a : ℝ) + b) / 2 - 1 / 5 := by
  have hA : (10 : ℝ) ≤ a := by exact_mod_cast ha
  have hB : (10 : ℝ) ≤ b := by exact_mod_cast hb
  let z := (π / 2) * centralSignMass a * centralSignMass b
  have hdiv (m : ℕ) (hm : 2 ≤ m) : (m : ℝ) ^ 2 / ((m : ℝ) + 1 / 2) ≤ (m : ℝ) - 2 / 5 := by
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hsq : (((a : ℝ) * b) * z) ^ 2 ≤ ((a : ℝ) - 2 / 5) * ((b : ℝ) - 2 / 5) :=
    (scaledCenter_ab_sq_le a b).trans (mul_le_mul (hdiv a (by omega)) (hdiv b (by omega)) (by positivity) (by linarith))
  have hp : ((a : ℝ) * b) * z ≤ ((a : ℝ) + b) / 2 - 2 / 5 := by
    have h := half_sum_bound_of_sq (by linarith : 0 ≤ (a : ℝ) - 2 / 5) (by linarith) hsq
    linarith only [h]
  have hq : 2 * z ≤ (1 : ℝ) / 5 := by
    apply le_of_sq_le_sq _ (by norm_num)
    calc
      _ ≤ (2 : ℝ) ^ 2 / (((a : ℝ) + 1 / 2) * ((b : ℝ) + 1 / 2)) := scaledCenter_sq_le a b 2
      _ ≤ (2 : ℝ) ^ 2 / ((10 : ℝ) * 10) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        exact mul_le_mul (by linarith) (by linarith) (by norm_num) (by positivity)
      _ = _ := by norm_num
  rw [normalizedMixed_unit_path a b (by omega) (by omega) hea heb]
  calc
    _ = ((a : ℝ) * b) * z + 2 * z := by dsimp [z]; ring
    _ ≤ _ := by linarith only [hp, hq]

theorem normalizedMixed_smallPart_le (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hl : 144 ≤ a + b + c) (hsmall : a < 10 ∨ b < 10) :
    normalizedMixedTwoSlack a b c + normalizedMixedOneSlack a b c ≤ (11 : ℝ) / 24 * ((a : ℝ) + b + c + 1) := by
  let l : ℝ := (a : ℝ) + b + c
  have hl' : 144 ≤ l := by dsimp [l]; exact_mod_cast hl
  have ha' : 0 ≤ (a : ℝ) := Nat.cast_nonneg _
  have hb' : 0 ≤ (b : ℝ) := Nat.cast_nonneg _
  have hc' : 0 ≤ (c : ℝ) := Nat.cast_nonneg _
  have haL : (a : ℝ) + 1 ≤ l + 1 := by dsimp [l]; linarith
  have hbL : (b : ℝ) + 1 ≤ l + 1 := by dsimp [l]; linarith
  have sq₀ : normalizedMixedTwoSlack a b c ^ 2 ≤ 10 * (l + 1) := by
    apply (normalizedMixedTwoSlack_sq_general a b c ha hb).trans
    rcases hsmall with hs | hs
    · have hs' : (a : ℝ) + 1 ≤ 10 := by exact_mod_cast (show a + 1 ≤ 10 by omega)
      exact mul_le_mul hs' hbL (by positivity) (by norm_num)
    · have hs' : (b : ℝ) + 1 ≤ 10 := by exact_mod_cast (show b + 1 ≤ 10 by omega)
      rw [mul_comm ((a : ℝ) + 1)]
      exact mul_le_mul hs' haL (by positivity) (by norm_num)
  let s := √(l + 1)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = l + 1 := Real.sq_sqrt (by linarith)
  have hs12 : 12 ≤ s := le_of_sq_le_sq (by rw [hsq]; linarith) hs
  have hu₀ : normalizedMixedTwoSlack a b c ≤ (19 / 6 : ℝ) * s := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, hsq]
    nlinarith only [sq₀, hl']
  have hu₁ : normalizedMixedOneSlack a b c ≤ (7 / 3 : ℝ) * s := by
    have hs₁ := normalizedMixedOneSlack_sq_general a b c ha hc
    have hcL : (c : ℝ) ≤ l + 1 := by dsimp [l]; linarith
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, hsq]
    nlinarith only [hs₁, hcL, hl']
  have hsL : 12 * s ≤ l + 1 := by
    rw [← hsq, pow_two]
    exact mul_le_mul_of_nonneg_right hs12 hs
  change _ ≤ (11 : ℝ) / 24 * (l + 1)
  linarith only [hu₀, hu₁, hsL]

private theorem parity_branches (a b c : ℕ)
    (hab : (a : ℤ) % 2 = (b : ℤ) % 2) (hac : (a : ℤ) % 2 ≠ (c : ℤ) % 2) :
    (Even a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c) := by
  rcases Nat.even_or_odd a with ha | ha
  · obtain ⟨j, hj⟩ := ha
    exact Or.inl ⟨⟨j, hj⟩, ⟨b / 2, by omega⟩, ⟨c / 2, by omega⟩⟩
  · obtain ⟨j, hj⟩ := ha
    exact Or.inr ⟨⟨j, hj⟩, ⟨b / 2, by omega⟩, ⟨c / 2, by omega⟩⟩

theorem mixed_theta_facets_lt_wedge_large (a b c : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hl : 144 ≤ a + b + c)
    (hab : (a : ℤ) % 2 = (b : ℤ) % 2) (hac : (a : ℤ) % 2 ≠ (c : ℤ) % 2) :
    Nat.card {F // IsFacet (thetaGraph (thetaLengths a b c)) F} < wedgeBenchmark (a + b + c) := by
  let l := a + b + c
  let L : ℝ := (a : ℝ) + b + c
  let T := normalizedWedgeBenchmark l
  have hL : 144 ≤ L := by dsimp [L]; exact_mod_cast hl
  have hW : (wedgeEffectiveLength l : ℝ) / 2 - 2 / (wedgeEffectiveLength l : ℝ) ≤ T :=
    normalizedWedgeBenchmark_lower l (by omega)
  have hEL : L - 1 ≤ (wedgeEffectiveLength l : ℝ) := by
    have h : a + b + c ≤ wedgeEffectiveLength l + 1 := by dsimp [wedgeEffectiveLength, l]; omega
    have h' : L ≤ (wedgeEffectiveLength l : ℝ) + 1 := by dsimp [L]; exact_mod_cast h
    linarith
  have hrecip : 2 / (wedgeEffectiveLength l : ℝ) ≤ (1 : ℝ) / 50 := by
    apply (div_le_iff₀ (by linarith)).mpr
    linarith
  have hT : (L - 1) / 2 - 1 / 50 ≤ T := by linarith only [hEL, hrecip, hW]
  have h : normalizedThetaFacets a b c < T := by
    rw [normalizedThetaFacets_mixed a b c ha hb hc hab hac]
    by_cases hsmall : a < 10 ∨ b < 10
    · have he := normalizedMixed_smallPart_le a b c ha hb hc hl hsmall
      change _ ≤ (11 : ℝ) / 24 * (L + 1) at he
      linarith only [he, hL, hT]
    push Not at hsmall
    obtain ⟨ha10, hb10⟩ := hsmall
    rcases parity_branches a b c hab hac with ⟨hae, hbe, hco⟩ | ⟨hao, hbo, hce⟩
    · by_cases h1 : c = 1
      · subst c
        have hunit := normalizedMixed_unit_path_le a b ha10 hb10 hae hbe
        dsimp [L] at hT
        push_cast at hT
        linarith only [hunit, hT]
      · have hc3 : 3 ≤ c := by obtain ⟨j, hj⟩ := hco; omega
        have hc3' : (3 : ℝ) ≤ c := by exact_mod_cast hc3
        have hA : (10 : ℝ) ≤ a := by exact_mod_cast ha10
        have hB : (10 : ℝ) ≤ b := by exact_mod_cast hb10
        have htwo := normalizedMixedTwoSlack_le_of_even a b c ha hb hae hbe
        have hone := normalizedMixedOneSlack_le_of_min a b c 10 (by norm_num) (by linarith) (by linarith)
        dsimp [L] at hT
        linarith only [htwo, hone, hc3', hT]
    · have ha11 : 11 ≤ a := by obtain ⟨j, hj⟩ := hao; omega
      have hb11 : 11 ≤ b := by obtain ⟨j, hj⟩ := hbo; omega
      have ha11' : (11 : ℝ) ≤ a := by exact_mod_cast ha11
      have hb11' : (11 : ℝ) ≤ b := by exact_mod_cast hb11
      have hc2 : (2 : ℝ) ≤ c := by
        have h : 2 ≤ c := by obtain ⟨j, hj⟩ := hce; omega
        exact_mod_cast h
      have heven : l % 2 = 0 := by
        obtain ⟨i, hi⟩ := hao
        obtain ⟨j, hj⟩ := hbo
        obtain ⟨k, hk⟩ := hce
        dsimp [l]
        omega
      have heff : wedgeEffectiveLength l = l := by simp [wedgeEffectiveLength, heven]
      rw [heff] at hW
      simp only [l, Nat.cast_add] at hW
      change L / 2 - 2 / L ≤ T at hW
      have hsmallFrac : 2 / L ≤ (1 : ℝ) / 70 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      have htwo := normalizedMixedTwoSlack_le_of_ge_three a b c (by omega) (by omega)
      have hone := normalizedMixedOneSlack_le_of_min a b c 11 (by norm_num) (by linarith) (by linarith)
      dsimp [L] at hW
      dsimp [L] at hsmallFrac
      linarith only [htwo, hone, hc2, hW, hsmallFrac]
  unfold normalizedThetaFacets T normalizedWedgeBenchmark at h
  have hp : 0 < 2 * π / (2 : ℝ) ^ l := by positivity
  have hc : (Nat.card {F // IsFacet (thetaGraph (thetaLengths a b c)) F} : ℝ) < (wedgeBenchmark l : ℝ) := by
    by_contra! hn
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hn hp.le)) h
  exact_mod_cast hc

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicSameParity.lean =====
section
/-! A prescribed sign total fixes one sign once the other signs are given.
This bounds all positive-length same-parity theta counts by the wedge benchmark. -/

open Real Finset

namespace BraunBruegge

private theorem binomialSignCount_succ_le (n : ℕ) (r : ℤ) : binomialSignCount (n + 1) r ≤ 2 ^ n := by
  classical
  let f (b : SignsWithTotal (Fin (n + 1)) r) (i : Fin n) := b.val i.succ
  have hf : Function.Injective f := by
    intro x y e
    have htail : ∑ i : Fin n, stepSign (x.val i.succ) = ∑ i : Fin n, stepSign (y.val i.succ) := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg stepSign (congrFun e i)
    have hx := x.property
    have hy := y.property
    rw [Fin.sum_univ_succ, htail] at hx
    rw [Fin.sum_univ_succ] at hy
    have hzero : x.val 0 = y.val 0 := stepSign_injective (by linarith)
    apply Subtype.ext
    funext i
    refine Fin.cases hzero (fun j => congrFun e j) i
  have hc := Nat.card_le_card_of_injective f hf
  rw [card_signsWithTotal, Fintype.card_fin, Nat.card_fun, Nat.card_fin, show Nat.card Bool = 2 by simp] at hc
  exact hc

theorem normalizedSignMass_le_half (m : ℕ) (r : ℤ) (hm : 0 < m) : normalizedSignMass m r ≤ 1 / 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h : (binomialSignCount (n + 1) r : ℝ) ≤ 2 ^ n := by exact_mod_cast binomialSignCount_succ_le n r
  unfold normalizedSignMass
  apply (div_le_iff₀ (by positivity)).mpr
  rw [pow_succ]
  linarith

theorem centralSignMass_le_half (m : ℕ) (hm : 0 < m) : centralSignMass m ≤ 1 / 2 := by
  let r := 2 * (((m / 2 : ℕ) : ℤ)) - m
  have h := card_signsWithTotal_of_eq (I := Fin m) (m / 2) r (by simp [r])
  rw [card_signsWithTotal, Fintype.card_fin] at h
  have e := normalizedSignMass_le_half m r hm
  simpa only [normalizedSignMass, h, centralSignMass] using e

theorem normalizedThetaFacets_same (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : (a : ℤ) % 2 = (b : ℤ) % 2) (hac : (a : ℤ) % 2 = (c : ℤ) % 2) :
    normalizedThetaFacets a b c = 2 * π * normalizedCommonSum (ThetaTotal a) a b c := by
  have h := theta_facet_card_same_parity a b c ha hb hc hab hac
  rw [Finset.sum_coe_sort (ThetaTotal a) (fun r => binomialSignCount a r * binomialSignCount b r * binomialSignCount c r)] at h
  change Nat.card {F // IsFacet (thetaGraph (thetaLengths a b c)) F} = signProductCount (ThetaTotal a) a b c at h
  rw [normalizedThetaFacets, h, cast_signProductCount]
  field_simp

theorem same_parity_theta_facets_lt_wedge (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hl : 6 ≤ a + b + c) (hab : (a : ℤ) % 2 = (b : ℤ) % 2) (hac : (a : ℤ) % 2 = (c : ℤ) % 2) :
    Nat.card {F // IsFacet (thetaGraph (thetaLengths a b c)) F} < wedgeBenchmark (a + b + c) := by
  let l := a + b + c
  have he : (6 : ℝ) ≤ wedgeEffectiveLength l := by
    exact_mod_cast (show 6 ≤ wedgeEffectiveLength l by unfold wedgeEffectiveLength; omega)
  have hfrac : (2 : ℝ) / (wedgeEffectiveLength l : ℝ) ≤ 1 / 3 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hW := normalizedWedgeBenchmark_lower l hl
  have hB : (2 : ℝ) < normalizedWedgeBenchmark l := by linarith only [he, hfrac, hW]
  have hprod : normalizedCommonSum (ThetaTotal a) a b c ≤ (1 : ℝ) / 4 := by
    apply (normalizedCommonSum_le_two_centers _ _ _ _).trans
    have e := mul_le_mul (centralSignMass_le_half a ha) (centralSignMass_le_half b hb)
      (centralSignMass_nonneg b) (show 0 ≤ (1 : ℝ) / 2 by norm_num)
    norm_num at e ⊢
    exact e
  have hN : normalizedThetaFacets a b c < normalizedWedgeBenchmark l := by
    rw [normalizedThetaFacets_same a b c ha hb hc hab hac]
    have e := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 2 * π)
    linarith only [e, Real.pi_lt_four, hB]
  unfold normalizedThetaFacets normalizedWedgeBenchmark at hN
  have hp : 0 < 2 * π / (2 : ℝ) ^ l := by positivity
  have hc : (Nat.card {F // IsFacet (thetaGraph (thetaLengths a b c)) F} : ℝ) < (wedgeBenchmark l : ℝ) := by
    by_contra! hn
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hn hp.le)) hN
  exact_mod_cast hc

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicThetaSize.lean =====
section
/-! With positive path lengths and at most one unit path, every theta step
is a distinct graph edge. The vertex and edge numbers differ by one. -/

open Finset
open scoped Sym2

namespace BraunBruegge

variable {length : Fin 3 → ℕ}

theorem theta_vertex_card_add_one (positive : ∀ p, 0 < length p) :
    Fintype.card (ThetaVertex length) + 1 = ∑ p, length p := by
  simp only [ThetaVertex, Fintype.card_sum, Fintype.card_bool, Fintype.card_sigma, Fintype.card_fin, Fin.sum_univ_three]
  have h₀ := positive 0
  have h₁ := positive 1
  have h₂ := positive 2
  omega

private theorem equal_theta_positions_of_different_paths {p q : Fin 3} (hpq : p ≠ q)
    (i : Fin (length p + 1)) (j : Fin (length q + 1)) (e : thetaPosition p i = thetaPosition q j) :
    (i.val = 0 ∧ j.val = 0) ∨ (i.val = length p ∧ j.val = length q) := by
  unfold thetaPosition at e
  split_ifs at e <;> simp_all [thetaStart, thetaFinish]

abbrev ThetaEdgeIndex (length : Fin 3 → ℕ) := Σ p : Fin 3, Fin (length p)

private def thetaStepEdge (a : ThetaEdgeIndex length) : Sym2 (ThetaVertex length) :=
  s(thetaPosition a.1 a.2.castSucc, thetaPosition a.1 a.2.succ)

private theorem thetaStepEdge_injective (short : ∀ p q, length p = 1 → length q = 1 → p = q) :
    Function.Injective (thetaStepEdge (length := length)) := by
  rintro ⟨p, i⟩ ⟨q, j⟩ he
  change s(thetaPosition p i.castSucc, thetaPosition p i.succ) =
    s(thetaPosition q j.castSucc, thetaPosition q j.succ) at he
  by_cases hpq : p = q
  · subst q
    rcases Sym2.eq_iff.mp he with ⟨h, _⟩ | ⟨h₁, h₂⟩
    · have h' := congrArg Fin.val (thetaPosition_injective p h)
      exact congrArg (Sigma.mk p) (Fin.ext h')
    · have h₁' := congrArg Fin.val (thetaPosition_injective p h₁)
      have h₂' := congrArg Fin.val (thetaPosition_injective p h₂)
      simp only [Fin.val_succ, Fin.val_castSucc] at h₁' h₂'
      omega
  · rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
    · have h₁' := equal_theta_positions_of_different_paths hpq _ _ h₁
      have h₂' := equal_theta_positions_of_different_paths hpq _ _ h₂
      simp only [Fin.val_succ, Fin.val_castSucc] at h₁' h₂'
      have hi := i.isLt
      have hj := j.isLt
      have hlen₁ : length p = 1 := by omega
      have hlen₂ : length q = 1 := by omega
      exact (hpq (short p q hlen₁ hlen₂)).elim
    · have h := equal_theta_positions_of_different_paths hpq _ _ h₁
      simp only [Fin.val_succ, Fin.val_castSucc] at h
      have hi := i.isLt
      omega

noncomputable def thetaEdgesEquivSteps (short : ∀ p q, length p = 1 → length q = 1 → p = q) :
    ThetaEdgeIndex length ≃ (thetaGraph length).edgeSet := by
  let f (a : ThetaEdgeIndex length) : (thetaGraph length).edgeSet := ⟨thetaStepEdge a, theta_step_adj a.1 a.2⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    exact thetaStepEdge_injective short (congrArg Subtype.val h)
  · rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | hf u v =>
      have h : (thetaGraph length).Adj u v := he
      obtain ⟨p, i, h₁ | h₂⟩ := h.2
      · obtain ⟨rfl, rfl⟩ := h₁
        exact ⟨⟨p, i⟩, rfl⟩
      · obtain ⟨rfl, rfl⟩ := h₂
        exact ⟨⟨p, i⟩, Subtype.ext Sym2.eq_swap⟩

theorem theta_edge_card (short : ∀ p q, length p = 1 → length q = 1 → p = q) :
    Nat.card (thetaGraph length).edgeSet = ∑ p, length p := by
  rw [← Nat.card_congr (thetaEdgesEquivSteps short), Nat.card_eq_fintype_card]
  simp [ThetaEdgeIndex, Fintype.card_sigma]

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicWedge.lean =====
section
/-! One-vertex gluing of connected graphs multiplies the numbers of facets of
their symmetric edge polytopes. Both restrictions use the glued vertex as
the zero coordinate of the polar. -/

open Set

namespace BraunBruegge

variable {V W : Type*}

def wedgeLeft : Option V ↪ Option (V ⊕ W) := Function.Embedding.inl.optionMap

def wedgeRight : Option W ↪ Option (V ⊕ W) := Function.Embedding.inr.optionMap

def wedge (G : SimpleGraph (Option V)) (H : SimpleGraph (Option W)) : SimpleGraph (Option (V ⊕ W)) :=
  G.map wedgeLeft ⊔ H.map wedgeRight

@[simp] theorem wedgeLeft_none : wedgeLeft (none : Option V) = (none : Option (V ⊕ W)) := rfl

@[simp] theorem wedgeRight_none : wedgeRight (none : Option W) = (none : Option (V ⊕ W)) := rfl

@[simp] theorem wedgeLeft_some (v : V) : wedgeLeft (some v) = (some (.inl v) : Option (V ⊕ W)) := rfl

@[simp] theorem wedgeRight_some (w : W) : wedgeRight (some w) = (some (.inr w) : Option (V ⊕ W)) := rfl

theorem wedge_adj_iff {G : SimpleGraph (Option V)} {H : SimpleGraph (Option W)} {x y : Option (V ⊕ W)} :
    (wedge G H).Adj x y ↔
      (∃ u v, G.Adj u v ∧ wedgeLeft u = x ∧ wedgeLeft v = y) ∨
      (∃ u v, H.Adj u v ∧ wedgeRight u = x ∧ wedgeRight v = y) := by
  rw [wedge, SimpleGraph.sup_adj, SimpleGraph.map_adj wedgeLeft, SimpleGraph.map_adj wedgeRight]

def wedgeInl (G : SimpleGraph (Option V)) (H : SimpleGraph (Option W)) : G →g wedge G H where
  toFun := wedgeLeft
  map_rel' e := wedge_adj_iff.mpr (Or.inl ⟨_, _, e, rfl, rfl⟩)

def wedgeInr (G : SimpleGraph (Option V)) (H : SimpleGraph (Option W)) : H →g wedge G H where
  toFun := wedgeRight
  map_rel' e := wedge_adj_iff.mpr (Or.inr ⟨_, _, e, rfl, rfl⟩)

private def wedgeLeftProject : Option (V ⊕ W) → Option V
  | none => none
  | some (.inl v) => some v
  | some (.inr _) => none

private def wedgeRightProject : Option (V ⊕ W) → Option W
  | none => none
  | some (.inl _) => none
  | some (.inr w) => some w

@[simp] private theorem wedgeLeftProject_left (u : Option V) :
    wedgeLeftProject (wedgeLeft u : Option (V ⊕ W)) = u := by cases u <;> rfl

@[simp] private theorem wedgeLeftProject_right (v : Option W) :
    wedgeLeftProject (wedgeRight v : Option (V ⊕ W)) = none := by cases v <;> rfl

@[simp] private theorem wedgeRightProject_left (u : Option V) :
    wedgeRightProject (wedgeLeft u : Option (V ⊕ W)) = none := by cases u <;> rfl

@[simp] private theorem wedgeRightProject_right (v : Option W) :
    wedgeRightProject (wedgeRight v : Option (V ⊕ W)) = v := by cases v <;> rfl

private theorem reachable_map_of_adj_reachable {α β : Type*} {A : SimpleGraph α} {B : SimpleGraph β}
    (f : α → β) (h : ∀ ⦃u v⦄, A.Adj u v → B.Reachable (f u) (f v))
    {u v : α} (p : A.Reachable u v) : B.Reachable (f u) (f v) := by
  obtain ⟨w⟩ := p
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons e _ ih => exact (h e).trans ih

theorem wedge_connected_iff {G : SimpleGraph (Option V)} {H : SimpleGraph (Option W)} :
    (wedge G H).Connected ↔ G.Connected ∧ H.Connected := by
  constructor
  · intro h
    have hL {u v : Option (V ⊕ W)} (he : (wedge G H).Adj u v) :
        G.Reachable (wedgeLeftProject u) (wedgeLeftProject v) := by
      rcases wedge_adj_iff.mp he with ⟨x, y, e, rfl, rfl⟩ | ⟨x, y, _, rfl, rfl⟩
      · simpa using e.reachable
      · simp
    have hR {u v : Option (V ⊕ W)} (he : (wedge G H).Adj u v) :
        H.Reachable (wedgeRightProject u) (wedgeRightProject v) := by
      rcases wedge_adj_iff.mp he with ⟨x, y, _, rfl, rfl⟩ | ⟨x, y, e, rfl, rfl⟩
      · simp
      · simpa using e.reachable
    refine ⟨⟨fun u v => ?_⟩, ⟨fun u v => ?_⟩⟩
    · simpa using reachable_map_of_adj_reachable wedgeLeftProject (fun _ _ e => hL e) (h (wedgeLeft u) (wedgeLeft v))
    · simpa using reachable_map_of_adj_reachable wedgeRightProject (fun _ _ e => hR e) (h (wedgeRight u) (wedgeRight v))
  · rintro ⟨hG, hH⟩
    have h (v : Option (V ⊕ W)) : (wedge G H).Reachable none v := by
      rcases v with _ | (v | w)
      · exact SimpleGraph.Reachable.refl _
      · exact (hG none (some v)).map (wedgeInl G H)
      · exact (hH none (some w)).map (wedgeInr G H)
    exact ⟨fun u v => (h u).symm.trans (h v)⟩

theorem mem_polar_wedge_iff {G : SimpleGraph (Option V)} {H : SimpleGraph (Option W)}
    {f : Option (V ⊕ W) → ℝ} : f ∈ polar (wedge G H) none ↔
      f ∘ wedgeLeft ∈ polar G none ∧ f ∘ wedgeRight ∈ polar H none := by
  constructor
  · intro h
    exact ⟨⟨h.1, fun _ _ e => h.2 ((wedgeInl G H).map_adj e)⟩,
      ⟨h.1, fun _ _ e => h.2 ((wedgeInr G H).map_adj e)⟩⟩
  · rintro ⟨hG, hH⟩
    refine ⟨hG.1, ?_⟩
    intro u v he
    rcases wedge_adj_iff.mp he with ⟨x, y, e, rfl, rfl⟩ | ⟨x, y, e, rfl, rfl⟩
    · exact hG.2 e
    · exact hH.2 e

theorem tightGraph_wedge (G : SimpleGraph (Option V)) (H : SimpleGraph (Option W))
    (f : Option (V ⊕ W) → ℝ) : tightGraph (wedge G H) f =
      wedge (tightGraph G (f ∘ wedgeLeft)) (tightGraph H (f ∘ wedgeRight)) := by
  ext u v
  constructor
  · rintro ⟨he, ht⟩
    rcases wedge_adj_iff.mp he with ⟨x, y, e, rfl, rfl⟩ | ⟨x, y, e, rfl, rfl⟩
    · exact wedge_adj_iff.mpr (Or.inl ⟨x, y, ⟨e, ht⟩, rfl, rfl⟩)
    · exact wedge_adj_iff.mpr (Or.inr ⟨x, y, ⟨e, ht⟩, rfl, rfl⟩)
  · intro he
    rcases wedge_adj_iff.mp he with ⟨x, y, ⟨e, ht⟩, rfl, rfl⟩ | ⟨x, y, ⟨e, ht⟩, rfl, rfl⟩
    · exact ⟨wedge_adj_iff.mpr (Or.inl ⟨x, y, e, rfl, rfl⟩), ht⟩
    · exact ⟨wedge_adj_iff.mpr (Or.inr ⟨x, y, e, rfl, rfl⟩), ht⟩

theorem mem_extreme_wedge_iff [Fintype V] [Fintype W] {G : SimpleGraph (Option V)} {H : SimpleGraph (Option W)}
    {f : Option (V ⊕ W) → ℝ} : f ∈ (polar (wedge G H) none).extremePoints ℝ ↔
      f ∘ wedgeLeft ∈ (polar G none).extremePoints ℝ ∧ f ∘ wedgeRight ∈ (polar H none).extremePoints ℝ := by
  rw [mem_extreme_polar_iff, mem_extreme_polar_iff, mem_extreme_polar_iff, mem_polar_wedge_iff,
    tightGraph_wedge, wedge_connected_iff]
  tauto

private def joinPolar (f : Option V → ℝ) (g : Option W → ℝ) : Option (V ⊕ W) → ℝ
  | none => 0
  | some (.inl v) => f (some v)
  | some (.inr w) => g (some w)

private theorem joinPolar_left {f : Option V → ℝ} (g : Option W → ℝ) (hf : f none = 0) :
    joinPolar f g ∘ wedgeLeft = f := by
  funext v
  cases v with
  | none => exact hf.symm
  | some v => rfl

private theorem joinPolar_right (f : Option V → ℝ) {g : Option W → ℝ} (hg : g none = 0) :
    joinPolar f g ∘ wedgeRight = g := by
  funext w
  cases w with
  | none => exact hg.symm
  | some w => rfl

noncomputable def wedgePolarVerticesEquiv [Fintype V] [Fintype W]
    (G : SimpleGraph (Option V)) (H : SimpleGraph (Option W)) :
    (polar (wedge G H) none).extremePoints ℝ ≃
      ((polar G none).extremePoints ℝ) × ((polar H none).extremePoints ℝ) where
  toFun s := ⟨⟨s.val ∘ wedgeLeft, (mem_extreme_wedge_iff.mp s.property).1⟩,
    ⟨s.val ∘ wedgeRight, (mem_extreme_wedge_iff.mp s.property).2⟩⟩
  invFun p := ⟨joinPolar p.1.val p.2.val, mem_extreme_wedge_iff.mpr (by
    rw [joinPolar_left _ p.1.property.1.1, joinPolar_right _ p.2.property.1.1]
    exact ⟨p.1.property, p.2.property⟩)⟩
  left_inv s := by
    apply Subtype.ext
    funext u
    rcases u with _ | (v | w)
    · exact s.property.1.1.symm
    · rfl
    · rfl
  right_inv p := Prod.ext (Subtype.ext (joinPolar_left _ p.1.property.1.1))
    (Subtype.ext (joinPolar_right _ p.2.property.1.1))

/-- Gluing two connected graphs at their distinguished vertices multiplies
actual facet counts. The factors each have at least two vertices. -/
theorem wedge_facet_card [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph (Option V)} {H : SimpleGraph (Option W)} (hG : G.Connected) (hH : H.Connected) :
    Nat.card {F // IsFacet (wedge G H) F} = Nat.card {F // IsFacet G F} * Nat.card {F // IsFacet H F} := by
  rw [← Nat.card_congr (polarVerticesEquivFacets (wedge_connected_iff.mpr ⟨hG, hH⟩) none),
    ← Nat.card_congr (polarVerticesEquivFacets hG none), ← Nat.card_congr (polarVerticesEquivFacets hH none),
    Nat.card_congr (wedgePolarVerticesEquiv G H), Nat.card_prod]

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicWedgeSize.lean =====
section
/-! The two sides of a graph wedge share a vertex and have disjoint edge sets. -/

open Set
open scoped Sym2

namespace BraunBruegge

variable {V W : Type*}

private theorem wedgeImages_eq_only_at_none {v : Option V} {w : Option W}
    (h : wedgeLeft v = wedgeRight w) : v = none ∧ w = none := by
  cases v <;> cases w <;> simp_all

private def leftWedgeEdge (G : SimpleGraph (Option V)) (H : SimpleGraph (Option W)) (e : G.edgeSet) :
    (wedge G H).edgeSet :=
  ⟨e.val.map wedgeLeft, by
    obtain ⟨⟨u, v⟩, he⟩ := e
    exact (wedgeInl G H).map_adj he⟩

private def rightWedgeEdge (G : SimpleGraph (Option V)) (H : SimpleGraph (Option W)) (e : H.edgeSet) :
    (wedge G H).edgeSet :=
  ⟨e.val.map wedgeRight, by
    obtain ⟨⟨u, v⟩, he⟩ := e
    exact (wedgeInr G H).map_adj he⟩

private theorem wedge_edge_images_disjoint (G : SimpleGraph (Option V)) (H : SimpleGraph (Option W))
    (e : G.edgeSet) (f : H.edgeSet) : leftWedgeEdge G H e ≠ rightWedgeEdge G H f := by
  obtain ⟨⟨u, v⟩, he⟩ := e
  obtain ⟨⟨x, y⟩, hf⟩ := f
  intro h
  have h' : s(wedgeLeft u, wedgeLeft v) = s(wedgeRight x, wedgeRight y) := congrArg Subtype.val h
  have hG : G.Adj u v := he
  rcases Sym2.eq_iff.mp h' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact hG.ne ((wedgeImages_eq_only_at_none h₁).1.trans (wedgeImages_eq_only_at_none h₂).1.symm)
  · exact hG.ne ((wedgeImages_eq_only_at_none h₁).1.trans (wedgeImages_eq_only_at_none h₂).1.symm)

noncomputable def wedgeEdgesEquiv (G : SimpleGraph (Option V)) (H : SimpleGraph (Option W)) :
    G.edgeSet ⊕ H.edgeSet ≃ (wedge G H).edgeSet := by
  let f : G.edgeSet ⊕ H.edgeSet → (wedge G H).edgeSet := Sum.elim (leftWedgeEdge G H) (rightWedgeEdge G H)
  apply Equiv.ofBijective f
  constructor
  · rintro (a | a) (b | b) he
    · have h : a.val.map wedgeLeft = b.val.map wedgeLeft := congrArg Subtype.val he
      have e : a = b := Subtype.ext ((Sym2.map.injective wedgeLeft.injective) h)
      exact congrArg Sum.inl e
    · exact (wedge_edge_images_disjoint G H a b he).elim
    · exact (wedge_edge_images_disjoint G H b a he.symm).elim
    · have h : a.val.map wedgeRight = b.val.map wedgeRight := congrArg Subtype.val he
      have e : a = b := Subtype.ext ((Sym2.map.injective wedgeRight.injective) h)
      exact congrArg Sum.inr e
  · rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | hf u v =>
      have h : (wedge G H).Adj u v := he
      rcases wedge_adj_iff.mp h with ⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩
      · exact ⟨.inl ⟨s(a, b), hab⟩, rfl⟩
      · exact ⟨.inr ⟨s(a, b), hab⟩, rfl⟩

theorem wedge_edge_card [Fintype V] [Fintype W] (G : SimpleGraph (Option V)) (H : SimpleGraph (Option W)) :
    Nat.card (wedge G H).edgeSet = Nat.card G.edgeSet + Nat.card H.edgeSet := by
  rw [← Nat.card_congr (wedgeEdgesEquiv G H), Nat.card_sum]

theorem wedge_vertex_card_add_one [Fintype V] [Fintype W] :
    Fintype.card (Option (V ⊕ W)) + 1 = Fintype.card (Option V) + Fintype.card (Option W) := by
  simp only [Fintype.card_option, Fintype.card_sum]
  omega

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicWedgeAttainment.lean =====
section
/-! Literal connected simple graphs attain the balanced odd-cycle wedge
benchmark for every total edge count at least six. -/

namespace BraunBruegge

private abbrev CycleRemainder (k : ℕ) := {u : Fin (k + 3) // u ≠ 0}

private instance (k : ℕ) : Nonempty (CycleRemainder k) := by
  refine ⟨⟨1, fun h => ?_⟩⟩
  have he := congrArg Fin.val h
  simp at he

private def rootedCycle (k : ℕ) : SimpleGraph (Option (CycleRemainder k)) :=
  (SimpleGraph.cycleGraph (k + 3)).comap (Equiv.optionSubtypeNe (0 : Fin (k + 3)))

private def rootedCycleIso (k : ℕ) : rootedCycle k ≃g SimpleGraph.cycleGraph (k + 3) :=
  SimpleGraph.Iso.comap (Equiv.optionSubtypeNe _) _

private theorem rootedCycle_connected (k : ℕ) : (rootedCycle k).Connected :=
  (rootedCycleIso k).connected_iff.mpr SimpleGraph.connected_cycleGraph_add_one

private theorem rootedCycle_vertex_card (k : ℕ) : Fintype.card (Option (CycleRemainder k)) = k + 3 := by
  rw [(rootedCycleIso k).card_eq, Fintype.card_fin]

private theorem rootedCycle_edge_card (k : ℕ) : Nat.card (rootedCycle k).edgeSet = k + 3 := by
  rw [Nat.card_congr (rootedCycleIso k).mapEdgeSet, cycle_edge_card]

private theorem rootedCycle_facet_card (k : ℕ) (hk : Odd (k + 3)) :
    Nat.card {F // IsFacet (rootedCycle k) F} = oddCycleFacetNumber (k + 3) := by
  have : Nontrivial (Fin (k + 3)) := Fintype.one_lt_card_iff_nontrivial.mp (by simp)
  rw [facet_card_relabel (rootedCycleIso k) (rootedCycle_connected k) none, cycle_facet_card_odd_as_number k hk]

private abbrev bridgeGraph : SimpleGraph (Option Unit) := ⊤

private def bridgeEquiv : Option Unit ≃ Fin 1 ⊕ Fin 1 where
  toFun := fun v => v.elim (.inl 0) (fun _ => .inr 0)
  invFun := Sum.elim (fun _ => none) (fun _ => some ())
  left_inv v := by rcases v with _ | ⟨⟩ <;> rfl
  right_inv v := by
    rcases v with v | v
    · exact congrArg Sum.inl (Subsingleton.elim _ _)
    · exact congrArg Sum.inr (Subsingleton.elim _ _)

private def bridgeIso : bridgeGraph ≃g completeBipartiteGraph (Fin 1) (Fin 1) where
  toEquiv := bridgeEquiv
  map_rel_iff' := by
    rintro (_ | ⟨⟩) (_ | ⟨⟩) <;> simp [bridgeEquiv, bridgeGraph, completeBipartiteGraph]

private theorem bridge_connected : bridgeGraph.Connected := SimpleGraph.connected_top

private theorem bridge_edge_card : Nat.card bridgeGraph.edgeSet = 1 := by
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  simp

private theorem bridge_facet_card : Nat.card {F // IsFacet bridgeGraph F} = 2 := by
  let : Nontrivial (Fin 1 ⊕ Fin 1) := ⟨⟨.inl 0, .inr 0, Sum.inl_ne_inr⟩⟩
  rw [facet_card_relabel bridgeIso bridge_connected none, card_complete_bipartite_facets (R := Fin 1) (0 : Fin 1)]
  simp

theorem transport_attainment {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) (hG : G.Connected) (n m value : ℕ) (hv : Fintype.card V = n)
    (he : Nat.card G.edgeSet = m) (hf : Nat.card {F // IsFacet G F} = value) :
    ∃ H : SimpleGraph (Fin n), H.Connected ∧ Nat.card H.edgeSet = m ∧ Nat.card {F // IsFacet H F} = value := by
  let e := Fintype.equivFinOfCardEq hv
  let i := SimpleGraph.Iso.map e G
  have hcard := Fintype.one_lt_card (α := V)
  let : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin, ← hv]; exact hcard)
  exact ⟨_, i.connected_iff.mp hG, (Nat.card_congr i.mapEdgeSet).symm.trans he,
    (facet_card_relabel i hG (Classical.choice hG.nonempty)).symm.trans hf⟩

theorem wedgeBenchmark_attained (l : ℕ) (hl : 6 ≤ l) :
    ∃ G : SimpleGraph (Fin (l - 1)), G.Connected ∧ Nat.card G.edgeSet = l ∧
      Nat.card {F // IsFacet G F} = wedgeBenchmark l := by
  obtain ⟨hx, hy, hxo, hyo, hxy, _, _⟩ := wedge_lengths l hl
  let i := wedgeLeftLength l - 3
  let j := wedgeRightLength l - 3
  have hi : i + 3 = wedgeLeftLength l := by dsimp [i]; omega
  have hj : j + 3 = wedgeRightLength l := by dsimp [j]; omega
  let G := wedge (rootedCycle i) (rootedCycle j)
  have conn : G.Connected := wedge_connected_iff.mpr ⟨rootedCycle_connected i, rootedCycle_connected j⟩
  have hV : Fintype.card (Option (CycleRemainder i ⊕ CycleRemainder j)) + 1 = wedgeEffectiveLength l := by
    rw [wedge_vertex_card_add_one, rootedCycle_vertex_card, rootedCycle_vertex_card, hi, hj, hxy]
  have hE : Nat.card G.edgeSet = wedgeEffectiveLength l := by
    change Nat.card (wedge (rootedCycle i) (rootedCycle j)).edgeSet = _
    rw [wedge_edge_card, rootedCycle_edge_card, rootedCycle_edge_card, hi, hj, hxy]
  have hF : Nat.card {F // IsFacet G F} = oddCycleFacetNumber (wedgeLeftLength l) * oddCycleFacetNumber (wedgeRightLength l) := by
    change Nat.card {F // IsFacet (wedge (rootedCycle i) (rootedCycle j)) F} = _
    rw [wedge_facet_card (rootedCycle_connected i) (rootedCycle_connected j),
      rootedCycle_facet_card i (hi.symm ▸ hxo), rootedCycle_facet_card j (hj.symm ▸ hyo), hi, hj]
  by_cases h0 : l % 2 = 0
  · have heff : wedgeEffectiveLength l = l := by simp [wedgeEffectiveLength, h0]
    apply transport_attainment G conn
    · omega
    · exact hE.trans heff
    · rw [hF, wedgeBenchmark, heff, Nat.sub_self, pow_zero, one_mul]
  · have h1 : l % 2 = 1 := by omega
    have heff : wedgeEffectiveLength l = l - 1 := by simp [wedgeEffectiveLength, h1]
    let H := wedge G bridgeGraph
    have hconn : H.Connected := wedge_connected_iff.mpr ⟨conn, bridge_connected⟩
    apply transport_attainment H hconn
    · have h := wedge_vertex_card_add_one (V := CycleRemainder i ⊕ CycleRemainder j) (W := Unit)
      have hcard : Fintype.card (Option Unit) = 2 := by simp
      rw [hcard] at h
      omega
    · change Nat.card (wedge G bridgeGraph).edgeSet = _
      rw [wedge_edge_card, hE, bridge_edge_card, heff]
      omega
    · change Nat.card {F // IsFacet (wedge G bridgeGraph) F} = _
      rw [wedge_facet_card conn bridge_connected, hF, bridge_facet_card, wedgeBenchmark, heff,
        show l - (l - 1) = 1 by omega, pow_one]
      ring

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicThetaBound.lean =====
section
/-! The full mixed-parity comparison, including the exact finite base,
and the sharp benchmark witnesses. -/

open Finset

namespace BraunBruegge

theorem mixed_theta_facets_le_wedge (a b c : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hmin : 5 ≤ a + b + c)
    (hab : (a : ℤ) % 2 = (b : ℤ) % 2) (hac : (a : ℤ) % 2 ≠ (c : ℤ) % 2) :
    Nat.card {F // IsFacet (thetaGraph (thetaLengths a b c)) F} ≤ wedgeBenchmark (a + b + c) := by
  by_cases h : 144 ≤ a + b + c
  · exact (mixed_theta_facets_lt_wedge_large a b c ha hb hc h hab hac).le
  let l := a + b + c
  have hrow := mixedRows_checked l hmin (by omega)
  have hA : a + b < l := by omega
  have he : l - a - b = c := by omega
  have hp : a % 2 ≠ (l - a - b) % 2 := by rw [he]; omega
  have hc' := checkMixedAtTotal_sound l a b hrow ha hb hA (by omega) hp
  rwa [he, computedMixedFacetCount_eq a b c ha hb hc hab hac, computedWedgeCount_eq] at hc'

private theorem theta_short_lengths_pairwise (a b c : ℕ)
    (hs : ∀ i j, thetaLengths a b c i = 1 → thetaLengths a b c j = 1 → i = j) :
    ¬(a = 1 ∧ b = 1) ∧ ¬(a = 1 ∧ c = 1) ∧ ¬(b = 1 ∧ c = 1) := by
  exact ⟨fun h => (by decide : (0 : Fin 3) ≠ 1) (hs 0 1 h.1 h.2),
    fun h => (by decide : (0 : Fin 3) ≠ 2) (hs 0 2 h.1 h.2),
    fun h => (by decide : (1 : Fin 3) ≠ 2) (hs 1 2 h.1 h.2)⟩

theorem theta_facets_le_wedge_of_pair_parity (a b c : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hshort : ∀ i j, thetaLengths a b c i = 1 → thetaLengths a b c j = 1 → i = j)
    (hab : (a : ℤ) % 2 = (b : ℤ) % 2) :
    Nat.card {F // IsFacet (thetaGraph (thetaLengths a b c)) F} ≤ wedgeBenchmark (a + b + c) := by
  obtain ⟨h₁, h₂, h₃⟩ := theta_short_lengths_pairwise a b c hshort
  by_cases hac : (a : ℤ) % 2 = (c : ℤ) % 2
  · exact (same_parity_theta_facets_lt_wedge a b c ha hb hc (by omega) hab hac).le
  · exact mixed_theta_facets_le_wedge a b c ha hb hc (by omega) hab hac

theorem theta_diamond_facet_card :
    Nat.card {F // IsFacet (thetaGraph (thetaLengths 2 2 1)) F} = 12 := by
  have he := computedMixedFacetCount_eq 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact he.symm.trans (by decide +kernel)

theorem wedgeBenchmark_attained_all (l : ℕ) (hl : 5 ≤ l) :
    ∃ G : SimpleGraph (Fin (l - 1)), G.Connected ∧ Nat.card G.edgeSet = l ∧
      Nat.card {F // IsFacet G F} = wedgeBenchmark l := by
  by_cases h : 6 ≤ l
  · exact wedgeBenchmark_attained l h
  have he : l = 5 := by omega
  subst l
  let length := thetaLengths 2 2 1
  let G := thetaGraph length
  have hpos : ∀ i, 0 < length i := by decide +revert
  have hshort : ∀ i j, length i = 1 → length j = 1 → i = j := by decide +revert
  have hv : Fintype.card (ThetaVertex length) = 5 - 1 := by
    have hcard := theta_vertex_card_add_one hpos
    rw [Fin.sum_univ_three] at hcard
    change Fintype.card (ThetaVertex length) + 1 = 5 at hcard
    omega
  have hG : G.Connected := thetaGraph_connected hpos
  have hE : Nat.card G.edgeSet = 5 := by
    change Nat.card (thetaGraph length).edgeSet = 5
    rw [theta_edge_card hshort, Fin.sum_univ_three]
    rfl
  have hF : Nat.card {F // IsFacet G F} = wedgeBenchmark 5 := by
    change Nat.card {F // IsFacet (thetaGraph (thetaLengths 2 2 1)) F} = _
    rw [theta_diamond_facet_card, ← computedWedgeCount_eq]
    decide +kernel
  let : Nontrivial (ThetaVertex length) := ⟨⟨thetaStart, thetaFinish, by simp [thetaStart, thetaFinish]⟩⟩
  exact transport_attainment G hG _ _ _ hv hE hF

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicThetaReindex.lean =====
section
/-! Reindexing the three paths is an isomorphism of the actual graphs.
The facet bound therefore applies without a prescribed parity order. -/

namespace BraunBruegge

private def thetaVertexReindex (length : Fin 3 → ℕ) (e : Fin 3 ≃ Fin 3) :
    ThetaVertex (length ∘ e) ≃ ThetaVertex length :=
  (Equiv.refl Bool).sumCongr (Equiv.sigmaCongrLeft (β := fun p => Fin (length p - 1)) e)

private theorem thetaVertexReindex_position (length : Fin 3 → ℕ) (e : Fin 3 ≃ Fin 3)
    (p : Fin 3) (i : Fin ((length ∘ e) p + 1)) :
    thetaVertexReindex length e (thetaPosition p i) = thetaPosition (length := length) (e p) i := by
  unfold thetaPosition
  simp only [Function.comp_apply]
  split_ifs <;> rfl

def thetaGraphPathReindex (length : Fin 3 → ℕ) (e : Fin 3 ≃ Fin 3) : thetaGraph (length ∘ e) ≃g thetaGraph length where
  toEquiv := thetaVertexReindex length e
  map_rel_iff' := by
    intro u v
    constructor
    · intro h
      refine ⟨fun he => h.1 (congrArg (thetaVertexReindex length e) he), ?_⟩
      obtain ⟨p, i, hp⟩ := h.2
      obtain ⟨q, rfl⟩ := e.surjective p
      refine ⟨q, i, ?_⟩
      have conv (j : Fin (length (e q) + 1)) (w : ThetaVertex (length ∘ e))
          (hw : thetaPosition (length := length) (e q) j = thetaVertexReindex length e w) :
          thetaPosition (length := length ∘ e) q j = w :=
        (thetaVertexReindex length e).injective ((thetaVertexReindex_position length e q j).trans hw)
      rcases hp with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl ⟨conv i.castSucc u ha, conv i.succ v hb⟩
      · exact Or.inr ⟨conv i.castSucc v ha, conv i.succ u hb⟩
    · intro h
      refine ⟨fun he => h.1 ((thetaVertexReindex length e).injective he), ?_⟩
      obtain ⟨p, i, hp⟩ := h.2
      refine ⟨e p, i, ?_⟩
      have conv (j : Fin ((length ∘ e) p + 1)) (w : ThetaVertex (length ∘ e))
          (hw : thetaPosition (length := length ∘ e) p j = w) :
          thetaPosition (length := length) (e p) j = thetaVertexReindex length e w :=
        (thetaVertexReindex_position length e p j).symm.trans (congrArg (thetaVertexReindex length e) hw)
      rcases hp with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl ⟨conv i.castSucc u ha, conv i.succ v hb⟩
      · exact Or.inr ⟨conv i.castSucc v ha, conv i.succ u hb⟩

theorem theta_reindex_facet_card (length : Fin 3 → ℕ) (e : Fin 3 ≃ Fin 3) (hp : ∀ i, 0 < length i) :
    Nat.card {F // IsFacet (thetaGraph (length ∘ e)) F} = Nat.card {F // IsFacet (thetaGraph length) F} := by
  let : Nontrivial (ThetaVertex (length ∘ e)) := ⟨⟨thetaStart, thetaFinish, by simp [thetaStart, thetaFinish]⟩⟩
  let : Nontrivial (ThetaVertex length) := ⟨⟨thetaStart, thetaFinish, by simp [thetaStart, thetaFinish]⟩⟩
  exact facet_card_relabel (thetaGraphPathReindex length e) (thetaGraph_connected fun p => hp (e p)) thetaStart

theorem theta_facets_le_wedge (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hshort : ∀ i j, thetaLengths a b c i = 1 → thetaLengths a b c j = 1 → i = j) :
    Nat.card {F // IsFacet (thetaGraph (thetaLengths a b c)) F} ≤ wedgeBenchmark (a + b + c) := by
  let length := thetaLengths a b c
  have hpos : ∀ i, 0 < length i := by intro i; fin_cases i <;> assumption
  have htransfer (x y z : ℕ) (e : Fin 3 ≃ Fin 3) (he : thetaLengths x y z = length ∘ e)
      (hxy : (x : ℤ) % 2 = (y : ℤ) % 2) :
      Nat.card {F // IsFacet (thetaGraph length) F} ≤ wedgeBenchmark (x + y + z) := by
    have positive (i : Fin 3) : 0 < thetaLengths x y z i := by rw [he]; exact hpos (e i)
    have hshort' (i j : Fin 3) (hi : thetaLengths x y z i = 1) (hj : thetaLengths x y z j = 1) : i = j := by
      rw [he] at hi hj
      exact e.injective (hshort (e i) (e j) hi hj)
    rw [← theta_reindex_facet_card length e hpos, ← he]
    exact theta_facets_le_wedge_of_pair_parity x y z (positive 0) (positive 1) (positive 2) hshort' hxy
  by_cases hab : (a : ℤ) % 2 = (b : ℤ) % 2
  · exact theta_facets_le_wedge_of_pair_parity a b c ha hb hc hshort hab
  · by_cases hac : (a : ℤ) % 2 = (c : ℤ) % 2
    · have he : thetaLengths a c b = length ∘ Equiv.swap (1 : Fin 3) 2 := by
        funext i
        fin_cases i <;> rfl
      simpa only [Nat.add_right_comm a c b] using htransfer a c b _ he hac
    · have hbc : (b : ℤ) % 2 = (c : ℤ) % 2 := by omega
      have he : thetaLengths b c a = length ∘ (Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 0 2) := by
        funext i
        fin_cases i <;> rfl
      simpa only [Nat.add_comm (b + c) a, Nat.add_assoc] using htransfer b c a _ he hbc

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicCoreTheta.lean =====
section
/-! An open ear on a cycle gives the third path of a theta graph. The two
arcs of the cycle and the ear have disjoint interiors. -/

open scoped Fin.NatCast

namespace BraunBruegge

variable {V : Type*} {n : ℕ}

private def rotatedCycleLabel (f : Fin (n + 3) ↪ V) (r : Fin (n + 3)) (i : ℕ) : V :=
  f (r + (i : Fin (n + 3)))

private theorem rotatedCycleLabel_injective (f : Fin (n + 3) ↪ V) (r : Fin (n + 3))
    {i j : ℕ} (hi : i < n + 3) (hj : j < n + 3)
    (he : rotatedCycleLabel f r i = rotatedCycleLabel f r j) : i = j := by
  have hc := congrArg Fin.val (add_left_cancel (f.injective he))
  simpa only [Fin.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hc

private theorem rotatedCycleLabel_step (f : Fin (n + 3) ↪ V) (r : Fin (n + 3)) (i : ℕ) :
    ((SimpleGraph.cycleGraph (n + 3)).map f).Adj
      (rotatedCycleLabel f r i) (rotatedCycleLabel f r (i + 1)) := by
  unfold rotatedCycleLabel
  rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
  exact (SimpleGraph.Embedding.map f _).map_rel_iff.mpr (cycle_next_adj _)

private def earThetaPaths {G : SimpleGraph V}
    (f : Fin (n + 3) ↪ V) (hF : (SimpleGraph.cycleGraph (n + 3)).map f ≤ G)
    (ear : GraphEar G ((SimpleGraph.cycleGraph (n + 3)).map f) (Set.range f))
    (hOpen : ear.start ≠ ear.finish) (r s : Fin (n + 3))
    (hr : f r = ear.start) (hs : f s = ear.finish) :
    ThetaPathWords G (thetaLengths (s - r).val (n + 3 - (s - r).val) ear.length) := by
  let N := n + 3
  let d := (s - r).val
  let length := thetaLengths d (N - d) ear.length
  let rot := rotatedCycleLabel f r
  have hd : d < N := (s - r).isLt
  have hdPos : 0 < d := by
    by_contra! hn
    have hZero : s - r = 0 := Fin.ext (by exact Nat.eq_zero_of_le_zero hn)
    have hEq : s = r := sub_eq_zero.mp hZero
    exact hOpen (hr.symm.trans (congrArg f hEq.symm) |>.trans hs)
  have hr0 : rot 0 = ear.start := by simpa [rot, rotatedCycleLabel] using hr
  have hrN : rot N = ear.start := by simpa [rot, rotatedCycleLabel, N] using hr
  have hrd : rot d = ear.finish := by
    simpa [rot, rotatedCycleLabel, d, add_comm r] using hs
  have hRange (i : ℕ) : rot i ∈ Set.range f := Set.mem_range_self _
  have hInj {i j : ℕ} (hi : i < N) (hj : j < N) (he : rot i = rot j) : i = j :=
    rotatedCycleLabel_injective f r hi hj he
  let word (p : Fin 3) (i : ℕ) := if p = 0 then rot i else if p = 1 then rot (N - i) else ear.vertex i
  refine {
    start := ear.start
    finish := ear.finish
    endpoints_ne := hOpen
    label := word
    label_zero := ?_
    label_last := ?_
    step_adj := ?_
    interior_ne_endpoints := ?_
    interior_injective := ?_ }
  · intro p
    fin_cases p
    · exact hr0
    · change rot (N - 0) = ear.start
      simpa only [Nat.sub_zero] using hrN
    · exact ear.vertex_zero
  · intro p
    fin_cases p
    · exact hrd
    · change rot (N - (N - d)) = ear.finish
      rw [show N - (N - d) = d by omega]
      exact hrd
    · exact ear.vertex_last
  · intro p i hi
    fin_cases p
    · exact hF (rotatedCycleLabel_step f r i)
    · change i < N - d at hi
      change G.Adj (rot (N - i)) (rot (N - (i + 1)))
      have he : N - (i + 1) + 1 = N - i := by omega
      rw [← he]
      exact (hF (rotatedCycleLabel_step f r (N - (i + 1)))).symm
    · exact ear.step_adj hi
  · intro p i hi hj
    fin_cases p
    · change i < d at hj
      change rot i ≠ ear.start ∧ rot i ≠ ear.finish
      rw [← hr0, ← hrd]
      exact ⟨fun h => by have := hInj (by omega) (by omega) h; omega,
        fun h => by have := hInj (by omega) hd h; omega⟩
    · change i < N - d at hj
      change rot (N - i) ≠ ear.start ∧ rot (N - i) ≠ ear.finish
      rw [← hr0, ← hrd]
      exact ⟨fun h => by have := hInj (by omega) (by omega) h; omega,
        fun h => by have := hInj (by omega) hd h; omega⟩
    · change i < ear.length at hj
      change ear.vertex i ≠ ear.start ∧ ear.vertex i ≠ ear.finish
      exact ⟨fun h => ear.interior_outside hi hj (h.symm ▸ ear.start_mem),
        fun h => ear.interior_outside hi hj (h.symm ▸ ear.finish_mem)⟩
  · intro p q i j hi hi' hj hj' he
    fin_cases p <;> fin_cases q
    · change i < d at hi'
      change j < d at hj'
      exact ⟨rfl, hInj (by omega) (by omega) he⟩
    · change i < d at hi'
      change j < N - d at hj'
      have h : i = N - j := hInj (by omega) (by omega) he
      omega
    · change rot i = ear.vertex j at he
      exact (ear.interior_outside hj hj' (he ▸ hRange i)).elim
    · change i < N - d at hi'
      change j < d at hj'
      have h : N - i = j := hInj (by omega) (by omega) he
      omega
    · change i < N - d at hi'
      change j < N - d at hj'
      have h : N - i = N - j := hInj (by omega) (by omega) he
      exact ⟨rfl, by omega⟩
    · change rot (N - i) = ear.vertex j at he
      exact (ear.interior_outside hj hj' (he ▸ hRange (N - i))).elim
    · change ear.vertex i = rot j at he
      exact (ear.interior_outside hi hi' (he.symm ▸ hRange j)).elim
    · change ear.vertex i = rot (N - j) at he
      exact (ear.interior_outside hi hi' (he.symm ▸ hRange (N - j))).elim
    · exact ⟨rfl, ear.interior_injective ⟨hi, hi'⟩ ⟨hj, hj'⟩ he⟩

/-- An open ear and the original cycle account for every vertex and edge
of a bridgeless bicyclic graph, which therefore obeys the theta bound. -/
theorem open_ear_bicyclic_facet_bound [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) (hRank : Nat.card G.edgeSet = Nat.card V + 1)
    (hNoBridge : ∀ e ∈ G.edgeSet, ¬G.IsBridge e)
    (f : Fin (n + 3) ↪ V) (hF : (SimpleGraph.cycleGraph (n + 3)).map f ≤ G)
    (ear : GraphEar G ((SimpleGraph.cycleGraph (n + 3)).map f) (Set.range f))
    (hOpen : ear.start ≠ ear.finish) :
    Nat.card {F // IsFacet G F} ≤ wedgeBenchmark (Nat.card G.edgeSet) := by
  classical
  obtain ⟨r, hr⟩ := ear.start_mem
  obtain ⟨s, hs⟩ := ear.finish_mem
  let N := n + 3
  let d := (s - r).val
  let length := thetaLengths d (N - d) ear.length
  let rot := rotatedCycleLabel f r
  have hd : d < N := (s - r).isLt
  have hdPos : 0 < d := by
    by_contra! hn
    have hZero : s - r = 0 := Fin.ext (by exact Nat.eq_zero_of_le_zero hn)
    have hEq : s = r := sub_eq_zero.mp hZero
    exact hOpen (hr.symm.trans (congrArg f hEq.symm) |>.trans hs)
  have hPositive (p : Fin 3) : 0 < length p := by
    fin_cases p
    · exact hdPos
    · change 0 < N - d
      omega
    · exact ear.positive
  have hrd : rot d = ear.finish := by
    simpa [rot, rotatedCycleLabel, d, add_comm r] using hs
  have hr0 : rot 0 = ear.start := by simpa [rot, rotatedCycleLabel] using hr
  have hrN : rot N = ear.start := by simpa [rot, rotatedCycleLabel, N] using hr
  have hNoShortA (h : d = 1) (he : ear.length = 1) : False := by
    have e := rotatedCycleLabel_step f r 0
    change ((SimpleGraph.cycleGraph (n + 3)).map f).Adj (rot 0) (rot 1) at e
    rw [hr0, ← h, hrd] at e
    exact ear.single_edge_new he e
  have hNoShortB (h : N - d = 1) (he : ear.length = 1) : False := by
    have e := rotatedCycleLabel_step f r d
    change ((SimpleGraph.cycleGraph (n + 3)).map f).Adj (rot d) (rot (d + 1)) at e
    rw [show d + 1 = N by omega, hrd, hrN] at e
    exact ear.single_edge_new he e.symm
  have hShort (p q : Fin 3) (hp : length p = 1) (hq : length q = 1) : p = q := by
    fin_cases p <;> fin_cases q
    · rfl
    · change d = 1 at hp
      change N - d = 1 at hq
      dsimp [N] at *
      omega
    · exact (hNoShortA hp hq).elim
    · change N - d = 1 at hp
      change d = 1 at hq
      dsimp [N] at *
      omega
    · rfl
    · exact (hNoShortB hp hq).elim
    · exact (hNoShortA hq hp).elim
    · exact (hNoShortB hq hp).elim
    · rfl
  let words := earThetaPaths f hF ear hOpen r s hr hs
  have hTheta := thetaGraph_connected hPositive
  have hCardV := theta_vertex_card_add_one hPositive
  have hCardE := theta_edge_card hShort
  rw [← Nat.card_eq_fintype_card, Fin.sum_univ_three] at hCardV
  rw [Fin.sum_univ_three] at hCardE
  change Nat.card (ThetaVertex length) + 1 = d + (N - d) + ear.length at hCardV
  change Nat.card (thetaGraph length).edgeSet = d + (N - d) + ear.length at hCardE
  have hModelRank : Nat.card (thetaGraph length).edgeSet + Nat.card V =
      Nat.card G.edgeSet + Nat.card (ThetaVertex length) := by omega
  let iso := iso_of_equal_rank_of_no_bridges hG hTheta words.embedding words.embedding_le hModelRank hNoBridge
  let _ : Nontrivial (ThetaVertex length) := ⟨⟨thetaStart, thetaFinish, by simp [thetaStart, thetaFinish]⟩⟩
  rw [← facet_card_relabel iso hTheta thetaStart, ← Nat.card_congr iso.mapEdgeSet, hCardE]
  exact theta_facets_le_wedge d (N - d) ear.length (hPositive 0) (hPositive 1) ear.positive hShort

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicCoreWedge.lean =====
section
/-! A closed ear on a cycle embeds a wedge of two cycles. If the ambient
graph is bridgeless and bicyclic, the embedding is an isomorphism. -/

namespace BraunBruegge

variable {V W X : Type*}

private def closedEarEmbedding {G C : SimpleGraph V} {S : Set V} (ear : GraphEar G C S)
    {m : ℕ} (hm : m + 3 = ear.length) : Fin (m + 3) ↪ V where
  toFun i := ear.vertex i.val
  inj' := by
    intro i j h
    apply Fin.ext
    change ear.vertex i.val = ear.vertex j.val at h
    have hi : i.val < ear.length := hm ▸ i.isLt
    have hj : j.val < ear.length := hm ▸ j.isLt
    rcases Nat.eq_zero_or_pos i.val with hzero | hpos
    · rcases Nat.eq_zero_or_pos j.val with hz | hp
      · exact hzero.trans hz.symm
      · have hmem : ear.vertex i.val ∈ S := by simpa only [hzero, ear.vertex_zero] using ear.start_mem
        exact (ear.interior_outside hp hj (h ▸ hmem)).elim
    · rcases Nat.eq_zero_or_pos j.val with hz | hp
      · have hmem : ear.vertex j.val ∈ S := by simpa only [hz, ear.vertex_zero] using ear.start_mem
        exact (ear.interior_outside hpos hi (h.symm ▸ hmem)).elim
      · exact ear.interior_injective ⟨hpos, hi⟩ ⟨hp, hj⟩ h

private theorem closedEarEmbedding_step {G C : SimpleGraph V} {S : Set V} (ear : GraphEar G C S)
    {m : ℕ} (hm : m + 3 = ear.length) (hClosed : ear.start = ear.finish) (i : Fin (m + 3)) :
    G.Adj (closedEarEmbedding ear hm i) (closedEarEmbedding ear hm (i + 1)) := by
  change G.Adj (ear.vertex i.val) (ear.vertex (i + 1).val)
  have hi : i.val < ear.length := hm ▸ i.isLt
  have hs := ear.step_adj hi
  by_cases h : i.val + 1 < m + 3
  · rwa [Fin.val_add_one_of_lt' h]
  · have he : i.val + 1 = ear.length := by omega
    have hLast : i = Fin.last (m + 2) := Fin.ext (by simp; omega)
    rw [he, ear.vertex_last, ← hClosed] at hs
    simpa only [hLast, Fin.val_add_one, ite_true, ear.vertex_zero] using hs

private theorem closedEarEmbedding_le {G C : SimpleGraph V} {S : Set V} (ear : GraphEar G C S)
    {m : ℕ} (hm : m + 3 = ear.length) (hClosed : ear.start = ear.finish) :
    (SimpleGraph.cycleGraph (m + 3)).map (closedEarEmbedding ear hm) ≤ G := by
  intro a b hab
  obtain ⟨i, j, hij, rfl, rfl⟩ :=
    (SimpleGraph.map_adj (closedEarEmbedding ear hm) _ a b).mp hab
  rcases cycle_adj_step.mp hij with rfl | rfl
  · exact closedEarEmbedding_step ear hm hClosed i
  · exact (closedEarEmbedding_step ear hm hClosed j).symm

private def joinedWedgeEmbedding (f : Option W ↪ V) (g : Option X ↪ V)
    (hroot : f none = g none) (hsep : ∀ w x, f (some w) ≠ g (some x)) :
    Option (W ⊕ X) ↪ V where
  toFun
    | none => f none
    | some (.inl w) => f (some w)
    | some (.inr x) => g (some x)
  inj' := by
    rintro (_ | (w | x)) (_ | (w' | x')) h
    · rfl
    · have h' : f none = f (some w') := h
      cases f.injective h'
    · have h' : f none = g (some x') := h
      rw [hroot] at h'
      cases g.injective h'
    · have h' : f (some w) = f none := h
      cases f.injective h'
    · have h' : f (some w) = f (some w') := h
      simpa using f.injective h'
    · exact (hsep w x' h).elim
    · have h' : g (some x) = f none := h
      rw [hroot] at h'
      cases g.injective h'
    · exact (hsep w' x h.symm).elim
    · have h' : g (some x) = g (some x') := h
      simpa using g.injective h'

private theorem joinedWedgeEmbedding_le {G : SimpleGraph V} {A : SimpleGraph (Option W)}
    {B : SimpleGraph (Option X)} {f : Option W ↪ V} {g : Option X ↪ V}
    (hroot : f none = g none) (hsep : ∀ w x, f (some w) ≠ g (some x))
    (hA : A.map f ≤ G) (hB : B.map g ≤ G) :
    (wedge A B).map (joinedWedgeEmbedding f g hroot hsep) ≤ G := by
  let e := joinedWedgeEmbedding f g hroot hsep
  have hL (x : Option W) : e (wedgeLeft x) = f x := by cases x <;> rfl
  have hR (x : Option X) : e (wedgeRight x) = g x := by
    cases x
    · exact hroot
    · rfl
  intro a b hab
  obtain ⟨x, y, hxy, rfl, rfl⟩ := (SimpleGraph.map_adj e _ a b).mp hab
  rcases wedge_adj_iff.mp hxy with ⟨u, v, huv, rfl, rfl⟩ | ⟨u, v, huv, rfl, rfl⟩
  · rw [hL, hL]
    exact hA ((SimpleGraph.Embedding.map f A).map_rel_iff.mpr huv)
  · rw [hR, hR]
    exact hB ((SimpleGraph.Embedding.map g B).map_rel_iff.mpr huv)

private abbrev CycleRest {n : ℕ} (r : Fin (n + 3)) := {i : Fin (n + 3) // i ≠ r}

private def rootedCycleAt {n : ℕ} (r : Fin (n + 3)) : SimpleGraph (Option (CycleRest r)) :=
  (SimpleGraph.cycleGraph (n + 3)).comap (Equiv.optionSubtypeNe r)

private def rootedCycleAtIso {n : ℕ} (r : Fin (n + 3)) :
    rootedCycleAt r ≃g SimpleGraph.cycleGraph (n + 3) :=
  SimpleGraph.Iso.comap (Equiv.optionSubtypeNe r) _

private theorem rootedCycleAtCard {n : ℕ} (r : Fin (n + 3)) :
    Nat.card (Option (CycleRest r)) = n + 3 ∧
    Nat.card (rootedCycleAt r).edgeSet = n + 3 := by
  constructor
  · rw [Nat.card_congr (rootedCycleAtIso r).toEquiv, Nat.card_fin]
  · rw [Nat.card_congr (rootedCycleAtIso r).mapEdgeSet, cycle_edge_card]

private theorem rootedCycleAtConnected {n : ℕ} (r : Fin (n + 3)) : (rootedCycleAt r).Connected :=
  (rootedCycleAtIso r).connected_iff.mpr SimpleGraph.connected_cycleGraph_add_one

private theorem rootedCycleAt_facets {n : ℕ} (r : Fin (n + 3)) [Nonempty (CycleRest r)] :
    Nat.card {F // IsFacet (rootedCycleAt r) F} = cycleFacetNumber (n + 3) := by
  classical
  rw [facet_card_relabel (rootedCycleAtIso r) (rootedCycleAtConnected r) none]
  exact cycle_facets_eq_number _ (by omega)

/-- A closed ear on an embedded cycle accounts for the whole bridgeless
bicyclic graph and gives its exact two-cycle product facet count. -/
theorem closed_ear_bicyclic_facet_card [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (hRank : Nat.card G.edgeSet = Nat.card V + 1)
    (hNoBridge : ∀ e ∈ G.edgeSet, ¬G.IsBridge e)
    {n : ℕ} (f : Fin (n + 3) ↪ V) (hF : (SimpleGraph.cycleGraph (n + 3)).map f ≤ G)
    (ear : GraphEar G ((SimpleGraph.cycleGraph (n + 3)).map f) (Set.range f))
    (hClosed : ear.start = ear.finish) : ∃ m : ℕ,
      Nat.card G.edgeSet = n + 3 + (m + 3) ∧
      Nat.card {F // IsFacet G F} = cycleFacetNumber (n + 3) * cycleFacetNumber (m + 3) := by
  classical
  let c := SimpleGraph.cycleGraph (n + 3)
  let m := ear.length - 3
  have hLength : m + 3 = ear.length := by
    have := ear.closed_length hClosed
    dsimp [m]
    omega
  obtain ⟨r, hr⟩ := ear.start_mem
  let L := rootedCycleAt r
  let R := rootedCycleAt (0 : Fin (m + 3))
  let lf := (rootedCycleAtIso r).toEquiv.toEmbedding.trans f
  let rf := (rootedCycleAtIso (0 : Fin (m + 3))).toEquiv.toEmbedding.trans (closedEarEmbedding ear hLength)
  have hroot : lf none = rf none := by
    change f r = ear.vertex 0
    rw [hr, ear.vertex_zero]
  have hsep (u : CycleRest r) (v : CycleRest (0 : Fin (m + 3))) : lf (some u) ≠ rf (some v) := by
    change f u.val ≠ ear.vertex v.val.val
    have hv : 0 < v.val.val := Nat.pos_of_ne_zero (fun h => v.property (Fin.ext h))
    have hv' : v.val.val < ear.length := hLength ▸ v.val.isLt
    exact fun h => ear.interior_outside hv hv' ⟨u.val, h⟩
  have hL : L.map lf ≤ G := by
    intro a b h
    obtain ⟨u, v, huv, rfl, rfl⟩ := (SimpleGraph.map_adj lf L a b).mp h
    exact hF ((SimpleGraph.Embedding.map f c).map_rel_iff.mpr ((rootedCycleAtIso r).map_rel_iff.mpr huv))
  have hR : R.map rf ≤ G := by
    intro a b h
    obtain ⟨u, v, huv, rfl, rfl⟩ := (SimpleGraph.map_adj rf R a b).mp h
    exact closedEarEmbedding_le ear hLength hClosed
      ((SimpleGraph.Embedding.map (closedEarEmbedding ear hLength) (SimpleGraph.cycleGraph (m + 3))).map_rel_iff.mpr
        ((rootedCycleAtIso (0 : Fin (m + 3))).map_rel_iff.mpr huv))
  have hLC := rootedCycleAtConnected r
  have hRC := rootedCycleAtConnected (0 : Fin (m + 3))
  have hWC := wedge_connected_iff.mpr ⟨hLC, hRC⟩
  obtain ⟨hlv, hle⟩ := rootedCycleAtCard r
  obtain ⟨hrv, hre⟩ := rootedCycleAtCard (0 : Fin (m + 3))
  have hWV := wedge_vertex_card_add_one (V := CycleRest r) (W := CycleRest (0 : Fin (m + 3)))
  simp only [← Nat.card_eq_fintype_card, hlv, hrv] at hWV
  have hWE := wedge_edge_card L R
  change Nat.card L.edgeSet = n + 3 at hle
  change Nat.card R.edgeSet = m + 3 at hre
  have hModelRank : Nat.card (wedge L R).edgeSet + Nat.card V =
      Nat.card G.edgeSet + Nat.card (Option (CycleRest r ⊕ CycleRest (0 : Fin (m + 3)))) := by omega
  let iso := iso_of_equal_rank_of_no_bridges hG hWC _
    (joinedWedgeEmbedding_le hroot hsep hL hR) hModelRank hNoBridge
  let _ : Nonempty (CycleRest r) := ⟨⟨(exists_ne r).choose, (exists_ne r).choose_spec⟩⟩
  let _ : Nonempty (CycleRest (0 : Fin (m + 3))) :=
    ⟨⟨(exists_ne (0 : Fin (m + 3))).choose, (exists_ne (0 : Fin (m + 3))).choose_spec⟩⟩
  refine ⟨m, ?_, ?_⟩
  · rw [← Nat.card_congr iso.mapEdgeSet, hWE, hle, hre]
  · rw [← facet_card_relabel iso hWC none, wedge_facet_card hLC hRC, rootedCycleAt_facets, rootedCycleAt_facets]

end BraunBruegge
end

-- ===== from lean/Conjectures/BraunBrueggeBicyclicMaximum.lean =====
section
/-! The balanced odd-cycle construction gives the exact largest facet count
of a connected bicyclic graph, with the diamond as the order-four case. -/

namespace BraunBruegge

variable {V : Type*}

private theorem bicyclic_nontrivial [Fintype V] {G : SimpleGraph V}
    (hRank : Nat.card G.edgeSet = Nat.card V + 1) : Nontrivial V := by
  have hfour := bicyclic_vertex_card_ge_four hRank
  rw [Nat.card_eq_fintype_card] at hfour
  exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)

/-- The facet bound for bridgeless bicyclic graphs follows by adding one ear
to a simple cycle and checking the resulting closed or open core. -/
theorem bridgeless_bicyclic_facet_bound [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (hRank : Nat.card G.edgeSet = Nat.card V + 1)
    (hNoBridge : ∀ e ∈ G.edgeSet, ¬G.IsBridge e) :
    Nat.card {F // IsFacet G F} ≤ wedgeBenchmark (Nat.card G.edgeSet) := by
  classical
  let _ := bicyclic_nontrivial hRank
  have hNotAcyclic : ¬G.IsAcyclic := fun ha => by
    have hTree : G.IsTree := ⟨hG, ha⟩
    have hTreeCard := (SimpleGraph.isTree_iff_connected_and_card.mp hTree).2
    change Nat.card G.edgeSet + 1 = Nat.card V at hTreeCard
    omega
  obtain ⟨v, c, hc⟩ := by simpa only [SimpleGraph.IsAcyclic, not_forall, not_not] using hNotAcyclic
  let k := c.length - 3
  have hlen : c.length = k + 3 := by
    have := hc.three_le_length
    dsimp [k]
    omega
  let f := cycleWalkEmbedding hc hlen
  have hF := cycleWalkEmbedding_le hc hlen
  have hProper : (SimpleGraph.cycleGraph (k + 3)).map f ≠ G := by
    intro hEq
    have hV := Nat.card_le_card_of_injective f f.injective
    rw [Nat.card_fin] at hV
    have hE : ((SimpleGraph.cycleGraph (k + 3)).map f).edgeSet.ncard = k + 3 := by
      rw [SimpleGraph.edgeSet_map, Set.ncard_image_of_injective _ f.sym2Map.injective]
      exact cycle_edge_card k
    rw [hEq] at hE
    change Nat.card G.edgeSet = k + 3 at hE
    omega
  obtain ⟨ear⟩ := exists_graph_ear f hG hF hProper hNoBridge
  by_cases hClosed : ear.start = ear.finish
  · obtain ⟨m, he, hf⟩ := closed_ear_bicyclic_facet_card hG hRank hNoBridge f hF ear hClosed
    rw [he, hf]
    simpa using cycleProducts_le_wedgeBenchmark (k + 3) (m + 3) 0 (by omega) (by omega)
  · exact open_ear_bicyclic_facet_bound hG hRank hNoBridge f hF ear hClosed

/-- Every finite connected bicyclic graph obeys the balanced odd-cycle facet bound. -/
theorem bicyclic_facet_bound [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (hRank : Nat.card G.edgeSet = Nat.card V + 1) :
    Nat.card {F // IsFacet G F} ≤ wedgeBenchmark (Nat.card G.edgeSet) := by
  classical
  let _ := bicyclic_nontrivial hRank
  obtain ⟨r⟩ := hG.nonempty
  rw [← Nat.card_congr (polarVerticesEquivFacets hG r)]
  apply bicyclic_polar_bound_of_bridgeless _ hG hRank r
  intro W _ H w hW hb hNoBridge
  let _ := bicyclic_nontrivial hb
  rw [Nat.card_congr (polarVerticesEquivFacets hW w)]
  exact bridgeless_bicyclic_facet_bound hW hb hNoBridge

/-- Braun–Bruegge's sharp bicyclic facet maximum on every order at least four.
The bound is for literal facets of the symmetric edge polytope. -/
theorem braun_bruegge_bicyclic_facet_maximum (n : ℕ) (hn : 4 ≤ n) :
    (∀ G : SimpleGraph (Fin n), G.Connected → Nat.card G.edgeSet = n + 1 →
      Nat.card {F // IsFacet G F} ≤ wedgeBenchmark (n + 1)) ∧
    (∃ G : SimpleGraph (Fin n), G.Connected ∧ Nat.card G.edgeSet = n + 1 ∧
      Nat.card {F // IsFacet G F} = wedgeBenchmark (n + 1)) := by
  constructor
  · intro G hG hEdges
    have hRank : Nat.card G.edgeSet = Nat.card (Fin n) + 1 := by simpa using hEdges
    rw [← hEdges]
    exact bicyclic_facet_bound hG hRank
  · obtain ⟨G, hG, hEdges, hFacets⟩ := wedgeBenchmark_attained_all (n + 1) (by omega)
    let e := SimpleGraph.Iso.map (finCongr (show n + 1 - 1 = n by omega)) G
    have hRank : Nat.card G.edgeSet = Nat.card (Fin (n + 1 - 1)) + 1 := by
      simpa only [Nat.card_fin, show n + 1 - 1 = n by omega] using hEdges
    let _ := bicyclic_nontrivial hRank
    let _ : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
    obtain ⟨r⟩ := hG.nonempty
    exact ⟨_, e.connected_iff.mp hG, (Nat.card_congr e.mapEdgeSet).symm.trans hEdges,
      (facet_card_relabel e hG r).symm.trans hFacets⟩

end BraunBruegge
end

open Prove2MeBraunBrueggeMaximum

open scoped BigOperators

/-! Bridge (new for this port): with any decidable equality on the vertices, the platform's
`polytope`, `IsFacet`, `facetCount` and `benchmark` are the repository's `symmetricEdgePolytope`,
`IsFacet`, facet count and `wedgeBenchmark`. -/
namespace BraunMaxBridge

theorem polytope_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    polytope G = BraunBruegge.symmetricEdgePolytope G := by
  unfold polytope BraunBruegge.symmetricEdgePolytope BraunBruegge.edgeVectors
  congr 1
  ext z
  simp only [Set.mem_setOf_eq]
  have he : ∀ u v : V, edgeVector u v = BraunBruegge.edgeVector u v := by
    intro u v
    unfold edgeVector BraunBruegge.edgeVector
    congr
    all_goals exact Subsingleton.elim _ _
  simp only [he]

theorem facetCount_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    facetCount G = Nat.card {F // BraunBruegge.IsFacet G F} := by
  unfold facetCount
  refine Nat.card_congr (Equiv.subtypeEquivRight (fun F => ?_))
  unfold IsFacet BraunBruegge.IsFacet
  rw [polytope_eq]

theorem benchmark_eq (l : ℕ) : benchmark l = BraunBruegge.wedgeBenchmark l := rfl

end BraunMaxBridge

theorem solution (n : ℕ) (_hn : 4 ≤ n) :
    (∀ G : SimpleGraph (Fin n), G.Connected → G.edgeSet.ncard = n+1 →
      facetCount G ≤ benchmark (n+1)) ∧
    (∃ G : SimpleGraph (Fin n), G.Connected ∧ G.edgeSet.ncard = n+1 ∧
      facetCount G = benchmark (n+1)) := by
  obtain ⟨h1, h2⟩ := BraunBruegge.braun_bruegge_bicyclic_facet_maximum n _hn
  refine ⟨fun G hG hE => ?_, ?_⟩
  · rw [BraunMaxBridge.facetCount_eq, BraunMaxBridge.benchmark_eq]
    exact h1 G hG (by rw [Nat.card_coe_set_eq]; exact hE)
  · obtain ⟨G, hG, hE, hF⟩ := h2
    refine ⟨G, hG, by rw [← Nat.card_coe_set_eq]; exact hE, ?_⟩
    rw [BraunMaxBridge.facetCount_eq, BraunMaxBridge.benchmark_eq]
    exact hF
