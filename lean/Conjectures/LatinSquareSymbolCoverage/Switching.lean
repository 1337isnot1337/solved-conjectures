import Conjectures.LatinSquareSymbolCoverage.Defs
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Card

/-!
# Perfect matchings of dense regular bipartite graphs: the four-row rotation

A bipartite graph on `n` rows and `n` columns is a finset of pairs.  `PM H` is the set of its
perfect matchings, `PMQ H Q` those containing the pairs `Q`.  The main result is the edge
probability estimate (1) of the written proof (`card_filter_edge` in `EdgeProb.lean`), for which this
file counts the rotations.
-/

namespace LatinSquareSymbolCoverage

open Finset

variable {n : ℕ}

/-- The perfect matchings of the bipartite graph `H`. -/
def PM (H : Finset (Fin n × Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter fun σ => ∀ x, (x, σ x) ∈ H

/-- The perfect matchings of `H` containing all the pairs in `Q`. -/
def PMQ (H Q : Finset (Fin n × Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  (PM H).filter fun σ => ∀ q ∈ Q, σ q.1 = q.2

/-- `H` is `d`-regular. -/
structure Regular (H : Finset (Fin n × Fin n)) (d : ℕ) : Prop where
  row : ∀ x, (univ.filter fun y => (x, y) ∈ H).card = d
  col : ∀ y, (univ.filter fun x => (x, y) ∈ H).card = d

/-- The number `e(U,V)` of edges of `H` between `U` and `V`. -/
def edges (H : Finset (Fin n × Fin n)) (U V : Finset (Fin n)) : ℕ :=
  ((U ×ˢ V).filter (· ∈ H)).card

/-- Every cut of `H` is within `η n²` of the density `p`. -/
def Disc (H : Finset (Fin n × Fin n)) (p η : ℝ) : Prop :=
  ∀ U V : Finset (Fin n), |(edges H U V : ℝ) - p * U.card * V.card| ≤ η * (n : ℝ) ^ 2

lemma mem_PM {H : Finset (Fin n × Fin n)} {σ : Equiv.Perm (Fin n)} :
    σ ∈ PM H ↔ ∀ x, (x, σ x) ∈ H := by simp [PM]

lemma mem_PMQ {H Q : Finset (Fin n × Fin n)} {σ : Equiv.Perm (Fin n)} :
    σ ∈ PMQ H Q ↔ (∀ x, (x, σ x) ∈ H) ∧ ∀ q ∈ Q, σ q.1 = q.2 := by
  simp [PMQ, mem_PM]

lemma PMQ_empty (H : Finset (Fin n × Fin n)) : PMQ H ∅ = PM H := by
  simp [PMQ]

lemma PMQ_insert (H Q : Finset (Fin n × Fin n)) (x y : Fin n) :
    PMQ H (insert (x, y) Q) = (PMQ H Q).filter fun σ => σ x = y := by
  ext σ
  simp only [PMQ, mem_filter, forall_mem_insert]
  tauto

lemma edges_eq_sum (H : Finset (Fin n × Fin n)) (U V : Finset (Fin n)) :
    edges H U V = ∑ x ∈ U, (V.filter fun y => (x, y) ∈ H).card := by
  unfold edges
  rw [card_filter, sum_product]
  exact sum_congr rfl fun x _ => (card_filter _ _).symm

/-- Removing few elements lowers a cardinality by little. -/
lemma card_le_card_add_of {α : Type*} [DecidableEq α] {s t u : Finset α}
    (h : ∀ a ∈ s, a ∉ u → a ∈ t) : s.card ≤ t.card + u.card := by
  refine (card_le_card fun a ha => ?_).trans (card_union_le t u)
  rw [mem_union]
  exact (em (a ∈ u)).symm.imp_left (h a ha)

/-- The rotation `x → u → v → w → x`. -/
def rot (x u v w : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.swap x u * Equiv.swap u v * Equiv.swap v w

lemma rot_apply {x u v w : Fin n} (hxu : x ≠ u) (hxv : x ≠ v) (hxw : x ≠ w) (huv : u ≠ v)
    (huw : u ≠ w) (hvw : v ≠ w) :
    rot x u v w x = u ∧ rot x u v w u = v ∧ rot x u v w v = w ∧ rot x u v w w = x ∧
      ∀ z, z ≠ x → z ≠ u → z ≠ v → z ≠ w → rot x u v w z = z := by
  simp only [rot, Equiv.Perm.mul_apply]
  refine ⟨?_, ?_, ?_, ?_, fun z h1 h2 h3 h4 => ?_⟩
  · rw [Equiv.swap_apply_of_ne_of_ne hxv hxw, Equiv.swap_apply_of_ne_of_ne hxu hxv,
      Equiv.swap_apply_left]
  · rw [Equiv.swap_apply_of_ne_of_ne huv huw, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hxv.symm huv.symm]
  · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne huw.symm hvw.symm,
      Equiv.swap_apply_of_ne_of_ne hxw.symm huw.symm]
  · rw [Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_right]
  · rw [Equiv.swap_apply_of_ne_of_ne h3 h4, Equiv.swap_apply_of_ne_of_ne h2 h3,
      Equiv.swap_apply_of_ne_of_ne h1 h2]

/-! ## The switching -/

section Switch

variable (H Q : Finset (Fin n × Fin n)) (x : Fin n)

/-- The rows not used by the specified pairs. -/
def freeRows : Finset (Fin n) := univ \ Q.image Prod.fst

/-- Forward rotations available in the matching `F`. -/
def fwd (F : Equiv.Perm (Fin n)) : Finset (Σ _ : Fin n, Fin n × Fin n) :=
  ((freeRows Q).filter fun u => u ≠ x ∧ (x, F u) ∈ H).sigma fun u =>
    ((freeRows Q) ×ˢ (freeRows Q)).filter fun p =>
      p.1 ≠ x ∧ p.1 ≠ u ∧ p.2 ≠ x ∧ p.2 ≠ u ∧ p.2 ≠ p.1 ∧
      (u, F p.1) ∈ H ∧ (p.1, F p.2) ∈ H ∧ (p.2, F x) ∈ H

/-- Inverse rotations available in `F`, where `r` is the row matched to the column `y`. -/
def bwd (F : Equiv.Perm (Fin n)) (r : Fin n) : Finset (Fin n × Fin n) :=
  ((freeRows Q) ×ˢ (freeRows Q)).filter fun p =>
    p.1 ≠ x ∧ p.1 ≠ r ∧ p.2 ≠ x ∧ p.2 ≠ r ∧ p.2 ≠ p.1 ∧
    (p.1, F x) ∈ H ∧ (p.2, F p.1) ∈ H ∧ (r, F p.2) ∈ H

lemma mem_freeRows {u : Fin n} : u ∈ freeRows Q ↔ ∀ q ∈ Q, q.1 ≠ u := by
  simp only [freeRows, mem_sdiff, mem_univ, true_and, mem_image, not_exists, not_and]

variable {H Q x} {y : Fin n}

/-- The two kinds of rotations are in bijection. -/
lemma sum_fwd_eq_sum_bwd (hx : x ∈ freeRows Q) (hy : y ∉ Q.image Prod.snd) (hxy : (x, y) ∈ H) :
    ∑ F ∈ (PMQ H Q).filter (fun σ => σ x = y), (fwd H Q x F).card
      = ∑ F ∈ (PMQ H Q).filter (fun σ => ¬ σ x = y), (bwd H Q x F (F.symm y)).card := by
  rw [← card_sigma, ← card_sigma]
  refine card_bij' (fun a _ => ⟨a.1 * rot x a.2.1 a.2.2.1 a.2.2.2, (a.2.1, a.2.2.1)⟩)
    (fun b _ => ⟨b.1 * (rot x b.2.1 b.2.2 (b.1.symm y))⁻¹, ⟨b.2.1, (b.2.2, b.1.symm y)⟩⟩)
    ?_ ?_ ?_ ?_
  · rintro ⟨F, u, v, w⟩ h
    simp only [mem_sigma, mem_filter, fwd, mem_product] at h
    obtain ⟨⟨hF, hFx⟩, ⟨huR, hux, h1⟩, ⟨hvR, hwR⟩, hvx, hvu, hwx, hwu, hwv, h2, h3, h4⟩ := h
    obtain ⟨c1, c2, c3, c4, c5⟩ :=
      rot_apply (x := x) (u := u) (v := v) (w := w) hux.symm hvx.symm hwx.symm hvu.symm
        hwu.symm hwv.symm
    rw [mem_PMQ] at hF
    set c := rot x u v w with hc
    have hfix : ∀ q ∈ Q, c q.1 = q.1 := fun q hq =>
      c5 _ ((mem_freeRows Q).1 hx q hq) ((mem_freeRows Q).1 huR q hq)
        ((mem_freeRows Q).1 hvR q hq) ((mem_freeRows Q).1 hwR q hq)
    have hF' : F * c ∈ PMQ H Q := by
      rw [mem_PMQ]
      refine ⟨fun z => ?_, fun q hq => ?_⟩
      · rw [Equiv.Perm.mul_apply]
        by_cases z1 : z = x
        · subst z1; rw [c1]; exact h1
        by_cases z2 : z = u
        · subst z2; rw [c2]; exact h2
        by_cases z3 : z = v
        · subst z3; rw [c3]; exact h3
        by_cases z4 : z = w
        · subst z4; rw [c4]; exact h4
        rw [c5 z z1 z2 z3 z4]; exact hF.1 z
      · rw [Equiv.Perm.mul_apply, hfix q hq]; exact hF.2 q hq
    have hr : (F * c).symm y = w := by
      rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply, c4, hFx]
    have hne : ¬ (F * c) x = y := by
      rw [Equiv.Perm.mul_apply, c1, ← hFx]
      exact fun e => hux (F.injective e)
    simp only [mem_sigma, mem_filter, bwd, mem_product]
    refine ⟨⟨hF', hne⟩, ⟨huR, hvR⟩, hux, ?_, hvx, ?_, hvu, ?_, ?_, ?_⟩
    · rw [hr]; exact hwu.symm
    · rw [hr]; exact hwv.symm
    · rw [Equiv.Perm.mul_apply, c1]; exact hF.1 u
    · rw [Equiv.Perm.mul_apply, c2]; exact hF.1 v
    · rw [hr, Equiv.Perm.mul_apply, c3]; exact hF.1 w
  · rintro ⟨F, u, v⟩ h
    simp only [mem_sigma, mem_filter, bwd, mem_product] at h
    obtain ⟨⟨hF, hFx⟩, ⟨huR, hvR⟩, hux, hur, hvx, hvr, hvu, h1, h2, h3⟩ := h
    have hFr : F (F.symm y) = y := F.apply_symm_apply y
    set w := F.symm y with hw
    have hwx : w ≠ x := fun e => hFx (e ▸ hFr)
    have hwR : w ∈ freeRows Q := by
      rw [mem_freeRows]
      intro q hq e
      rw [mem_PMQ] at hF
      apply hy
      refine mem_image.2 ⟨q, hq, ?_⟩
      rw [← hF.2 q hq, e, hFr]
    obtain ⟨c1, c2, c3, c4, c5⟩ :=
      rot_apply (x := x) (u := u) (v := v) (w := w) hux.symm hvx.symm hwx.symm hvu.symm
        hur hvr
    rw [mem_PMQ] at hF
    set c := rot x u v w with hc
    have i1 : c⁻¹ u = x := Equiv.Perm.inv_eq_iff_eq.2 c1.symm
    have i2 : c⁻¹ v = u := Equiv.Perm.inv_eq_iff_eq.2 c2.symm
    have i3 : c⁻¹ w = v := Equiv.Perm.inv_eq_iff_eq.2 c3.symm
    have i4 : c⁻¹ x = w := Equiv.Perm.inv_eq_iff_eq.2 c4.symm
    have i5 : ∀ z, z ≠ x → z ≠ u → z ≠ v → z ≠ w → c⁻¹ z = z := fun z a b d e =>
      Equiv.Perm.inv_eq_iff_eq.2 (c5 z a b d e).symm
    have hF' : F * c⁻¹ ∈ PMQ H Q := by
      rw [mem_PMQ]
      refine ⟨fun z => ?_, fun q hq => ?_⟩
      · rw [Equiv.Perm.mul_apply]
        by_cases z1 : z = x
        · subst z1; rw [i4, hFr]; exact hxy
        by_cases z2 : z = u
        · subst z2; rw [i1]; exact h1
        by_cases z3 : z = v
        · subst z3; rw [i2]; exact h2
        by_cases z4 : z = w
        · subst z4; rw [i3]; exact h3
        rw [i5 z z1 z2 z3 z4]; exact hF.1 z
      · rw [Equiv.Perm.mul_apply, i5 _ ((mem_freeRows Q).1 hx q hq)
          ((mem_freeRows Q).1 huR q hq) ((mem_freeRows Q).1 hvR q hq)
          ((mem_freeRows Q).1 hwR q hq)]
        exact hF.2 q hq
    simp only [mem_sigma, mem_filter, fwd, mem_product]
    refine ⟨⟨hF', ?_⟩, ⟨huR, hux, ?_⟩, ⟨hvR, hwR⟩, hvx, hvu, hwx, hur.symm, hvr.symm,
      ?_, ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, i4, hFr]
    · rw [Equiv.Perm.mul_apply, i1]; exact hF.1 x
    · rw [Equiv.Perm.mul_apply, i2]; exact hF.1 u
    · rw [Equiv.Perm.mul_apply, i3]; exact hF.1 v
    · rw [Equiv.Perm.mul_apply, i4]; exact hF.1 w
  · rintro ⟨F, u, v, w⟩ h
    simp only [mem_sigma, mem_filter, fwd, mem_product] at h
    obtain ⟨⟨-, hFx⟩, ⟨-, hux, -⟩, -, hvx, hvu, hwx, hwu, hwv, -⟩ := h
    have c4 := (rot_apply (x := x) (u := u) (v := v) (w := w) hux.symm hvx.symm hwx.symm
      hvu.symm hwu.symm hwv.symm).2.2.2.1
    have hr : (F * rot x u v w).symm y = w := by
      rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply, c4, hFx]
    dsimp only
    rw [hr, mul_inv_cancel_right]
  · rintro ⟨F, u, v⟩ h
    dsimp only
    rw [inv_mul_cancel_right]

end Switch

end LatinSquareSymbolCoverage
