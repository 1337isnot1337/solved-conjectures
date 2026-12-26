import StarRounding
import StarStrict

/-!
# Equality in the rounded singleton link bound

Deletion of any closed neighbourhood accounts for at least its rounded
contribution. The neighbourhood sum forces equality everywhere. Strictness
then determines the possible sizes when the remainder is zero or one
short of a full block.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] {E : Finset (Finset A)} {r t : ℕ}

/-- When deletion meets the local bound, the complement must be extremal
and the rounding step must be tight. -/
private theorem deletion_bounds (cap : ShortLinks E 1 t) (u : Uniform E r) (hr : 3 ≤ r)
    (V : Finset A) (sub : ∀ e ∈ E, e ⊆ V) (eq : E.card = rounded V.card (t+1) r)
    (v : A) (hv : v ∈ V) :
    let B := linkBlock E {v}
    B.card.choose r ≤ (E.filter fun e => ¬ Disjoint e B).card ∧
      ((E.filter fun e => ¬ Disjoint e B).card = B.card.choose r →
        B.card ≤ V.card ∧ B.card ≤ t+1 ∧
        B.card.choose r + rounded (V.card - B.card) (t+1) r = rounded V.card (t+1) r ∧
        (E.filter fun e => Disjoint e B).card = rounded (V.card - B.card) (t+1) r) := by
  intro B
  have inside : B ⊆ V := by
    refine union_subset (singleton_subset_iff.mpr hv) ?_
    intro x hx
    obtain ⟨Y, hy, mem⟩ := mem_biUnion.mp hx
    exact sub Y (mem_filter.mp hy).1 mem
  have le := card_le_card inside
  have upper : B.card ≤ t+1 := (cap.block_card_le (card_singleton v)).trans (by omega)
  have total := rounded_step (n := V.card - B.card) (r := r) upper (by omega) (by omega)
  rw [Nat.sub_add_cancel le] at total
  let F := E.filter fun e => Disjoint e B
  have less : F ⊆ E := filter_subset _ _
  have residual : F.card ≤ rounded (V.card - B.card) (t+1) r := by
    rw [← card_sdiff_of_subset inside]
    apply (cap.mono less).rank_one (fun e he => u e (less he)) hr
    intro e he x hx
    exact mem_sdiff.mpr ⟨sub e (less he) hx, disjoint_left.mp (mem_filter.mp he).2 hx⟩
  have partition : F.card + (E.filter fun e => ¬ Disjoint e B).card = E.card :=
    card_filter_add_card_filter_not (fun e => Disjoint e B)
  unfold F at residual partition
  refine ⟨by omega, fun hit => ⟨le, upper, ?_, ?_⟩⟩ <;> omega

/-- In an extremal family with either indicated remainder, every r-set
through v within its neighbourhood is an edge. The neighbourhood has
size t+1 or t and the disjoint family also attains its bound. -/
theorem ShortLinks.rigid (cap : ShortLinks E 1 t) (u : Uniform E r)
    (hr : 3 ≤ r) (fit : r ≤ t) (V : Finset A) (sub : ∀ e ∈ E, e ⊆ V)
    (rem : V.card % (t+1) = t ∨ V.card % (t+1) = 0)
    (eq : E.card = rounded V.card (t+1) r) (v : A) (hv : v ∈ V) :
    let B := linkBlock E {v}
    (B.card = t+1 ∨ (B.card = t ∧ V.card % (t+1) = t)) ∧
    (∀ F : Finset A, F.card = r → v ∈ F → F ⊆ B → F ∈ E) ∧
    (E.filter fun e => Disjoint e B).card = rounded (V.card - B.card) (t+1) r := by
  have bounds := deletion_bounds cap u hr V sub eq
  have lower (w) (hw : w ∈ V) := (bounds w hw).1
  have total := le_antisymm (neighbourhood_sum u hr V sub) (sum_le_sum lower)
  have hit := (sum_eq_sum_iff_of_le lower).mp total.symm v hv
  obtain ⟨le, upper, tight, residual⟩ := (bounds v hv).2 hit.symm
  refine ⟨?_, neighbourhood_full u hr V sub total v hv, residual⟩
  have pos : 0 < (linkBlock E {v}).card :=
    card_pos.mpr ⟨v, subset_linkBlock E {v} (mem_singleton_self _)⟩
  by_cases whole : (linkBlock E {v}).card = t+1
  · exact .inl whole
  rcases rem with last | zero
  · refine .inr ⟨?_, last⟩
    by_contra short
    exact tight.not_lt (rounded_strict hr (by omega) pos le (by omega) (by omega))
  exact (tight.not_lt (rounded_strict_dvd hr (by omega) pos le (by omega) zero)).elim

end Stars
