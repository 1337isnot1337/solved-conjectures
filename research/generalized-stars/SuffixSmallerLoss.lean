import SuffixSmallerAverage

/-!
# Conditional loss on every remaining set

For every g-set Y, after conditioning we either keep a witness outside
the processed points, or we can already charge the required loss on Y
itself. The reverse increment pays for Y if the witness is processed
first. This gives the exact per-point rate even for a short remainder.
-/

namespace Stars.Smaller
open Finset

variable {V R : Type*} [DecidableEq V] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {U P S : Finset V} {w f : Finset V → R}
    {g : ℕ} {β δ η : R} {x : V}

private def Charges (S : Finset V) (f : Finset V → R) (g : ℕ) (β η : R) : Prop :=
  ∀ Y ⊆ S, Y.card = g → (g : R) * η ≤ f Y ∨
    ∃ z ∈ S, z ∉ Y ∧ β ≤ f (insert z Y) - f Y ∧ (g : R) * η ≤ f (insert z Y) - f {z}

private theorem conditioned (h : Loss U w) (reverse : (g : R) * η + δ ≤ β)
    (single : ∀ x ∈ U, w {x} ≤ δ) (bad : Witness U w g β) (hp : P ⊆ U) :
    Charges (U \ P) (after w P) g β η := by
  intro Y hy size
  obtain ⟨yu, ds⟩ := subset_sdiff.mp hy
  obtain ⟨z, hz, zy, cost⟩ := bad Y yu size
  have rev : (g : R) * η ≤ w (Y ∪ {z}) - w {z} := by
    rw [union_singleton]
    linarith only [reverse, single z hz, cost, h.nonneg yu]
  unfold after
  by_cases zp : z ∈ P
  · exact Or.inl (rev.trans (h.inc Y _ P (singleton_subset_iff.mpr zp) hp yu ds))
  refine Or.inr ⟨z, mem_sdiff.mpr ⟨hz, zp⟩, zy, ?_, ?_⟩
  · have forw := cost.trans (h.grow subset_union_left (union_subset yu hp)
      hz (fun m => (mem_union.mp m).elim zy zp))
    rw [insert_union]
    linarith only [forw]
  have push := h.inc Y {z} (insert z P) (singleton_subset_iff.mpr (mem_insert_self ..))
    (insert_subset hz hp) yu (disjoint_insert_right.mpr ⟨zy, ds⟩)
  rw [union_insert] at push
  rw [insert_union, singleton_union]
  linarith only [rev, push]

omit [IsStrictOrderedRing R] in
/-- The last increment can be charged after any other points. -/
private theorem final_gain (h : Loss S f) (hx : x ∈ S)
    (hit : ∃ Y ⊆ S, x ∉ Y ∧ β ≤ f (insert x Y) - f Y) :
    β ≤ f S - f (S.erase x) := by
  obtain ⟨Y, hy, out, cost⟩ := hit
  have gain := h.grow (subset_erase.mpr ⟨hy, out⟩) (erase_subset x S) hx (notMem_erase _ _)
  rw [insert_erase hx] at gain
  exact cost.trans gain

/-- When fewer than g points would be left after a witness block,
a putative deficit forces every g-set avoiding x to target x. -/
private theorem short (h : Loss S f) (charges : Charges S f g β η)
    (step : ((g : R) + 1) * η ≤ β) (he : 0 ≤ η)
    (lb : g + 2 ≤ S.card) (ub : S.card ≤ 2 * g)
    (xs : x ∈ S) (pay : β ≤ f S - f (S.erase x)) : S.card * η ≤ f S := by
  by_contra! small
  let Z := S.erase x
  have zu : Z ⊆ S := erase_subset _ _
  have count : Z.card + 1 = S.card := card_erase_add_one xs
  have cmp : (S.card : R) ≤ 2 * g := by exact_mod_cast ub
  have cap := mul_le_mul_of_nonneg_right cmp he
  have tiny : f Z < g * η := by
    change β ≤ f S - f Z at pay
    linarith only [pay, small, cap, step, he]
  have zx : x ∉ Z := notMem_erase _ _
  have all (Y) (hy : Y ⊆ Z) (cy : Y.card = g) :
      β ≤ f (insert x Y) - f Y ∧ (g : R) * η ≤ f (insert x Y) - f {x} := by
    obtain ⟨z, hz, _, fore, rev⟩ := (charges Y (hy.trans zu) cy).resolve_left
      ((h.mono hy zu).trans_lt tiny).not_ge
    have eq : z = x := by
      by_contra ne
      have full := h.mono (insert_subset (mem_erase.mpr ⟨ne, hz⟩) hy) zu
      linarith only [h.nonneg (hy.trans zu), tiny, full, fore, step, he]
    exact eq ▸ And.intro fore rev
  have with_x (T) (ht : T ⊆ Z) (ct : T.card = g - 1) :
      (g : R) * η ≤ f (insert x T) := by
    have xt : x ∉ T := fun m => zx (ht m)
    have fit : (insert x T).card = g := by rw [card_insert_of_notMem xt, ct]; omega
    have inside := insert_subset xs (ht.trans zu)
    rcases charges _ inside fit with ok | ⟨z, hz, out, fore, _⟩
    · exact ok
    have zz : z ∈ Z := mem_erase.mpr ⟨fun e => out (mem_insert.mpr (Or.inl e)), hz⟩
    obtain ⟨Y, hy, cy⟩ := exists_subset_card_eq
      (show g ≤ (Z.erase z).card by rw [card_erase_of_mem zz]; omega)
    have cost := (all Y (hy.trans (erase_subset _ _)) cy).1
    have ysub : Y ⊆ S.erase z := hy.trans (erase_subset_erase z zu)
    have fx := h.mono (insert_subset (mem_erase.mpr ⟨(mem_erase.mp zz).1.symm, xs⟩)
      ysub) (erase_subset z S)
    have fz := final_gain h hz ⟨_, inside, out, fore⟩
    linarith only [small, cap, step, he, fz, fx, cost, h.nonneg (ysub.trans (erase_subset _ _))]
  have after_x := h.cond (singleton_subset_iff.mpr xs)
  rw [sdiff_singleton_eq_erase] at after_x
  have full : after f {x} Z = f S - f {x} := by
    rw [after, union_singleton, show insert x Z = S from insert_erase xs]
  rw [← count, Nat.cast_add, Nat.cast_one] at small
  by_cases rich : η ≤ f {x}
  · have charge := after_x.average (Subset.refl Z) (d := g) (by omega) (by omega)
      (η := η) (le_refl (0 : R)) (by
        intro Y hy cy
        rw [after, union_singleton, add_zero]
        exact (all Y hy cy).2)
    rw [full] at charge
    linarith only [charge, rich, small]
  have charge := after_x.average (Subset.refl Z) (d := g - 1) (by omega) (by omega)
    (η := η) (sub_nonneg.mpr (le_of_not_ge rich)) (by
      intro T ht ct
      rw [after, union_singleton, Nat.cast_sub (show 1 ≤ g by omega), Nat.cast_one]
      linarith only [with_x T ht ct])
  rw [full] at charge
  linarith only [charge, small]

/-- After an arbitrary prefix P, the loss on at least g remaining
points is at least their number times the per-point rate η. -/
theorem residual (h : Loss U w) (hg : 0 < g) (_hm : g < U.card) (he : 0 ≤ η)
    (step : ((g : R) + 1) * η ≤ β) (reverse : (g : R) * η + δ ≤ β)
    (single : ∀ x ∈ U, w {x} ≤ δ) (bad : Witness U w g β)
    (hp : P ⊆ U) (fit : g ≤ (U \ P).card) :
    (U \ P).card * η ≤ w U - w P := by
  suffices aux : ∀ s ≤ U.card, ∀ T ⊆ U, (U \ T).card = s → g ≤ s →
      (s : R) * η ≤ w U - w T from
    aux _ (card_le_card sdiff_subset) P hp rfl fit
  clear hp fit
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro _ T ht count fit
    let S := U \ T
    let f := after w T
    have size : S.card = s := count
    have hx : Loss S f := h.cond ht
    have full : f S = w U - w T := by
      unfold f S
      rw [after, sdiff_union_of_subset ht]
    have charges : Charges S f g β η := conditioned h reverse single bad ht
    by_cases all : ∀ Y ⊆ S, Y.card = g → (g : R) * η ≤ f Y
    · have enough := hx.average (Subset.refl S) hg (by omega) (η := η) (le_refl (0 : R))
        (fun Y hy cy => by rw [add_zero]; exact all Y hy cy)
      rwa [full, size, add_zero] at enough
    push Not at all
    obtain ⟨Y, ys, cy, low⟩ := all
    obtain ⟨x, xs, xy, fore, _⟩ := (charges Y ys cy).resolve_left low.not_ge
    have inc := insert_subset xs ys
    have take : (insert x Y).card = g + 1 := by rw [card_insert_of_notMem xy, cy]
    have first : ((g : R) + 1) * η ≤ f (insert x Y) :=
      step.trans (by linarith only [hx.nonneg ys, fore])
    by_cases eq : s = g + 1
    · rw [eq, Nat.cast_add, Nat.cast_one, ← full]
      exact first.trans (hx.mono inc (Subset.refl S))
    by_cases small : s ≤ 2 * g
    · rw [← full, ← size]
      have lower := card_le_card inc
      exact short hx charges step he (by omega) (by omega) xs
        (final_gain hx xs ⟨Y, ys, xy, fore⟩)
    obtain ⟨iu, dis⟩ := subset_sdiff.mp inc
    have sub := union_subset iu ht
    have left : (U \ (insert x Y ∪ T)).card + (g + 1) = s := by
      rw [card_sdiff_of_subset sub, card_union_of_disjoint dis, take]
      have le := card_le_card sub
      rw [card_union_of_disjoint dis, take] at le
      rw [card_sdiff_of_subset ht] at count
      omega
    have done := ih _ (show (U \ (insert x Y ∪ T)).card < s by omega)
      (card_le_card sdiff_subset) _ sub rfl (by omega)
    change _ ≤ w (insert x Y ∪ T) - w T at first
    rw [← left, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    linarith only [done, first]

end Stars.Smaller
