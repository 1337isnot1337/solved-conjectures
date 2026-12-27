import SuffixSmallerLoss
import SuffixEntropy

/-!
# A block containing at least g + 1 witness charges

At sizes k from g + 1 through 2g + 1, either a new point gives a
witness charge or all tests have witnesses inside the current set.
In the latter case the exact-size selection lemma already gives k − g
charges and we may add any further point.
-/

namespace Stars.Smaller
open Finset

variable {V R : Type*} [DecidableEq V] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {U P S : Finset V} {w : Finset V → R} {g : ℕ} {β δ : R}

private def lowIncrements (P : Finset V) (w : Finset V → R) (β : R) (T : Finset V) : Prop :=
  ∀ x ∈ T, x ∈ P → w (insert x (P \ T)) - w (P \ T) < β

omit [IsStrictOrderedRing R] in
private theorem lowIncrements_union (h : Loss U w) (hp : P ⊆ U) {T : Finset V}
    (s : lowIncrements P w β S) (t : lowIncrements P w β T) : lowIncrements P w β (S ∪ T) := by
  intro x hx xp
  have extend (A : Finset V) (sub : A ⊆ S ∪ T) (xa : x ∈ A) (ok : lowIncrements P w β A) :
      w (insert x (P \ (S ∪ T))) - w (P \ (S ∪ T)) < β :=
    (h.grow (sdiff_subset_sdiff (Subset.refl P) sub) (sdiff_subset.trans hp)
      (hp xp) (fun hm => (mem_sdiff.mp hm).2 xa)).trans_lt (ok x xa xp)
  exact (mem_union.mp hx).elim (fun hs => extend S subset_union_left hs s)
    (fun ht => extend T subset_union_right ht t)

private theorem charge (sub : S ⊆ P)
    (none : ∀ T ⊆ S, T.Nonempty → ¬ lowIncrements P w β T) :
    S.card * β ≤ w P - w (P \ S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases empty : S = ∅
    · simp [empty]
    have fail := none S (Subset.refl _) (nonempty_iff_ne_empty.mpr empty)
    unfold lowIncrements at fail
    push Not at fail
    obtain ⟨x, xs, xp, gain⟩ := fail
    have rem := ih _ (erase_ssubset xs) ((erase_subset _ _).trans sub)
      (fun T ht => none T (ht.trans (erase_subset _ _)))
    rw [sdiff_erase xp] at rem
    rw [← card_erase_add_one xs, Nat.cast_add, Nat.cast_one]
    linarith only [gain, rem]

/-- When every g-set in P has a witness in P, exact selection gives
one charge for each point beyond g, up to size 2g + 1. -/
theorem closed_cost (h : Loss U w) (hp : P ⊆ U)
    (lo : g ≤ P.card) (hi : P.card ≤ 2*g + 1) (inside : Witness P w g β) :
    (↑(P.card - g) : R) * β ≤ w P := by
  by_contra! small
  have pieces (S : Finset V) (sp : S ⊆ P)
      (sz : S.card = min (P.card - (P.card - g) + 1) (P.card - g)) :
      ∃ T ⊆ S, T.Nonempty ∧ lowIncrements P w β T := by
    by_contra! none
    have cost := charge sp none
    rw [show S.card = P.card - g by omega] at cost
    linarith only [cost, small, h.nonneg (show P \ S ⊆ U from sdiff_subset.trans hp)]
  obtain ⟨T, tp, ct, good⟩ := select_exact P (P.card-g) (by omega)
    (lowIncrements P w β) (by simp [lowIncrements]) (lowIncrements_union h hp) pieces
  obtain ⟨x, xp, out, cost⟩ := inside (P \ T) sdiff_subset
    (by rw [card_sdiff_of_subset tp]; omega)
  exact cost.not_gt (good x (by_contra fun e => out (mem_sdiff.mpr ⟨xp, e⟩)) xp)

/-- At each size up to 2g + 2, a block of g + 1 + k points can be
chosen to realize at least k charges. -/
theorem closed_block (h : Loss U w) (_hg : 0 < g) (hm : 2*g+2 ≤ U.card)
    (bad : Witness U w g β) :
    ∃ S ⊆ U, S.card = 2*g+2 ∧ ((g : R)+1)*β ≤ w S := by
  have series (k : ℕ) (bound : k ≤ g+1) :
      ∃ P ⊆ U, P.card = g+1+k ∧ (k : R)*β ≤ w P := by
    induction k with
    | zero =>
      obtain ⟨P, hp, size⟩ := exists_subset_card_eq (show g+1 ≤ U.card by omega)
      exact ⟨P, hp, size, by simpa using h.nonneg hp⟩
    | succ k ih =>
      obtain ⟨P, hp, size, previous⟩ := ih (by omega)
      have more : ∃ x ∈ U, x ∉ P ∧ (↑(k+1 : ℕ) : R)*β ≤ w (insert x P) := by
        by_cases inside : Witness P w g β
        · obtain ⟨x, hx, xp⟩ := exists_mem_notMem_of_card_lt_card
            (show P.card < U.card by omega)
          have paid := closed_cost h hp (by omega) (by omega) inside
          rw [show P.card - g = k+1 by omega] at paid
          exact ⟨x, hx, xp, paid.trans (h.mono (subset_insert _ _) (insert_subset hx hp))⟩
        unfold Witness at inside
        push Not at inside
        obtain ⟨Y, yp, cy, out⟩ := inside
        obtain ⟨x, hx, xy, cost⟩ := bad Y (yp.trans hp) cy
        have xp : x ∉ P := fun mem => cost.not_gt (out x mem xy)
        refine ⟨x, hx, xp, ?_⟩
        rw [Nat.cast_add, Nat.cast_one]
        linarith only [previous, cost.trans (h.grow yp hp hx xp)]
      obtain ⟨x, hx, xp, paid⟩ := more
      exact ⟨insert x P, insert_subset hx hp, by rw [card_insert_of_notMem xp]; omega, paid⟩
  obtain ⟨S, hs, size, paid⟩ := series (g+1) le_rfl
  rw [Nat.cast_add, Nat.cast_one] at paid
  exact ⟨S, hs, by omega, paid⟩

/-- Process the block first and use the residual rate on its complement. -/
theorem closed_lower (h : Loss U w) (hg : 0 < g) (hm : 3*g+2 ≤ U.card)
    (hd : 0 ≤ δ) (ha : δ ≤ β) (single : ∀ x ∈ U, w {x} ≤ δ)
    (bad : Witness U w g β) :
    ((g : R)+1)*β + ((U.card : R)-2*g-2)*min δ ((β-δ)/g) ≤ w U := by
  obtain ⟨S, hs, size, paid⟩ := closed_block h hg (by omega) bad
  let ρ := min δ ((β-δ)/g)
  have pos : (0 : R) < g := Nat.cast_pos.mpr hg
  have nonneg : 0 ≤ ρ := le_min hd (div_nonneg (sub_nonneg.mpr ha) pos.le)
  have rev : (g : R) * ρ + δ ≤ β := by
    rw [mul_comm, ← le_sub_iff_add_le]
    exact (le_div_iff₀ pos).mp (min_le_right _ _)
  have step : ((g : R) + 1) * ρ ≤ β := by
    rw [add_mul, one_mul]
    exact (add_le_add le_rfl (min_le_left _ _)).trans rev
  have rest := residual h hg (by omega) nonneg step rev single bad hs
    (by rw [card_sdiff_of_subset hs]; omega)
  rw [card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs), size,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at rest
  unfold ρ at rest
  linarith only [paid, rest]

end Stars.Smaller
