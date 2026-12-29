import StarSplitOrder

/-!
# Tests forced by a safe suffix

Use the order from the two-split argument in trailing.md. Extensions
of the safe suffix by individual points rule out those points as targets.
-/

namespace Stars.Extras
open Finset
open Stars.Nested

variable {r n a b g A D : ℕ} {d : ℕ → ℕ} {R : Finset (Fin r → Fin n)}
  {S Z I Y : Finset (Fin r)}

theorem forced_costs (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : a < b)
    (active : ∀ k, k ∈ [a,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (obs : Obstructing R d) (size : Sᶜ.card = b)
    (good : safe R (d a * d b) S)
    (grow : ∀ y ∈ Y, safe R (d a * d b) (insert y S)) :
    Forces R a (d a) Sᶜ Y := by
  intro P sub card
  have bd := Nat.le_mul_of_pos_left (d b) ((active a).mp (by simp)).2.2.le
  have small : safe R (d b) S := fun y hy => bd.trans_lt (good y hy)
  obtain ⟨y,mem,limit⟩ | ⟨y,ys,limit⟩ := two_costs pos ab active obs size small P sub card
  swap
  · exact False.elim ((good y ys).not_ge ((peak_mono R sub y).trans limit))
  have yp := (mem_sdiff.mp mem).2
  refine ⟨y,mem,?_,limit⟩
  intro hy
  have inc : P ⊆ (insert y S)ᶜ := by
    rw [compl_insert]
    exact fun z h => mem_erase.mpr ⟨fun eq => yp (eq ▸ h), sub h⟩
  exact (grow _ hy _ (mem_insert_self _ _)).not_ge ((peak_mono R inc y).trans
    (limit.trans (Nat.le_mul_of_pos_right _ ((active b).mp (by simp)).2.2.le)))

/-- Apply ordinary selection on Z at the smaller threshold A. The free
set obtained uses only the other coordinates of Z for conditioning. -/
theorem forced_set (size : Z.card = a+g) (force : Forces R a A Z Y) :
    ∃ T ⊆ Z, T.card = min (a+1) g ∧
      ∀ W ⊆ T, W.Nonempty → ∃ x ∈ W, peak R (Z \ W) x ≤ A := by
  let Good (U : Finset (Fin r)) := ∀ x ∈ U, A < peak R (Z \ U) x
  have join {U V} (u : Good U) (v : Good V) : Good (U ∪ V) := by
    intro x hx
    rcases mem_union.mp hx with left | right
    · exact (u x left).trans_le (peak_mono R
        (sdiff_subset_sdiff (Subset.refl Z) subset_union_left) x)
    exact (v x right).trans_le (peak_mono R
      (sdiff_subset_sdiff (Subset.refl Z) subset_union_right) x)
  by_contra! fail
  obtain ⟨U, sub, count, good⟩ := select_exact Z g (by omega) Good (by simp [Good]) join
    (fun T h n => fail T h (by omega))
  obtain ⟨x,hx,_,cost⟩ := force (Z \ U) sdiff_subset (by rw [card_sdiff_of_subset sub]; omega)
  have mem : x ∈ U := by
    obtain ⟨xz,away⟩ := mem_sdiff.mp hx
    exact by_contra fun xu => away (mem_sdiff.mpr ⟨xz,xu⟩)
  exact (good _ mem).not_ge cost

/-- Adjoining the forced set to I outside Z preserves freeness at D.
This lets maximality of I replace a separate small-intersection count. -/
theorem forced_union {T : Finset (Fin r)} (sub : T ⊆ Z) (ad : A ≤ D)
    (localFree : ∀ W ⊆ T, W.Nonempty → ∃ x ∈ W, peak R (Z \ W) x ≤ A)
    (free : ∀ W ⊆ I, W.Nonempty → ¬ safe R D W) :
    ∀ W ⊆ (I \ Z) ∪ T, W.Nonempty → ¬ safe R D W := by
  intro W inc ne good
  by_cases meets : (W ∩ Z).Nonempty
  · have inside : W ∩ Z ⊆ T := by
      intro x hx
      obtain ⟨xw, xz⟩ := mem_inter.mp hx
      exact (mem_union.mp (inc xw)).resolve_left (fun h => (mem_sdiff.mp h).2 xz)
    obtain ⟨x, hx, cost⟩ := localFree _ inside meets
    have known : Z \ (W ∩ Z) ⊆ Wᶜ := by
      intro y hy
      obtain ⟨yz, away⟩ := mem_sdiff.mp hy
      exact mem_compl.mpr fun yw => away (mem_inter.mpr ⟨yw,yz⟩)
    exact (good _ (mem_inter.mp hx).1).not_ge ((peak_mono R known x).trans (cost.trans ad))
  apply free _ _ ne good
  intro x hx
  exact (mem_sdiff.mp ((mem_union.mp (inc hx)).resolve_right
    (fun h => meets ⟨x,mem_inter.mpr ⟨hx,sub h⟩⟩))).1

end Stars.Extras
