import GrekosDensityExpand
import GrekosDensityThin
import GrekosDensityGrid
import GrekosDensityShifts
import GrekosDensityGain

/-! Each round expands the common set of labels, then pays for two
insertions and two reflections. The absence of a free line forces the
growth to exceed the number of labels after 2L rounds. -/

namespace GrekosDensity
open GrekosOrderGrowth.Uniform GrekosGroupOrders

variable {H : Type*} [AddCommGroup H] [DecidableEq H]
    {m n : ℕ} {T A : Set H} {pool : Finset H} {S : Fin n → Finset H}

/-- Select the same label set at many tuples and prescribe one predecessor
for every label of its closed neighborhood. -/
private theorem one_round {j : ℕ} {q : Quota}
    (hm : 2 ≤ m) (hyp : Hyp T A m pool) (moves : Moves pool A m S)
    (I K : Finset (Fin n)) (f : Row H n → H) (hi : I.card = P m) (hk : K.card = P m)
    (hp : Positive I (fun t (_ : Grid m) => f t))
    (hn : Positive K (fun t (_ : Grid m) => -f t))
    (a : Fin (d m) → H) (ha : Function.Injective a) (haC : ∀ i, Bad T A m (a i))
    (hag : ∀ i, a i ∈ guardSet pool S)
    (e : H) (he : e ∈ A) (hne : ∀ i, e ≠ a i)
    (hj : j+2 ≤ J m)
    (act : Active pool A m S j q (fun t w => f t + gval m a e w)) :
    Active pool A m S (j+2) (cycleQ m q) (fun t w => f t + gval m a e w) := by
  obtain ⟨W, _, ⟨y, hy⟩, relabel⟩ := thin hm f (gval m a e) act
  have large := grid_expansion hm hyp a ha haC hag e he hne y W hy
  -- Identity choices on unused labels keep the offset formula global.
  have choices (w : Grid m) :
      ∃ (x : Grid m) (v v' : H), (w ∈ neighbors W → x ∈ W) ∧ v ∈ A ∧ v' ∈ A ∧
        gval m a e x - v + v' = gval m a e w := by
    by_cases hw : w ∈ neighbors W
    · obtain ⟨x,hx,v,hv,v',hv',heq⟩ :=
        offset_move a (fun i => (haC i).1) e he W w hw
      exact ⟨x,v,v',fun _ => hx,hv,hv',heq.symm⟩
    · exact ⟨w,e,e,fun h => False.elim (hw h),he,he,sub_add_cancel _ _⟩
  choose τ v v' hτ hv hv' heq using choices
  have h := expand hm moves I K f hi hk hp hn (fun w => gval m a e (τ w))
    v v' hv hv' (by omega) (relabel τ hτ large)
  simpa only [heq, Nat.add_assoc] using h

/-- A grid in an array with both signs available contradicts the pool hypothesis. -/
theorem rounds_contradiction (hm : 2 ≤ m) (hyp : Hyp T A m pool)
    (moves : Moves pool A m S) (I K : Finset (Fin n)) (f : Row H n → H)
    (hi : I.card = P m) (hk : K.card = P m)
    (hp : Positive I (fun t (_ : Grid m) => f t))
    (hn : Positive K (fun t (_ : Grid m) => -f t))
    (a : Fin (d m) → H) (ha : Function.Injective a) (haC : ∀ i, Bad T A m (a i))
    (hag : ∀ i, a i ∈ guardSet pool S)
    (e : H) (he : e ∈ A) (hne : ∀ i, e ≠ a i)
    (act : Active pool A m S (warm m) (seed m 0) (fun t _ => f t)) : False := by
  have reached (j : ℕ) (hj : j ≤ cycles m) :
      Active pool A m S (warm m + L m + j*2) (after m j)
        (fun t w => f t + gval m a e w) := by
    induction j with
    | zero =>
      rw [zero_mul, Nat.add_zero, after_zero]
      have hd : 0 < d m := Nat.mul_pos (by omega) (by omega)
      have inf : T.Infinite := (haC ⟨0, hd⟩).2.mono Set.sdiff_subset
      exact attach_offsets hm hyp inf moves I f hi hp act (gval m a e)
    | succ j ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, after_succ]
      apply one_round hm hyp moves I K f hi hk hp hn a ha haC hag e he hne _
        (ih (by omega))
      unfold cycles at hj
      unfold J
      omega
  obtain ⟨_, U, M, _, hU, hM, _⟩ := reached (cycles m) le_rfl
  have hN : 0 < N m := Nat.pow_pos (Nat.pow_pos (by decide : 0 < (2 : ℕ)))
  obtain ⟨t,ht⟩ : U.Nonempty := Finset.card_pos.mp
    (Nat.pos_of_mul_pos_left (lt_of_lt_of_le (Nat.pow_pos hN) hU))
  have hcard := (Finset.card_le_univ (M t)).trans_eq (card_grid m)
  exact (strict_gain hm).not_ge ((hM t ht).2.trans (Nat.mul_le_mul_left _ hcard))

end GrekosDensity
