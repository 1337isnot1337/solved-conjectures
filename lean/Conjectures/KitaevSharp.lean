import Conjectures.KitaevEvenOrder
import Conjectures.KitaevAdmissible
import Conjectures.KitaevIsolated

/-! When the order is odd, deletions have even order and preserve the
desired multiplicity. Otherwise the matching and the single remaining
good tour give the input to reverse restoration. -/

namespace KitaevTours
open Finset Surplus
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {w : List V}

theorem Represents.all_deletions (hw : Represents G w) (hn : 4 ≤ Fintype.card V)
    (odd : Fintype.card V % 2 = 1) : Deletions G (Fintype.card V / 2) := by
  intro x
  have size : Fintype.card {v : V // v ≠ x} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl (fun v => v = x)]
    simp
  obtain ⟨_,rep⟩ := hw.delete x
  obtain ⟨out,copies,h⟩ := rep.even_order (by omega) (by omega)
  refine ⟨out,?_,h⟩
  intro z
  have eq : Fintype.card {v : V // v ≠ x} / 2 = Fintype.card V / 2 := by omega
  refine Eq.trans ?_ ((copies z).trans eq)
  simp only [List.count_eq_countP]
  refine congrArg (fun p => List.countP p out) ?_
  funext y
  change (y.val == z.val) = decide (y = z)
  exact Bool.eq_iff_iff.mpr (by simp [Subtype.ext_iff])

theorem Represents.odd_order (hw : Represents G w) (hn : 4 ≤ Fintype.card V)
    (odd : Fintype.card V % 2 = 1) : WithinBound G := by
  let D := hw.orientation
  obtain ⟨X,Y,opt,run,result⟩ := reduction D
  rcases (hw.all_deletions hn odd).reduce hn opt.independent with done|⟨degree,twins⟩
  · exact done
  obtain ⟨W,H,f⟩ := run.frontier opt
  have finish (part : Remainder H D.costs (span G Y)) : WithinBound G :=
    f.earlier.restore_all hn degree twins (f.earlier.odd odd (f.complete part))
  cases result with
  | matched size pairs =>
    exact finish (f.matching run.terminal.toStage Subset.rfl size pairs)
  | sources lo hi ad => exact admissible_finish opt run hn odd degree lo hi ad f.portions
  | odd _ tour => exact finish (.of_covered (tour.mono f.cross))
  | even size drop =>
    obtain ⟨_,_,pending,part⟩ := f.last_two run.terminal.toStage size drop
    exact pending.restore_all hn degree twins (pending.odd odd part)
  | large size order =>
    have ne := card_pos.mp (show 0 < Y.card by omega)
    have deg := degree_bound degree run.subset ne
    exact Last.large_surplus order run.terminal.toStage.disjoint
      (card_pos.mp (by omega)) size f.portions

/-- Every represented graph on at least four vertices admits a word
in which each letter occurs exactly half the order rounded down. -/
theorem Represents.half_order (hw : Represents G w) (hn : 4 ≤ Fintype.card V) :
    ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out := by
  rcases Nat.mod_two_eq_zero_or_one (Fintype.card V) with even|odd
  · exact hw.even_order hn even
  exact hw.odd_order hn odd

end
end KitaevTours
