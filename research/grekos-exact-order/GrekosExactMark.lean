import Conjectures.GrekosOrderGrowth.Cyclic
import Conjectures.GrekosGrowthMark
import GrekosExactBands
import GrekosExactCover
import GrekosExactIsolation

/-!
# Extending a stage by one protected mark

Use the Haight–Ruzsa alphabet from `GrekosOrderGrowth.cyclic` and the
threshold and periodic lift from `GrekosGrowthMark` and `GrekosGrowthLift`.
The new mark is already in the original periodic tail. Restricting the
other elements by the digit condition preserves every earlier protection.
-/

open scoped Pointwise
open GrekosOrderGrowth GrekosOrderGrowth.Block Finset

namespace GrekosExact

variable {h : ℕ}

private theorem protect_subset {A D : Set ℕ} {c : ℕ} (sub : D ⊆ A)
    (old : Protected h A c) : Protected h D c := by
  intro u hu bad
  exact old u (Set.nsmul_subset_nsmul_left sub hu)
    (Set.nsmul_subset_nsmul_left (Set.sdiff_subset_sdiff_left sub) bad)

/-- Old representations survive below X. The lifted tail covers everything else. -/
private theorem mark_full (s : Stage h) {A Q : Set ℕ} {X : ℕ}
    (keep : ∀ x < X, x ∈ s.A → x ∈ A)
    (after : ∀ x > s.R, x ∈ Q → x ∈ A)
    (cover : ∀ n ≥ X, Rep {x | s.R < x ∧ x ∈ Q} h n) :
    h • A = Set.univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro n
  apply rep_iff_mem.mp
  by_cases small : n < X
  · obtain ⟨x, hx, eq⟩ := rep_iff_mem.mpr (Set.eq_univ_iff_forall.mp s.full n)
    refine ⟨x, fun i => keep _ ?_ (hx i), eq⟩
    have le : x i ≤ n :=
      (single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq eq
    exact le.trans_lt small
  obtain ⟨x, hx, eq⟩ := cover n (le_of_not_gt small)
  exact ⟨x, fun i => after _ (hx i).1 (hx i).2, eq⟩

/-- Extend the fixed prefix through a fresh mark with a digit band for each possible
multiplicity from 1 through h−1. -/
theorem mark_extension (hh : 3 ≤ h) : MarkExtension h := by
  intro s
  obtain ⟨d, P, op, tail⟩ := s.tail
  obtain ⟨X, hd, high, wide⟩ := threshold op.pos (by omega : 1 ≤ h) s.R
  have xp : 0 < X := Nat.zero_lt_of_lt high
  obtain ⟨M, large, B, lt, zero, full, avoid⟩ := cyclic (h+1) (by omega)
  have ab : Alphabet (h+1) M B := ⟨large, lt, zero, full, avoid⟩
  obtain ⟨b, bx, div, digits⟩ := exists_bands hh xp ab
  have br : s.R < b := high.trans_le bx
  have old : b ∈ s.A := (tail b br).mpr
    ((op.periodic b 0 (Nat.modEq_zero_iff_dvd.mpr (hd.trans div))).mpr op.zero)
  let L := (h-1)*(4*h)
  let A : Set ℕ := insert b {x | x ∈ s.A ∧ (bad X M B L x).card ≤ 2}
  have member : b ∈ A := Set.mem_insert _ _
  have sub : A ⊆ s.A := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | h
    · exact old
    exact h.1
  have keep (x) (hx : x < X) (ha : x ∈ s.A) : x ∈ A :=
    Set.mem_insert_iff.mpr (.inr ⟨ha, by simp [bad_small ab hx]⟩)
  have after (x) (hx : s.R < x) (h : x ∈ ordinary P X M B L) : x ∈ A :=
    Set.mem_insert_iff.mpr (.inr ⟨(tail x hx).mpr h.1, h.2⟩)
  have den := mark_full s keep after (fun _ hn => cover_exact op hh hd high wide.le ab L hn)
  have last : OrdinaryTail h A b := by
    refine ⟨_, _, ordinary_full op (by omega) xp hd ab L, ?_⟩
    intro x hx
    constructor
    · intro h
      have reg := (Set.mem_insert_iff.mp h).resolve_left hx.ne'
      exact ⟨(tail x (br.trans hx)).mp reg.1, reg.2⟩
    · exact after x (br.trans hx)
  have new : Protected h A b := isolation hh ab digits
    (fun _ h ne => ((Set.mem_insert_iff.mp h).resolve_left ne).2)
  have gt := s.low.trans_lt br
  have marks : ∀ c ∈ insert b s.C, c ∈ A ∧ 1 < c ∧ c ≤ b := by
    intro c hc
    rcases mem_insert.mp hc with rfl | h
    · exact ⟨member, gt, le_rfl⟩
    obtain ⟨mem, big, le⟩ := s.marks c h
    exact ⟨keep c (le.trans_lt high) mem, big, le.trans br.le⟩
  have isolate : ∀ c ∈ insert b s.C, Protected h A c := by
    intro c hc
    rcases mem_insert.mp hc with rfl | h
    · exact new
    exact protect_subset sub (s.protect c h)
  let t : Stage h := ⟨A, b, insert b s.C, gt.le, keep 0 xp s.zero,
    keep 1 (s.low.trans_lt high) s.one, marks, isolate, den, last⟩
  exact ⟨t, fun x hx => ⟨keep x (hx.trans_lt high), fun h => sub h⟩, b, br, rfl⟩

end GrekosExact
