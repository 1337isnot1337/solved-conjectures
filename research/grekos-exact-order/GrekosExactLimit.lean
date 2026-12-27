import GrekosExactDefs

/-!
# From finite extensions to infinitely many marked deletions

In each round add a new mark and then visit all marks, including the new
one. Agreement through the earlier cutoff makes each omission at order 2h−2
permanent. The extension properties are explicit hypotheses.
-/

open scoped Pointwise

namespace GrekosExact

/-- Every summand in a representation of n over the naturals is at most n. -/
theorem prefix_sums {A B : Set ℕ} {k n : ℕ} (same : ∀ x ≤ n, x ∈ A ↔ x ∈ B) :
    n ∈ k • A ↔ n ∈ k • B := by
  rw [← rep_iff_mem, ← rep_iff_mem]
  exact exists_congr fun x => and_congr_left fun sum =>
    forall_congr' fun i => same _ (sum ▸ Finset.single_le_sum
      (f := x) (fun j _ => Nat.zero_le _) (Finset.mem_univ i))

private theorem prefix_delete {A B : Set ℕ} {k n b : ℕ} (same : ∀ x ≤ n, x ∈ A ↔ x ∈ B) :
    n ∈ k • (A \ {b}) ↔ n ∈ k • (B \ {b}) :=
  prefix_sums fun x hx => and_congr_left' (same x hx)

variable {h : ℕ}

private def initial (hh : 3 ≤ h) : Stage h where
  A := Set.univ
  R := 1
  C := ∅
  low := le_rfl
  zero := Set.mem_univ _
  one := Set.mem_univ _
  marks := by simp
  protect := by simp
  full := Set.nsmul_univ (by omega)
  tail := by
    refine ⟨1, Set.univ, ⟨by decide, Set.mem_univ _, fun _ _ _ => Iff.rfl, ?_⟩,
      fun _ _ => Iff.rfl⟩
    intro y
    exact ⟨fun _ => 0, fun _ => Set.mem_univ _, Nat.modEq_one⟩

private def Missing (r b : ℕ) (s : Stage h) : Prop :=
  ∃ N > r, N ≤ s.R ∧ N ∉ (2*h-2) • (s.A \ {b})

/-- Visit the finite set F in any order. A new gap is chosen past
the cutoff that already protects all earlier gaps in this visit. -/
private theorem visit (gap : GapExtension h) (s : Stage h) (F : Finset ℕ) (sub : F ⊆ s.C) :
    ∃ t : Stage h, s.Agrees t ∧ s.R ≤ t.R ∧ t.C = s.C ∧ ∀ b ∈ F, Missing s.R b t := by
  induction F using Finset.induction_on with
  | empty => exact ⟨s, fun _ _ => Iff.rfl, le_rfl, rfl, by simp⟩
  | @insert b F _ ih =>
    obtain ⟨hb, subF⟩ := Finset.insert_subset_iff.mp sub
    obtain ⟨t, st, le, marks, old⟩ := ih subF
    obtain ⟨u, tu, eq, N, gt, up, miss⟩ := gap t b (by rwa [marks])
    refine ⟨u, fun x hx => (st x hx).trans (tu x (hx.trans le)),
      le.trans (gt.le.trans up), eq.trans marks, ?_⟩
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | prev
    · exact ⟨N, le.trans_lt gt, up, miss⟩
    obtain ⟨M, low, high, absent⟩ := old c prev
    refine ⟨M, low, high.trans (gt.le.trans up), fun mem => absent ?_⟩
    exact (prefix_delete (fun x hx => tu x (hx.trans high))).mpr mem

private structure Round (s t : Stage h) : Prop where
  fixed : s.Agrees t
  higher : s.R < t.R
  keep : s.C ⊆ t.C
  fresh : ∃ b ∈ t.C, s.R < b
  gaps : ∀ b ∈ t.C, Missing s.R b t

private theorem round_exists (mark : MarkExtension h) (gap : GapExtension h) (s : Stage h) :
    ∃ t, Round s t := by
  obtain ⟨v, sv, b, high, ins⟩ := mark s
  have bv : b ∈ v.C := by rw [ins]; exact Finset.mem_insert_self _ _
  have up := high.trans_le (v.marks b bv).2.2
  obtain ⟨t, vt, le, eq, gaps⟩ := visit gap v v.C (Finset.Subset.refl _)
  refine ⟨t, fun x hx => (sv x hx).trans (vt x (hx.trans up.le)), up.trans_le le,
    by rw [eq, ins]; exact Finset.subset_insert _ _, ⟨b, by rwa [eq], high⟩, ?_⟩
  intro c hc
  obtain ⟨N, gt, bound, miss⟩ := gaps c (by rwa [eq] at hc)
  exact ⟨N, up.trans gt, bound, miss⟩

private theorem preserved {f : ℕ → Stage h} (step : ∀ n, Round (f n) (f (n+1)))
    {i j : ℕ} (le : i ≤ j) :
    (f i).Agrees (f j) ∧ (f i).R ≤ (f j).R ∧ (f i).C ⊆ (f j).C := by
  induction j, le using Nat.le_induction with
  | base => exact ⟨fun _ _ => Iff.rfl, le_rfl, Finset.Subset.refl _⟩
  | succ j _ ih =>
    exact ⟨fun x hx => (ih.1 x hx).trans ((step j).fixed x (hx.trans ih.2.1)),
      ih.2.1.trans (step j).higher.le, ih.2.2.trans (step j).keep⟩

/-- The diagonal set retains the protected marks as well as their gaps.
The nth round already fixes every decision through n. -/
theorem protected_limit (hh : 3 ≤ h) (mark : MarkExtension h) (gap : GapExtension h) :
    ∃ A : Set ℕ, 0 ∈ A ∧ 1 ∈ A ∧ h • A = Set.univ ∧
      {b : ℕ | b ∈ A ∧ 1 < b ∧ Protected h A b ∧ ((2*h-2) • (A \ {b}))ᶜ.Infinite}.Infinite := by
  choose next valid using round_exists mark gap
  let f : ℕ → Stage h := Nat.rec (initial hh) (fun _ s => next s)
  have step (i : ℕ) : Round (f i) (f (i+1)) := valid (f i)
  have high (i : ℕ) : i ≤ (f i).R := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact ih.trans_lt (step i).higher
  let A := {x : ℕ | x ∈ (f x).A}
  have fixed (i x : ℕ) (hx : x ≤ (f i).R) : x ∈ A ↔ x ∈ (f i).A := by
    rcases le_total x i with le | le
    · exact (preserved step le).1 x (high x)
    exact ((preserved step le).1 x hx).symm
  refine ⟨A, (f 0).zero, (f 1).one, Set.eq_univ_of_forall ?_, ?_⟩
  · intro n
    apply (prefix_sums (fun x hx => fixed n x (hx.trans (high n)))).mpr
    rw [(f n).full]
    exact Set.mem_univ _
  apply Set.infinite_of_forall_exists_gt
  intro r
  obtain ⟨b, hb, gt⟩ := (step r).fresh
  obtain ⟨mem, big, bound⟩ := (f (r+1)).marks b hb
  refine ⟨b, ⟨(fixed (r+1) b bound).mpr mem, big, ?_, ?_⟩, (high r).trans_lt gt⟩
  · intro x hx sum
    let j := max (r+1) (b+x)
    have up : b + x ≤ (f j).R := (le_max_right _ _).trans (high j)
    have marked : b ∈ (f j).C := (preserved step (le_max_left _ _)).2.2 hb
    have hxj : x ∈ (h-2) • (f j).A :=
      (prefix_sums fun y hy => fixed j y (hy.trans ((Nat.le_add_left x b).trans up))).mp hx
    apply (f j).protect b marked x hxj
    exact (prefix_delete fun y hy => fixed j y (hy.trans up)).mp sum
  apply Set.infinite_of_forall_exists_gt
  intro L
  let i := max r L
  have marked : b ∈ (f (i+1)).C :=
    (preserved step (Nat.succ_le_succ (le_max_left r L))).2.2 hb
  obtain ⟨N, past, up, miss⟩ := (step i).gaps b marked
  refine ⟨N, fun h => miss ?_, ((le_max_right r L).trans (high i)).trans_lt past⟩
  exact (prefix_delete fun x hx => fixed (i+1) x (hx.trans up)).mp h

/-- One new-mark extension and one single-deletion gap extension at
every stage suffice for the order-h witness. -/
theorem limit (hh : 3 ≤ h) (mark : MarkExtension h) (gap : GapExtension h) : Witness h := by
  obtain ⟨A, _, _, full, many⟩ := protected_limit hh mark gap
  exact ⟨A, full, many.mono fun _ h => ⟨h.1, h.2.2.2⟩⟩

end GrekosExact
