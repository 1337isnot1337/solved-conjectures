import Conjectures.GyarfasNearlyBipartite.Gates

/-!
# Splits at the four branch ports of a test

For each of the six tests at specified gates, retain an arbitrary admissible set of splits at its
four branch ports. The disk pairs of the test, attached at the copies that serve the specified
gates, always satisfy the interval inequalities. This file contains the search through these sets.
The runs are in the files `LocalSplitsA` to `LocalSplitsH`.
-/

namespace GyarfasNearlyBipartite

/-- The site with number `4 i + t` is the site `(i, 2 t + 3)`. -/
def siteOf (s : ℕ) : ℕ × ℕ := (s / 4, 2 * (s % 4) + 3)

/-- The numbers of all sites at the branch ports of test `q`. -/
def branchSites (q : ℕ) : List ℕ :=
  (gateTests.getD q []).flatMap fun e => [4 * e.1, 4 * e.1 + 1, 4 * e.1 + 2, 4 * e.1 + 3]

/-- The gate at port `i` in test `q`, or zero if `i` is not a branch port. -/
def gateAt (q i : ℕ) : ℕ :=
  List.rec 0 (fun e _ ih => bif Nat.beq e.1 i then e.2.1 else ih) (gateTests.getD q [])

/-- The disk pairs of test `q`, joining the copies at the specified gates. -/
def copyPairs (q : ℕ) (cuts : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (gatePairs.getD q []).map fun e =>
    (copyBefore cuts e.1 (gateAt q e.1), copyBefore cuts e.2 (gateAt q e.2))

/-- Apply `F` to all sublists, in reverse order and after `chosen`, whose pairs occur in the table of
admissible pairs. -/
def subsetWalk (F : List ℕ → Bool) (l : List ℕ) : List ℕ → Bool :=
  List.rec F (fun a _ ih chosen => ih chosen &&
    (bif chosen.all fun b => pairTable.testBit (44 * b + a) then ih (a :: chosen) else true)) l

/-- The test at the end of a branch of the search. -/
def localTest (q : ℕ) (chosen : List ℕ) : Bool :=
  forcePairs (chosen.reverse.map siteOf) fun cuts => fastTest cuts (copyPairs q cuts)

theorem subsetWalk_sound (F : List ℕ → Bool) : ∀ (l chosen : List ℕ),
    subsetWalk F l chosen = true → ∀ s : List ℕ, s.Sublist l →
      (∀ a ∈ s, ∀ b ∈ chosen, pairTable.testBit (44 * b + a) = true) →
      s.Pairwise (fun a b => pairTable.testBit (44 * a + b) = true) →
      F (s.reverse ++ chosen) = true := by
  intro l
  induction l with
  | nil => intro chosen h s hs _ _; rw [List.sublist_nil.1 hs]; exact h
  | cons a l ih =>
    intro chosen h s hs h1 h2
    have h : (subsetWalk F l chosen && (bif chosen.all fun b => pairTable.testBit (44 * b + a)
      then subsetWalk F l (a :: chosen) else true)) = true := h
    rw [Bool.and_eq_true] at h
    cases hs with
    | cons _ hs => exact ih chosen h.1 s hs h1 h2
    | @cons_cons s _ _ hs =>
      rw [List.pairwise_cons] at h2
      have hall : (chosen.all fun b => pairTable.testBit (44 * b + a)) = true :=
        List.all_eq_true.2 (h1 a (List.mem_cons_self ..))
      have h3 := h.2
      rw [hall, Bool.cond_true] at h3
      rw [List.reverse_cons, List.append_assoc]
      refine ih (a :: chosen) h3 s hs (fun x hx b hb => ?_) h2.2
      rcases List.mem_cons.1 hb with rfl | hb
      · exact h2.1 x hx
      · exact h1 x (List.mem_cons_of_mem _ hx) b hb

/-- Divide the search at the first site. -/
theorem subsetWalk_cons {F : List ℕ → Bool} {a : ℕ} {l chosen : List ℕ}
    (h1 : subsetWalk F l chosen = true) (h2 : subsetWalk F l (a :: chosen) = true) :
    subsetWalk F (a :: l) chosen = true := by
  change (subsetWalk F l chosen && (bif chosen.all fun b => pairTable.testBit (44 * b + a)
      then subsetWalk F l (a :: chosen) else true)) = true
  rw [h1, h2, Bool.true_and, Bool.cond_self]

/-- Skip the first site if it conflicts with a chosen one. -/
theorem subsetWalk_skip {F : List ℕ → Bool} {a : ℕ} {l chosen : List ℕ}
    (h : (chosen.all fun b => pairTable.testBit (44 * b + a)) = false)
    (h1 : subsetWalk F l chosen = true) : subsetWalk F (a :: l) chosen = true := by
  change (subsetWalk F l chosen && (bif chosen.all fun b => pairTable.testBit (44 * b + a)
      then subsetWalk F l (a :: chosen) else true)) = true
  rw [h1, h, Bool.true_and, Bool.cond_false]

theorem branchSites_lt : ∀ q < 6, ∀ s ∈ branchSites q, s < 44 := by decide

theorem branchSites_nodup : ∀ q < 6, (branchSites q).Nodup := by decide

/-- If the run for test `q` succeeds, then all admissible sets of splits at its branch ports leave
the pairs of the test linked in the sense of the interval inequalities. -/
theorem linked_of_subsetWalk {q : ℕ} (hq : q < 6)
    (h : subsetWalk (localTest q) (branchSites q) [] = true) (s : List ℕ)
    (hs : s.Sublist (branchSites q)) (hp : s.Pairwise fun a b => pairOK (siteOf a) (siteOf b) = true) :
    Linked (s.map siteOf) (copyPairs q (s.map siteOf)) := by
  have hlt : ∀ a ∈ s, a < 44 := fun a ha => branchSites_lt q hq a (hs.subset ha)
  have hnd : s.Nodup := hs.nodup (branchSites_nodup q hq)
  have hp2 : s.Pairwise fun a b => pairTable.testBit (44 * a + b) = true := by
    refine (hp.and hnd).imp_of_mem fun {a b} ha hb hab => ?_
    have ha := hlt a ha
    have hb := hlt b hb
    have := pairTable_sound (a / 4) (by omega) (a % 4) (by omega) (b / 4) (by omega) (b % 4)
      (by omega) hab.1 fun e => hab.2 (by
        have h1 := (Prod.ext_iff.1 e).1
        have h2 := (Prod.ext_iff.1 e).2
        dsimp only at h1 h2
        omega)
    rwa [Nat.div_add_mod, Nat.div_add_mod] at this
  have := subsetWalk_sound _ _ _ h s hs (fun _ _ _ hb => absurd hb List.not_mem_nil) hp2
  rw [List.append_nil, localTest, List.reverse_reverse, forcePairs_eq] at this
  exact linked_of_fastTest this

end GyarfasNearlyBipartite
