import GrekosVerifyLocal
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Bounded refutations for tests on binary words

Tests have natural-number ranks. A probe may inspect a bounded set of
coordinates of every word. Once lower ranks hold, an exact test is
equivalent to passing all its probes. Only the exact test must be
invariant under permutations within each header class. In particular
the pin data requested by a probe may depend on the assignment.

A failed candidate has a bounded refutation at the decoding stage, at
the header comparison or at one exact test. In the last case all the
probes witnessing failure fit on a single joint window.
-/

namespace GrekosVerify

open GrekosBinary

/-- A test family with possibly different probe types at each test. -/
structure Tests (ι : Type*) (k : ℕ) where
  Index : Type
  Probe : Index → Type
  rank : Index → ℕ
  require : Index → (Fin k → ι → Bool) → Prop
  need : (j : Index) → Probe j → Finset ι
  pass : (j : Index) → (q : Probe j) → (Fin k → need j q → Bool) → Prop

variable {ι : Type*} {k b : ℕ} {H : Finset ι} {h : Fin k → H → Bool}
  {f : Finset ι → ℕ} {V : Tests ι k}

/-- The quantitative bound is per probe. Semantic hypotheses need
only hold on words meeting all the tests of lower rank. -/
structure Valid (V : Tests ι k) (h : Fin k → H → Bool) (b : ℕ) : Prop where
  bounded : ∀ j q, (V.need j q).card ≤ b
  stable : ∀ (j : V.Index) (x : Fin k → ι → Bool), bits H ∘ x = h →
    (∀ i, V.rank i < V.rank j → V.require i x) →
    ∀ σ : Equiv.Perm (Fin k), h ∘ σ = h → (V.require j (x ∘ σ) ↔ V.require j x)
  test : ∀ (j : V.Index) (x : Fin k → ι → Bool), bits H ∘ x = h →
    (∀ i, V.rank i < V.rank j → V.require i x) →
    (V.require j x ↔ ∀ q, V.pass j q (bits (V.need j q) ∘ x))

/-- A single matching of full words works for every test. -/
def Candidate (V : Tests ι k) (h : Fin k → H → Bool) (f : Finset ι → ℕ) : Prop :=
  ∃ x : Fin k → ι → Bool, bits H ∘ x = h ∧
    (∀ T : Finset ι, T.card ≤ k → reading (bag x) T = f T) ∧
    ∀ j, V.require j x

/-- A local obstruction uses readings of degree at most k. For a failed
test it lists at most k! probes, whose union with the header fits in S.
On this single window every compatible assignment fails a listed probe. -/
def Refuted (V : Tests ι k) (h : Fin k → H → Bool) (f : Finset ι → ℕ)
    (b : ℕ) : Prop :=
  (∃ S : Finset ι, S.card ≤ 2*k-1 ∧ ¬ ∃ U, Measured f k S U) ∨
  ¬ Measured f k H (bag h) ∨
  ∃ (j : V.Index) (q : Equiv.Perm (Fin k) → V.Probe j)
    (S : Finset ι) (inside : H ⊆ S),
    S.card ≤ H.card + k.factorial * b ∧
    ∃ useBits : ∀ σ, V.need j (q σ) ⊆ S,
      ∀ y : Fin k → S → Bool, Measured f k S (bag y) → narrow inside ∘ y = h →
        ∃ σ, ¬ V.pass j (q σ) (narrow (useBits σ) ∘ y)

private theorem least_bad {x : Fin k → ι → Bool} (bad : ¬ ∀ j, V.require j x) :
    ∃ j, ¬ V.require j x ∧ ∀ i, V.rank i < V.rank j → V.require i x := by
  classical
  obtain ⟨i, hi⟩ := not_forall.mp bad
  have someRank : ∃ r : ℕ, ∃ j, V.rank j = r ∧ ¬ V.require j x := ⟨_, i, rfl, hi⟩
  obtain ⟨j, rj, hj⟩ := Nat.find_spec someRank
  refine ⟨j, hj, ?_⟩
  intro i lt
  by_contra fail
  rw [rj] at lt
  exact (Nat.find_min someRank lt) ⟨i, rfl, fail⟩

-- All matchings fail the same exact test, though their witnesses may
-- use different coordinates. For permutations that change a header
-- reuse the witness for the original matching.
private theorem probes {j : V.Index} {x : Fin k → ι → Bool}
    (valid : Valid V h b) (headers : bits H ∘ x = h) (bad : ¬ V.require j x)
    (lower : ∀ i, V.rank i < V.rank j → V.require i x) :
    ∃ q : Equiv.Perm (Fin k) → V.Probe j,
      ∀ σ : Equiv.Perm (Fin k), h ∘ σ = h →
        ¬ V.pass j (q σ) (bits (V.need j (q σ)) ∘ (x ∘ σ)) := by
  classical
  obtain ⟨q0, _⟩ := not_forall.mp (mt (valid.test j x headers lower).mpr bad)
  have pick (σ : Equiv.Perm (Fin k)) :
      ∃ q, h ∘ σ = h → ¬ V.pass j q (bits (V.need j q) ∘ (x ∘ σ)) := by
    by_cases e : h ∘ σ = h
    · have hdr : bits H ∘ (x ∘ σ) = h := by rw [← Function.comp_assoc, headers, e]
      have lo (i) (lt : V.rank i < V.rank j) : V.require i (x ∘ σ) :=
        (valid.stable i x headers (fun t ht => lower t (lt_trans ht lt)) σ e).mpr (lower i lt)
      have fail := mt (valid.stable j x headers lower σ e).mp bad
      obtain ⟨q, hq⟩ := not_forall.mp (mt (valid.test j _ hdr lo).mpr fail)
      exact ⟨q, fun _ => hq⟩
    · exact ⟨q0, fun e' => False.elim (e e')⟩
  exact Classical.axiomOfChoice pick

private theorem bundle (valid : Valid V h b) {j : V.Index}
    (q : Equiv.Perm (Fin k) → V.Probe j) :
    ∃ S : Finset ι, H ⊆ S ∧ S.card ≤ H.card + k.factorial * b ∧
      ∀ σ, V.need j (q σ) ⊆ S := by
  classical
  let P : Finset (Equiv.Perm (Fin k)) := Finset.univ
  let U := P.biUnion (fun σ => V.need j (q σ))
  have bound : U.card ≤ k.factorial * b := by
    calc
      U.card ≤ ∑ σ ∈ P, (V.need j (q σ)).card := Finset.card_biUnion_le
      _ ≤ ∑ _σ ∈ P, b := Finset.sum_le_sum (fun σ _ => valid.bounded j (q σ))
      _ = k.factorial * b := by simp [P, Fintype.card_perm]
  refine ⟨H ∪ U, Finset.subset_union_left,
    (Finset.card_union_le H U).trans (Nat.add_le_add_left bound _), ?_⟩
  intro σ i hi
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ _, hi⟩)

/-- A candidate is absent exactly when a bounded local refutation
exists. No consistency assumption is needed on the supplied readings
apart from the prescribed multiplicity at the empty set. -/
theorem absent_iff (valid : Valid V h b) (empty : f ∅ = k) :
    ¬ Candidate V h f ↔ Refuted V h f b := by
  classical
  constructor
  · intro absent
    by_cases small : ∀ S : Finset ι, S.card ≤ 2*k-1 → ∃ U, Measured f k S U
    · by_cases head : Measured f k H (bag h)
      · obtain ⟨x, hx, reads, localMatch⟩ := reconstruct empty small head
        have bad : ¬ ∀ j, V.require j x := fun ok => absent ⟨x, hx, reads, ok⟩
        obtain ⟨j, hj, lower⟩ := least_bad bad
        obtain ⟨q, fail⟩ := probes valid hx hj lower
        obtain ⟨S, inside, bound, useBits⟩ := bundle valid q
        refine Or.inr (Or.inr ⟨j, q, S, inside, bound, useBits, ?_⟩)
        intro y mys ny
        obtain ⟨σ, e, rfl⟩ := localMatch S inside y mys ny
        exact ⟨σ, fail σ e⟩
      · exact Or.inr (Or.inl head)
    · obtain ⟨S, hs⟩ := not_forall.mp small
      exact Or.inl ⟨S, (not_imp.mp hs).1, (not_imp.mp hs).2⟩
  · rintro (⟨S, _, bad⟩ | bad | ⟨j, q, S, inside, _, useBits, bad⟩) ⟨x, hx, reads, ok⟩
    · exact bad ⟨_, measured_bits reads S⟩
    · rw [← hx] at bad
      exact bad (measured_bits reads H)
    · obtain ⟨σ, fail⟩ := bad _ (measured_bits reads S) hx
      exact fail ((valid.test j x hx (fun i _ => ok i)).mp (ok j) (q σ))

end GrekosVerify
