import GrekosComposeProbes

/-!
# Word checks and carry windows as one test family

Every local history check applies to every word. Once these checks
succeed, one can interpret pin descriptions and test the carry windows.
The exact tests are invariant under header-preserving permutations.
The probes themselves may depend on the assignment.
-/

namespace GrekosCompose
open GrekosVerify GrekosBinary

variable {ι : Type*} [DecidableEq ι] {k n : ℕ} (D : Model ι k n)

/-- Rank zero checks a word condition at all occurrences. Rank one
checks a single window with one common matching throughout. -/
def tests : Tests ι k where
  Index := Fin D.checks ⊕ Span D.L D.width
  Probe
    | .inl _ => Unit
    | .inr s => Probe D s
  rank
    | .inl _ => 0
    | .inr _ => 1
  require
    | .inl c, x => ∀ r, D.accept c (D.header r) (bits (D.inspect c) (x r))
    | .inr s, x => feasible D s (row D x)
  need
    | .inl c, _ => D.inspect c
    | .inr s, q => need D s q
  pass
    | .inl c, _, y => ∀ r, D.accept c (D.header r) (y r)
    | .inr s, q, y => feasible D s (opened D s q y)

variable {D} {a b : ℕ} {f : Finset ι → ℕ}

/-- Derive the probe size, permutation and local completeness
requirements from just the per-word and per-digit probe laws. -/
theorem valid (laws : Probes D a b) :
    Valid (tests D) D.header (budget D a b) := by
  constructor
  · rintro (c | s) q
    · exact (laws.word c).trans (le_max_left _ _)
    · exact need_bound s laws q
  · rintro (c | s) x _ _ σ same
    · exact check_perm (fun label v => D.accept c label (bits (D.inspect c) v))
        D.header x σ same
    · change feasible D s (row D (x ∘ σ)) ↔ feasible D s (row D x)
      unfold feasible
      rw [aggregate_perm D x σ same]
  · rintro (c | s) x hdr prior
    · exact ⟨fun ok _ => ok, fun ok => ok ()⟩
    · have good (r : Fin k) : Good D r (x r) :=
        ⟨congrFun hdr r, fun c => prior (.inl c) (Nat.zero_lt_one) r⟩
      exact probe_iff s laws good

/-- Unfold the abstract candidate into the signed equation with its
individual slot intervals and one assignment of the decoded words. -/
theorem decoded_iff (bd : Bounds D) :
    Candidate (tests D) D.header f ↔
    ∃ x : Fin k → ι → Bool, (∀ r, Good D r (x r)) ∧
      (∀ U : Finset ι, U.card ≤ k → reading (bag x) U = f U) ∧ Equation D x := by
  constructor
  · rintro ⟨x, hdr, read, ok⟩
    have good (r : Fin k) : Good D r (x r) :=
      ⟨congrFun hdr r, fun c => ok (.inl c) r⟩
    exact ⟨x, good, read, (equation_iff bd good).mpr fun s => ok (.inr s)⟩
  rintro ⟨x, good, read, eq⟩
  refine ⟨x, funext fun r => (good r).1, read, ?_⟩
  rintro (c | s)
  · exact fun r => (good r).2 c
  · exact (equation_iff bd good).mp eq s

/-- For supplied readings, the absence of matching words and legal
digits has a bounded refutation. The probe for one assignment can
inspect different pin fields from the probe for another. -/
theorem decoded_absent_iff (bd : Bounds D) (laws : Probes D a b) (empty : f ∅ = k) :
    (¬ ∃ x : Fin k → ι → Bool, (∀ r, Good D r (x r)) ∧
      (∀ U : Finset ι, U.card ≤ k → reading (bag x) U = f U) ∧ Equation D x) ↔
    Refuted (tests D) D.header f (budget D a b) := by
  rw [← decoded_iff bd]
  exact GrekosVerify.absent_iff (valid laws) empty

end GrekosCompose
