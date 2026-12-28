# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3727) with Claude Opus 5.6.

The theorem of the [written proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/independent-pairs-minimal/PROOF.md) is proved in Lean 4 with Mathlib, for every $`k\ge3`$ and without unproved hypotheses. The sources are

- [the main module](../../lean/Conjectures/IndependentPairsMinimal.lean) with the example and the final theorems,
- [definitions and the density lemma](../../lean/Conjectures/IndependentPairsMinimal/Defs.lean),
- [the exponent of two and the count of patterns](../../lean/Conjectures/IndependentPairsMinimal/Valuation.lean),
- [words with free places and odd periods](../../lean/Conjectures/IndependentPairsMinimal/Words.lean).

All names below are in the namespace `IndependentPairsMinimal`. The proofs depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Main theorem

**Lean excerpt**

```lean
theorem exists_minimal_subshift (k : ℕ) (hk : 3 ≤ k) :
    ∃ (X : Subshift (ZMod k) ℤ) (x : ZMod k → X.carrier),
      AddAction.IsMinimal ℤ X.carrier ∧
      HasInvariantProbabilityMeasure X.carrier ∧
      (∀ i, (x i).1 0 = i) ∧
      Function.Injective x ∧
      (∀ o : ZMod k,
        IsIETuple ℤ (fun i : {i : ZMod k // i ≠ o} => x i.1) ∧
        IsITTuple ℤ (fun i : {i : ZMod k // i ≠ o} => x i.1) ∧
        IsINTuple ℤ (fun i : {i : ZMod k // i ≠ o} => x i.1)) ∧
      (∀ i j : ZMod k,
        IsIETuple ℤ ![x i, x j] ∧ IsITTuple ℤ ![x i, x j] ∧ IsINTuple ℤ ![x i, x j]) ∧
      ¬ IsINTuple ℤ x ∧ ¬ IsITTuple ℤ x ∧ ¬ IsIETuple ℤ x
```

For every $`k\ge3`$ there is a minimal subshift on $`k`$ letters that has an invariant probability measure and contains $`k`$ distinct points with the following properties. Any $`k-1`$ of the points form an IE-tuple, an IT-tuple and an IN-tuple. Every pair of the points, also with equal entries, is an IE-pair, an IT-pair and an IN-pair. All $`k`$ points together form neither an IN-tuple nor an IT-tuple nor an IE-tuple.

## Further statements

- `question_4_38_false_IT` negates the statement asked for in Question 4.38 of García-Ramos and Li, for actions of $`\mathbb Z`$ by homeomorphisms on compact metrizable spaces. `question_4_38_false_IE` and `question_4_38_false_IN` do the same for the versions with IE-tuples and IN-tuples.
- `card_independenceSet_le` is the count in part 2 of the proof. If the cylinders of the $`k`$ letters in the example have an independence set with $`m\ge1`$ elements, then $`k^m\le km^2(k-1)^m`$.
- `card_independenceSet_le_sixteen` says that for $`k=3`$ no independence set for the three cylinders has more than 16 elements.
- `hasPositiveIndependenceDensity_of_intervals` is Lemma 1 of the proof, and `theta_pattern` and `ncard_theta_restrictions_le` are part 3 of Lemma 2, for the translates of the sequence.

## Definitions

- `Subshift` is Mathlib's type of closed shift-invariant sets of sequences, and minimality is Mathlib's `AddAction.IsMinimal`, which says that every orbit is dense. The action is $`(n\cdot x)_m=x_{n+m}`$.
- `IsIndependenceSet`, `HasPositiveIndependenceDensity`, `IsIETuple`, `IsITTuple` and `IsINTuple` follow Section 3.1 and Definitions 3.2, 4.10 and 4.21 of the [survey](https://arxiv.org/abs/2401.10012). They are stated for actions of any additive group on a topological space. The tuple notions quantify over all choices of neighbourhoods, and positive density means that one $`q\gt0`$ works for all nonempty finite subsets of the group.
- `HasInvariantProbabilityMeasure` says that there is a Borel probability measure that every element of $`\mathbb Z`$ preserves. For the example it follows from Mathlib's Krylov–Bogolyubov theorem.

## Differences from the written proof

The written proof defines the example as the image of a product of two minimal subshifts. The Lean example is the orbit closure of one sequence, which combines the exponent of two modulo $`k`$ with one sequence built from the words of Section 4. Minimality is derived from the fact that every window of this sequence occurs in it with bounded gaps. The minimality of the two factors and of their product, and the parts of Lemmas 2 to 4 on limit points of the two factors, are therefore not separate Lean statements. The enumeration of the words of each level may contain repetitions, which changes the lengths of the words but not the argument.

The formalization covers the action of the integers, as the written theorem does. It does not treat other groups.
