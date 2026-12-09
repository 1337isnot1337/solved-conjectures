# Lean formalization

The main declaration is [`permutation_counterexample`](Permutation.lean). It states the existence of one statistic on permutations of every length with the following properties.

- Its values lie in the natural numbers, and at length $n$ it is at most $2(n+1)^4$ pointwise.
- Twice the statistic equals a sum of counts of open 26-letter patterns. Each term has a realized relative order and exactly 22 required adjacencies, or four contiguous blocks. Putting weight $1/2$ on each term gives the claimed nonnegative half-integer expression.
- No list of terms of length at most 26 represents the statistic. List multiplicities encode all nonnegative integer coefficients.

The quartic witness suffices to disprove the unrestricted same-cutoff extension. The written proof gives the exact degree of the mean and extends the construction to every mean degree from four upward.

The arithmetic obstruction is in [Certificate.lean](Certificate.lean). The explicit tester checks are in [Test.lean](Test.lean) and [TestTransfer.lean](TestTransfer.lean). [Obstruction.lean](Obstruction.lean) proves the exclusion of integer expressions. [Layout.lean](Layout.lean) and [Expression.lean](Expression.lean) prove the half-integer representation for arbitrary input lengths. The final module uses order-preserving standardization to state the result on permutations.

## Replay

The package pins Lean 4.33.1 and the matching mathlib revision. From this directory run the following commands.

```sh
lake update
lake exe cache get Mathlib.Tactic Mathlib.Data.List.Sort Mathlib.Data.Finset.Sort
lake build
python verify.py
```

Lean uses ordinary `decide` for the parity certificate and `native_decide` for specific finite tester and indexing tables. The final module prints the theorem's axiom dependencies. The Python verifier provides a separate exact check of the finite arithmetic and the tester supports.

The endpoint compiled with Lean 4.33.1 and mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. A fresh `lake build` of the package passed using a local checkout of that exact dependency revision. The axiom audit reports `propext`, `Classical.choice`, `Quot.sound`, and 17 generated dependencies from the indicated native computations. It reports no `sorryAx`.
