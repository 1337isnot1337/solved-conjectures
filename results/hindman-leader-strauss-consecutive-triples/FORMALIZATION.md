# Lean formalization of the Hindman–Leader–Strauss results

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3525) with Claude Sonnet 5.6.

Source: [HLSConsecutiveTriples.lean](../../lean/Conjectures/HLSConsecutiveTriples.lean), namespace `HLSConsecutiveTriples`. The written proofs are [PROOF.md](PROOF.md) and [DOMINATION.md](DOMINATION.md).

The three answers to the paper of Hindman, Leader and Strauss (Questions 3.5 and 5.10 and Conjecture 5.2), and the sliding theorem of [PROOF.md](PROOF.md), are proved without extra hypotheses. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

Positive integers are `ℕ+`. Indices of sequences, rows and blocks start at $`0`$.

## Definitions

- `IsCentral C`: $`C\subseteq\mathbb N`$ belongs to an idempotent $`p`$ of $`\beta\mathbb N`$ such that $`p`$ lies in the left ideal $`\beta\mathbb N+w+p`$ for every $`w`$. This says that $`p`$ is a minimal idempotent.
- `Ends a m k`: the finitely supported integer row $`a`$ has $`a_m=a_k=1`$ and vanishes outside $`[m,k]`$.
- `startingAt A m`: the rows of $`A`$ whose first nonzero entry is at $`m`$.
- `FinMat`: a finite rational matrix. `FinMat.IPR`: every finite coloring of the positive integers has a color containing all entries of $`Bx`$ for some positive integer input $`x`$.
- An infinite matrix is a function from rows to finitely supported rational rows. `IPR`, `CentrallyIPR`, `Dominates` and `ImageMaximal` follow the definitions in [DOMINATION.md](DOMINATION.md). Image maximality includes image partition regularity, and quantifies over row extensions on the same columns.
- `IsEnumeration M`: every $`M_n`$ is image partition regular, and every image partition regular finite matrix with at least one row and one column occurs as some $`M_n`$. Repetitions are allowed. `exists_enumeration` shows that such a sequence exists.
- `DH M`: the Deuber–Hindman matrix of the enumeration $`M`$. A column is a column of one block. A row is a nonempty finite set of blocks with one row from each of them. The theorems hold for every enumeration.

## Theorems

`sliding_central` is the theorem of [PROOF.md](PROOF.md). Let $`A`$ be a set of rows, each with first and last nonzero entry one, with finitely many rows starting at each index, and let $`C`$ be central. There is a strictly increasing sequence of positive integers $`y`$ whose nonempty finite sums lie in $`C`$, and with $`\sum_i a_iy_i\in C`$ for every $`a\in A`$. `sliding_colouring` is the version for finite colorings.

**Lean excerpt**

```lean
theorem sliding_central (A : Set (ℕ →₀ ℤ)) (hA : ∀ a ∈ A, ∃ m k, Ends a m k)
    (hfin : ∀ m, (startingAt A m).Finite) {C : Set ℕ+} (hC : IsCentral C) :
    ∃ y : ℕ → ℕ+, StrictMono y ∧
      (∀ F : Finset ℕ, F.Nonempty → ∃ s ∈ C, (s : ℕ) = ∑ i ∈ F, (y i : ℕ)) ∧
      ∀ a ∈ A, ∃ s ∈ C, ((s : ℕ) : ℤ) = a.sum fun i c => c * ((y i : ℕ) : ℤ)
```

`question_3_5` answers Question 3.5 affirmatively. For every finite coloring there is a strictly increasing $`y`$ whose finite sums and all sums $`y_i+2y_{i+1}+y_{i+2}`$ have one color.

`question_5_10` answers Question 5.10 negatively. The matrix `tripleMatrix`, with rows $`z_i`$ and $`z_i+2z_{i+1}+z_{i+2}`$, is centrally image partition regular, its absolute row sums are at most four, and `DH M` does not image dominate it.

**Lean excerpt**

```lean
theorem question_5_10 {M : ℕ → FinMat} (hM : IsEnumeration M) :
    CentrallyIPR tripleMatrix ∧ (∀ r, ((tripleMatrix r).sum fun _ q => |q|) ≤ 4) ∧
      ¬ Dominates (DH M) tripleMatrix
```

`conjecture_5_2` disproves Conjecture 5.2. Rows can be adjoined to `DH M`, on its own columns, so that the extension is centrally image partition regular, image dominates `DH M`, and is not image dominated by it. Hence `DH M` is not image maximal.

**Lean excerpt**

```lean
theorem conjecture_5_2 {M : ℕ → FinMat} (hM : IsEnumeration M) :
    ∃ F : ℕ → (DCol M →₀ ℚ), CentrallyIPR (Sum.elim (DH M) F) ∧
      Dominates (Sum.elim (DH M) F) (DH M) ∧ ¬ Dominates (DH M) (Sum.elim (DH M) F) ∧
      ¬ ImageMaximal (DH M)
```

`ipr_central` states that a finite image partition regular rational matrix has an image in every central set. This is the published result (Theorem 2.2 of the paper) that [DOMINATION.md](DOMINATION.md) cites; it is proved here, not assumed.

## Further statements

- `sliding_word`: all shifts of any fixed word with end coefficients one, together with the finite sums, lie in a central set.
- `DH_centrallyIPR` and `DH_dominates_finite`: `DH M` is centrally image partition regular, and its images contain an image of every finite image partition regular matrix.
- `conjecture_5_2_new_rows`: the counterexample to Conjecture 5.2 can be chosen with every adjoined row different from every row of `DH M`.

## How the proof of the cited theorem goes

The written text cites it, so the Lean proof supplies its own argument.

- A coloring by orders of magnitude forces the entries of one monochromatic image to be nearly equal or very far apart. Applying this level by level, and using linearly independent supports of nonnegative solutions, gives vectors $`g_1,g_2,\ldots\ge0`$ such that the columns $`Bg_1,Bg_2,\ldots`$ form a first entries matrix with all first entries equal to one (`exists_lead`).
- An induction on these vectors finds one ultrafilter on positive integer inputs under which every row is distributed like a given minimal idempotent (`first_entries`).

The overlapping tuple construction of [PROOF.md](PROOF.md) is `construction`. It also allows one auxiliary finite choice after each tuple, which is how the other columns of the Deuber–Hindman matrix are handled. In it the tuple at stage $`n`$ has coordinates $`0,\ldots,n`$, and unused coordinates are ignored.

## Not covered

- Necessity of the end coefficients being one (Theorem 3.6 of the paper), a published result that the written text quotes.
- The remark that infinitely many adjoined rows are needed (Theorem 5.1 of the paper).
