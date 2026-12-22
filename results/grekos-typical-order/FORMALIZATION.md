# Lean formalization of the upper bound S(3) ≤ 5

The module `GrekosTypicalOrder` formalizes the [upper bound](upper.md) of the theorem $`S(3)=5`$ completely. It also proves that the value $`S(3)=5`$, with the maximum attained, follows from the existence of a basis like the one in the [lower-bound construction](lower.md). It does **not** formalize that construction: the thinning lemma, the change of modulus, the gap construction and the passage to the limit are not in Lean. The formal status is therefore **partial**: the upper bound is complete, and the lower bound is an explicit hypothesis.

[Lean source](../../lean/Conjectures/GrekosTypicalOrder.lean)

## Definitions

* For `A : Set ℕ`, `h • A` is Mathlib's pointwise `nsmul`. It is the set of sums of exactly $`h`$ elements of $`A`$, with repetitions allowed, and `0 • A = {0}`.
* `Cofinite' S` means that $`S`$ contains every natural number from some point on.
* `order A : ℕ∞` is the infimum of $`h`$ over all positive $`h`$ for which `h • A` is cofinite. It equals `⊤` when no such $`h`$ exists. This is Grekos's $`G(A)`$.
* `typicalOrder A` is `limsup (fun a => order (A \ {a})) (atTop ⊓ 𝓟 A)`, the limit superior of $`G(A\setminus\{a\})`$ as $`a\to\infty`$ inside $`A`$.
* `S h` is `⨆ (A : Set ℕ) (_ : order A ≤ h), typicalOrder A`, Grekos's $`S(h)`$ written as a supremum.

The source works with sets of integers that are bounded below. Translating $`A`$ by $`t`$ translates $`hA`$ by $`ht`$. This preserves cofiniteness of every $`h`$-fold sumset and commutes with single deletions, so restricting to subsets of $`\mathbb N`$ gives the same $`S(h)`$. This reduction from integer sets to subsets of $`\mathbb N`$ is a paper argument only; it is not formalized in Lean.

## Theorems

* `at_most_two_bad`: suppose `3 • A` is cofinite. There are no three distinct $`b,c,d\in A`$ such that, for each of them, `5 • (A \ {x})` fails to be cofinite. This follows [upper.md](upper.md) step by step: the pair constraint, the array of forced pair sums for the first omission, two selected rows and the second omission.
* `bad_ncard_le_two`: the same statement in counting form, `{a | Bad A a}.ncard ≤ 2`.
* `typicalOrder_le_five`: `order A ≤ 3 → typicalOrder A ≤ 5`.
* `S_three_le_five`: `S 3 ≤ 5`.
* `typicalOrder_eq_five_of_lowerBoundBasis` and `S_three_eq_five_of_lowerBoundBasis`: suppose some `A` satisfies `LowerBoundBasis A`, that is, `3 • A` is cofinite and infinitely many $`b\in A`$ leave `4 • (A \ {b})` not cofinite. Then `S 3 = 5`, and some `A` with `order A ≤ 3` has `typicalOrder A = 5`.

**Lean excerpt**

```lean
theorem S_three_le_five : S 3 ≤ 5

theorem S_three_eq_five_of_lowerBoundBasis (h : ∃ A, LowerBoundBasis A) :
    S 3 = 5 ∧ ∃ A : Set ℕ, order A ≤ 3 ∧ typicalOrder A = 5
```

## Coverage

| Part of the written theorem | Lean status |
| --- | --- |
| At most two bad elements, so $`S(3)\le5`$ | Fully proved |
| Reduction of $`S(3)=5`$ to a basis with infinitely many order-four failures | Fully proved |
| Existence of such a basis ([lower.md](lower.md), [pairs.md](pairs.md), [gap.md](gap.md), [finite.md](finite.md)) | Not formalized; hypothesis `∃ A, LowerBoundBasis A` |
| Extension to infinite abelian groups and its sharpness example | Not formalized |

The file uses no `sorry`, custom axioms or `native_decide`. For each theorem listed above, `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`. `lake build Conjectures.GrekosTypicalOrder` succeeds under the default lakefile.
