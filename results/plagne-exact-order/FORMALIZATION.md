# Lean formalization of Plagne's Conjecture 28 for large orders

The module proves Plagne's Conjecture 28 for every order $`h\ge48`$, in Lean 4 with Mathlib and without extra assumptions. The final statement is `PlagneExactOrder.conjecture28_of_ge_48`. The proof follows the analytic argument for $`h\ge48`$ in the [written proof](PROOF.md). It includes a complete proof of Kneser's addition theorem for finite subsets of any abelian group, using DeVos's short induction, so Kneser does not enter as a hypothesis. The module does not cover Plagne's Conjecture 2, the integer statement on deleting an element from a basis.

[Lean source](../../lean/Conjectures/PlagneExactOrder.lean)

## Definitions

Everything takes place in $`\mathbb Z/n\mathbb Z`$, written `ZMod n`. Here `k • A` is the pointwise $`k`$-fold sumset of a finite set $`A`$, and `reps A k x` counts the ordered $`k`$-tuples from $`A`$ whose sum is $`x`$. Following Plagne (pp. 1722–1723 and 1762–1763):

- `IsPeriodic E`: some nonzero subgroup $`H`$ satisfies $`E+H\subseteq E`$, stated in Lean as $`x+y\in E`$ for all $`x\in E`$ and $`y\in H`$. Since $`0\in H`$, this is the same as $`E+H=E`$.
- `IsVosperian A`: $`\lvert A+X\rvert\ge\min(n-1,\lvert A\rvert+\lvert X\rvert)`$ for every $`X`$ with $`\lvert X\rvert\ge2`$.
- `ExactlyGenerates A`: $`iA`$ is the whole group for some $`i\ge1`$.
- `CoveredUpTo A h`: every element lies in some $`iA`$ with $`1\le i\le h`$.
- `DegenerateTwice A N`: $`NA`$ is periodic and every element of $`NA`$ has at least two ordered representations as a sum of $`N`$ elements of $`A`$.

**Lean excerpt**

```lean
def Conjecture28 (h : ℕ) : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ A : Finset (ZMod n), 3 ≤ A.card → ExactlyGenerates A →
    CoveredUpTo A h → IsVosperian A → DegenerateTwice A (h * (h + 1) / 2 + 1)
```

In words: for $`n\ge3`$, let $`A`$ have at least three elements, generate exactly, cover the group within $`h`$ steps and be Vosperian. Then $`NA`$ with $`N=h(h+1)/2+1`$ is periodic, and each of its elements has at least two representations.

## Main theorems

**Lean excerpt**

```lean
theorem conjecture28_of_ge_48 (h : ℕ) (hh : 48 ≤ h) : Conjecture28 h
```

This is Conjecture 28 for every $`h\ge48`$. The exact-generation hypothesis is not needed in this range.

**Lean excerpt**

```lean
theorem kneser_general : ∀ (m : ℕ) (G : Type u) [AddCommGroup G] [DecidableEq G]
    (X Y : Finset G), X.Nonempty → Y.Nonempty → (X + Y).card + X.card = m → KneserIneq X Y
```

Here `KneserIneq X Y` states $`\lvert X+K\rvert+\lvert Y+K\rvert\le\lvert X+Y\rvert+\lvert K\rvert`$, where $`K`$ is the stabilizer of $`X+Y`$. The parameter $`m`$ is only the induction measure, so this is Kneser's theorem for all nonempty finite $`X`$ and $`Y`$ in any abelian group `G` (universe-polymorphic, with decidable equality, which classical logic supplies). `kneserHypothesis_holds` specializes it to `ZMod n`, and `conjecture28_of_ge_48_of_kneser` is the reduction that takes it as an input.

The formal proof follows the written argument:

1. Pick a small layer by maximizing $`b_i/i`$.
2. Count overlaps with the earlier layers, and bound the deficits.
3. Apply the packing inequality.
4. Derive a polynomial contradiction for $`h\ge48`$ (`numeric_contra`).

## What is not formalized

- Conjecture 28 for $`7\le h\le47`$. The written proof covers this range with the exhaustive computation in [verify.py](verify.py), which has not been formalized or replayed in Lean.
- Conjecture 28 for $`3\le h\le6`$, which relies on Plagne's own results.
- The transfer to Conjecture 2: Plagne's Theorem 12, Lemma 17 and Lemma 27 (with $`\ell=1`$), together with Theorem 1 and (1.7) for small $`h`$. Conjecture 2 is not stated in the module.

## Checks

Compiled under the repository's pinned toolchain with:

```sh
lake env lean -DwarningAsError=true Conjectures/PlagneExactOrder.lean
lake build Conjectures.PlagneExactOrder
```

Both succeeded in a local container, not on homelab; the computation should be replayed on homelab before publication. `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for `kneser_general` and `conjecture28_of_ge_48`. The module uses no `sorry`, custom axioms or `native_decide`. It is not yet imported by `lean/Conjectures.lean`, which must happen before publication on `main`. Only an adversarial local review of the formalization has been done; it is not the independent mathematical review of [PROOF.md](PROOF.md). Because Conjecture 28 is covered only for $`h\ge48`$ and Conjecture 2 is not covered, this is a partial Lean verification: if published, the result's README status should move from no Lean verification to partial Lean verification (🟡).
