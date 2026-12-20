# Lean formalization of the omission bound

[Overview](README.md) · [Omission proof](omissions.md) · [Growth proof](growth.md) · [Lean source](../../lean/Conjectures/Erdos423Hofstadter.lean)

The module `Conjectures.Erdos423Hofstadter` formalizes the [omission theorem](omissions.md) and its consequence for Hofstadter's sequence. Both final theorems are **conditional** on one explicitly stated analytic hypothesis about primes in short intervals, which Mathlib does not provide. The [growth theorem](growth.md) is not formalized.

## Final statements

`Erdos423Hofstadter.omission_lower_bound_of_shortIntervalPrimes`: let $`A`$ be a set of natural numbers not containing $`0`$, such that every sufficiently large element of $`A`$ is the sum of all elements of $`A`$ in an interval $`[u,v]`$ with $`u<v`$ in $`A`$. If `ShortIntervalPrimes 23` holds, then for all sufficiently large $`X`$ the number $`H(X)`$ of integers in $`[1,X]`$ missing from $`A`$ satisfies

```math
H(X)\ge\frac{\log X}{600\,\log\log X}.
```

**Lean excerpt**

```lean
theorem omission_lower_bound_of_shortIntervalPrimes (hP : ShortIntervalPrimes 23) (A : Set ℕ)
    (h0A : (0 : ℕ) ∉ A) (hrep : ∃ N0 : ℕ, ∀ n ∈ A, N0 ≤ n → Represented A n) :
    ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X →
      Real.log X / Real.log (Real.log X) / 600 ≤ (holeCount A X : ℝ)
```

`Erdos423Hofstadter.hofstadter_sub_self_lower_bound_of_shortIntervalPrimes`: if `ShortIntervalPrimes 23` holds, then Hofstadter's sequence satisfies $`a_n-n\ge\log n/(600\log\log n)`$ for all sufficiently large $`n`$.

**Lean excerpt**

```lean
theorem hofstadter_sub_self_lower_bound_of_shortIntervalPrimes (hP : ShortIntervalPrimes 23) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Real.log n / Real.log (Real.log n) / 600 ≤ (hofstadterA n : ℝ) - n
```

Both theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`, as reported by `#print axioms` in the root file.

## Definitions

- `Represented A n` says that there are $`u<v`$ in $`A`$ with $`n`$ equal to the sum of the elements of $`A\cap[u,v]`$. This is a sum of at least two consecutive elements of $`A`$. Since $`0\notin A`$, these elements are automatically smaller than $`n`$.
- `holeCount A X` is the cardinality of the integers in $`[1,X]`$ not in $`A`$.
- `hof` is Hofstadter's sequence (OEIS A005243), 0-indexed: `hof 0 = 1`, `hof 1 = 2`, and `hof (n+2)` is the least integer exceeding `hof (n+1)` that equals `hof i + ⋯ + hof j` for some $`i<j<n+2`$. It is defined by structural recursion on finite prefixes, with `sInf` as the least element. `hofstadterA n = hof (n - 1)` is the 1-indexed $`a_n`$. The module proves `hof_two : hof 2 = 3`, strict monotonicity, and that the value set satisfies the omission theorem's hypothesis for every element at least $`3`$. It also proves the identity $`H(a_n)=a_n-n`$.
- `ShortIntervalPrimes a` says that there are $`c>0`$ and $`x_0`$ such that for all real $`x\ge x_0`$ the interval $`(x,x+x/(\log x)^a]`$ contains at least $`c\,x/(\log x)^{a+1}`$ primes. With $`a=23`$ this follows from the prime number theorem with the de la Vallée Poussin error term. That theorem is not in Mathlib, so it enters as a hypothesis.

## What the Lean proof covers

The Lean proof follows the argument of [the omission proof](omissions.md). It uses its own explicit parameters instead of the written ones, with the absolute constant $`1/600`$. Every step except the short-interval prime count is proved in Lean.

- **Initial omission.** For $`Y\ge1`$ with $`100Y^4`$ beyond the representation threshold, some hole lies in $`(Y,400Y^4]`$. The proof uses a power $`2^j`$ with $`j`$ odd and the identity $`(2v+1)^2=8N+(2u-1)^2+8D`$.
- **Good hole.** If $`H(X)=k`$ is small, there is a hole $`h`$ with $`X^{1/20}\le h\le X^{1/3}`$ and no hole in $`(h,hL^{50}]`$, where $`L=\log X`$.
- **Test numbers.** With $`d=2^{f+1}\in(hL^{22},2hL^{22}]`$, the test numbers are $`2^fq`$ for primes $`q\in(d+h,d+2h)`$. The short-interval hypothesis gives at least $`ch/L^2`$ of them. The only representation of a test number by consecutive integers runs across the hole $`h`$ (lemma `factor_unique`). Each represented test number is therefore assigned to a block of holes given by its least and largest crossed holes.
- **Small blocks** (largest hole at most $`h`$). These are counted by a difference-of-squares identity and a divisor-sum bound over an arithmetic progression. The bound uses an elementary smooth/rough splitting of the divisor function and a fourth-moment estimate.
- **Large blocks** (largest hole beyond $`hL^{50}`$). These are counted by divisibility in arithmetic progressions, with 2-adic gcd averaging.
- **Conclusion.** Combining the block bounds over at most $`k^2`$ pairs of holes contradicts the prime count when $`k<\log X/(600\log\log X)`$.

The formal theorem does not assume that $`A`$ is infinite. If $`A`$ is finite, the hypothesis holds vacuously and the bound is immediate from the count of missing integers.

## What is not formalized

- The prime number theorem with the de la Vallée Poussin error term, or any other proof of `ShortIntervalPrimes 23`. The two final theorems are conditional on it.
- The growth theorem $`a_n\ll_\epsilon n^{(5+\sqrt{517})/20+\epsilon}`$ and the simpler exponent $`(1+\sqrt{10})/3+\epsilon`$ of [the growth proof](growth.md). The external inputs of that proof, Koch's lemmas and Bloom's bound, are not stated in Lean either.
- The open target $`a_n=n+o(n)`$.

## Files

- [Root module](../../lean/Conjectures/Erdos423Hofstadter.lean), with the `#print axioms` checks.
- [Arithmetic lemmas](../../lean/Conjectures/Erdos423Hofstadter/Arith.lean): divisor bounds, progression counts and gcd averaging.
- [Definitions and representation lemmas](../../lean/Conjectures/Erdos423Hofstadter/Setup.lean).
- [Counting](../../lean/Conjectures/Erdos423Hofstadter/Count.lean): good hole, covering by blocks, and small and large block bounds.
- [Assembly](../../lean/Conjectures/Erdos423Hofstadter/Main.lean): parameter choices and the omission theorem.
- [Hofstadter's sequence](../../lean/Conjectures/Erdos423Hofstadter/Hofstadter.lean): definition and corollary.

Build with `lake build Conjectures.Erdos423Hofstadter` under the pinned toolchain. The main theorem in `Main.lean` raises `maxHeartbeats` to 1000000 for that one declaration; the whole module elaborates in well under a minute.

## Verification label and integration status

This is a **conditional, partial** Lean verification. The kernel checks every step of the omission argument, but both final theorems assume `ShortIntervalPrimes 23`, so they must not be described as unconditional kernel-verified results. The growth theorem has no Lean proof. The appropriate README status for this result is partial Lean verification of the omission theorem only.

Before the module can land on `main`, integration still has to:

- import `Conjectures.Erdos423Hofstadter` from `lean/Conjectures.lean` (the `markdown` check rejects unimported Lean modules on `main`);
- register both final theorems with `scripts/verify_lean.sh`, the project axiom audit and the kernel recheck;
- update the result's [landing page](README.md), which still records no Lean work, to link this page and state the conditional partial status;
- move this result's `Not formalized` row from `docs/lean-status-written.md` to `docs/lean-status.md` with the new conditional partial status.
