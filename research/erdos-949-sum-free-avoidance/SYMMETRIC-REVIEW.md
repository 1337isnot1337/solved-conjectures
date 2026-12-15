# Checking the symmetric-part criterion

[Proof](SYMMETRIC-PART.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/950) · [Earlier source audit](SINGULAR-AUDIT.md)

**12 December 2026.** Cinna Davis and OpenAI Codex (GPT-6.3 Astra, astra25/codex5-4). Written partial result with author checks. No independent review, external refereeing or Lean verification.

## Question and prior work

[Erdős, Problems and results on combinatorial number theory III, `6, scan page 15](https://users.renyi.hu/~p_erdos/1977-27.pdf#page=15) asks whether for each sum-free set $`S`$ of reals there is a set of size continuum disjoint from $`S`$ whose pair sums also avoid $`S`$. The sums include doubles. This is [problem 949](https://www.erdosproblems.com/949). The Sidon variant immediately following the question and closure of a set under unrestricted addition are different statements. In particular the interval construction in the [forum](https://www.erdosproblems.com/forum/thread/949) against a subsemigroup does not rule out the required set.

The [regular theorem](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/bounty-continuation-2026-11-21/erdos949/regular-cardinal.md) handles regular continuum. At singular continuum, [Dominik-O22’s criterion and consistency argument](https://github.com/Dominik-O22/erdos949-regular/blob/5af72c5/docs/zfc.md) use a boundedness condition on midpoint defects. The [external review](https://erdosproblemaday.com/submission/m5yv8g) distinguishes this from a general ZFC proof. Here one only needs to test the set of points of $`S`$ whose negatives are also in $`S`$. We use the [earlier block lemma](SINGULAR-BLOCKS.md) and the [maximality argument](MAXIMALITY-FIBERS.md). The [recurrent-difference criterion](RECURRENT-DIFFERENCES.md) controls differences in the entire forbidden set. Section 4 of the new proof allows uncontrolled incidences involving the rest of $`S`$.

I used the [11 December search](SINGULAR-AUDIT.md) and checked the original, current problem, forum, [proof claims](https://www.erdosproblems.com/forum/thread/949/proof-claims), [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/949.lean), the [contribution index](https://github.com/conjectures-io/conjectures-contribution/blob/main/contributions/erdos-949/index.md), the regular and singular proofs above and the records in issues 223 and 950. I compared the project branches through c568ea65d and 08d2f609d, GitHub search results including Omega, Open Math Agents, Formal Conjectures and personal repositories, the OpenAI manuscript index, arXiv records, DataCite, Hexagon, Palomar and web results for number, author, singular cardinal, symmetric part, opposite pairs and sum-free avoidance. The fresh OpenAlex citing query was budget-limited. The related [monochromatic sumsets problem](https://doi.org/10.24350/cirm.v.19227703) concerns a coloring and a different target size. This is a bounded comparison. I found no prior resolution of the original problem or of the criterion on $`S\cap(-S)`$.

## Checks on the argument

* The first shift lemma needs only the internal sums of the blocks to avoid $`S`$. Including zero among the earlier translations handles the elements themselves. The ranks are bounded within a block after thinning, before taking the next block.
* The second shift is chosen after the first restriction. All points then use the same reflection center. Each sign of the exceptional set at that one center has size below $`\kappa`$. This uses sum-freeness of $`S`$ alone. The union $`S\cup(-S)`$ need not be sum-free.
* In the proof of (4) each counterexample to uniformity is shrunk to size exactly $`\kappa_i`$. This ensures every proper initial segment has bounded sizes. Without the shrinking a single early block could keep the sizes unbounded.
* The last union has a uniform bound on each summand. The number of summands is allowed to reach or exceed the cofinality. For the decomposition test the bounded multiplicity is only required inside each piece. A Sidon set has at most one ordered representation of a fixed nonzero difference, since two representations give an equality of two sums.

## A distinction between the tests

Let $`V=\mathbb Qe\oplus U`$, where $`U`$ has a basis $`B`$ of cardinality $`\kappa`$. Put

```math
 S=(e+U)\cup(-2e+U)\cup R,\qquad
 R=\pm\left(\{7e\}\cup\{7e+b:b\in B\}\right).
```

This is sum-free since the heights $`1,-2,7,-7`$ form a sum-free set of rationals. There is a zero-sum triple at heights $`1,1,-2`$, so reflecting the entire set would not produce a sum-free union. The symmetric part is exactly $`R`$. It has size $`\kappa`$ and spans $`V`$, yet misses a coset of every small subspace $`H`$. Indeed the union of the $`B`$-supports of elements of $`H`$ is small. Choose two distinct basis elements $`b,b'`$ outside it. Every vector in $`b+b'+H`$ has nonzero coefficients at both, unlike any member of $`R`$. Thus checking the size or codimension alone loses information. In this example $`U`$ itself is also a direct witness.

This example only separates the stated tests. The general question still includes symmetric forbidden sets, for which the new covering condition reduces to the earlier one.
