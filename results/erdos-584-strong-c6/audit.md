# Proof audit and checks

**11 December 2026.** This is a self-audit of the [written argument](proof.md). The [source and priority screen](sources.md) concerns the original fixed-exponent question. The [research checkpoint](https://github.com/1337isnot1337/solved-conjectures/tree/e44a22f399c10238a1b14481fe79ce3375a6b3cd/research/erdos-584-strong-c6) contains the proof and test program. At that stage the proof had no independent review or formalization. The [subsequent Lean proof](README.md#lean-verification) establishes the power saving. Publication uses the repository owner’s [temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264).

## Points where the proof could fail

**Internal witnesses.** The existence of a common neighbor of two same-side vertices follows by taking a cycle through incident edges at the two vertices. In a bipartite four- or six-cycle the shorter distance along the cycle between distinct same-side vertices is two. The second neighbor comes from applying the extra square condition at the first neighbor. Both witnesses have to be active. If the square could run outside the subgraph we could no longer invoke the one-label restriction for its new vertex.

**A partial domain.** Lemma 1 only evaluates the functions at points of their domains. The random bases require separate single-row substitutions. They never require simultaneous substitutions or a full Cartesian product inside the domain. For either row, summing over the other rows bounds the number of points with small replacement sets. Independence of the two sampled lists is used only after fixing the original matrix. The projection estimate produces one common fiber for all output rows. Its density exceeds $`1/p`$, so a parallel-line collision holds separately for every prescribed direction. The direction may depend on the fiber.

**Recovering integers.** The high powers of the digit base could wrap modulo $`p`$. No such power is used until equality of the individual signed digit sums has been established over the integers. In fact $`2mMb^2/p\le2m p^{-1/(2k)}\to0`$. This holds for fixed dimensions. The energy equation then rules out all alternative parameter lists. A frozen code row is a function of its parameter, so recovering the parameters also recovers the random columns. The remaining identity block recovers the tail. An arbitrary matrix outside the family fails at a single row because the row choices are independent.

**Two different probability spaces.** One chooses the table by independent sampling for different parameters. Concentration concerns counts across those parameters. After freezing the table a uniformly chosen slope uses independent row indices with replacement. Repeating a row is allowed. The frequency bound needs only a product of upper bounds for those row probabilities. For zero auxiliary rank, either a carry affects the test or the test factors through the parameter coordinates and their squared norm. In the latter case one nonconstant polynomial suffices. For positive auxiliary rank the fiber probability before concentration is bounded conditionally on all digits.

**Uniformity over subgraphs.** The character estimate has a deterministic bound for every pair of label functions, including choices depending on the graph. For the last probabilistic step first fix a choice of at most one label pair per index. It asks at most one question about each cyclic shift. The union bound ranges over all such choices satisfying the size restriction regardless of whether the choices are compatible. The rarity of one fixed subgraph would not by itself prove the assertion.

**Scales.** After choosing $`k`$ as a function of $`\beta`$, write $`P=kr`$. The first saving in the exponent of $`n`$ is $`a(1-\beta)/P`$. The union bound needs a saving strictly smaller than $`1-2\beta`$, since its logarithmic cost is of order at most $`n^{1-\beta}\log n`$. Taking half the smaller number suffices. No uniform power saving as $`\beta\to0`$ or $`\beta\to1/2`$ is claimed. The threshold in $`n`$ can be extremely large.

## Reproduction

Run the standard-library program from the repository root.

```sh
python3 results/erdos-584-strong-c6/check.py
```

The program checks the dimension identity and the two strict exponent inequalities as polynomials in $`k-32`$. It also performs three small tests.

1. For binary input rows of length two it enumerates row maps on the full product and after any single deletion, checking the resulting common affine linear part.
2. In a two-parameter, base-two example over $`\mathbb F_{101}`$, it enumerates the tested slopes and competing parameter lists. Removing the energy block creates a collision between $`(1,1)`$ and $`(0,2)`$.
3. For binary two-by-two input matrices it checks the character second moment for all 625 right-label choices, with absence allowed, at all three nonzero frequencies.

The small examples exercise algebraic steps outside the asymptotic dimension range. They do not construct the theorem’s large graphs, establish the probabilistic estimates or check the proof in a proof assistant.
