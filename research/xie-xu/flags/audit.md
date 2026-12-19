# Source, scope and checks for the two-quotient theorem

[Proof](proof.md) · [Statement](README.md) · [Issue 206](https://github.com/1337isnot1337/solved-conjectures/issues/206)

## Target and contribution

Yan-Ting Xie and Shou-Jun Xu, *Ultra log-concavity and real-rootedness of dependence polynomials*, [Electronic Journal of Combinatorics 33 (2026), P4.9](https://doi.org/10.37236/13310), [Conjecture 17, page 18](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p9/pdf#page=18), [preprint v2, Conjecture 4.4](https://arxiv.org/pdf/2408.09152v2#page=15). The strongest clause asks that the counts divided by the ambient binomial coefficients be log-concave for all additive 2-matroids. The multiplicative notion of a 2-matroid is different.

Here the unfiltered construction satisfies the additive axiom. Setting all weights to one proves all three inequalities for this class. In particular the single-marker result covers all quotients of rank drop at most two. For a common ordinary matroid filter the numerical theorem is unconditional even when the additive axiom fails.

The comparison uses the independent-set polynomial for the first step and the complementary polynomial for the second. In each case we keep the extra variable separate from the ordinary weight variable. The resulting two linear bounds at each index have exactly the same coefficients. This permits summing over mutually exclusive markers.

## Examples separating the statements

**Beyond two matroids.** Partition the ordinary points into groups. Take $N$ to allow at most one point per group. Let the excess of a set be its size minus the number of groups met. For $H,M$ allow excess at most one and at most two, respectively. The rank with allowance $a$ is $`\min(|S|,r_N(S)+a)`$. This is a matroid rank function by the same minimum argument as in the [proof](proof.md#quotients-and-augmentation), starting with the free matroid and $N$. Consecutive differences are zero or one and nondecreasing. This gives $`M\to H\to N`$.

With one marker, choose two points in each of three distinct groups. If the system were an intersection of two matroids, each chosen pair together with the marker would be a circuit in at least one of them. Two of these circuits must lie in the same matroid. Circuit elimination at the marker gives a dependent subset of the union of their two ordinary pairs. That four-set has excess two and is feasible, a contradiction.

**Beyond the antipodal criterion.** Take six groups of two points and one singleton, with one marker. Let $F_j$ count feasible $j$-sets with feasible complement. Count partitions by their marked side, which contains at most one from each pair. The unmarked complement can double at most two pairs. Balance at seven per side allows the marked side to take one from every pair and omit the singleton, or skip one pair and take the singleton. Both sides count, giving $`F_7=2(2^6+6\cdot 2^5)=512`$. For sizes six and eight, count the smaller side. The marked side either skips one pair without the singleton, skips two with it, or takes the singleton and meets all pairs. Thus $`F_6=6\cdot2^5+\binom62 2^4+2^6=496`$. The test $`7F_7\ge8F_6`$ fails. Nonetheless (1) holds at every index for arbitrary positive weights. The examples and these obstruction counts come from the [earlier grouped construction](https://github.com/1337isnot1337/solved-conjectures/blob/5e06ff174920bafccde1f080a3ad62af31b6862f/research/xie-xu/groups.md). Its proof uses constant ordinary weights and permits a separate catalogue of allowed repetitions. The present proof covers the full catalogue with arbitrary group sizes and weights. It makes no assertion for every choice of catalogue.

**The missing general case.** Take ten points in two disjoint groups of five. Within each group distinguish a pair and forbid the three triples consisting of this pair and one of the other three points. Allow every other triple, all smaller sets and no larger sets. This is an additive 2-matroid since every pair is feasible. All pairs being feasible permits at most one marker in our construction. Yet deleting any one point leaves one of the two groups intact. Its three forbidden triples cannot be accounted for by an intersection of two matroids. Two of them would have to be circuits in the same matroid, and eliminating a common point leaves a subset of an allowed triple. Thus even the filtered representation is restrictive. This example has small rank and is covered by the known low-rank results.

## Audit of the argument

* The bound on the difference of the two rank functions is used together with monotonicity of the difference under inclusion. A pointwise rank gap alone would not justify the extension rank formula.
* For the complementary polynomial both families use the complements of the same ordinary support. Reciprocating the ordinary weights and multiplying by their product restores the original weight. The marking variable reverses sides independently of ordinary size.
* The derivative in the proof has total order $n-1$ on a form of degree $n+1$. Its mixed derivatives therefore carry factorials for the **original** exponents. The factors $`(k+1)/k`$ and $`(\ell+1)/\ell`$ both matter for the ambient normalization.
* Working first with undivided Hessian determinants allows loops, trailing zeros and the indices $k=1,n$. When $I_{k+1}$ is positive the shared middle levels are both nonzero. The number $n$ counts ordinary points, so the stronger conclusion uses a ground-set count of $n+1$.
* The claims for matroid intersection, Lorentzian operators and matroid indicator functions are inputs, credited in the proof. We do not assume that the full multivariate polynomial of an intersection is Lorentzian.

## Reproducible checks

Run `python3 -B check.py` here. The [standard-library program](check.py) enumerates all nonempty downsets on one through four labelled points, selects ordinary matroids by augmentation, computes ranks and compares the rank-gap description with the two successive quotients. It checks both supporting inequalities using the exact complementary reversal, for every additional matroid filter in these sizes and two choices of positive ordinary weights.

| Ordinary points | Matroids | Elementary steps | Chains of two steps | Filtered steps with weights |
|---:|---:|---:|---:|---:|
| 1 | 2 | 3 | 4 | 12 |
| 2 | 5 | 11 | 20 | 110 |
| 3 | 16 | 52 | 132 | 1,664 |
| 4 | 68 | 338 | 1,254 | 45,968 |

The same run checks augmentation in every unfiltered chain and the final inequalities with marker weights one and seven. Direct enumeration in the six-pair example above returns $`(F_6,F_7)=(496,512)`$. It also checks a second marker using $H$ as its own quotient, including the normalization on the smaller number of points. All computations are supplementary to the proof.

## Bounded prior-resolution search

The [initial source screen](https://github.com/1337isnot1337/solved-conjectures/issues/206#issuecomment-7655729253) and the December 12 follow-up looked for the full assertion, the two-step special case and direct implications. This included the journal and preprint identifiers and statement numbers, author aliases, augmentation gaps, indicators of matroid quotients, matroid parity with one pair, flag matroids, matroid morphisms, matchings, the repository branches and issues, arXiv, DataCite, Crossref, formal-library and public proof indexes. Some OpenAlex, Semantic Scholar and Crossref requests were rate limited. The search gives bounded evidence.

* [Pitchford's dependence-polynomial work](https://github.com/ipitchford/dependence-ultra-log-concavity) concerns the graph statement and low ranks. [Branch's rank-five result](https://github.com/oakplank/mathematics/tree/main/combinatorics/xie-xu-rank-five) and [the eight-element comparison](https://github.com/eb1386/mathproofs/tree/main/xie-xu-eight-points) use the [Kahn–Neiman criterion](https://arxiv.org/pdf/0907.0243). The six-pair system above fails the criterion itself. [Li's counterexamples](https://crabresearch.com/research/augmentation-gap-log-concavity?lang=en) allow a larger gap.
* [Eur and Huh](https://arxiv.org/abs/1906.00481) count sets simultaneously independent on one side of a morphism and spanning on the other. Our sum switches between two independence families depending on marker choice. [Schweitzer](https://arxiv.org/abs/2608.23262) handles two ordinary matroids on the same ground set. The circuit example above separates the two settings. The proof explicitly adapts Schweitzer's operator for the optional ordinary constraint.
* The earlier research on [extremal marginals](https://github.com/1337isnot1337/solved-conjectures/blob/5e06ff174920bafccde1f080a3ad62af31b6862f/research/xie-xu/marginals.md) and [joint exchange tests](https://github.com/1337isnot1337/solved-conjectures/blob/5188cb740043b932b2bf23c1f9938168e4e5898a/research/xie-xu/exchange/README.md) gives necessary conditions on a hypothetical weighted failure. It supplies no hypothesis for the proof here.

I found no earlier proof of the stated weighted theorem or of the unrestricted conjecture. This is a partial theorem with author checks, without independent review, external refereeing or Lean verification.
