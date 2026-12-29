# Grekos's exact typical order

**Earlier claim.** [Xiao-Hui Yan, Theorem 1.1](https://www.researchgate.net/publication/418987456_The_exact_value_of_Grekos%27_S_function) states $`S(h)=2h-1`$ for every positive integer $`h`$. ResearchGate dates the upload to 8 December 2026, before this draft. See [Yan’s notice](https://github.com/1337isnot1337/solved-conjectures/issues/1575#issuecomment-7664348763). The estimates on the number of exceptional deletions below are a separate question.

**Proposed formula for review.** The [general construction](general-order.md)
gives the following written argument at every $`h\ge4`$.

```math
S(h)=2h-1.
```

One basis of least order $`h`$ has infinitely many marks. After
removing any one mark it remains a basis, but its $`(2h-2)`$-fold
sum misses infinitely many integers. The [upper bound](upper.md)
then forces equality for all but finitely many of the marks.

The [previous bounds](https://github.com/1337isnot1337/solved-conjectures/tree/64537da6f4f1775cf15103f796d43510b8627a85/results/grekos-order-growth)
were $`2h-2\le S(h)\le2h-1`$ for $`h\ge3`$. The upper bound improves
the earlier $`2h`$ of [Cassaigne and Plagne](https://doi.org/10.1090/S0002-9939-04-07344-7)
by one. The [order-three proof](https://github.com/1337isnot1337/solved-conjectures/tree/d37513ffdd12be665456992cf1a10b436e4e4c93/results/grekos-typical-order)
already gives $`S(3)=5`$, and [Grekos, p. 92](https://dml.cz/bitstream/handle/10338.dmlcz/120520/ActaOstrav_06-1998-1_11.pdf#page=7)
records $`S(2)=3`$. The earlier integer constructions for
[order four](order-four.md), [order five](order-five.md) and
[order six](order-six.md) give the same values at those orders.

The [verification notes](general-order.md#lean-verification-and-finite-checks)
separate the written and formal parts. Lean proves the equivalence to
[finite certificates](GrekosExactCertificate.lean), the
[protection test for periodic tails](GrekosExactTailIff.lean) and
[binary reconstruction and gluing](GrekosBinary.lean). The
[local certificate theorems](local-certificates.md) also verify the digit
schedules, bounded refutations for signed candidates, stability under
changes away from pinned digits, and coverage between the paired endpoints.
The Lean endpoint result still assumes the gap extension at that order.
Its existence for every stage is the main written argument.

## Bounds on exceptional deletions

The [uniform extension](extension.md) gives a finite bound depending only on the order for the number of exceptions. It also applies to translatable semigroups, including all infinite abelian groups. For $`h\ge3`$ write $`E`$ for the set of elements whose deletion leaves infinitely many omissions at order $`2h-1`$. Let $`L(x)=\lceil\log_2 x\rceil`$ for positive integers and $`L(0)=0`$.

The [segment argument](segments.md) reuses one coordinate for several insertions. With $`m=h-1`$, $`a=L(8m)`$ and $`B=3^{\lceil(h+1)/3\rceil}`$ it gives

```math
|E|\le6m^2\,2^{16(a+3)B},\qquad
L(L(|E|))\le L(B)+L(a+1)+5
=\frac{\log_2 3}{3}h+O(\log\log h).
```

The leading coefficient in this upper bound is about 0.5283. The [earlier count](density.md) and its [refinement using short representations](short-representations.md) also give the following estimates, which can be sharper at small orders.

```math
|E|\lt\min\left\{2(16(h-1)^2)^{2^h},\quad
\big(2^{19}\lceil\log_2(h-1)\rceil^2\big)^{2^h}\right\}.
```

Combining the first of these with the segment estimate gives $`L(L(|E|))\le h+4`$ at every $`h\ge3`$. At order three the earlier result already gives the stronger bound of two.

## The endpoint at orders four through six

The [single-mark](finite-extension.md) and [several-mark](several-marks.md) cyclic extensions at order four protect multiplicities but leave open how to preserve the earlier integers at each stage. The [integer argument](order-four.md) uses twelve redundant periods to accommodate the old prefix. It constructs a basis of least order four with infinitely many different elements whose separate deletions each leave infinitely many gaps in the sixfold sum. The [order-five argument](order-five.md) gives the analogous statement with eightfold sums. It uses the asymmetry between two complementary triples and a test for incomplete quadruples.

The [order-six construction](order-six.md) protects the marks while creating infinitely many gaps in tenfold sums after each marked deletion. At this order, two complementary quadruples can each contain a term whose value has yet to be fixed. Recording allowable intervals in the low residues lets the argument test collisions before choosing the final coefficients.

All three constructions are **written proofs for review**. The [Lean reduction](GrekosExactOrder.lean) applies to every $`h\ge3`$. It proves $`S(h)=2h-1`$ assuming [one gap extension](GrekosExactDefs.lean) at that order. The [mark extension](GrekosExactMark.lean) is unconditional. The [limit proof](GrekosExactLimit.lean) turns the two extension steps into infinitely many marked deletions, each with infinitely many gaps. At order four there are also Lean proofs of the carry bounds, pair decoding and reset tests. At six, Lean checks [interval filling](GrekosSixLift.lean), [the schedule of slots](GrekosSixSample.lean) and [the exclusion for incomplete rows](GrekosSixGuard.lean). Instantiating the validators and constructing the extensions at every stage still require written arguments. See the verification notes for [order four](order-four.md#verification-and-scope) and [order six](order-six.md#limit-and-scope).

## Target

[Grekos, p. 92](https://dml.cz/bitstream/handle/10338.dmlcz/120520/ActaOstrav_06-1998-1_11.pdf#page=7) asks to evaluate $`S(h)`$. [Plagne, Problem 4 on p. 199](https://gaceta.rsme.es/abrir.php?id=549#page=9) asks for a simple formula, giving $`2h-1`$ as one possibility. For each basis of order at most $`h`$ take the limit superior of its exact orders after separate single deletions as the deleted element tends to infinity. Maximize over those bases. Sums allow repetitions. The leading constant in Plagne's Problem 6 is treated in [issue 1597](https://github.com/1337isnot1337/solved-conjectures/issues/1597). This exact question is [issue 1620](https://github.com/1337isnot1337/solved-conjectures/issues/1620), which records the prior-work screen.

## Self-check

The proof uses only finite products and the condition that the set of putative bad elements is infinite. For every step first choose the number of variables and sizes needed at the output. The product argument gives a finite input size, and each induction on the number of variables requests arrays of all finite sizes. The set of shifts can be huge but is fixed before choosing the number of positive variables in the final induction. The unused position is selected uniformly over the shifts. Its reserve is larger than the total number of terms in all retained representations. The second reflection can always make the next translate as large as required. In the grid argument, two equal values at different points can use different representations, and the count of incidences remains valid.

This self-check concerns the original written array proof. The [quantitative refinements](density.md#verification-and-scope) include complete Lean proofs of all three explicit bounds, including the statements over the natural numbers.
