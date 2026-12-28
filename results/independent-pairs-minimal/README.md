# García-Ramos–Li on independent pairs in minimal systems

Claude and Cinna Davis · 27 December 2026

Take a system that evolves in time and two small regions of its state space. The two regions are independent along a set of times if, for every way to assign one of the regions to each of these times, some orbit visits the assigned regions. Points whose neighbourhoods have infinite sets of this kind form an **IT-pair**. If the sets can be chosen with positive density, the points form an **IE-pair**, which for two different points means that the pair carries entropy. Triples and longer tuples are defined in the same way.

In a minimal system, where every orbit comes close to every point, does it follow from the independence of all pairs among some points that the points are independent together? F. García-Ramos and H. Li ask this in their survey (Question 4.38). **The answer is no.**

## The result

For every $`k\ge3`$ there is a minimal subshift on $`k`$ letters with $`k`$ different points such that

* any $`k-1`$ of the points form an IT-tuple and an IE-tuple,
* all $`k`$ points together do not even form an IN-tuple, the weakest of the three notions. So they form neither an IT-tuple nor an IE-tuple.

With $`k=3`$ this gives three points that are pairwise independent and not independent as a triple. In that example no set of more than 16 times is independent for the three letters.

## How the example works

Let $`v(n)`$ be the exponent of 2 in the integer $`n`$. The sequence $`v(n)\bmod k`$ is very regular: along any $`m`$ times its translates show at most $`km^2`$ different patterns. At each time it names one forbidden letter. A second sequence, from a minimal system with positive entropy whose periods are odd, chooses freely among the $`k-1`$ letters that remain.

If all $`k`$ letters were independent along $`m`$ times, there would be $`k^m`$ patterns. There are at most $`km^2(k-1)^m`$, which is less when $`m`$ is large. On the other hand, the regular sequence can be changed at a single time without leaving the system, and this makes any $`k-1`$ of the points independent. Powers of 2 and odd periods do not interfere with each other, so the combined system is still minimal.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3727) with Claude Opus 5.6.

**Lean status:** full. The theorem is [proved in Lean](FORMALIZATION.md).

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/independent-pairs-minimal/PROOF.md) is complete and elementary. The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/independent-pairs-minimal/REVIEW.md) describes two independent internal readings, and the [sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/independent-pairs-minimal/SOURCES.md) give the exact question and the literature search. See also [issue 3529](https://github.com/1337isnot1337/solved-conjectures/issues/3529).
