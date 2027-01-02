# Erdős–Ruzsa prime covers and sparse Jacobsthal gaps

**Partial result on [Erdős problem 1200](https://www.erdosproblems.com/1200).** Choose one residue class for each selected prime and let $K$ be the sum of the reciprocals of those primes. For every fixed $K$, even completely arbitrary classes leave a positive proportion of an interval of $N$ consecutive integers uncovered if all the primes are at most

```math
 N^{1/2+c e^{-K}}
```

for a sufficiently small absolute $c>0$ and sufficiently large $N$ depending on $K$. The [original question](https://users.renyi.hu/~p_erdos/1980-03.pdf#page=18) allows primes up to $N$ and remains open here.

The [main estimate](missing-primes.md) measures the contribution of each prime missing below the square root. A consequence for Jacobsthal's function is a fixed power saving over the quadratic exponent in the number of distinct prime factors whenever their reciprocal sum stays bounded.

* [Lower sieve proof](missing-primes.md)
* [Large prime classes, growing costs and Jacobsthal gaps](sparse-gaps.md)
* [Sources, scope and audit](missing-primes-audit.md)
* [Exact finite checks](check_missing.py)
* [Earlier shift and random-class results](../../docs/research-results/README.md#partial-results-on-open-erdős-problems) and [the common-shift estimate](../../docs/erdos-ruzsa-research.md)

**Lean status:** partial. The [Lean formalization](FORMALIZATION.md) proves the main estimate and the statement above from two published theorems, which are explicit hypotheses. The Jacobsthal bounds are not formalized.

Written proof with author self-audit and finite cross-checks. No independent review. [Issue 63](https://github.com/1337isnot1337/solved-conjectures/issues/63) tracks the general question.
