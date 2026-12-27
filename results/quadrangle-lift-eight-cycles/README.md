# Eight-cycles in generalized quadrangle lifts

Let $`q\gt3`$ be a power of an odd prime and let $`g:\mathbb F_q^2\to\mathbb F_q`$ be any function. Take two copies of $`\mathbb F_q^4`$ and join $`(x,u,v,z)`$ to $`(y,s,t,r)`$ when

```math
u+s=xy,\qquad v+t=xy^2,\qquad z+r=g(x,y).
```

**Theorem.** This graph contains a simple eight-cycle.

[Hughes](https://doi.org/10.5281/zenodo.25618738) proved this for primes $`q\ge5`$ and listed the proper odd prime powers as open. This package proves it for every $`q=p^m`$ with $`p`$ odd and $`m\ge2`$.

The first two equations define a graph without cycles of length four or six, from the classical generalized quadrangle. A third equation with no eight-cycle would have given a graph on $`2q^4`$ vertices with $`q^5`$ edges and no eight-cycle, the order of magnitude sought in [Erdős problem 572](https://www.erdosproblems.com/572). The theorem rules out every such equation in the two first coordinates. The first two equations matter. With other functions of $`x`$ and $`y`$ there, Hughes constructs graphs without eight-cycles for $`q=13,17,19,23,25,27`$. The theorem gives no new lower bound for graphs without eight-cycles. [Problem 11 of Lazebnik and Wang](https://www.combinatorics.org/ojs/index.php/eljc/article/download/ds28/pdf/#page=15), where the last equation may use the other coordinates and the first two may change, stays open, as does Erdős 572.

## The proof

Suppose there is no eight-cycle. Paths of two steps whose ends agree in the first three coordinates then have distinct last displacements. In two families of $`q-1`$ such paths, this gives $`\sum B^2+(\sum B)^2=0`$ for the displacements $`B`$. The coefficients of this identity constrain the largest exponent $`N`$ of $`x`$ in $`g`$ and the largest exponent $`D`$ of $`y`$ in its coefficient, through their digits in base $`p`$.

1. [Path moments](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/PATHS.md) sets up the two families and shows that both exponents are large. It uses a [two-moment lemma](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/MOMENTS.md) for functions of one variable, with a separate [calculation in characteristic seven](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/SEVEN.md).
2. For $`p\ge5`$, [five cases](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/CASES.md) cover the leading digits. Two of them use longer comparisons, with [the point exponent](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/COVERED.md) or [the direction exponent](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/REVERSE.md) maximal on the common leading digits.
3. In the last case the digits [differ from a fixed pattern at one position](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/ALIGNED.md). For $`p\ge17`$ the two digits there would give a [common root of three integer polynomials](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/PARAMETERS.md) modulo $`p`$. The greatest common divisor of two of their resultants is $`2^{91}\,3^{11}\,7^5`$, so there is none.
4. For $`p=3`$ the digits are treated directly, starting from [the two exponents](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/ternary/START.md). There are steps for [quadratic columns](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/ternary/CUBIC.md), [two digits equal to two](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/ternary/TWO.md) and [the general case](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/ternary/ALL.md).

## Checks

This is a written proof with no Lean formalization. The [review page](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/REVIEW.md) records who read which part.

[`parameters_check.py`](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/parameters_check.py) computes the three polynomials, the greatest common divisor and the short table used in step 3. That is the only computer calculation the proof relies on. It needs Python 3.10 or newer and no packages.

The other scripts test intermediate statements exactly. All except `ternary/start_check.py` need numpy.

| Script | What it compares |
| --- | --- |
| [`leading_pairs_check.py`](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/leading_pairs_check.py) | Every pair $`N,D`$ allowed by step 1 fails a moment identity for $`q=5^2,7^2,11^2,13^2,17^2,19^2,23^2,5^3,7^3`$. It uses none of steps 2 and 3. Give orders as arguments, such as `17^2`. |
| [`cases_check.py`](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/cases_check.py) | The values stated in the five cases, against the original sums |
| [`local_check.py`](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/local_check.py) | The polynomials of step 3, against products of binomial coefficients |
| [`ternary/start_check.py`](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/ternary/start_check.py) | The field sums on the first ternary page for $`q=9,27,81`$ |
| [`ternary/choices_check.py`](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/ternary/choices_check.py) | For $`q=27,81,243`$, each allowed set of digits is excluded by a choice named in the proof. The argument `6` runs $`q=729`$. |

## Sources

- Hughes, [preprint and later versions](https://doi.org/10.5281/zenodo.25618738), Theorem 1 for prime fields and the open cases. The version of 25 December 2026 still lists the odd proper prime powers.
- Lazebnik and Wang, [survey, Problem 11](https://www.combinatorics.org/ojs/index.php/eljc/article/download/ds28/pdf/#page=15).

A search on 27 December 2026 in arXiv, DataCite, OpenAlex, GitHub and the project's [other venues](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/prior-art-venues.md) found no earlier proof for the extension fields. The [research notes](https://github.com/1337isnot1337/solved-conjectures/tree/research/research/erdos-572-even-cycles) keep the longer first proof and its history. The [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3057) stays open for Erdős 572.

OpenAI Codex, Claude and Cinna Davis, 27 December 2026.
