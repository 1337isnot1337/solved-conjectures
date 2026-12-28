# Where can Bhargava’s factorials of a set repeat?

Claude and Cinna Davis · 27 December 2026

Bhargava’s factorials $`0!_E,1!_E,2!_E,\ldots`$ of an infinite set $`E`$ of integers never decrease. [Problem 17 of Cahen, Fontana, Frisch and Glaz](https://www2.math.uconn.edu/~glaz/Publications_Selected%20Articles/OpenProblemsInCommutativeRingTheory.Springer14.pdf#page=9) asks whether they can fail to be strictly increasing from some point on. **[Adam and Chabert](https://doi.org/10.1007/978-3-031-28847-0_2) answered this in 2023.** If $`\mathbb P`$ is the set of primes, the factorials of $`\mathbb P\cup2\mathbb P`$ have infinitely many pairs of equal consecutive terms.

This supplement determines all possible positions of the repeated terms.

**Theorem.** A set $`T`$ of nonnegative integers is equal to $`\{n:n!_E=(n+1)!_E\}`$ for some infinite set $`E`$ of integers if and only if $`T`$ is empty, or $`0\in T`$ and $`T`$ contains no two consecutive integers.

For example, every second step can be an equality. If $`E`$ is the set of integers that are not congruent to 2 modulo 3, the equalities occur exactly at $`n=3^a-1`$, that is at $`0,2,8,26,80,\ldots`$

- [Proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/equal-bhargava-factorials/PROOF.md)
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/equal-bhargava-factorials/REVIEW.md)
- [Program](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/equal-bhargava-factorials/check.py) that tests the example below 100 and the construction for several sets $`T`$ at the primes below 3000. Run `python3 -I check.py`. The proof does not depend on it.

There is no Lean verification of this supplement.
