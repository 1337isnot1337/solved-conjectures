# Erdős’s minimum-length unit-fraction conjecture

How many distinct denominators at least $`N`$ does it take for their reciprocals to sum to one?

Write $`k(N)`$ for the minimum number needed. Start with the largest available fractions, $`1/N,1/(N+1),\ldots`$, and write $`h(N)`$ for the first length at which their sum reaches or exceeds one. Every representation needs at least that many terms.

**The two shortest possibilities occur rarely.** For every $`\theta>(4-\sqrt7)/3=0.451416\ldots`$,

```math
 \#\{N\le X:k(N)\le h(N)+1\}\ll_\theta X^\theta .
```

No upper bound on the denominators is imposed. This also bounds the number of starts with $`k(N)-(e-1)N\le C`$ at each fixed $`C\lt(5-e)/2`$.

The proof compares the sums left after removing denominators above $`N^2`$ at two nearby starts. Large prime factors at the lower end survive most changes the representation can afford at the upper end. This separates the sums even when the distance between starts is smaller than the square root. For longer representations the same estimate also forces a denominator in an intermediate size range under a bound on the number of terms above $`N^2`$.

[Theorems and proof](short-intervals.md) · [Sources, scope and checks](short-intervals-audit.md) · [Finite verifier](check_short_intervals.py)

**Finite certificates.** [Kyunghan Bae, October 2026](https://zenodo.org/records/23305279/files/erdos295-extension.pdf#page=1) gives $`k(18)\le34`$, $`k(19)\le36`$, $`k(20)\le38`$ and $`k(21)\le39`$. These are upper bounds for individual inputs. The estimate above counts inputs where very short expansions are possible.

## Subsequent work

[Juan Soriano and OpenAI Codex](https://github.com/juankysoriano/erdos-295-crossing/tree/669c60fac9e1e7bfc6d9dd7a38411740debeae72) report on 20 December that $`k(N)\ge h(N)+2`$ for all sufficiently large starts. On 28 December [Juan Camilo Osorio Oviedo](https://github.com/osvo/erdos-295-short-intervals/tree/e7222b154cbd2b926a631e399b54f642ed797d36) extended the separation argument to a third length, reporting $`O(X^{3/7})`$ starts with $`k(N)\le h(N)+2`$ up to $`X`$. The two claims concern different cutoffs. Neither gives divergence of the excess.

## What remains open

[Erdős and Graham, printed p. 35](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=31), ask whether $`k(N)-(e-1)N`$ tends to infinity at **all** starts. The bound above allows infinitely many isolated exceptions. It is a partial result on [Erdős problem 295](https://www.erdosproblems.com/295).

The work builds on earlier estimates by tienxion, Jacob Branch with OpenAI Codex, and Pengcheng Chen. The [audit](short-intervals-audit.md) distinguishes their contributions, including the stronger prior count for the first length alone.

**Lean status:** partial. The [Lean formalization](FORMALIZATION.md) proves the basic bounds, displays (7), (9) and (10), Section 4 and the README corollary without hypotheses, and Theorem 1 from the note's Theorem 2 as an explicit hypothesis. Theorem 3 is stated but not proved. Written proof with author checks under the [owner's temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264). No independent review or external refereeing is claimed.
