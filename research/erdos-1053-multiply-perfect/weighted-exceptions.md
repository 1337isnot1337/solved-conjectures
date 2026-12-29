# The cost of exceptional exponents in the multiplier bound

**Earlier bounds, checked 29 December.** [Yi Yu, Theorem 1](https://zenodo.org/records/24730006/files/ext_erdosproblems_1053_erdos_1053_sc_ext2.pdf#page=1) gives both uniform estimates for $`H_B=\sum_{p^{B+1}\mid n}1/p`$. With $`r_B`$ the largest prime at most $`B+1`$, they are $`k\ll(1+H_1)e^{H_1}`$ at $`B=1`$ and $`k\ll_B\exp((r_B-1)H_B)`$ at $`B\ge2`$. The first statement already implies bounded multipliers for bounded $`H_1`$, and the second gives this for each fixed $`B\ge2`$. [Yu’s other Theorem 1](https://zenodo.org/records/24729999/files/ext_erdosproblems_1053_erdos_1053_sc_ext1.pdf#page=1) gives the corresponding estimates with a different exceptional set.

The original comparison used [Yu’s morning paper](https://doi.org/10.5281/zenodo.24714397). DataCite registered the [exceptional-set estimate](https://api.datacite.org/dois/10.5281/zenodo.24729999) at 20:21:06 UTC and the [fixed-threshold estimate](https://api.datacite.org/dois/10.5281/zenodo.24730006) at 20:21:24 on 1 December. The commits for [the first local bound](https://github.com/1337isnot1337/solved-conjectures/commit/f9258324d013a06912e2d49d3e9b7b5abb384b66) and [the sharper version](https://github.com/1337isnot1337/solved-conjectures/commit/afc85a7e5b0c0e33fed50b5dee4fdbbe97d7167e) are timestamped 20:44 and 21:26 UTC. We credit Yu for the two uniform estimates. The [weighted calculation](weighted-exceptions.md#allowing-different-costs-in-different-progressions) also assigns a separate cost to each exceptional prime. No priority claim is made for that refinement.

Let $`\sigma(n)=kn`$ with $`k`$ integral and set $`a_p=v_p(n)`$. For a fixed integer $`B\ge2`$, write $`H_B=\sum_{a_q>B}1/q`$. Let $`r_B`$ be the largest prime at most $`B+1`$. Then

```math
k\ll_B \exp((r_B-1)H_B).
```

For $`B=1`$ we instead obtain $`k\ll (1+H_1)e^{H_1}`$. Both inequalities strengthen the [first uniform multiplier bound](bounded-multiplier.md). The exponent coefficient there was $`B+1`$. The proof below uses the fact that, in a fixed interval, the prime reciprocals spent on exceptional, ordinary, and absent primes are disjoint.

### Allowing different costs in different progressions

Fix a nonempty finite set $`\mathcal D`$ of integers at least two, a real $`A\ge0`$, and $`\epsilon>0`$. Mark some prime divisors of $`n`$ as exceptions, forming a set $`E`$. Every unmarked prime divisor $`p`$ must satisfy $`a_p\le p^A`$ and $`d\mid a_p+1`$ for at least one $`d\in\mathcal D`$. Let $`V\subseteq E`$ include every $`q`$ with $`a_q>q^A`$. The following costs are sufficient:

```math
c_q=\max\left(\{1+\epsilon\}\cup
    \{\varphi(d):q\in V,\ d\in\mathcal D,\ d\mid q-1\}\right),
\qquad
\log k\le \sum_{q\in E}\frac{c_q}{q}+O_{A,\mathcal D,\epsilon}(1).
```

In particular, large exponents in a class other than 1 modulo $`d`$ do not increase the cost for that order. Marked primes of moderate exponent may still serve as sieve moduli for every order.

### A bound in each interval

Write $`s(t)=\sum_{q\le t}1/q`$ over all primes. Split this into $`h(t)`$ from the marked primes, $`l(t)`$ from unmarked prime divisors of $`n`$, and $`u(t)`$ from absent primes. Write $`W(t)=\sum_{q\in E,\ q\le t}c_q/q`$ and $`w(t)=l(t)+h(t)-W(t)`$. Use dyadic $`t`$ and write $`\Delta f=f(2t)-f(t)`$. For $`t\ge t_0`$, where $`t_0`$ is the first dyadic number above $`\max(C_{A,\mathcal D},(1+\log(2k))^2)`$, we have

```math
\Delta l\le C e^{-u(t)-w(t)}\Delta s.
```

To see this, assign each unmarked divisor one permitted $`d`$. Use the [Selberg sieve](reciprocal-sieve.md#uniform-upper-sieve) on $`(t,2t]`$ at $`z=t^{1/K}`$, taking $`K`$ sufficiently large in terms of $`A,\mathcal D`$. Remove the zero classes and, for each fixed choice of $`d`$, the $`\varphi(d)`$ classes of order $`d`$ at primes $`q\equiv1\pmod d`$ up to $`z`$ outside $`V`$. Omit a fixed finite initial set of moduli to ensure that fewer than $`q`$ classes are removed. The sum of $`\rho(q)\log q/q`$ is $`O_{\mathcal D}(\log z)`$, since the number $`\rho(q)`$ of removed classes is bounded. Mertens' theorem in a fixed progression shows the logarithm of the sieve normalization is at least

```math
2\log\log t-\varphi(d)\sum_{\substack{q\in V,\ q\le z\\q\equiv1\bmod d}}\frac1q-O_{A,\mathcal D}(1)
\ge 2\log\log t-W(t)-O_{A,\mathcal D}(1).
```

An unmarked prime assigned order $`d`$ that hits a removed nonzero class contributes a copy of $`q`$ to $`\sigma(n)`$. Across all orders together there are at most $`z^{A+1}+\log k/\log 2`$ such primes. The remaining sieve errors are $`O_{\mathcal D}(\sqrt t)`$ on taking $`K`$ large. After division by $`t`$, all these errors are $`O(t^{-1/2})`$ above $`t_0`$. This is absorbed by $`e^{W(t)}/(\log t)^2`$. Finally $`s(t)=\log\log t+O(1)`$ and $`\Delta s\gg1/\log t`$ by the prime number theorem. Since $`s(t)-W(t)=u(t)+w(t)`$, the interval bound follows.

### Controlling the total excess over the exceptional cost

Choose a constant $`b`$ so large that $`\delta=Ce^{-b}`$ satisfies $`2\delta\le\min(1/2,\epsilon/2)`$. On any interval starting with $`w(t)\ge b`$, use $`\Delta s=\Delta l+\Delta h+\Delta u`$ in the preceding inequality and absorb its $`\Delta l`$ term. Since every $`c_q-1\ge\epsilon`$, this gives

```math
\Delta w\le 2\delta e^{-u(t)}\Delta u-\frac\epsilon2\Delta h.
```

The sum of $`e^{-u(t)}\Delta u`$ over all dyadic intervals is bounded absolutely. Indeed $`u`$ is nondecreasing, $`\Delta u\le\Delta s=O(1)`$, and the sum is bounded by a constant times the integral of $`e^{-v}`$ from zero to infinity.

Consider the last consecutive run of dyadic starting points on which $`w(t)\ge b`$, ending after every prime divisor of $`n`$ has been counted. If the final value is below $`b`$, there is nothing to prove. A run beginning later than $`t_0`$ starts at most $`O(1)`$ above $`b`$ since $`\Delta w\le\Delta l=O(1)`$. Summing the inequality then bounds the final $`w`$ by $`b+O(1)`$. If the run begins at $`t_0`$, its final value is at most

```math
s(t_0)+O(1)-\frac\epsilon2(h(\infty)-h(t_0)).
```

Dropping the negative term first gives $`\log k\le W(\infty)+s(t_0)+O(1)`$ by the Euler product, which bounds $`\log k`$ by $`l(\infty)+h(\infty)+O(1)`$. The costs $`c_q`$ are bounded in terms of the fixed parameters, so $`h(\infty)\gg\log k`$ as $`k\to\infty`$, whereas $`h(t_0)\le s(t_0)=O(1+\log\log(3+\log k))`$. Restoring the negative term bounds the final $`w`$ by a constant in this case as well. Bounded $`k`$ is immediate. This proves the cost inequality.

For the first assertion with $`B\ge2`$, mark the primes of exponent above $`B`$, take $`A`$ with $`2^A\ge B`$, and use the prime orders at most $`B+1`$. Every unmarked prime has at least one such order. Set $`V=E`$ and $`\epsilon=1/2`$. Then $`c_q\le r_B-1`$ for all marked primes since $`r_B\ge3`$. This gives the claimed constant.

### The endpoint of coefficient one

When $`B=1`$, take $`\mathcal D=\{2\}`$ and repeat the interval estimate using $`W(t)=h(t)`$, so $`w(t)=l(t)`$. Its proof used only $`W(t)\ge\varphi(d)\sum_{q\in V,\ q\le z,\ q\equiv1\bmod d}1/q`$ at this step. The resulting estimate is $`\Delta l\ll e^{-u(t)-l(t)}\Delta s`$. Once $`l(t)`$ exceeds a fixed constant, absorb the $`\Delta l`$ term on the right as above. As $`\Delta l=O(1)`$, this gives

```math
\Delta(e^{l})\ll e^{-u(t)}(\Delta u+\Delta h).
```

Sum from the first such dyadic point above $`t_0`$. Monotonicity of $`l`$ and the bounded overshoot give $`e^{l(\infty)}\ll 1+e^{s(t_0)}+H_1`$, also when the threshold is never reached. The Euler product therefore gives $`k\ll e^{H_1}(1+H_1+\log(3+\log k))`$. This first implies $`\log k\ll 1+H_1`$ by absorption, and substitution proves $`k\ll(1+H_1)e^{H_1}`$.

The exceptional harmonic sum can grow for every fixed bound on the exponents. These inequalities leave the unrestricted Erdős problem open.
