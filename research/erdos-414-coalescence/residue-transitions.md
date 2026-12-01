# Every modulus admits an exact classification of divisor-step transitions

Let $h(n)=n+\tau(n)$. For a periodic set $S$ of positive integers, call $n$ an exit if $n\in S$ and $h(n)\notin S$. Among nonempty proper periodic sets, **exactly four** have $o(X/\log X)$ exits up to $X$:

- the odd integers,
- the even integers,
- the integers congruent to 2 modulo 4,
- the integers not divisible by 4.

Each of these four has $\asymp\sqrt X$ exits. Every other nonempty proper periodic set has $\gg_S X/\log X$ exits. In particular no such periodic set is closed under all actual forward steps. Szczupak identified the square and twice-odd-square mechanisms and reported a finite modular scan. Here an exact one-edge classification and its directed reachability give the list for every modulus. The result concerns all potential transitions from a congruence class. It does not force a specified path to take any particular exit. [Szczupak, §1](https://doi.org/10.5281/zenodo.22757690) · [Earlier periodic-color comparison](invariant-colors.md)

## Which one-step transitions occur

Fix $M\ge2$ and a residue $r$. For each $p^e\parallel M$ where $p^e\nmid r$, write $f_p=v_p(r)<e$; these exponents are fixed for every representative. Put

```math
 g=\prod_{p^e\parallel M,\ p^e\nmid r}p^{f_p},\qquad B=\tau(g).
```

Then the following describe exactly which increments occur modulo $M$, with infinitely many inputs for each allowed increment.

1. Every multiple of $2B$ modulo $M$ occurs at $\gg_M X/\log X$ inputs $n\le X$ with $n\equiv r\pmod M$.
2. Further increments can occur only if $gx^2\equiv r\pmod M$ is solvable. In that case **every** multiple of $B$ modulo $M$ occurs. Increments outside the subgroup of multiples of $2B$ have at most $O_M(\sqrt X)$ inputs in total.

Indeed $n=g w$ with $(w,g)=1$, and $\tau(n)=B\tau(w)$. A representative with $\tau(w)$ odd has $w$ square. This proves the exclusions and the square-root upper bound.

For the constructions, take $c$ equal to a product of the primes $p$ with $p^e\parallel M$ and $p^e\mid r$, each to an even positive exponent divisible by $M$ and at least $e$. Thus $c$ is a square and $\tau(c)\equiv1\pmod M$. There is a unit $z$ modulo $M$ with $gcz\equiv r\pmod M$, by solving at the prime powers of $M$ separately. Choose a fixed prime $q\equiv1\pmod M$. For the first statement take $n=g c q^j p$ with variable prime $p\equiv z\pmod M$, distinct from all fixed factors. Its divisor count is $2B(j+1)\pmod M$, so varying the fixed choice of $j$ covers the desired subgroup. The prime number theorem in this fixed progression gives the lower count. All auxiliary primes can be chosen to avoid the finitely many previously used.

If $g x^2\equiv r\pmod M$ is solvable, choose a unit $z$ with $g c z^2\equiv r\pmod M$. At prime powers with fixed exponent divide the given $x$ by the unit $\sqrt c$, and at the other primes choose any unit. Take distinct fixed primes $u,v$ in the classes $z,z^{-1}$ respectively, and set

```math
 A=g c u^{2M}v^{2(M-1)}.
```

It has residue $r$ and $\tau(A)\equiv B(2M+1)(2M-1)\equiv-B\pmod M$. For a variable prime $q\equiv1\pmod M$ not dividing $A$, $Aq^j$ gives increment $-B(j+1)\pmod M$. Positive $j$ suffice for every requested multiple.

## How often an allowed transition occurs

Write $M=2^k N$ with $N$ odd, and let $D$ be a requested increment class that is a multiple of $B$ modulo $M$.

If $D\equiv0\pmod{2^k}$, the transition has **positive lower density** among all inputs. Here is a construction requiring no independence assumption about divisor residues. Let $b$ vary over squarefree integers coprime to $M$. Its residue modulo $M$ and $2^{\omega(b)}$ modulo $N$ give finitely many possible pairs $(z,t)$ of units (with the usual trivial classes for modulus 1). For each pair preselect a constant $A=gc q^j p$ as above. Take the primes $p,q$ outside $M$, with $q\equiv1\pmod M$ and $gcpz\equiv r\pmod M$. Choose $j$ so that $2Bt(j+1)\equiv D\pmod N$ and $2^k\mid j+1$. These conditions are compatible because $N$ is odd and $(B,N)\mid D$. Restrict $b$ to be coprime to every preselected constant as well. The remaining squarefree integers have positive lower density by the squarefree sieve. Each gives a valid input $A b$ using the constant for its observed pair. The constants belong to a fixed finite set, so bounding $b$ by $X/\max A$ and accounting for the finite multiplicity gives $\gg_M X$ distinct inputs.

If $D\not\equiv0\pmod{2^k}$, put $j=v_2(D)-v_2(B)$. This is well-defined and nonnegative for an allowed class. If $j\ge1$, the count of inputs up to $X$ has the sharp order

```math
 \asymp_M \frac{X(\log\log X)^{j-1}}{\log X}.
```

For the upper bound, write $n=g w$ as before. We must have $v_2(\tau(w))=j$. Write $w=u v$ for its coprime squarefull part $u$ and squarefree remainder $v$. Then $\omega(v)\le j$. For $u\le\sqrt X$, sum the standard upper bound for integers with at most $j$ distinct prime factors in the squarefree variable and use $\sum_{u\text{ squarefull}}1/u<\infty$. The terms with $u>\sqrt X$ contribute $O(X^{3/4})$ because there are $O(\sqrt z)$ squarefull numbers up to $z$. The one-prime-factor-count bound also follows from the one-linear-form instance of Tenenbaum's Theorem 1 by dyadic summation. [Tenenbaum's fixed-count estimate](https://tenenb.perso.math.cnrs.fr/PPP/omegas-conjoints.pdf)

For the lower bound choose a nonnegative $h$ such that $2^j B(2h+1)\equiv D\pmod M$. The valuation condition gives an odd solution after division at 2, and the odd part is solvable since $(2^j B,N)\mid D$. Use inputs $g c q^{2h}p_1\cdots p_j$, with $q\equiv1\pmod M$ fixed and all primes distinct and outside the fixed support. Take the first $j-1$ primes in the class 1 up to $X^{1/(3j)}$, and the last in the class required for $n\equiv r\pmod M$. The last prime can exceed $\sqrt X$, and the prime number theorem for its fixed progression gives $\gg_M X/(p_1\cdots p_{j-1}\log X)$ choices for each ordered list when $X$ is sufficiently large. The reciprocal sum over distinct small primes gives a factor $\gg_M(\log\log X)^{j-1}$, with at most $(j-1)!$ orderings per input. This proves the lower bound, including $j=1$. When $j=0$ the square congruence criterion and square-root upper bound from the previous section apply; the count within that thinner set can depend on the odd part of $M$.

## Directed reachability using only the frequent transitions

Use the edges $r\to r+2B k\pmod M$. Their targets are exactly the residues congruent to $r$ modulo $d=(2B,M)$. The strongly connected components and outgoing directions are as follows.

| Modulus | Components and directions |
| --- | --- |
| $M$ odd | All residues communicate. |
| $M\equiv2\pmod4$ | The odd and the even residues form separate closed components. |
| $4\mid M$ | Odd residues communicate with one another, as do the residues $2\pmod4$ and the residues $0\pmod4$ within their respective classes. Among different components only $0\pmod4\to2\pmod4$ is possible. |

Here is a descent proving the table without a scan. At primes $p^e\parallel M$ for which $r$ is a unit or $p^e\mid r$, keep that status. At each remaining prime with $a_p=v_p(r)>0$, if $v_p(2B)\le a_p$ we may make the new residue 0 modulo $p^e$. At all other primes keep the residue as it was. These choices are compatible by the Chinese remainder theorem since they agree with $r$ modulo $d$. Each such step removes at least one positive fixed exponent until no further removal is possible.

At termination the remaining positive fixed exponents form $g$, and for each of its primes $v_p(2\tau(g))>v_p(g)$. Hence $g\mathrm{rad}(g)\mid 2\tau(g)$. Because $\tau(g)\le g$ with equality only at 1 and 2, the only possibilities are $g=1$ and $g=2$. In the first case the outgoing choices reach every residue of the original parity if $M$ is even, and every residue if it is odd. The second case can occur only if $4\mid M$ and the original class was $2\pmod4$, since existing positive exponents only disappear in the descent. From that class $v_2(2B)\ge2$ keeps the exact 2-adic valuation 1 throughout, and at $g=2$ all residues $2\pmod4$ are reachable. This proves the directed table. With the less frequent transitions restored the entire graph is strongly connected: odd square edges lead to even residues, even square edges lead to odd residues, and twice-odd-square edges allow the step from $2\pmod4$ to $0\pmod4$. Reachability in these graphs allows different integer representatives at successive edges.

Apply the table after making the period of $S$ a multiple of 4. A set with $o(X/\log X)$ exits must be a union of components closed under their outgoing edges, by the prime construction. The four listed proper nonempty choices are exactly those unions. For odd and even integers the exits are the squares of the corresponding parity. For $2\pmod4$ they are precisely twice the odd squares. Among the nonmultiples of four the exits include every twice odd square and can additionally occur only at odd squares. This gives the stated order in all four cases.

## Consequence for proportional trajectories

Suppose a positive rational $\lambda\ne1$ has $\lambda n$ integral and $h(\lambda n)=\lambda h(n)$ on a nonempty periodic set $S$ with $o(X/\log X)$ exits. Then the only possibilities are **doubling on all odd integers** and **halving on $2\pmod4$**. This remains true if the identity is required at all but a density-zero set of members of $S$: integrality and the divisor ratio at a given integer depend only on its valuations at the finitely many primes in the numerator and denominator of $\lambda$. Any failure recurs throughout a positive-density progression within $S$.

On either of the two sets containing all odd integers, the identity at $n=1$ forces $\lambda$ integral with $\tau(\lambda)=\lambda$, so $\lambda=2$. This fails at 2 if the set also contains $2\pmod4$. The same observation excludes any nonidentity solution on the whole set of integers. On all even integers the denominator divides 2. Choose even inputs with valuations tending to infinity at every prime of $\lambda$; the product formula gives $\tau(\lambda n)/\tau(n)\to1$, so $\lambda=1$. Finally on $2\pmod4$, the denominator again divides 2. The presence of an odd prime in the numerator is impossible by varying its valuation in $n$ and holding the other valuations fixed. Thus $\lambda=2^d$, $d\ge-1$, and the identity says $(d+2)/2=2^d$. The nonidentity solution is $d=-1$.

If any trajectory stays indefinitely in one of the two doubling or halving classes, the two proportional trajectories give a counterexample to coalescence. More generally, any two distinct positive proportional synchronized tails of this map are disjoint even if no residue separation is known: if they met at different index offsets, one tail would satisfy $n_{j+b}/n_j$ equal to a fixed nonunit ratio for all sufficiently large $j$ and a fixed $b>0$. But $h(n)/n\to1$, so this ratio must tend to 1. The classification leaves open the possibility that an individual orbit avoids a frequent exit set. [Odd escape and the remaining coalescence condition](odd-first-square-basins.md)
