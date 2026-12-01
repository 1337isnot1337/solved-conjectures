# Periodic colorings and the cost of correcting them

Research checkpoint for [Erdős 414](https://www.erdosproblems.com/414). Write $h(n)=n+\tau(n)$. An invariant coloring is any function $C$ on the positive integers with $C(h(n))=C(n)$ for every $n$. The conjecture is equivalent to constancy of every binary invariant coloring. Indeed, intersecting forward orbits define equivalence classes, and the indicator of any one class is invariant.

**Proposition.** Let $P$ be a periodic coloring and let $C$ be any invariant coloring into the same set. If $P$ takes two different values on integers of the same parity, then, for all sufficiently large $X$, the colorings disagree at least $c_P X/\log X$ times up to $X$, for some $c_P>0$. If $P$ has two distinct colors, one on the evens and one on the odds, there are at least $\lfloor\sqrt X\rfloor-1$ disagreements. In particular an eventually periodic invariant coloring is constant.

**Proof of the same-parity assertion.** Take $M$ to be the least common multiple of 2 and a period. Choose $r$ equal to 0 or 1 and a residue $b$ of parity $r$ whose color differs from the color at residue $r$. Such a choice exists by the hypothesis. Set $A=1$ for $r=1$. For $r=0$ take $A$ to be the product of $p^M$ over all primes dividing $M$. Then $M$ divides $A$ in the latter case, and in both cases $\tau(A)\equiv1\pmod M$.

Choose a prime $q\equiv1\pmod M$ and choose a positive exponent $e$ with $2(e+1)\equiv b-r\pmod M$. The congruence is solvable since the right side is even. For each prime $p\equiv1\pmod M$ different from $q$, put $n=Aq^ep$. Its residue is $r$ and its increment is the fixed integer

```math
D=2(e+1)\tau(A)\equiv b-r\pmod M.
```

The endpoint $h(n)=n+D$ therefore has color $P(b)$, using residue notation. These edges are pairwise vertex-disjoint. The starts are distinct, the ends are translates of the starts, and the two residue classes are different. Each edge requires at least one disagreement with $C$. The prime number theorem for the fixed progression $1\pmod M$, applied up to $(X-D)/(Aq^e)$, gives the claimed lower bound.

**Proof for the parity coloring.** For every positive $s$, divisor pairing shows that $\tau(s^2)$ is odd and at most $2s-1$. The edge from $s^2$ ends strictly between $s^2$ and $(s+1)^2$, with the opposite parity. These edges are vertex-disjoint. Those with $1\le s<\lfloor\sqrt X\rfloor$ already give the claimed count. In fact the square edges are exactly the edges on which the parity coloring itself changes.

If $C$ is eventually periodic, take a periodic extension $P$ of its tail. The two bounds force $P$ to be constant. Every orbit tends to infinity since $h(n)>n$, so the tail color propagates to every starting value.

**Gap.** These witnesses join *residue classes* using different starting integers. An arbitrary nonperiodic invariant coloring can separate integers in the same residue class. The argument does not join two prescribed orbits.
