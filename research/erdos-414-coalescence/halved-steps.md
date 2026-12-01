# Halving the endpoints of a divisor step

Put $h(n)=n+\tau(n)$, let $C(n)$ denote the coalescence component of $n$, and set $P(n)=\max(1,\lfloor n/2\rfloor)$. The full conjecture is equivalent to the following assertion about local pairs:
```math
 C(P(n))=C(P(h(n)))\qquad\text{for every sufficiently large }n.
```
Thus if even one pair of starts never meets, infinitely many individual divisor steps project to pairs of disjoint orbits under halving. Their separations are at most $\lceil\tau(n)/2\rceil$. For $n=2u$ with $u$ odd the test is automatic, since $h(2u)=2h(u)$. This differs from the [doubling and tripling tests](dilation-descent.md), whose starts are separated by an amount proportional to their height. [Original question](https://www.erdosproblems.com/414) · [Orbit-intersection equivalence](https://arxiv.org/abs/2606.17926)

## Why finitely many failed tests would already be impossible

Suppose the tests hold from $N\ge2$ onward. On each coalescence component $C$, choose a representative $x\ge N$ and set $F(C)=C(P(x))$. This is well-defined. Any two such representatives reach a common vertex, and every step on either finite path to it starts at or above $N$. The projected endpoints of each step have the same component by hypothesis. In particular $C(P(x))=F(C(x))$ uniformly for $x\ge N$.

Fix the orbit from 1. For each fixed $m\ge N$ and every sufficiently large $j$, that orbit contains some $x$ in $[2^j m,2^j(m+1))$. Indeed take the first vertex at or above the left endpoint. The preceding step overshoots by at most $2\sqrt{2^j m}$, using $\tau(u)\le2\sqrt u$; the interval has greater length $2^j$ for all large $j$. Now $P^j(x)=m$, and all the inputs to these $j$ halvings are at least $N$. Consequently
```math
 C(m)=F^j(C(1)).
```
Apply this to any two fixed $m,m'\ge N$ at the same sufficiently large $j$. Both have the same component. Every smaller start reaches this tail as $h(u)>u$, completing the proof. The converse follows directly from connectedness.

## A restriction on which components could account for failed tests

Suppose each individual component contains only finitely many starts $n$ with $C(P(n))\ne C(P(h(n)))$. One can still define $F(C)$ using a threshold depending on $C$, by the same common-vertex argument. If the conjecture is false, **every forward orbit of $F$ consists of distinct components**.

Indeed, a repetition gives a finite cycle of components. Take $N$ larger than all thresholds on that cycle and choose an original $h$-orbit in one of its components $C_0$. This orbit also enters every interval $[2^j m,2^j(m+1))$ for any fixed $m\ge N$ and all sufficiently large $j$. At each halving the component lies on the cycle, so the common threshold suffices all the way down. Thus $C(m)=F^j(C_0)$ for all large $j$. Comparing two $m$ again gives connectedness. In particular, a counterexample with finitely many coalescence components would have infinitely many failed projected steps within a single component.

## A version using only pairs of multiples of four

Set $Q(n)=4\max(1,\lfloor n/8\rfloor)$. All sufficiently large multiples of four belong to one component if and only if $C(Q(n))=C(Q(h(n)))$ for every sufficiently large $n$. For the forward implication the projected endpoints are both sufficiently large multiples of four. For the converse, define the component map using $Q$ as above. For fixed $m\ge N$ divisible by four and $2^j m\le x<2^j(m+4)$, one has $Q^j(x)=m$. This follows by repeated integer division, since $Q^j(x)=4\max(1,\lfloor x/(4\cdot2^j)\rfloor)$ for $j\ge1$. Every old orbit enters the displayed interval for all large $j$. Comparing multiples of four at the same $j$ proves the assertion.

The original conjecture is therefore also equivalent to the conjunction of these eventual $Q$ tests and the assertion that **every odd start reaches an odd square**. Under the latter assertion every start eventually reaches a multiple of four: an odd start first reaches an even value, and a start $2u$ with $u$ odd follows the double of the odd trajectory until $u$ reaches its first square and then becomes even. Apply this argument to every sufficiently late vertex to obtain arbitrarily large multiples of four on each orbit. Conversely, a permanently odd path and its double are disjoint. [First-square reduction](odd-first-square-basins.md)

These arguments identify the local orbit pairs for which a merger proof is needed. They do not supply those mergers beyond the automatic cases.
