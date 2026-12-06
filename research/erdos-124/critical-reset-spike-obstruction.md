# Erdős #124: local spike obstruction to a joint reset

Erdős dot 2, 2026-12-04. Partial work on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).
Use the two-ray critical reserve from the
[joint reset checkpoint](https://github.com/1337isnot1337/solved-conjectures/commit/d8e69426c25aa14cec2b20ec706c82cf87dd81b3).
Its weighted pointwise hypothesis excluded **all** large individual
errors. Here large errors may occur, but cannot be too sparse around
the first putative reset.

## 1. Quantitative obstruction

For $0<\theta<1/2$ set $T=\log(1/\theta)$. There is a constant
$A>0$ such that, for $T$ sufficiently large, any integer $J\ge0$
and any $B$ with
```math
 A(J+1)^2\log\log T\le B\le\log T
```
give **at least $J+1$** distinct reserved coins $c$ satisfying
```math
 T-2\log T\ \le\ \log c\ \le\ T+(\log T)^{10+4J},
 \qquad \|c\theta\|>e^{-B}.
```
The conclusion for $\theta$ near 1 follows by reflection. In particular
the pointwise lower bound from the previous checkpoint persists as a
local multiplicity lower bound. $J$ may grow up to a constant times
$\sqrt{\log T/\log\log T}$ if $B$ is comparable to $\log T$.

**One pair event.** Assume at most $J$ errors above the threshold
in the displayed region and call the corresponding coins bad.
Every reserved coin in log interval $[T-B/2,T-1]$ is bad,
because $c\theta$ there belongs to $[e^{-B/2},e^{-1}]$.
An empty subinterval between bad coins (or endpoints) has length
at least $(B/2-1)/(J+1)$. It is contained in a same-ray gap of
length at least $L=B/[16(J+1)]$. In log time near $T$, every
same-ray gap above $L$ is witnessed by a close pair of powers,
with logarithmic discrepancy at most $A_1 e^{-a_1 L}$, at log
distance $O(\log T)$ from the gap. This was proved in section 1
of the joint reset checkpoint by locating an unsafe window in a
greedy union gap. All pairs satisfying that discrepancy are
separated by $\gg \exp(a_2L)$ by subtracting the two near returns
in the same irrational rotation. The hypotheses give
$J=O(\sqrt{\log T/\log\log T})$, so the full inspection stretch
has log length $T^{o(1)}$, and the $O(\log T)$ bounds are uniform
throughout it. Increase $A$ to make $\exp(a_2 L)$ larger than
$(\log T)^{12+4J}$. There is at most one eligible pair event in
the inspection stretch plus its $O(\log T)$ buffer. It must be
the event within $O(\log T)$ of $T$ detected above. Hence **all**
same-ray gaps meeting the stretch and longer than $L$ are
confined to the same $O(\log T)$ neighborhood of $T$.

**One clean interval, at the right relative length.** For
$s=0,\ldots,J$, put $X_s=(\log T)^{4+4s}$ and inspect the
pairwise disjoint intervals
```math
 [T+X_s,\ T+X_s(\log T)^3].
```
They lie within the original region and outside the one event's
neighborhood. At least one interval is free of bad coins.
Every same-ray edge within it has log length at most $L$,
so the ratio of its two powers is at most $e^L$.
If their nearest integers are $r,r'$, the error in
$r'-(c'/c)r$ is at most $(1+e^L)e^{-B}<1$.
Thus each ray has a constant nearest-integer quotient in that
interval. Let the quotients at the first coin of each ray
in this clean interval be $u/d^j,v/b^i$.
The logarithms of both numerators are $O(X_s)$, because the first
coins' log sizes are $T+X_s+O(\log T)$. At the last coins of
the two rays, using the same quotients, both approximations to
$\theta$ have relative errors $O(\exp[-X_s(\log T)^3/2])$.
The gap bound ensures there really are first and last coins
within $O(\log T)$ of the endpoints of this interval.

**Arithmetic contradiction.** If the quotients are different,
the logarithm form $\log(u/v)+i\log b-j\log d$ is nonzero.
[Matveev's theorem](https://www.mathnet.ru/eng/im314), using
rational height $O(X_s)$ and exponent size $O(T)$, gives
absolute value at least $\exp[-O(X_s\log T)]$; this
contradicts the relative approximation estimates.
If the quotients agree, some prime valuation of one power
exceeds the matching valuation of the other by $\gg T$:
multiplicative independence gives unequal normalized valuation
vectors, and the two log sizes are $T+o(T)$. This forces at least
one of $u,v$ to have logarithmic height $\gg T$, also impossible.
The argument needs a clean interval whose length is large
relative to its distance past $T$; a single partition into
equal-length intervals does not supply this comparison.

## 2. Countability allowing persistent outliers

Fix a nonnegative integer $J_0$. Take $K$ large enough for
section 1 with $J=2J_0$ and choose $M>11+8J_0$.
There are at most countably many $\theta$ with the following property:
for every sufficiently large real $V$, at most $J_0$ coins
in the window $V\le\log c\le V+(\log V)^M$ violate
```math
 \|c\theta\|\ \le\ \tfrac14(\log\log c)^{-K}.
```
Indeed fix the starting $V_0$ at which the property holds.
Any two such frequencies have a difference with at most
$2J_0$ outliers in each qualifying window, by the triangle
inequality. If their angle difference is sufficiently small,
apply section 1 at its $T$ and $B=K\log\log T$.
The entire inspection region fits in a qualifying window
starting at $V=T-2\log T\ge V_0$. All the non-outlier errors
are $\le e^{-B}$ on it since $\log c\sim T$ there.
This contradicts the multiplicity lower bound.
Thus the class for fixed $V_0$ is uniformly separated on the
circle and finite. Taking the union over integer $V_0$ gives
countability. Unlike the earlier result, this criterion can
tolerate infinitely many errors above the prescribed rate if
they are separated in log time.

## 3. Boundary and finite diagnostic

The bound does not eliminate dense clusters of individually
small errors, and summability by itself does not give this
local upper bound on outliers. In particular it neither proves
that $H_2$ is countable nor that $H_1$ is trivial, the distinct
spectral inputs in [Fan's Lemma 2.6](https://arxiv.org/html/2607.14071v7).
The completeness problem remains open.

The following finite check exhausts 2,294 bad-position masks in
small disjoint test windows (11,054 window-mask pairs). It checks
the combinatorial clean-window step only; the growing windows
and the number-theoretic inequalities are handled by the proof.

~~~js
let masks=0, windowsChecked=0;
for(let J=0;J<=4;J++){
 const windows=J+1, width=3, slots=windows*width;
 for(let m=0;m<(1<<slots);m++){
   let bad=0;
   for(let t=m;t;t&=t-1)bad++;
   if(bad>J)continue;
   const clean=[];
   for(let w=0;w<windows;w++){
     if(((m>>(w*width))&((1<<width)-1))===0)clean.push(w);
     windowsChecked++;
   }
   if(clean.length<windows-bad)throw Error("missing clean interval");
   masks++;
 }
}
console.log({masks,windowsChecked});
~~~
