# The universal comparison that survives

[Rivero, equation (3)](https://www.numdam.org/item/AIHPB_2012__48_4_1081_0.pdf#page=2) · [Counterexample to convergence](proof.md) · [Sources](audit.md)

Let $X$ be a real Lévy process starting at zero. Allow independent
exponential killing at lifetime $\zeta$, taking $`\zeta=\infty`$
in the unkilled case and requiring drift to minus infinity in that
case. Write
```math
 I=\int_0^\zeta e^{X_s}\,ds,\qquad
 M=\sup_{0\lt s<\zeta}X_s,\qquad F(x)=\mathbb P(M>x).
```
Assume $`F(0)>0`$. This excludes a process confined to the nonpositive
half-line, in particular the negative of a subordinator.

**Theorem.** There are constants $`c,C,h>0`$ depending on the process
such that for every real $x$ and every $`u\ge1`$,
```math
 \begin{aligned}
 c F(x)&\le\mathbb P(I>e^x)\le(1+C)F(x),
 \\ \mathbb P(I>u e^x,\ M\le x)&\le C e^{-hu}F(x).
 \end{aligned}                                               \tag{1}
```
In particular the ratio stays bounded above and away from zero under
these general hypotheses. No regular variation or moment assumption
is needed.

## Passage and a lower estimate

For $`\sigma_y=\inf\{s\ge0:s<\zeta,\ X_s>y\}`$, the finite passage
event has probability $F(y)$ and $`X_{\sigma_y}\ge y`$ there by right
continuity. The strong Markov property, including the memoryless
lifetime in case of killing, gives
```math
 F(y+v)\ge F(y) F(v),\qquad
 \mathbb P(I>e^y)\ge F(y)\,\mathbb P(I>1).                  \tag{2}
```
Indeed the future process relative to the passage point is fresh.
Its contribution to the integral is at least $e^y$ times an independent
copy of $I$. The argument also covers $y<0$, when passage is immediate.
Since $F$ is positive somewhere on the positive half-line, iteration
gives $`F(y)>0`$ for every finite $y$. Since $`I>0`$ almost surely,
passage to some sufficiently high level followed by a fresh copy of
$I$ shows $`\mathbb P(I>1)>0`$.

## How long can the path occupy a unit interval?

Write
```math
 O_y=\int_0^\zeta \mathbf 1_{\{y\lt X_s\le y+1\}}\,ds,\qquad
 V=\int_0^\zeta \mathbf 1_{\{-1\le X_s\le1\}}\,ds .
```
The variable $V$ is finite almost surely by the lifetime or drift
hypothesis. Fix $b>0$ such that $`\mathbb P(V>b)\le1/2`$. For $t\ge0$
stop when accumulated occupation of $`(y,y+1]`$ first exceeds $t$,
using the infimum of those times. This is a stopping time for the
usual right-continuous filtration. It is finite precisely on $`O_y>t`$.
There the accumulated time at the stop is $t$ by continuity, and
the position lies in $`[y,y+1]`$ by right continuity. Indeed there
are visits arbitrarily close on the right of the stopping time.
Thus all future visits require the relative process to be in
$`[-1,1]`$. Strong Markov gives
```math
 \mathbb P(O_y>t+b)\le\tfrac12\,\mathbb P(O_y>t).
```
Since positive occupation requires $M>y$, iteration gives, uniformly
in $y$,
```math
 \mathbb P(O_y>t)\le2e^{-\lambda t} F(y),\qquad
 \lambda=(\log 2)/b.                                       \tag{3}
```

## Sum over levels below the maximum cutoff

On $`M\le x`$ we have
```math
 e^{-x}I\le\sum_{k=0}^\infty e^{-k} O_{x-k-1}.
```
If this exceeds $u$, then for some $k$ the occupation exceeds
$`(1-e^{-1/2})u e^{k/2}`$, by summing a geometric series. Set
$`a=\lambda(1-e^{-1/2})`$ and $`p=F(1)>0`$. Equations (2) and (3)
give
```math
 \begin{aligned}
 \mathbb P(I>u e^x,\ M\le x)
 &\le 2\sum_{k\ge0}e^{-a u e^{k/2}} F(x-k-1)
 \\ &\le 2 F(x)\sum_{k\ge0}p^{-k-1}e^{-a u e^{k/2}}
 \le C F(x)e^{-a u/2}.
 \end{aligned}
```
For the last step use $`2u e^{k/2}\ge u+e^{k/2}`$. The resulting
constant $`C=2\sum_{k\ge0}p^{-k-1}\exp(-a e^{k/2}/2)`$ is finite.
Putting $u=1$ and adding the probability of $M>x$ proves (1).
The bound also proves almost sure finiteness of $I$ by letting
$x$ tend to infinity, since $M$ is finite almost surely.
