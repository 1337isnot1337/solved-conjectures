# G1 · Statement of Prove2MeErdosNeyRandomIntervals.crossings_at_zero

For every pair of real numbers $`p,q`$ with $`0<q<p\le1`$ and every function $`u:\mathbb N\to\mathbb R`$ satisfying $`0\le u(i)\le1`$ for every natural $`i`$, put
```math
 W=\mathrm{gapSum}\ p\ q\ u,\qquad A=\mathrm{critical}\ p\ q .
```
The conclusion is the conjunction of the two assertions below. All sequence limits are along natural indices tending to $`+\infty`$.

## Almost-everywhere assertion

For $`\mathrm{drawLaw}`$-almost every $`\omega`$, put $`C=\mathrm{changeCount}\ p\ q\ u\ \omega`$. All three statements hold together for such $`\omega`$.

**1.** $`C(t)\to+\infty`$ if and only if $`W(t)\to+\infty`$.

**2.** If $`W(t)\to+\infty`$, then the real quotient
```math
   \frac{(C(t):\mathbb R)}{2\,W(t)}
```
tends to $`1`$.

**3.** If $`W(t)`$ fails to tend to $`+\infty`$, there exists a natural threshold $`T`$, which may depend on $`\omega`$, such that for every natural $`t\ge T`$,
```math
   \bigl(\mathrm{white}\ p\ q\ u\ \omega\ t\ 0=\mathrm{true}\bigr)
   \quad\Longleftrightarrow\quad
   \neg\,\mathrm{Summable}\ u.
```

## Profile assertion

Outside the almost-everywhere quantifier, for every pair of real numbers $`a,c`$ such that $`a>0`$ and $`\mathrm{HasLogLogProfile}\ u\ a\ c`$ holds,
```math
 W(t)\to+\infty
 \quad\Longleftrightarrow\quad
 (a\lt A)\ \lor\ (a=A\ \land\ c\le 2A).
```
There is no separate sign condition on $`c`$. At $`a=A`$ the upper endpoint $`c=2A`$ is included. The first assertion requires no profile hypothesis.
