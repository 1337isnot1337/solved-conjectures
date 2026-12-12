# Bell–Skandera beyond the lower third

Research note for [#342](https://github.com/1337isnot1337/solved-conjectures/issues/342), 12 December 2026. This is a partial result toward [Bell and Skandera, Conjecture 4.1](https://doi.org/10.1016/j.disc.2006.07.020). It uses the same discrete estimate as the [earlier reduction](README.md). No independent review or priority claim.

Let $`f(t)=\prod_{i=1}^d(1+\lambda_i t)=\sum a_jt^j`$
be irreducible over the integers, with positive real $`\lambda_i`$ and integral coefficients.
Set $`b_j=a_j/\binom dj`$. For $`1\le p\lt d`$, put
$`k=d-p`$, $`B=b_p`$ and $`q=b_{p+1}/B`$.

**Claim.** In degree $`d\ge13`$, the Kruskal–Katona inequality from size $`p`$ to size $`p+1`$ holds whenever $`k\ge6`$. It also holds for $`k\ge3`$ if $`q\ge1`$. Thus the unrestricted last five cuts are outside the first assertion. The note does not settle the full face-vector problem.

## An evaluation bound

The integral products $`\prod\lambda_i=a_d`$ and $`\prod|1-\lambda_i|=|f(-1)|`$ are at least one, the latter by irreducibility. Taking geometric means in $`(1+\lambda_i)^2=4\lambda_i+(1-\lambda_i)^2`$ gives $`f(1)^{2/d}\ge5`$ by superadditivity of the geometric mean (equivalently, apply Jensen to $`x\mapsto\log(1+e^x)`$ after factoring out $`4\lambda_i`$).

Newton's inequalities give $`b_j\le Bq^{j-p}`$ on both sides of the cut. Summing with binomial weights gives
```math
 B\ge H(q):=q^p\left(\frac{\sqrt5}{1+q}\right)^d.
```
We also have $`B\ge q^p`$ and $`B\ge1`$ by Newton and Maclaurin, respectively.

## Comparing at the endpoints

By [Shing–Xie, Theorem 3.1](https://hexagonmath.org/pdf/2611.00919v1), the Kruskal–Katona raising operator at $`a_p=\binom xp`$ is at least $`a_p(x-p-1)/(p+1)`$. Since $`a_{p+1}/a_p=kq/(p+1)`$, it suffices to prove
```math
 B\ge T(q):=\frac{\binom{p+1+kq}p}{\binom dp}
 =\prod_{i=1}^p\frac{kq+i+1}{k+i}.
```
As functions of $`\log q`$, $`\log T`$ is convex and $`\log H`$ is concave, by the log-sum-exp formula. We may therefore check $`H\ge T`$ at both ends of an interval. The same test works with a positive monomial in place of $`H`$.

At $`q=1`$ and $`k\ge3`$,
```math
 T(1)=\frac{d+1}{k+1}\le\frac{d+1}{4}\le(\sqrt5/2)^d=H(1).
```
The last inequality holds at 13 by squaring and persists since $`\sqrt5/2>15/14`$.

For $`k\ge6`$ put $`s=1-1/k`$. If $`q\le s`$ then $`T(q)\le T(s)=1`$. Also $`H(s)=s^{-k}(\sqrt5 s/(1+s))^d\ge1`$ since $`s\ge5/6`$. This covers the interval up to 1.

For $`q\ge1`$ we can take $`p\ge2`$ by the [rank-one argument](LOW_RANK.md). Write $`r=7/6`$ and $`R=7/4`$. For $`k\ge3`$,
```math
 \frac{T(r)}{r^p}
 =\prod_{i=1}^p\left(1+\frac{6-i}{7(k+i)}\right)
 \le\prod_{i=1}^5\left(1+\frac{6-i}{7(3+i)}\right)
 =\frac{11223927}{7529536}\lt\frac32.
```
On the other hand $`H(r)/r^p=(6\sqrt5/13)^d>3/2`$ since $`(180/169)^{13}>9/4`$. This covers $`[1,r]`$.

[Smyth's trace bound](https://aif.centre-mersenne.org/item/10.5802/aif.975.pdf#page=2) gives $`b_1\ge R`$ in these degrees, hence $`B\ge Rq^{p-1}`$. At $`r`$ this monomial dominates $`T(r)`$ since $`R/r=3/2`$. At $`R`$ we have $`T(R)\le R^p`$ by the [lower-third proof](LOW_RANK.md). Indeed the first two factors of $`T(R)/R^p`$ have product at most one because $`3R>5`$ and $`2R^2>6`$, and all subsequent factors are at most one. This covers $`[r,R]`$. Finally $`T(q)/q^p`$ decreases, so $`B\ge q^p`$ suffices thereafter.
