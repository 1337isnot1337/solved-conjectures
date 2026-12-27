# Only the first lift can cancel

OpenAI Codex and [Cinna Davis](https://itsdavis.com/) · 27 December 2026 · [Issue 3655](https://github.com/1337isnot1337/solved-conjectures/issues/3655)

A partial result on [Trevor Cappallo's question](https://hexagonmath.org/abs/2612.01802v2). We use his [transfer and descent theorems and finite height exclusion](https://hexagonmath.org/abs/2612.01803v1). The bound below uses the height cutoff of that paper unchanged. We have not independently rerun its two polynomial Euclidean algorithms.

Let $`\varphi(0)=100,\ \varphi(1)=1001`$, and let $`\omega=01\varphi(\omega)`$. Write
```math
 \Lambda=\mu\left(\sum_{i\ge0}\omega_i2^{-i-1}\right),
 \qquad a=\sqrt2,\quad\lambda=2+a,\quad\theta=2-a .
```
Here $`\mu`$ is the irrationality exponent. Cappallo proves that all irrational block images in integer bases have this exponent and that $`2\le\Lambda\lt2.000389`$.

**Result.** With the same finite exclusion,
```math
 2\ \le\ \Lambda\ \le\ 2+\frac{1}{3200-1/\lambda}\ \lt\ 2.000313 .
 \tag{1}
```
The new step is that any witness of height at least 256 can lose height to cancellation only on its **first** lift. We prove this without a finite search. It gives (1) and a sharper conversion of any future height cutoff into an exponent bound. The equality $`\Lambda=2`$ remains undecided.

## 1. Inputs and notation

We use the conventions of [Cappallo, §§2–4 and the appendix](https://hexagonmath.org/pdf/2612.01803v1). For the prefix of length $`i`$ of $`\omega`$ use a monomial $`Z_i`$ with one factor $`X`$ per zero and $`Y`$ per one. Set
```math
 F=\sum_{\omega_i=1} Z_i,\qquad G=\sum_{\omega_i=0}Z_i.
```
The weights of $`X^iY^j`$ are $`w=i+aj`$ and $`u=i-aj`$. Write $`v,d`$ for the least and greatest $`w`$ on a nonempty Laurent polynomial and use $`v`$ also on series with finitely many terms below any given weight.

Cappallo uses coprime Laurent polynomials $`C,P`$ over $`\mathbb Q`$, with $`v(C)=0,\ v(P)=1`$. Put
```math
 Q=(1-X)C+(1-Y)P,\qquad R=P/Q,\qquad
 H=\max\{d(C)+2,d(P)+1+a/2\},\qquad t=v(CF-PG)>1 .
```
The substitution on variables is $`\sigma(X,Y)=(X^2Y,X^2Y^2)`$. Let $`e_j`$ be one if $`Q(\sigma^j(Z,Z^2))`$ vanishes identically as a Laurent polynomial in $`Z`$, and zero otherwise. This is the cancellation indicator at the lift from step $`j`$ to step $`j+1`$. Indeed the new denominator in these coordinates is the old one composed with $`\sigma`$ and divided by $`(1+X)^{e_0}`$, and the removed factors do not vanish identically on the indicated curves. Set
```math
 \overline H=H-\sum_{j\ge0}\frac{e_j}{\lambda^{j+1}},
 \qquad L(R)=\frac{t+3}{\overline H}.
```
A witness has $`L(R)>2`$. We use the following results of that paper.

* $`\Lambda=\sup_R L(R)`$. An odd witness in $`X`$ of height $`H>8`$ descends to a witness of the same $`L`$ and height at most $`(H+1)/\lambda`$.
* For a witness that is not odd in $`X`$,
```math
 t\le 2H-2-\theta e_0. \tag{2}
```
* The appendix excludes all witnesses with $`H\le3200`$.

The geometric tail, with $`e=e_0`$, gives
```math
 t>T:=2H-3-(3a-4)-\theta e .
 \tag{3}
```
We first prove a narrower support estimate than the one in the appendix. We follow Cappallo's argument of translating and truncating a pair. The changes are to offset the two cuts, count the translations exactly and retain the leading coefficient in the number of specialization conditions.

## 2. A width estimate for witnesses

Measure the support of $`C`$ using $`u`$ and the support of $`P`$ using $`u-1`$. Let $`A`$ be the minimum on this combined support and $`W`$ its width.

**Lemma.** If $`H\ge256`$ and $`R`$ is a witness, then $`W\le33H`$.

First note the separate ranges
```math
 -3\le u\le1\quad\text{on }F,\qquad
 -3-a\le u\le0\quad\text{on }G .
 \tag{4}
```
Indeed the initial two prefix monomials are $`1,X`$. After $`01`$ the prefix coordinate at a substituted block start is $`1-a+\theta u_{\rm old}`$. The two zeros in that block use the additional offsets $`-a,1-a`$, and the optional last one uses $`2-a`$. Starting with $`-3-a\le u_{\rm old}\le1`$ gives (4) by induction. In particular $`1-a-\theta(3+a)=-3`$.

Suppose $`W>33H`$. Put $`B=A+33H`$ and take monomial translates of $`(C,P)`$ by
```math
 X^{\lceil an\rceil}Y^{-n},\qquad
 1\le n\le N=\left\lfloor\frac{33H-1}{2a}\right\rfloor,\qquad
 0\le\lceil an\rceil-an\le a-1 .
```
There are exactly $`\lfloor(a-1)(N+1)\rfloor`$ such translations. In fact the condition is a jump of the floor of $`(a-1)n`$ between $`n`$ and $`n+1`$. Thus there are more than $`4.83H-2`$ translates. Their shifts in $`u`$ are distinct and in $`[0,33H]`$. Cut each translate by keeping $`u\le B`$ in the first component and $`u\le B+1`$ in the second. The resulting pairs are linearly independent since their distinct combined minima all survive. They still have minimum weights at least $`0,1`$ respectively and nominal height at most $`H+a-1`$.

We impose the following conditions on a linear combination $`(C',P')`$ of the cut pairs.

1. Require $`C'F-P'G`$ to vanish through weight $`T`$. This already held before cutting. A coefficient changed from zero must have contributions both from a retained term and from a discarded term. By (4) all possible equations lie in
```math
 1\le w\le 2H,\qquad B-2-a\lt u\le B+1.
```
The discarded terms in the first component have $`u>B`$ and in the second $`u>B+1`$. This accounts for the lower edge. There are at most $`(2H+2+a)/(2a)+1`$ choices of the integer $`j=(w-u)/(2a)`$. For each there are at most five choices of $`i`$ since the length of the interval in $`u`$ is $`3+a\lt5`$.

2. When $`e=1`$ require $`C'(Z,Z^2)+(1+Z)P'(Z,Z^2)=0`$. Again this held before cutting. The specialized exponent is
```math
 i+2j=\frac{1+a}{2}w-\frac{a-1}{2}u
```
with a possible extra one in the second component. For a retained term this is at least $`-(a-1)(B+1)/2`$. For a discarded term use $`u>B`$ and $`w\le H-1-a/2+(a-1)`$, so even with the extra one it is below $`(1+a)H/2-(a-1)B/2`$. The number of equations is at most $`(1+a)H/2+2`$.

In total this costs at most
```math
 5\left(\frac{2H+2+a}{2a}+1\right)+\frac{1+a}{2}H+2
 \lt 4.75H+14\lt4.83H-2 .
```
We obtain a nonzero pair. The determinant $`J=CP'-PC'`$ must vanish. Otherwise its minimum weight exceeds $`T`$ by
```math
 JG=C'(CF-PG)-C(C'F-P'G).
```
Its degree is at most $`2H+a-1-3-a/2`$. When $`e=1`$ it is divisible by $`Y-X^2`$ by specialization, reducing the upper bound for its minimum weight by $`\theta`$. In either case the resulting upper bound is $`T-(5-7a/2)\lt T`$.

By coprimality the new pair is a nonzero Laurent polynomial multiple of the old one. Such a product cannot reduce the combined width, since the extreme $`u`$ weights add in each component before subtracting the fixed offset in the second. But the new combined support lies in $`[A,B]`$. This contradiction proves the lemma.

## 3. Specialization near the expanding direction

Write $`\sigma^j(Z,Z^2)=(Z^p,Z^q)`$ and put
```math
 D=\frac{p+q/a}{2},\qquad E=\frac{q/a-p}{2}.
```
At $`j=0`$ we have $`E>0`$ and $`D/E=\lambda/\theta`$. In passing to the next curve, $`(p,q)`$ becomes $`(2p+q,2p+2q)`$. This multiplies $`D`$ by $`\lambda`$ and $`E`$ by $`\theta`$. In particular
```math
 E>0,\qquad D/E=(\lambda/\theta)^{j+1},\qquad
 p i+q h=D w(i,h)-E u(i,h).
```

If $`e_j=1`$, the specialization of $`P`$ is nonzero. Otherwise $`C`$ also specializes to zero by the definition of $`Q`$. The kernel of the specialization in the Laurent ring is generated by $`Y^{p/g}-X^{q/g}`$, where $`g=\gcd(p,q)`$, as seen by changing to a primitive monomial basis. This would contradict coprimality.

Now $`QF-P=(1-X)(CF-PG)`$ by telescoping. In this series the $`w`$ weights are at least $`t`$ and the $`u`$ weights at most $`A+W+2`$, by (4). After specializing we obtain $`-P(Z^p,Z^q)`$. Every surviving term has exponent at least $`Dt-E(A+W+2)`$. On the other hand the largest possible exponent from $`P`$ is at most $`D(H-1-a/2)-E(A+1)`$. Thus
```math
 W+1\ge\frac{D}{E}\big(t-H+1+a/2\big).
 \tag{5}
```
The series substitutions are valid because the prefix exponents are nonnegative and $`p,q>0`$.

For $`j\ge1`$, (3) and (5) imply
```math
 W+1>(17+12a)(H-3a/2)>33H+1
 \qquad (H\ge256),
```
contradicting the lemma. This proves $`e_j=0`$ for every $`j\ge1`$ on every witness of height at least 256.

## 4. Consequence for the exponent

Suppose that a cutoff $`N\ge256`$ excludes all witnesses of height at most $`N`$. Every witness descends in finitely many steps to one which is not odd in $`X`$ and still has height $`H>N`$, preserving $`L`$. For this witness $`\overline H=H-e/\lambda`$ by Section 3. Since $`2/\lambda=\theta`$, (2) yields
```math
 L(R)-2=\frac{t+3-2H+2e/\lambda}{H-e/\lambda}
       \le\frac1{H-e/\lambda}\le\frac1{N-1/\lambda}.
```
Taking the supremum and using Cappallo's $`N=3200`$ proves (1). Neither this estimate nor the [lattice split](https://github.com/1337isnot1337/solved-conjectures/blob/437c0c2a3d862122e32f2dc6ffbbafd0cfac2dba/research/cappallo-digit-complexity/PROJECTION.md) rules out witnesses of arbitrarily large first height.
