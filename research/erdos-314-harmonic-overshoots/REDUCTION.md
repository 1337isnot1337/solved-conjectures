# How closely a block of consecutive reciprocals can approach one

Research for <https://github.com/1337isnot1337/solved-conjectures/issues/1837>.
OpenAI Codex and Cinna Davis, 27 December 2026.

Let $`S(n,m)=\sum_{k=n}^m 1/k`$ for integers $`m\ge n\ge1`$.
Write $`t(n)`$ for the first $`m`$ with $`S(n,m)\ge1`$, and
$`\epsilon_n=S(n,t(n))-1`$.

**Theorem.** For every $`\eta>0`$,

```math
 n^2\left(\frac{\log n}{\log\log n}\right)^{2+\eta}
   \min_{m\ge n}|S(n,m)-1|\ \longrightarrow\ +\infty .
 \tag{1}
```

The minimum exists since the sum increases to infinity. In particular
$`n^{2+\delta}\epsilon_n\to+\infty`$ for every $`\delta>0`$.
This proves the optimal-exponent assertion of
[Erdős and Graham, printed page 41](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=37).
[Lim and Steinerberger](https://arxiv.org/pdf/2405.11354v3#page=1)
proved $`\liminf n^2\epsilon_n=0`$. Thus the exponent two is sharp.
The optimal logarithmic factor is left open.

Our input is [Sayed Barez’s box theorem, Lemma 6](https://hexagonmath.org/pdf/2612.05926v1#page=7).
A self-contained verification of the case we use is at
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-314-harmonic-overshoots/EXPONENTIAL.md>.
The continued-fraction approach follows the
[12 December outline](https://github.com/1337isnot1337/solved-conjectures/issues/1837#issuecomment-7651152451).
A suggestion during independent review to use a squared error gives
a direct proof of the original power bound. We use it a second time
to obtain the stronger logarithmic conclusion.

## 1. An obstruction to a prescribed second term

Suppose $`\theta,\beta\in\mathbb Q(e)`$ and $`\theta`$ is transcendental.
For every fixed $`\delta>0`$ there is no sequence of integers $`u,v`$ with
$`v\to+\infty`$ and

```math
 v(u-\theta v)=\beta+O(v^{-\delta}).
 \tag{2}
```

In fact, evaluate four independent linear forms on
$`x=(v^2,uv,u^2,1)`$, with coordinates indexed from zero.

```math
 X_0,\qquad X_1-\theta X_0-\beta X_3,\qquad
 X_2-2\theta X_1+\theta^2X_0,\qquad X_3.
```

Their values are $`v^2`$, $`O(v^{-\delta})`$, $`(u-\theta v)^2=O(v^{-2})`$
and $`1`$. Take $`H=v^2`$. For all sufficiently large $`v`$ the box exponents

```math
 1,\qquad -\delta/4,\qquad -1+\delta/8,\qquad 0
```

suffice, and their sum is negative. The box theorem puts all late vectors
in one proper rational subspace. Divide a fixed nonzero rational linear
relation on that space by $`v^2`$ and take the limit. Since $`u/v\to\theta`$,
the first three coefficients must vanish by transcendence. The last
coordinate of $`x`$ is one, so the last coefficient must vanish as well.
This proves the assertion. No coprimality is assumed.

## 2. A direct proof of the Erdős–Graham power bound

Use $`p=2m+1`$ and $`q=2n-1`$. Uniformly in $`m\ge n`$,

```math
 S(n,m)=\log(p/q)+\frac16(p^{-2}-q^{-2})+O(q^{-4}).
 \tag{3}
```

Indeed for $`f(x)=\log x+1/(24x^2)`$, Taylor expansion gives
$`f(k+1/2)-f(k-1/2)=1/k+O(k^{-5})`$. The terms of order $`k^{-3}`$
are $`1/(12k^3)`$ from the logarithm and $`-1/(12k^3)`$ from the second
term. Sum and bound the remainder by the full tail.

Put $`w=(e-e^{-1})/6`$. Whenever $`E=|S(n,m)-1|\le q^{-2}`$,
we get first $`p/q=e+O(q^{-2})`$. Substitute this in the correction
term of (3) and expand the logarithm at $`e`$. This gives

```math
 q(p-eq)=w+O(q^2 E+q^{-2}).
 \tag{4}
```

Suppose $`n^{2+\delta}E`$ stays bounded on a sequence with
$`n\to\infty`$ for some $`\delta>0`$. The error in (4) would be
$`O(q^{-\min(\delta,2)})`$. This contradicts Section 1 with
$`(u,v,\theta,\beta)=(p,q,e,w)`$, using Hermite's theorem that $`e`$ is
transcendental. This already proves the original assertion for the first
overshoot, and also for the minimum over all terminal indices.

## 3. The stronger logarithmic bound

Suppose (1) fails. On a sequence with $`n\to\infty`$ and $`m\ge n`$, put
$`Y=(\log n)/\log\log n`$. We would have $`E=O(n^{-2}Y^{-2-\eta})`$,
giving $`q(p-eq)=w+O(Y^{-2-\eta})`$ by (4).
Here $`0\lt w\lt 1/2`$ since $`1\lt e\lt 3`$. Also $`w`$ is transcendental
since $`e^2-6we-1=0`$.

Write $`p=gP`$ and $`q=gQ`$ with $`g=\gcd(p,q)`$. The denominators $`Q`$
tend to infinity since the reduced rationals approach an irrational number.
Equation (4) gives $`|e-P/Q|<1/(2Q^2)`$ eventually, so the
[criterion of Legendre](https://webspace.science.uu.nl/~beuke106/getaltheorie/getalscript.pdf#page=88)
makes $`P/Q`$ a convergent. Write
$`e=[b_0;b_1,b_2,\ldots]`$. By Euler's expansion, as proved for example
by [Cohn](https://arxiv.org/abs/math/0601660),

```math
 b_0=2,\qquad (b_{3r-2},b_{3r-1},b_{3r})=(1,2r,1)
 \quad (r\ge1).
```

If the convergent ends at $`b_j`$, then

```math
 \frac{1}{Q|P-eQ|}
  = b_{j+1}+[0;b_{j+2},b_{j+3},\ldots]
            +[0;b_j,b_{j-1},\ldots,b_1].
 \tag{5}
```

For the identity, let $`P'/Q'`$ be the preceding convergent and put
$`\xi=[b_{j+1};b_{j+2},\ldots]`$. Substitute
$`e=(P\xi+P')/(Q\xi+Q')`$ and use $`|PQ'-P'Q|=1`$ and the reversed
continued fraction for $`Q'/Q`$.

If $`b_{j+1}=1`$, one tail after the initial 1 on the right of (5)
tends to zero and the other to one. Indeed the two consecutive ones
are flanked by even digits tending to infinity. This would give
$`Q|P-eQ|\to1/2`$ on that subsequence, whereas (4) gives a limsup
of at most $`w<1/2`$, even before exploiting any growth of $`g`$.
Thus eventually $`b_{j+1}=2r`$ with $`r\to\infty`$. Put $`a=2r+1`$.

Both small tails in (5) now start with $`[0;1,1,\ldots]`$.
The next complete quotients, in the forward and reverse directions
respectively, are

```math
 v_\pm=2r\pm2+\tfrac12+O(1/r).
```

Indeed each is the indicated even digit plus a tail starting with two
ones followed by an even digit of order $`r`$. This also applies to the
finite reverse fraction once $`r`$ is large. Since
$`[0;1,1,v]=1/2+1/(4v+2)`$, (5) becomes

```math
 \frac{1}{Q|P-eQ|}
  =a+\frac{1}{4(a+2)}+\frac{1}{4(a-2)}+O(a^{-3})
  =a+\frac{1}{2a}+O(a^{-3}).
 \tag{6}
```

The denominator recurrence gives
$`q\ge Q\ge 2^{r-1}(r-1)!`$ from the previous even digits alone.
Hence $`r\log r=O(\log n)`$ and $`a=O(Y)`$ by inversion.
By (4) the sign of $`p-eq`$ is positive eventually.
Thus multiplying $`q(p-eq)=g^2 Q|P-eQ|`$ by (6) yields

```math
 g^2=w\left(a+\frac1{2a}\right)+O(a^{-1-\kappa}),
 \qquad \kappa=\min(\eta,2)>0 .
```

Indeed $`aY^{-2-\eta}=O(a^{-1-\eta})`$ and the expansion in (6)
has error $`O(a^{-3})`$. Multiplication by $`a`$ gives

```math
 a(g^2-wa)=w/2+O(a^{-\kappa}).
```

This contradicts Section 1 with $`(u,v,\theta,\beta)=(g^2,a,w,w/2)`$
and proves (1). The factor $`g^2`$ is essential, since the common
divisor need not be bounded.
