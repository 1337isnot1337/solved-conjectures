# Common weights in Green's long-gap problem

[Issue #1500](https://github.com/1337isnot1337/solved-conjectures/issues/1500) · [Sources and scope](sources.md)

Green asks whether every set of $`\lfloor\sqrt p\rfloor`$ points modulo every sufficiently large prime has a nonzero dilate missing $`\lfloor100\sqrt p\rfloor`$ consecutive residues. This is equivalent to a progression in the complement. The universal question remains open here.

We prove a sharp obstruction to making the counts regular in many directions at once. The weights can be chosen **after** seeing the entire sampled progression, including its position and direction. All offsets and all directions tested lie inside a block of a fixed multiple of the mean spacing, where the multiple can depend on the precision. There is no averaging over the entire field once the weights are chosen.

## The local optimization theorem

Let $`n=|A|`$ for $`A\subset\mathbb F_p`$ and put $`h=p/n`$. We need only $`n,h\to\infty`$. Draw $`x,d`$ independently uniformly in $`\mathbb F_p,\mathbb F_p^\times`$ and put

```math
 S=\{j\in\mathbb Z:x+jd\in A\}.
```

Fix $`L\gt0`$. For an integer $`b\ge 1`$ let

```math
 F_b=\left\{\pm\prod_{i=1}^b p_i^{e_i}:0\le e_i\lt b\right\},
 \qquad Q_b=\max F_b,\qquad T_b=\lfloor bQ_bh\rfloor,
```

where $`p_i`$ is the $`i`$-th prime. Define

```math
 D_b(S)=\min_{w:S\to[0,\infty)}
 \mathbb E_{q,t}\left(
 \sum_{\substack{0\le j\lt Lh\\t+qj\in S}}w(t+qj)-L
 \right)^2,
```

where $`q,t`$ are independently uniform on $`F_b`$ and the integers in $`[-T_b,T_b]`$. We can truncate every weight at $`L`$ without increasing any loss. Only indices of absolute value at most $`(b+L)Q_bh`$ enter the optimization.

**Theorem.** With $`c_L=L^2/(L+1)`$,

```math
 \lim_{b\to\infty}\limsup_{n,h\to\infty}
 \sup_{|A|=n}\mathbb E_{x,d}|D_b(S)-c_L|=0.
```

In particular, given $`\epsilon\gt0`$, one can fix a finite family of integer multipliers and a finite block length in units of $`h`$ so that with probability at least $`1-\epsilon`$, **every** common choice of weights has mean squared error at least $`c_L-\epsilon`$. The constant weight $`L/(L+1)`$ attains the limiting expected value.

## Proof

Use $`H=\mathbb R\times\widehat{\mathbb Z}`$ with measure $`m`$ equal to Lebesgue times Haar probability. Write $`z_j=(j/h,j)`$, embedding integers diagonally in the profinite coordinate. On compactly supported continuous tests,

```math
 h^{-1}\sum_{j\in\mathbb Z}\delta_{z_j}\longrightarrow m.
```

Indeed, first partition the marks into classes modulo one fixed integer and use Riemann sums in each class, then approximate by such tests.

Suppose for a sequence $`b\to\infty`$ there are sets for which $`D_b\le c_L-\epsilon`$ on events $`E`$ of probability at least $`\eta\gt0`$. In disproving the iterated lower-tail assertion we may take $`n,h`$ arbitrarily large for each such $`b`$. Take $`p\gt Q_b`$. Condition on $`E`$, pick minimizing weights in $`[0,L]`$, extend them by zero outside the tested block, and then sample $`q,t`$. Put

```math
 X_j=\mathbf 1_{t+qj\in S},\qquad W_j=X_j w(t+qj),
```

using zero off $`S`$. All expectations below include the conditioning and the two final uniform choices.

### Limiting moment measures

Take subsequential vague limits of the following four positive locally bounded measures, respectively labelled $`U,V,Z,P`$:

```math
 \mathbb E\sum_j X_j\delta_{z_j},\quad
 \mathbb E\sum_j W_j\delta_{z_j},\quad
 \mathbb E\sum_j W_j^2\delta_{z_j},\quad
 \mathbb E\sum_{i\ne j} W_i W_j\delta_{(z_i,z_j)} .
```

To see the bounds, hold $`q,t`$ fixed. Before conditioning, $`x+td,qd`$ again have the uniform affine law. Each index has hit probability $`1/h`$. Two distinct indices in any fixed compact real window have joint probability $`n(n-1)/(p(p-1))\le h^{-2}`$ for large $`n`$, since their difference in absolute value is less than $`p`$. Conditioning costs a factor at most $`1/\eta`$ on nonnegative tests. Thus the first three limits are dominated by fixed multiples of $`m`$ and the fourth by a fixed multiple of $`m\otimes m`$. These estimates are uniform in the final choices of $`q,t`$. We pass the moment measures themselves to the limit, so no higher moment estimate is needed.

The measures are invariant under translations of $`H`$, acting diagonally on the last measure. For a fixed translation choose integers $`a`$ with $`z_a`$ tending to that translation and $`|a|=O(h)`$. This can be done by prescribing residues modulo an increasing sequence of factorials that grow sufficiently slowly compared with $`h`$. Shifting the indices by $`a`$ amounts to shifting $`t`$ by $`qa`$. This changes only a proportion $`O(1/b)`$ of the averaging interval. The preceding uniform bounds apply on both ends, and uniform continuity handles the approximation of the translation.

For each nonzero integer $`k`$, restrict all coordinates to $`kH`$ and divide by $`k`$. This preserves each limiting measure. At the finite stage one simply keeps indices divisible by $`k`$ and replaces $`q`$ by $`kq`$. For fixed $`k`$,

```math
 |kF_b\mathbin{\triangle}F_b|/|F_b|\longrightarrow0
```

by translation of the exponent box. The same uniform bounds work for $`kq`$ once $`p`$ exceeds the fixed prime divisors of $`k`$ and $`Q_b`$. The restriction has no boundary problem since $`kH`$ is open and closed.

### Why the off-diagonal density is constant

By translation invariance write

```math
 U=u m,\qquad V=\alpha m,\qquad Z=\gamma m,\qquad
 dP(s,t)=f(t-s)\,dm(s)\,dm(t).
```

The last form follows by changing variables to $`(s,t-s)`$ and applying uniqueness of Haar measure in the first variable. Multiplication by $`k`$ from $`H`$ onto $`kH`$ preserves the measure, since the real factor $`|k|`$ cancels the index of the profinite subgroup. Consequently $`f(kz)=f(z)`$ almost everywhere on $`H`$ for each nonzero integer $`k`$.

The additive adele group of the rationals is $`\mathbb A_{\mathbb Q}=\bigcup_{r\ge1}r^{-1}H`$. Extend $`f`$ to $`r^{-1}H`$ by $`f(rz)`$. Passing to common multiples proves consistency almost everywhere. This gives a bounded measurable function invariant under $`\mathbb Q^\times`$ up to null sets. By [Lagarias and Neshveyev, ergodicity on the full adeles](https://arxiv.org/abs/1211.3256), it is constant almost everywhere. Denote the constant by $`\beta`$.

### Bounds and optimization

For $`B_R=[0,R)\times\widehat{\mathbb Z}`$ with $`R\gt0`$, all limiting measures give zero mass to the relevant boundaries. Before conditioning, the count in $`B_R`$ has mean tending to $`R`$ and variance at most its mean, for every $`q,t`$. The conditional expected squared deviation from $`R`$ is therefore at most $`(R+o(1))/\eta`$. Jensen's inequality gives

```math
 (u-1)^2 R^2\le R/\eta.
```

Letting $`R`$ grow gives $`u=1`$. Cauchy–Schwarz applied to the one-index measures now gives $`\gamma\ge\alpha^2`$. Nonnegativity of the variance of the weighted count on $`B_R`$ yields

```math
 \gamma R+\beta R^2\ge\alpha^2 R^2,
```

so $`\beta\ge\alpha^2`$ by taking arbitrarily large fixed $`R`$. The limiting conditional loss on $`B_L`$ is thus at least

```math
 \gamma L+\beta L^2-2\alpha L^2+L^2
 \ \ge\ L\alpha^2+L^2(\alpha-1)^2
 \ \ge\ \frac{L^2}{L+1}.
```

This contradicts the choice of $`E`$. The lower tail vanishes in the asserted order of limits.

Finally, for each fixed $`b`$ the unconditioned unweighted count on $`B_L`$ has mean tending to $`L`$ and variance tending to $`L`$ by the exact two-index formula. The constant weight $`L/(L+1)`$ gives expected loss tending to $`c_L`$. Since $`0\le D_b\le L^2`$, vanishing of the expected negative part of $`D_b-c_L`$ and this upper bound on its expectation prove the theorem.

## The surviving obstruction

Suppose all cyclic gaps between successive hits in every direction have step length at most $`Ch`$. For any fixed nonzero direction modulo $`p`$, assign each hit its distance in steps from the preceding hit, divided by $`h`$. On every interval of $`\lceil Lh\rceil`$ steps, the weighted count differs from $`L`$ by at most $`C+1/h`$. Indeed the assigned lengths telescope between the last hits strictly before the two endpoints. This gives one assignment per direction, valid for every starting index.

For $`L`$ large enough that $`L^2/(L+1)\gt C^2`$, the theorem rules out even one common assignment achieving this error on the tested block with probability bounded away from zero in the two limits. In the single-direction construction the predecessor depends on the direction. No argument here turns those assignments into a common one. In particular we get no improvement to Shakan's universal gap constant from this calculation alone.
