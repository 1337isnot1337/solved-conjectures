# Removing the second congruence for large digits

**Partial result for [Erdős 168(ii)](https://github.com/1337isnot1337/solved-conjectures/issues/1362), 12 December 2026.** We keep the weights $`2^{-i}3^{-j}`$ fixed and use the [order, labels, and swap calculation](README.md). This argument uses the p-adic Subspace Theorem. It has no independent review or Lean verification.

**Theorem.** Let $`p/q,r/s`$ run over consecutive regular continued fraction convergents of $`\alpha=\log_2 3`$ in that order. If $`r/p`$ is unbounded among the pairs with $`3\nmid p+q`$, then the density $`\rho`$ in Erdős 168 is transcendental.

The [earlier large-digit test](README.md#5-the-infinite-criterion) also required $`3\mid p+q+r+s`$, but allowed some bounded ratios. Here the digit following $`p/q`$ need only be unbounded along the indicated set. Taken together with the [bounded-run result](bounded-runs.md), algebraicity would imply both of the following.

* For some constant $`A`$, every digit above $`A`$ follows a convergent whose numerator plus denominator is divisible by three.
* For **every** fixed bound, the lengths of runs of digits below that bound are bounded.

We do not know how to exclude this combination for $`\alpha`$.

## 1. Keep all crossings in the first strip

Pass to a sequence with $`r/p\to\infty`$ and $`3\nmid p+q`$. Let $`\beta`$ denote the order at $`p/q`$ on the side facing $`\alpha`$, and set

```math
X=2^{-p},\quad Y=3^{-q},\quad Z=2^{-r},\quad W=3^{-s},
\qquad u_k=r+kp,\quad v_k=s+kq,\quad \lambda_k=u_k/v_k.
```

As in [Section 3](README.md#3-separating-the-first-crossing), every inversion difference is $`a(p,q)+b(r,s)`$ with positive integers $`a,b`$. All those with $`b=1`$ occur, because $`\lambda_1`$ lies between the two orders. At $`\lambda_k`$ consider a pair $`(u_k+i,j),(i,j+v_k)`$ with $`0\le i\lt r/4`$, $`1\le j\lt s/4`$. This is a two-event tie. Denote its coefficient by $`H_k(i,j)`$, the mixed difference of the minimum as in the earlier note. We will extend these coefficients to all offsets, retaining the following features.

* Each coefficient is in $`\{-1,0,1\}`$ and is nonnegative if $`u_k+v_k\equiv2\bmod3`$.
* They repeat with period three in $`k`$, and with periods $`3p,3q`$ separately in $`i,j`$ past fixed initial rows and columns.

Here is an explicit extension. Use $`\omega=\exp(2\pi\mathrm i/3)`$ and count ordinary colours first, recording the sum of their powers of $`\omega`$. Equal additions to all counts have no effect. At the tie the length in row $`j+h`$ is $`\max(0,u_k+i-\lfloor\lambda_k h\rfloor)`$. Partition these rows into three groups.

1. For $`-j\le h\lt0`$ use length $`u_k+i-L(h)`$.
2. For $`0\le h\lt v_k`$ use length $`u_k+i-L(h)`$, interpreted modulo three.
3. For rows $`j+v_k+h`$ with $`h\ge0`$ use length $`\max(0,i-L(h))`$.

Here $`L(0)=0`$. For $`h\ne0`$, $`L(h)`$ is the floor of $`\beta h`$ in the indicated one-sided limit at $`p/q`$. These are the correct floors whenever $`0\lt\lvert h\rvert\lt v_k`$, because $`\lambda_k`$ and $`p/q`$ are Farey neighbours. In the middle group the actual lengths are positive even at $`i=0`$. In the last group all nonzero lengths in the original offset range occur with $`h\lt v_k`$. Thus the extension agrees on that range.

Now include the initial count and the fixed adjustments to rows $`0,1,3`$ using lengths $`u_k+i-L(t-j)`$ modulo three in row $`t`$. These lengths are positive before reduction, including at the smallest offsets for large $`r`$. Use the actual label sets for the two chosen events and take the mixed difference. All three groups give legitimate integer count classes. The two added sets have disjoint colours when $`u_k+v_k\equiv2\bmod3`$, even at rows 1 and 3. For disjoint additions they cannot both raise the initial minimum separately, proving the sign claim.

On positive arguments $`L(h+3q)=L(h)+3p`$, and the corresponding shift holds on negative arguments staying negative. Any $`3q`$ successive rows on one side give a zero character sum when lengths are untruncated and of the form $`c-L(h)`$. In fact the starting powers cancel, and the ending powers cancel in triples at distance $`q`$, with ratio $`\omega^{-p-q}\ne1`$. In the third group when increasing $`i`$ by $`3p`$, keep $`h=0`$ separate and shift only the positive indices. This avoids the possible floor jump at a positive multiple of $`q`$. The added rows $`1,\ldots,3q`$ then have nonnegative lengths and cancel in triples, while the separate row changes length by $`3p`$. This latter argument works for either order. Increasing $`j`$ by $`3q`$ extends the first group by a cancelling strip, and preserves the adjustments when $`j\ge4`$. Increasing $`k`$ by three extends the middle group by a cancelling strip of positive indices. All unshifted row and label residues are preserved in the corresponding comparisons. Thus the periodicity assertions hold, with $`i\ge0`$ for the horizontal one.

Put $`C_k=\sum_{i\ge0,\ j\ge1} H_k(i,j)2^{-i}3^{-j}`$. Then $`\lvert C_k\rvert\le1`$, and by periodicity all have a common denominator dividing

```math
D=27(2^{3p}-1)(3^{3q}-1).
```

The initial rows $`1,2,3`$ account for the factor 27. Define

```math
Q(t)=C_1+C_2t+C_3t^2.
```

The swap expansion yields, up to one common sign,

```math
T(\alpha)-T(\beta)=
  \pm\left(Z\frac{XQ(X)}{1-X^3}
         -W\frac{YQ(Y)}{1-Y^3}\right)+O(2^{-6r/5}). \tag{1}
```

Indeed the omitted terms $`b\ge2`$ cost $`O(2^{-2r})`$ by the geometric bound on the pairs, using $`Z,W\asymp2^{-r}`$. For $`b=1`$ the weights of offsets outside the specified rectangle total $`O(2^{-r/4})`$, since $`s\log_2 3=r+o(1)`$. Changing or adding their coefficients thus costs $`O(2^{-5r/4})`$. The finite inversion argument and exhaustion in the earlier note apply unchanged.

## 2. What coincidence would require

Suppose $`T(\alpha)=T(\beta)`$ infinitely often on this sequence. Set $`A=XQ(X)/(1-X^3)`$ and $`B=YQ(Y)/(1-Y^3)`$. Both are rational with numerators and denominators of size $`2^{O(p)}=2^{o(r)}`$. If exactly one is nonzero, (1) is impossible by its lower bound $`2^{-o(r)}`$. If both are nonzero infinitely often, apply the [p-adic Subspace Theorem, Theorem 9.2](https://pub.math.leidenuniv.nl/~evertsejh/dio17-9.pdf), to $`(ZA,WB)`$, clearing denominators. Use the two coordinate forms at 2 and 3, and the difference and second coordinate at infinity. Before the replacement at infinity, the product of all absolute values is at most $`2^{o(r)}`$, since $`Z,W`$ are units outside 2 and 3 and the common denominator for $`A,B`$ has size $`2^{o(r)}`$. Clearing the powers of 2 and 3 does not change this product. The replacement saves a factor of at least $`2^{r/5-o(r)}`$ by (1). The integral coordinates have size $`2^{O(r)}`$. Thus a fixed nonzero rational ratio $`ZA/(WB)`$ holds infinitely often. This is impossible since $`Z/W=3^s/2^r`$ has reduced numerator and denominator of size $`2^{r+o(r)}`$ and $`B/A`$ has height $`2^{o(r)}`$.

We conclude $`Q(X)=Q(Y)=0`$ along the remaining infinite sequence. The two arguments are distinct by unique factorization. Hence

```math
C_1=XY C_3,\qquad C_2=-(X+Y)C_3. \tag{2}
```

## 3. The two equations cannot hold together

Exactly one $`k\in\{1,2,3\}`$ has $`3\mid u_k+v_k`$. For this $`k`$, the [small swap table](README.md#3-separating-the-first-crossing) applies on $`2^i3^j\le128`$ and the omitted weight is $`151/2592`$. Thus

```math
\begin{array}{c|c}
v_k\bmod3 & \text{interval containing }C_k
\\ 1 & -19/81\ \pm\ 151/2592
\\ 2 & 535/2592\ \pm\ 151/2592
\end{array}
```

In particular $`C_k`$ is bounded away from zero, forcing $`k=3`$ by (2). Now $`3\mid r+s`$. Write $`\sigma=(p+q)\bmod3\in\{1,2\}`$. The determinant gives $`\sigma s\equiv ps-qr\bmod3`$.

If $`ps-qr=-1`$, then $`s\equiv-\sigma\bmod3`$. When $`\sigma=2`$, $`C_1\ge0`$ but $`C_3\lt0`$. When $`\sigma=1`$, $`C_2\ge0`$ but $`C_3>0`$. Both violate (2).

Suppose $`ps-qr=1`$. Then $`s\equiv\sigma\bmod3`$ and all $`\lambda_k`$ are below $`p/q`$. The nonnegative coefficient is $`C_{3-\sigma}`$. We record a few **positive** terms of it. These have offsets moving with $`p,q`$.

| $`\sigma`$ | $`k`$ | $`(i,j)`$ with $`H_k=1`$ |
| --- | --- | --- |
| 1 | 2 | $`(0,q+1),(1,q+1),(0,q+2)`$ |
| 2 | 1 | $`(p,q+1)`$ |

Here is a derivation. Write the offsets as $`(i_0+ap,j_0+q)`$ with $`a=\sigma-1`$. Start with the counts before the tie at $`\lambda_3`$ with offsets $`i_0,j_0`$. Call $`c=i_0+u_3-j_0`$ its horizontal colour. On changing to the displayed tie at $`\lambda_k`$, **remove one label of colour $`c-\sigma`$** and, when $`a=1`$, **add one label of colour $`c`$**. The labels of the new pair are $`c-\sigma,c+a\sigma`$.

To verify the count change, measure row number as $`j_0+h`$. The unclipped length is $`i_0+u_3`$ minus the floor of $`\lambda_k h+1/v_k`$ at the new tie, compared with the floor of $`\lambda_3 h`$ at the old one. The difference of floor arguments is

```math
\frac{1-\sigma h/v_3}{v_k}.
```

For $`0\lt h\lt v_3`$ it has absolute value at most $`1/v_k\lt2/v_3`$. Only residues $`1,-1`$ of $`u_3h`$ modulo $`v_3`$ can change a floor. As $`u_3 q\equiv-1\bmod v_3`$, they occur at $`h=v_3-q,q`$. At $`q`$ the new argument is exactly $`p`$, removing the last label in that row. At $`v_3-q`$ the new argument is $`u_3-p+(2-\sigma)/v_k`$, so the floor is unchanged. At $`h=v_3`$ the new argument is $`u_3+(1-\sigma)/v_k`$, giving the extra label precisely for $`\sigma=2`$. The row $`h=0`$ is unchanged. The bounded negative indices and the few positive indices beyond $`v_3`$ that can contribute have unchanged floors, by the nonintegral limiting fractional parts at each fixed nonzero distance from 0 or $`v_3`$. All altered rows are ordinary. This proves the comparison. Substitution in the small table's count formula gives the displayed entries, also checked [directly](check_large_digits.py).

For $`\sigma=1`$ the three terms give $`C_2\ge(1/3+1/6+1/9)Y=11Y/18`$. But (2) would give

```math
 C_2/Y\le(1+X/Y)(19/81+151/2592),
```

whose right side tends to $`2(19/81+151/2592)\lt11/18`$ since $`X/Y\to1`$. For $`\sigma=2`$ the single term gives $`C_1\ge XY/3`$, contradicting $`C_3\le686/2592\lt1/3`$ in (2). This proves eventual noncoincidence.

## 4. Transcendence

The argument in [Section 5 of the earlier note](README.md#5-the-infinite-criterion) now applies. To make the reduction explicit, $`R(\beta)`$ has denominator dividing $`D'=1728(2^{3p}-1)(3^{3q}-1)`$, and (1) gives

```math
0\lt\lvert \rho-R(\beta)\rvert\ll2^{-r}.
```

The strict inequality holds for all sufficiently large indices in the chosen sequence. This excludes rationality by integer separation since $`D'=2^{o(r)}`$. If $`\rho`$ were algebraic, apply the same p-adic Subspace Theorem to the two integers $`D'R(\beta),D'`$, using their difference with coefficient $`\rho`$ and the second coordinate at infinity, and coordinate forms elsewhere. Even the product at infinity alone is at most $`2^{-r+o(r)}`$, with height $`2^{O(p)}`$. A fixed rational ratio on an infinite subsequence would force $`\rho`$ rational by convergence. This completes the proof.

The [finite checker](check_large_digits.py) recomputes the needed small-offset inequalities, the moving-offset counts, and compares the extended coefficients with direct row counts in both orders on sample grids. It does not certify the infinite continued fraction condition.
