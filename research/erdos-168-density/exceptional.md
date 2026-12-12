# Large partial quotients at exceptional convergents

**Partial result for [Erdős 168(ii)](https://github.com/1337isnot1337/solved-conjectures/issues/1362), 12 December 2026.** Written proof with [finite checks](check_exceptional.py). No independent review or Lean verification.

Let $`\alpha=\log_2 3=[a_0;a_1,\ldots]`$ and let $`p_n/q_n`$ be its regular convergents. Put $`D_n=1+\sum_{j=0}^n a_j`$. Recall the [fixed labels, jumps and weighted sum](README.md#1-replace-the-boundary-correction-by-fixed-labels). In particular the extremal density is $`\rho=49/54-T(\alpha)/3`$ by [Li, Li and Yang, v1](https://arxiv.org/pdf/2612.11149v1).

**Theorem.** If

```math
\limsup_{\substack{n\to\infty\\3\mid p_n+q_n}}
\frac{a_{n+1}}{D_n}=\infty ,
```

then $`\rho`$ is transcendental.

The [earlier large-digit theorem](large-digits.md) treats unbounded next digits when $`3\nmid p_n+q_n`$. Consequently an algebraic density would require **all** of the following.

* At the nonexceptional convergents the next digits are bounded.
* Even at the exceptional convergents the next digit is $`O(D_n)`$.
* For every fixed bound there is a finite maximum length of runs of digits below it, by the [bounded-run theorem](bounded-runs.md).

We do not know how to exclude this combination for the actual logarithm ratio. The dominant-digit hypothesis does not follow from unboundedness of the digits.

## 1. Varying one digit

Fix a sufficiently large exceptional convergent $`p/q=p_n/q_n`$. Suppress the index in $`D=D_n`$ and put $`A=a_{n+1}`$. Write

```math
\theta_N=\frac pq+\frac{\epsilon}{q^2(N+\gamma)},
\quad
\gamma=\frac{q_{n-1}}q+[0;a_{n+2},a_{n+3},\ldots],
\quad
\epsilon=\mathop{\mathrm{sgn}}(\alpha-p/q).
```

The continued fraction identity gives $`\theta_A=\alpha`$. Here $`0\lt\gamma\lt2`$ is irrational. In what follows $`N`$ varies over positive integers while $`p,q,\gamma`$ stay fixed. All these slopes lie in $`(19/12,8/5)`$ once $`n`$ is large. Throughout the proof constants in $`O`$ estimates are absolute unless a dependence is indicated.

Use the abbreviations

```math
X=2^{-p},\qquad Y=3^{-q},\qquad I=i/p,\qquad J=j/q.
```

First sum only over the box $`0\le I\le4N`$, $`0\lt J\le4N`$. Put $`e_N=e_{\theta_N}`$. Use the following reference jump $`b(j)`$ and coordinates $`u,v`$.

| Sign | $`b(j)`$ | $`(u,v)`$ | $`(P,Q)`$ |
| --- | --- | --- | --- |
| $`\epsilon=1`$ | 0 if $`j=1`$, 1 otherwise | $`(I,J)`$ | $`(X,Y)`$ |
| $`\epsilon=-1`$ | 1 | $`(J,I)`$ | $`(Y,X)`$ |

Thus $`P>Q`$ by the definition of $`\alpha`$, and the weight is $`P^u Q^v`$. The letter $`P`$ here denotes the larger of two numbers in $`(0,1)`$. Let $`B`$ be the sum of the reference jumps with the original weights over the entire quadrant. It is rational. Define

```math
F_N=\sum_{\text{box}} (e_N(i,j)-b(j))\,2^{-i}3^{-j}.
```

Geometric tails give

```math
T(\theta_N)=B+F_N+O(X^{4N}+Y^{4N}). \tag{1}
```

The proof has two parts. First, $`F_N`$ is a finite exponential sum on residue classes of $`N`$, with rational coefficients of controlled height. Second, its coefficient of $`P^{3N}`$ is nonzero. The relevant contribution comes from a neighborhood of $`(u,v)=(3N,0)`$. We need the exact two bases even though they are close at the real place.

## 2. Counts along long strips

Use $`\omega=\exp(2\pi\mathrm i/3)`$ and set

```math
f(k)=\omega^{-\lfloor(1+\theta_N)k\rfloor},
\qquad S(h)=\sum_{k=1}^h f(k),\qquad H=\lfloor i/\theta_N\rfloor .
```

Let $`c=i-j\bmod3`$ be the ordinary color. Take the three counts immediately before the event, in the order $`c,c+1,c-1`$. Subtract their mean and multiply by three to obtain the vector $`W`$. Represent a centered vector $`w`$ by $`w_0+\omega w_1+\omega^2w_2`$. This map on the real plane of zero sum is invertible. By [the ordinary count formula (2)](bounded-runs.md#2-a-small-set-of-states), its value on $`W`$ is

```math
-\frac{3}{1-\omega}\left(S(H)+\omega\overline{S(j)}\right)+O(1). \tag{2}
```

The omitted ordinary terms depend only on $`i,j,H`$ modulo three. The initial count and the adjustments to rows 0, 1 and 3 also have bounded centered values. They are determined by the residues modulo three of their clipped lengths $`\max(0,i-\lfloor\theta_N(t-j)\rfloor)`$ for $`t=0,1,3`$. Thus we also know how to retain all of the bounded terms exactly.

Write $`m=(p+q)/3`$, which is coprime to $`q`$. On a strip

```math
\ell q(N+\gamma)\lt k\lt(\ell+1)q(N+\gamma),\qquad k>0,
```

put $`d_\ell=\ell`$ for the positive sign and $`d_\ell=-\ell-1`$ for the negative sign. Then

```math
f(k)=\omega^{-\lfloor(3t+d_\ell)/q\rfloor},
\qquad t=mk\bmod q,\quad 0\le t\lt q.
```

Indeed the perturbation in the numerator of the floor is $`\epsilon k/(q(N+\gamma))`$. The formula extends periodically of period $`q`$ on each strip separately. Only boundedly many strips are needed since $`H,j\le5qN`$. The sum of one period is

```math
L_\ell=
\begin{cases}
\omega^{-d_\ell} & q\equiv1\pmod3,
\\ -\omega^{1+d_\ell} & q\equiv2\pmod3.
\end{cases} \tag{3}
```

For $`d_\ell=0`$ count the integers $`t`$ in the three thirds. Increasing $`d_\ell`$ by one is, after translating $`t`$ modulo $`q`$, the same as adding $`q`$ or subtracting $`q`$ in the numerator according as $`q`$ is 1 or 2 modulo three. This proves (3).

**Short pieces.** A sum over any at most $`q`$ consecutive terms in a single periodic extension is $`O(D)`$. In fact, split $`k`$ modulo three. On each progression the rotation of $`mk/q`$ modulo one has step $`p/q`$ modulo one. The step function on the circle has boundedly many intervals and integral zero, since translation by a third multiplies it by $`\omega^{-1}`$. A block of any convergent denominator of $`p/q`$ differs in each interval count from length times interval measure by $`O(1)`$. Compare with a shifted equally spaced grid using the convergent error bound, with an exact grid for the last denominator. The greedy expansion of a length at most $`q`$ in those denominators uses at most $`O(D)`$ blocks by the continued fraction recursion. This proves the bound uniformly in the starting position.

**Drift.** Each length $`q`$ of the argument of $`S(H)`$ on strip $`\ell`$ contributes the vector with character $`-3L_\ell/(1-\omega)`$, and for $`S(j)`$ the character is $`-3\omega\overline{L_\ell}/(1-\omega)`$. In coordinates $`u,v`$ of Section 1, define

```math
w_0=(-1,0,1),\qquad w_1=(0,1,-1),\qquad w_2=(1,-1,0).
```

Interchange the last two components of **all** these vectors when $`q\equiv2\bmod3`$. Substitution of (3) gives the following table.

| Strip | Contribution per unit of $`u`$ | Contribution per unit of $`v`$ |
| --- | --- | --- |
| 0 | $`w_0`$ | $`w_2`$ |
| 1 | $`w_1`$ | $`w_1`$ |
| 2 | $`w_2`$ | $`w_0`$ |
| 3 | $`w_0`$ | $`w_2`$ |

More precisely, integrate the two columns from zero to $`u`$ and $`v`$, with each strip given length $`N`$. Their sum differs from $`W`$ by $`O(D)`$. Each of the finitely many incomplete periods costs $`O(D)`$, replacing $`N+\gamma`$ by $`N`$ in the strip endpoints costs $`O(1)`$, and $`H/q=I+O(1/q)`$ on the box. In particular the first three full strips cancel.


## 3. A finite sum with small rational coefficients

Divide the box into rectangles by the lines $`u=5N/2,7N/2`$ and $`v=N/2`$. Include both boundaries of the central interval in that interval, and include $`v=N/2`$ in the lower half. Let $`R`$ denote any one rectangle and $`F_N(R)`$ its contribution to $`F_N`$.

**Expansion.** There is a fixed positive integer $`K`$ with the following property. On each progression $`N=N_0+Kh`$ with $`0\le N_0\lt K`$ and for $`N\ge C D`$,

```math
F_N(R)=\sum_{(a,b)\in E_R} c_{a,b} P^{aKh}Q^{bKh}. \tag{4}
```

Here the exponents $`(a,b)`$ belong to a fixed finite set of nonnegative rational pairs with denominators dividing $`K`$. Each exponent pair belongs to the closure of the rectangle in coordinates $`(u/N,v/N)`$. Each coefficient is rational of height at most $`2^{O(pD)}`$, where height means the maximum of the absolute reduced numerator and denominator. The finite set, $`K`$ and $`C`$ are independent of the convergent. The coefficients may depend on the convergent, rectangle and progression.

We give details since bounds just on the **number** of coefficients would not suffice.

### Affine inequalities

Fix residues and write

```math
i=i_0+3p z,\qquad j=j_0+3q t,\qquad
0\le i_0\lt3p,\quad 0\le j_0\lt3q .
```

On a bounded number of pieces the counts modulo equal additions are affine in $`z,t,N`$ with slopes in a fixed finite rational set and constants $`O(D)`$. Each piece is specified by boundedly many affine inequalities with the same restrictions. The following details establish this assertion.

1. The identity

```math
\frac{1}{\theta_N}=\frac qp-
  \frac{\epsilon}{p^2(N+\gamma+\epsilon/(pq))}
```

shows that $`H=3qz+\lfloor i_0 q/p\rfloor+O(1)`$, with only boundedly many integer choices for the error. To choose one, compare $`i/(p(N+\gamma+\epsilon/(pq)))`$ to bounded integers. Indeed the fractional part of $`i_0 q/p`$ is an integer multiple of $`1/p`$, and the perturbation after multiplying by $`p`$ is bounded. Each comparison has fixed integer slopes after dividing the inequality by $`p`$. The same argument using $`\theta_N`$ itself gives $`\lfloor\theta_N(t'-j)\rfloor`$ for each $`t'=0,1,3`$, with main varying term $`-3pt`$. Clipping a length at zero only needs a test when $`j\le3`$ and $`i\lt5`$, since the other lengths are nonnegative. Isolate such small indices directly. This also fixes the row type at the event, and all length and color residues.
2. Locate $`H,j`$ among the strip endpoints by affine comparisons after division by $`q`$. The integer endpoints $`\lfloor\ell q(N+\gamma)\rfloor`$ are affine in $`N`$ with slope $`\ell q`$. Their residues modulo $`q`$ are fixed, as are the residues of $`H,j`$ on the pieces already chosen. Split each sum $`S`$ at the strip endpoints. The number of full periods in a piece is an affine integer expression with bounded integer slopes and bounded constant, by division by $`q`$. The residual sum is fixed and is $`O(D)`$ by Section 2. By (3), the full periods contribute slopes from a fixed finite set.
3. Use the exact ordinary character formula and the bounded terms described at (2). Differences between integer counts are integer linear combinations of the two coordinates of their character in the basis $`1,\omega`$. All the operations on the slopes here use only a fixed set of multipliers in $`\mathbb Q(\omega)`$. Finally, the jump depends just on which of the three counts achieve the minimum and which are increased. Split according to their pairwise comparisons.

All inequalities, including those for the rectangles, can now be written with bounded integer slopes and integer constants of size $`O(D)`$. Clear the fixed denominators of the slopes and round the right sides, taking account of strict endpoints. The summand on each piece is a fixed sign or zero times

```math
2^{-i_0}3^{-j_0} X^{3z}Y^{3t}.
```

### Geometric summation

For completeness, project these inequalities onto the $`z`$ axis. For a fixed $`z`$ the lower bound on $`t`$ is the maximum of finitely many affine expressions in $`z,N`$, rounded up, and the upper bound is a minimum rounded down. The box supplies bounds on both sides. Split $`z`$ and $`N`$ into progressions modulo a common multiple of the possible slope denominators. On each pair of progressions the rounded bounds are affine. Choose an active upper and lower expression, breaking ties by their indices, and require lower at most upper. Together with constraints just on $`z,N`$ these comparisons give an interval of allowed $`z`$ in the progression and possibly constraints on $`N`$ alone.

Each endpoint of the interval is selected from finitely many affine functions of $`N`$ after rounding to the $`z`$ progression. An additional fixed subdivision of the $`N`$ progression suffices for this rounding. Slopes at all stages belong to fixed finite rational sets and constants stay $`O(D)`$. For $`N\ge CD`$ with a sufficiently large absolute $`C`$, the order of all competing endpoints and the truth of the constraints on $`N`$ alone are fixed. This follows by comparing slopes, whose nonzero differences have a uniform positive lower bound. In particular a contributing interval is nonempty for all sufficiently large $`N`$ in that progression.

Sum first in $`t`$, then in $`z`$. The only denominators from geometric sums are $`1-Y^3`$ and terms $`1-X^{3d}Y^{3e}`$ for bounded integers $`d>0,e`$, since a step of size $`d`$ in $`z`$ changes an active endpoint by an integer $`e`$. None vanishes by unique factorization. The exponent pairs in the numerators are obtained at endpoints, possibly displaced by one step. Thus their limiting slopes in $`(u,v)`$ are limits of points of the contributing rectangle divided by $`N`$. Each slope is rational in a fixed finite set. Choose $`K`$ to implement all the subdivisions above and clear all slope denominators. Replacing $`N`$ by $`N_0+Kh`$ leaves exponents of $`X,Y`$ with bounded multiples of $`Kh`$ plus constants $`O(D)`$, including the residue factors of the summand. After restoring the bases 2 and 3 these constant powers are integral powers, of size $`O(pD)`$ in the exponents.

There are $`O(pq)`$ residue pairs and only boundedly many pieces per pair. The denominators above range over a fixed list of expressions, regardless of the residues, and have height $`2^{O(p)}`$. A product over that list and common powers of 2 and 3 of exponents $`O(pD)`$ clear all denominators at once. Summing the numerators adds at most $`O(\log(pq))`$ bits beyond the bound $`O(pD)`$. This proves (4).

## 4. Detecting a coefficient at the third return

Consider the one rectangle

```math
R_*:\quad 5N/2\le u\le7N/2,\qquad 0\le v\le N/2
```

inside the original box. Put $`x=u-3N`$ and $`y=v`$. By the drift table,

```math
W=
\begin{cases}
(x+y)w_2+O(D) & x\le0,
\\ xw_0+yw_2+O(D) & x\ge0.
\end{cases} \tag{5}
```

In particular if $`x+y\lt-C_1D`$ for a sufficiently large absolute constant, the ordinary color $`c`$ is the unique minimum. The jump then equals $`b(j)`$. For the negative sign the row is always ordinary in this rectangle. For the positive sign, row 1 increments only $`c-1`$, row 3 increments both $`c`$ and $`c-1`$, and the remaining rows increment $`c`$.

For each fixed convergent, the normalized sum $`P^{-3N} F_N(R_*)`$ has a finite limit on each progression in (4). Indeed $`x,y`$ lie on fixed grids of steps $`1/p,1/q`$ in one order or the other. For fixed grid coordinates the jump stabilizes, by the affine comparisons of Section 3, increasing $`K`$ to a multiple of three if necessary. Only the coordinates with $`x+y\ge-C_1D`$ can contribute. The sum of $`P^x Q^y`$ over this set with $`y\ge0`$ is finite by summing in $`x`$ first and using $`Q/P\lt1`$. This supplies summable domination for fixed $`p,q`$. We do not need it uniform in the convergent.

**The limit is strictly negative.** For the negative sign, every summand has nonpositive sign. For the positive sign, the only possible positive error comes from $`(i,1)`$ with jump one. We show that $`(i-2,2)`$ then has jump zero. The two events have the same ordinary color $`c`$. Their preceding lengths in rows 0, 1 and 3 are identical, namely $`i+2,i,i-3`$, since $`i`$ is large. Write $`H'=\lfloor(i-2)/\theta_N\rfloor`$. Subtracting the preceding count characters in the order second minus first, rotated by $`\omega^{-c}`$ without the factor three, gives

```math
\frac{f(H)-1}{1-\omega}\in\{0,-1,\omega^2\}. \tag{6}
```

Here are details of the subtraction. In [formula (2) of the bounded-run argument](bounded-runs.md#2-a-small-set-of-states) the new negative index contributes $`f(-2)=1`$. If $`H-H'=1`$ the first geometric numerators cancel. If $`H-H'=2`$ the extra term of their difference after rotation, before division by $`1-\omega`$, is $`-\omega^{-i-H}`$. It cancels $`f(H-1)`$ since $`i-2\lt\theta_N(H-1)\lt i-1`$. These are the only two cases. The row adjustments cancel by the length calculation.

Consequently the count of $`c`$ minus that of $`c-1`$ drops by at most one. When the first jump is one, $`c-1`$ was the unique minimum, so $`c`$ cannot be the unique minimum at the second event. This proves the assertion. Each such positive term in the limiting series therefore has a distinct negative term with $`4/3`$ times its weight. Every fixed pair lies in the rectangle for all sufficiently large $`N`$.

For both signs, take $`x=0`$ and any sufficiently large fixed grid value of $`y`$, large compared with $`D`$. This is an ordinary event with $`j>3`$ for large $`N`$. By (5) the ordinary color is not minimal. Hence there is a strictly negative term outside the pairs, proving strict negativity of the limit.

Distinct exponent pairs in (4) give distinct positive bases by unique factorization. On dividing by $`P^{3N}`$, a finite nonzero limit forces a term with $`(a,b)=(3,0)`$. No other rectangle has this point even in its normalized closure. The coefficient therefore survives in $`F_N`$.


## 5. Separation at the primes 2 and 3

Return to a subsequence with $`A/D\to\infty`$. Fix the sign and the class of $`A`$ modulo $`K`$ by passing to a subsequence. Put $`N=A=N_0+Kh`$ and $`M=pKh`$. Then

```math
pD=o(M),\qquad q\log_2 3=p+o(1).
```

Collect equal exponent pairs from all rectangles in (4). Pass to a further subsequence so that the nonzero support is fixed. In the order of bases $`X,Y`$, every term has the form

```math
z_{a,b}=c_{a,b}\,2^{-apKh}3^{-bqKh},\qquad
\lvert z_{a,b}\rvert=2^{-(a+b)M+o(M)}.
```

The coefficients have height $`2^{o(M)}`$. The term isolated in Section 4 has $`a+b=3`$ in either order of the bases. In particular there is a least **positive** weight $`\lambda=a+b\le3`$. Let $`c_{0,0}`$ be zero if that term is absent. From (1),

```math
T(\alpha)=B+c_{0,0}+O(2^{-\lambda M+o(M)}).
```

If $`T(\alpha)`$ were algebraic this would force $`T(\alpha)=B+c_{0,0}`$ eventually. Indeed evaluating a fixed minimal polynomial at a bounded rational of height $`2^{o(M)}`$ gives either zero or absolute value at least $`2^{-o(M)}`$, and its derivative is bounded on a fixed interval containing these numbers.

It follows from (1) and the finite support, for some fixed $`\delta>0`$, that

```math
\left|\sum_{a+b=\lambda} z_{a,b}\right|
  \le 2^{-(\lambda+\delta)M}. \tag{7}
```

A single term cannot satisfy this. For two or more terms apply the [p-adic Subspace Theorem, Theorem 9.2](https://pub.math.leidenuniv.nl/~evertsejh/dio17-9.pdf) as in the [arithmetic preliminaries](width.md#arithmetic-preliminaries). Clear the rational coefficients by a common denominator of size $`2^{o(M)}`$ and then clear the remaining powers of 2 and 3. The resulting integer coordinates have size $`2^{O(M)}`$. The product of coordinate absolute values at infinity, 2 and 3 over all coordinates is at most $`2^{o(M)}`$. In fact the powers of 2 and 3 have product one over these places and the cleared coefficients are integers of size $`2^{o(M)}`$. Replacing one coordinate by the sum at infinity gains a factor of $`2^{-\delta M+o(M)}`$ by (7). The theorem therefore gives a fixed nontrivial rational linear relation among these terms on an infinite subsequence.

This is impossible already at 2. Among the terms occurring in the relation the values of $`a`$ are distinct, since $`a+b=\lambda`$. The 2-adic valuations, including the fixed rational multipliers, are $`-aM+o(M)`$. Their minimum is unique for large $`M`$. This contradiction proves the theorem.

## 6. A consequence for rational approximations to the logarithm ratio

**Corollary.** If $`\rho`$ is algebraic, there is a constant $`C>0`$ such that, for all integers $`a`$ and all sufficiently large denominators $`b`$,

```math
\left|\log_2 3-\frac ab\right|
 \ge \frac{1}{b^2\exp(C\sqrt{\log b})}.
```

In particular, either the density is transcendental or $`\log_2 3`$ has irrationality exponent exactly two, possibly both. Here the exponent is the supremum of $`\mu`$ for which the error is less than $`b^{-\mu}`$ for infinitely many positive denominators. The corollary does not assert which alternative holds.

Indeed, algebraicity and the two large-digit theorems give $`a_i\le C_0 D_{i-1}`$ for every $`i\ge1`$ after increasing a constant for the finitely many initial digits. Put $`t=a_i/D_{i-1}`$. Since $`\log(1+t)\ll_{C_0}\min(1,t)`$,

```math
(\log D_i)^2-(\log D_{i-1})^2
\ll_{C_0}\min(1,t)\log(1+D_{i-1})
\le \log(1+a_i).
```

The last step is concavity for $`t\le1`$ and monotonicity otherwise. For $`i\ge2`$ the recursion gives $`q_i\ge(1+a_i)q_{i-2}`$. Multiply separately on the two parities and use $`q_1=a_1`$ to obtain $`\prod_{i=1}^n(1+a_i)\le2q_n^2`$. Summing the squared logarithm differences yields $`\log D_n=O(\sqrt{\log q_n})`$. Thus

```math
q_{n+1}\le q_n(1+a_{n+1})
 \le q_n\exp\big(O(\sqrt{\log q_n})\big).
```

Take $`q_n\le b\lt q_{n+1}`$. In the unimodular basis of successive convergents $`(p_n,q_n),(p_{n+1},q_{n+1})`$, the coefficients of $`(a,b)`$ are integers. The first is nonzero and the second is zero or has opposite sign. Since the two convergent errors have opposite signs, $`|b\alpha-a|\ge|q_n\alpha-p_n|>1/(q_n+q_{n+1})`$, the strict bound following from the continued fraction identity in Section 1 for a general convergent. This proves the claimed inequality. The convergents themselves have errors less than $`1/q_n^2`$ after division by $`q_n`$, so the exponent is exactly two under the algebraicity hypothesis.

## Reproducible checks and scope

Run `python3 check_exceptional.py` in this directory. The checker uses integer arithmetic to compare the strip sums and the two-row comparison with direct counts. It tests both sides and both nonzero denominator classes modulo three. These computations check finite identities used in the argument. They do not establish a recurrence property of the digits of $`\log_2 3`$.
