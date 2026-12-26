# Optimal sampling of polynomials with all zeros on the unit circle

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. The question and the answer

Let $`n\ge1`$, $`N=n+1`$ and $`\mathbb T=\{z\in\mathbb C:|z|=1\}`$. Choose $`N`$ samples $`w=(w_1,\ldots,w_N)\in\mathbb T^N`$. After seeing them, we may place $`n`$ zeros anywhere on the same circle. How small can we make the largest sampled modulus of the resulting monic polynomial?

```math
\mathcal P_n=\left\{\prod_{k=1}^n(z-z_k): z_k\in\mathbb T\right\},
\qquad
A(w)=\min_{P\in\mathcal P_n}\max_{1\le j\le N}|P(w_j)|.
```

In §8 of *Extremal problems on polynomials* (1976), p. 354, immediately after (2), Erdős asks whether the complete set of $`N`$th roots of unity maximizes $`A`$ and asks for the extreme value. See <https://static.renyi.hu/~p_erdos/1976-12.pdf#page=8>.

**Theorem 1.** For every $`n\ge1`$,

```math
\max_{w\in\mathbb T^N} A(w)=N\sin\frac{\pi}{2N}.
\tag{1}
```

Equality holds precisely when, after a permutation, $`w_j=\eta e^{2\pi i(j-1)/N}`$ for some $`\eta\in\mathbb T`$. For each such configuration there are exactly $`N`$ minimizing monic polynomials. Each omits one open gap between consecutive samples and has one simple zero in every other gap. Every choice of omitted gap occurs once.

All minima below are attained because the coefficient map from $`\mathbb T^n`$ to $`\mathcal P_n`$ is continuous and its image is compact. Repetitions are allowed. If any samples coincide, there are at most $`n`$ different ones. The minimum is then zero, attained by exactly those polynomials that vanish at every sample. For distinct samples the minimum is positive by the degree bound.

We first solve the minimization for fixed samples. A real interpolation problem gives an upper bound on the modulus of a leading coefficient. The signs at equality will force all the zeros back onto the circle. Sections 2 and 3 prove Theorem 1. The remaining sections give a closed formula for the polynomials, a stability estimate and the result for symmetric norms.

## 2. Fixed samples and positive weights

Order distinct samples by $`w_j=e^{it_j}`$, where $`t_1\lt\cdots\lt t_N\lt t_1+2\pi`$. Write $`t_{N+1}=t_1+2\pi`$. A gap means the open arc from $`t_j`$ to $`t_{j+1}`$ in this order. For positive weights $`\lambda_j`$ put

```math
W(z)=\prod_{j=1}^N(z-w_j),\qquad
A_\lambda(w)=\min_{P\in\mathcal P_n}\max_j\lambda_j|P(w_j)|.
```

**Theorem 2.** Put $`c_j=1/(\lambda_j|W'(w_j)|)`$. Then

```math
\frac1{A_\lambda(w)}=R=\max_{s\in\mathbb R}h(s),
\qquad h(s)=\sum_{j=1}^N c_j|\cos(s-t_j/2)|.
\tag{2}
```

Every minimizer satisfies $`\lambda_j|P(w_j)|=A_\lambda(w)`$ at **all** samples. It has one simple zero in each of $`n`$ gaps. There is at most one minimizer for each omitted gap. Formula (4) below constructs all of them.

The qualitative separation of the zeros already follows from the weighted trigonometric minimax argument of B. Nagy and Sz. Gy. Révész, Theorem 12 and its proof, <https://arxiv.org/pdf/2309.06083#page=17> and <https://arxiv.org/pdf/2309.06083#page=18>. Between successive zeros there must be an active sample. This accounts for $`n`$ samples out of $`n+1`$. We prove the formula and all the conclusions directly.

### Real interpolation data

For $`b\in\mathbb R^N`$, let $`Q_b`$ have degree at most $`n`$ and interpolate $`Q_b(w_j)=e^{int_j/2}b_j`$. The reflected polynomial $`Q_b^*(z)=z^n\overline{Q_b(1/\bar z)}`$, defined at zero by its coefficients, agrees with $`Q_b`$ at all $`N`$ samples. Thus $`Q_b^*=Q_b`$. It follows that

```math
F_b(t)=e^{-int/2}Q_b(e^{it})\in\mathbb R,\qquad
F_b(t+2\pi)=(-1)^nF_b(t).
```

Conversely, for every $`P\in\mathcal P_n`$ a constant of modulus one makes $`e^{-int/2}P(e^{it})`$ real for all $`t`$. Indeed each zero $`e^{iu}`$ contributes the factor

```math
e^{it}-e^{iu}=2i e^{i(t+u)/2}\sin((t-u)/2).
```

The same factorization gives the phase of $`W'(w_j)`$. Exactly $`N-j`$ sine factors are negative. By the Lagrange interpolation formula the coefficient of $`z^n`$ in $`Q_b`$ is

```math
\begin{aligned}
L(b)&=\sum_{j=1}^N \frac{e^{int_j/2} b_j}{W'(w_j)}
    =i^{-n}e^{-i\sum_k t_k/2} V(b),
\\ V(b)&=\sum_{j=1}^N\frac{(-1)^{N-j}e^{it_j/2}b_j}{|W'(w_j)|}.
\end{aligned}
\tag{3}
```

A precedent for optimizing a complex linear functional of real interpolation data is Erdős, *Some remarks on polynomials* (1947), Theorem 7, pp. 1175–1176, <https://www.renyi.hu/~p_erdos/1947-08.pdf#page=7> and <https://www.renyi.hu/~p_erdos/1947-08.pdf#page=8>. This is reference [6] in the 1976 paper. There the functional is evaluation at a complex point and the nodes are Chebyshev extrema on a real interval.

### The maximum projection and the zeros

Over the box $`|b_j|\le1/\lambda_j`$, the largest projection $`\mathop{\mathrm{Re}}(e^{-is}V(b))`$ in direction $`e^{is}`$ is $`h(s)`$. Maximizing also over directions gives $`\max_b|L(b)|=R>0`$. If $`P`$ has weighted maximum $`M`$, multiply it by the phase above and divide by $`M`$. The resulting real data lie in the box and have $`|L(b)|=1/M`$. Hence $`M\ge1/R`$.

Fix a maximizing $`s`$. No cosine in (2) can vanish. Otherwise varying the corresponding coordinate while maximizing the other projections would produce distinct points $`V(b)`$ in the closed disk of radius $`R`$ with projection $`R`$. Only the point $`Re^{is}`$ has that property. Thus the maximizing data in this direction are unique. They and the proposed monic polynomial are

```math
b_j=\frac{(-1)^{N-j}}{\lambda_j}\mathop{\mathrm{sgn}}\cos(s-t_j/2),
\qquad P=\frac{Q_b}{L(b)}.
\tag{4}
```

Extend the data by $`b_{N+1}=(-1)^n b_1`$ and $`\lambda_{N+1}=\lambda_1`$. Formula (4) still holds since the cosine changes sign when its argument shifts by $`\pi`$. As $`t`$ runs from $`t_1`$ to $`t_1+2\pi`$, the function $`\cos(s-t/2)`$ changes sign once, in the gap containing $`2s-\pi`$ modulo $`2\pi`$. On every other gap the alternating factor in (4) gives opposite endpoint signs for $`F_b`$. Continuity supplies $`n`$ distinct zeros of $`Q_b`$ on the circle. They exhaust the degree, so each is simple. This argument uses only the signs and nonvanishing of the data.

It follows that $`P\in\mathcal P_n`$ and $`\lambda_j|P(w_j)|=1/R`$ for every $`j`$. Conversely, the normalized data from any minimizing polynomial maximize $`|V|`$. Projecting along $`V`$ forces (4). The omitted gap determines the signs up to simultaneous reversal, which cancels in $`Q_b/L(b)`$. This proves Theorem 2.

## 3. Maximizing over the samples

Put $`d_j=t_{j+1}-t_j`$ and $`u_j=t_j/2+\pi/2`$, including $`u_{N+1}=u_1+\pi`$. On $`[u_j,u_{j+1}]`$ no cosine in (2) changes sign in the interior. Thus $`h`$ there is a linear combination of cosine and sine. If $`m_j=(u_j+u_{j+1})/2`$, symmetric integration about $`m_j`$ cancels the odd part and gives

```math
\begin{aligned}
2\sum_j c_j
&=\int_{u_1}^{u_1+\pi} h(s)\,ds
 =2\sum_j h(m_j)\sin(d_j/4)
\\ &\le 2R\sum_j\sin(d_j/4)
 \le 2RN\sin\frac{\pi}{2N}.
\end{aligned}
\tag{5}
```

The final inequality uses $`\sum_j d_j=2\pi`$ and strict concavity of sine on $`(0,\pi/2)`$. It is strict unless all gaps are equal.

The bound obtained by dropping the gap dependence in (5) is the planar signed-vector inequality of G. Ambrus and F. Grundbacher, Corollary 3, <https://arxiv.org/pdf/2502.13752v2#page=22>, previously F. Grundbacher, Theorem 3.1, <https://arxiv.org/pdf/2502.13752v1#page=3>. Indeed, by projection, $`R=\max_{\varepsilon_j=\pm1}|\sum_j\varepsilon_j c_j e^{it_j/2}|`$. Equation (5) proves the needed estimate here after the polynomial reduction.

For unit weights, interpolate $`z^n`$ at the samples and take leading coefficients. This yields

```math
1=\left|\sum_j\frac{w_j^n}{W'(w_j)}\right|\le\sum_j c_j.
```

Now (2) and (5) give the upper bound in (1), strictly for unequal gaps.

For a regular polygon, $`W(z)=z^N-w_1^N`$, so $`|W'(w_j)|=N`$. With unit weights, $`h(s)=N^{-1}\sum_j|\sin(s-u_j)|`$. The $`u_j`$ are equally spaced modulo $`\pi`$. Translation by $`\pi/N`$ and reflection in each $`m_j`$ preserve the sum. On the $`j`$th interval we therefore have $`h(s)=h(m_j)\cos(s-m_j)`$, with the same positive midpoint value on every interval. The maxima are precisely the $`N`$ midpoints modulo $`\pi`$, and both inequalities in (5) are equalities. Since $`2m_j-\pi=(t_j+t_{j+1})/2`$, each midpoint omits a different gap in (4). This proves Theorem 1.

## 4. Explicit polynomials and stability

### The omitted gap through $`-1`$

Rotate the regular samples so that $`t_j=(2j-N-1)\pi/N`$. For unit weights the unique minimizer omitting the gap through $`-1`$ is

```math
P_0(z)=(-1)^n\sin\frac{\pi}{2N}
\sum_{k=0}^{N-1}\frac{(-1)^kz^k}{\sin((2k+1)\pi/(2N))}.
\tag{6}
```

To see this, interpolate $`Q(w_j)=e^{-it_j/2}`$. Then

```math
e^{-int_j/2}Q(w_j)=e^{-iNt_j/2}=e^{-in\pi/2}(-1)^{N-j}.
```

Apart from the common phase, these are the data (4) for $`s=0`$, since all $`t_j`$ lie in $`(-\pi,\pi)`$. Powers of orders zero through $`N-1`$ are orthogonal on this grid. Inverting the interpolation and summing the centered geometric progression gives

```math
[z^k]Q=\frac1N\sum_{j=1}^N e^{-i(k+1/2)t_j}
=\frac{\sin(\pi(k+1/2))}{N\sin(\pi(k+1/2)/N)}.
```

Divide by the coefficient for $`k=n`$ to obtain (6). All the minimizers on this grid are $`e^{in\gamma}P_0(e^{-i\gamma}z)`$ for $`\gamma=2\pi l/N`$, $`0\le l\lt N`$. The same rotation rule carries the list to any rotated grid.

### A bound in terms of the angular deviations

For arbitrary distinct samples and positive weights write

```math
G=\left(\prod_j\lambda_j\right)^{1/N},\qquad
\alpha=\frac1N\sum_j\left(t_j-\frac{2\pi(j-1)}N\right),\qquad
x_j=t_j-\alpha-\frac{2\pi(j-1)}N.
```

Then

```math
A_\lambda(w)\le G N\sin\frac{\pi}{2N}
\exp\left(-\frac14\sum_j x_j^2\right).
\tag{7}
```

Equality holds exactly for regular samples and constant weights.

Indeed, set $`g(v)=\log(2\sin(v/2))`$ on $`(0,2\pi)`$. Then $`g''(v)=-1/(4\sin^2(v/2))\le-1/4`$ and

```math
D(t)=\log\prod_j|W'(w_j)|=2\sum_{i\lt j}g(t_j-t_i).
```

At the regular configuration $`t_j^0=t_j-x_j`$, $`D=N\log N`$ and the gradient vanishes. Indeed the cotangents in the derivative at each node cancel at offsets $`k`$ and $`N-k`$ modulo $`N`$. Each ordered difference with $`i\lt j`$ stays in $`(0,2\pi)`$ along the segment to $`t`$. Taylor's inequality therefore gives

```math
D(t)\le N\log N-\tfrac14\sum_{i\lt j}(x_j-x_i)^2
=N\log N-\tfrac N4\sum_j x_j^2,
```

where $`\sum_j x_j=0`$. By the arithmetic-geometric mean inequality,

```math
\sum_j c_j\ge \frac{N}{G}e^{-D(t)/N}
\ge \frac1G\exp\left(\frac14\sum_jx_j^2\right).
```

Substitution in (5) proves (7). Unequal gaps give strictness in (5). With equal gaps, equality in the arithmetic-geometric mean requires equal weights, which suffice by (1).

## 5. The formula for an absolute norm

Let $`\Phi`$ be a norm on $`\mathbb R^N`$ invariant under changing individual signs. Denote its dual norm by $`\Phi^*`$. We use the coordinates in the prescribed cyclic order of the samples. Put

```math
B_{\Phi,\lambda}(t)=\min_{P\in\mathcal P_n}\Phi\big((\lambda_j|P(w_j)|)_j\big).
```

**Theorem 3.** For distinct samples and positive weights,

```math
\frac1{B_{\Phi,\lambda}(t)}
=R_\Phi=\max_{\theta\in\mathbb R}\Phi^*(H(\theta)),
\qquad
H_j(\theta)=\frac{|\sin((\theta-t_j)/2)|}{\lambda_j|W'(w_j)|}.
\tag{8}
```

Moreover $`\log B_{\Phi,\lambda}`$ is jointly concave in the positive gaps $`d_j`$ of sum $`2\pi`$ and the real numbers $`\log\lambda_j`$.

**Proof of (8).** Both $`\Phi`$ and $`\Phi^*`$ are invariant under coordinate sign changes, the latter by duality. Both are nondecreasing coordinatewise on nonnegative vectors. Shrinking one coordinate is a convex combination of leaving it unchanged and reversing its sign.

Maximize $`|V(b)|`$ in (3) subject to $`\Phi((\lambda_j b_j)_j)\le1`$. For each direction $`s`$, duality gives the largest projection as $`\Phi^*(H(2s-\pi))`$. Hence the maximum modulus is $`R_\Phi>0`$. The normalization of a polynomial in Section 2, now dividing by its sampled norm, gives $`B_{\Phi,\lambda}\ge1/R_\Phi`$.

Take data maximizing a projection of value $`R_\Phi`$. For any nonzero datum with a nonzero cosine, its sign must agree with (4), since reversing a wrong sign would increase the projection. If a cosine vanishes, its datum must vanish too. Otherwise flipping this datum would give two distinct points of the disk with the same maximal projection.

Choose directions tending to $`s`$ with no cosine zero. Approximate the data by nonzero data with signs (4) in these directions, keeping the nonzero coordinates fixed once the directions are close enough. The approximations need satisfy no norm constraint. The sign argument of Section 2 gives $`n`$ distinct unit zeros for each approximating interpolant, so its leading coefficient is nonzero. After division by their leading coefficients these polynomials converge to $`Q_b/L(b)`$ since $`|L(b)|=R_\Phi`$. Compactness of $`\mathcal P_n`$ gives admissibility of the limit. Its sampled norm is at most $`1/R_\Phi`$, proving (8).

### Moving the evaluation point with a gap

Use lifts $`t_{i+N}=t_i+2\pi`$. Fix $`i`$ and $`0\lt a\lt1`$, and evaluate (8) at $`\theta=(1-a)t_i+a t_{i+1}`$. Each $`H_j`$ is positive. We show that $`\log H_j`$ is convex in the gaps and log weights, with strict inequality under averaging whenever the gap vectors differ.

The weight contributes the affine term $`-\log\lambda_j`$. Each inverse chord from $`j`$ to another node $`k`$, lifted with $`j\lt k\lt j+N`$, has logarithm $`-\log(2\sin((t_k-t_j)/2))`$, strictly convex in the indicated half difference. To include the numerator we group it with one or two of these chords.

If $`j=i`$ or $`j=i+1`$, group it with the chord to the other endpoint. Up to a constant, the logarithm of the ratio is

```math
\log\sin(bx)-\log\sin x,\qquad
x=(t_{i+1}-t_i)/2,\qquad b=a\ \text{or}\ 1-a.
```

Its second derivative is $`\csc^2 x-b^2\csc^2(bx)>0`$ by strict concavity of sine, which gives $`\sin(bx)>b\sin x`$ for $`0\lt x\lt\pi`$.

Otherwise lift $`t_j`$ into $`(t_{i+1}-2\pi,t_i)`$. Set $`x=(t_i-t_j)/2`$, $`y=(t_{i+1}-t_j)/2`$ and $`m=(1-a)x+ay`$. Then $`0\lt x\lt y\lt\pi`$. Grouping the numerator with both endpoint chords gives, up to a constant,

```math
\log\sin m-\log\sin x-\log\sin y.
```

Its second derivative in direction $`(u,v)`$ is

```math
\frac{u^2}{\sin^2 x}+\frac{v^2}{\sin^2 y}
-\frac{((1-a)u+av)^2}{\sin^2 m}.
```

By Cauchy–Schwarz the squared numerator in the last term is at most the sum of the first two terms times

```math
(1-a)^2\sin^2 x+a^2\sin^2 y
\lt ((1-a)\sin x+a\sin y)^2\le\sin^2 m.
```

The derivative is therefore positive in every nonzero direction. All half differences used in the groups and remaining factors are affine in the gaps. Together they determine the positions of every sample relative to $`j`$, hence all gaps. A change of gap vector changes at least one argument of a strictly convex term.

For fixed $`v\ge0`$ with $`\Phi(v)\le1`$ and $`v\ne0`$, the sum $`\sum_j v_jH_j`$ is log-convex by Hölder's inequality. Taking the supremum over $`v`$ gives $`\Phi^*(H)`$. Taking the supremum further over $`i`$ and $`0\lt a\lt1`$ gives $`R_\Phi`$, since continuity covers the endpoints. A supremum of convex functions is convex, so $`\log R_\Phi`$ is convex. Equation (8) proves the concavity assertion.

## 6. A common optimal design for symmetric norms

**Theorem 4.** Suppose the absolute norm $`\Phi`$ is also invariant under cyclic permutations. Then

```math
B_{\Phi,\lambda}(t)\le
\frac{GN}{\displaystyle\max_{0\le a\le1}
 \Phi^*\left(\left(|\sin(\pi(k-a)/N)|\right)_{k=0}^{N-1}\right)}.
\tag{9}
```

Equality holds exactly for regular samples and constant weights. Thus for unit weights the same design uniquely maximizes the minimum, up to rotation and relabeling, for every permutation-invariant absolute norm. Examples include the sum of the $`k`$ largest magnitudes for each $`1\le k\le N`$.

**Proof.** Repeated samples give zero. Otherwise average the $`N`$ simultaneous cyclic shifts of the gap and log-weight vectors. The average has gaps $`2\pi/N`$ and weights $`G`$. The dual norm is also cyclically invariant. A shift just relabels the samples up to rotation, so the values of $`B_{\Phi,\lambda}`$ before averaging are identical. Theorem 3 shows that averaging cannot decrease the value. In (8) for the average, $`|W'(w_j)|=N`$ and cyclic symmetry allows us to take $`\theta`$ in the first closed gap. The fraction $`a`$ of the gap traversed then gives (9).

To prove uniqueness, choose a maximizing angle for the average in this closed gap. In every shifted configuration take the same fraction of the corresponding gap. Denote the vector in (8) at the average by $`H^0`$ and the arithmetic mean of the shifted vectors at their chosen angles by $`\overline H`$. If each positive component of $`H^0`$ is strictly smaller than the corresponding component of $`\overline H`$, some $`\delta>0`$ satisfies $`\overline H\ge(1+\delta)H^0`$ coordinatewise. Monotonicity and the triangle inequality give

```math
(1+\delta)\Phi^*(H^0)\le\Phi^*(\overline H)\le R_\Phi
```

for the original $`R_\Phi`$. This proves strictness even when the dual norm has flat faces.

For an interior angle, unequal gaps give this strict componentwise comparison by strict convexity of each $`\log H_j`$ in the gaps from Section 5, followed by the arithmetic-geometric mean inequality. If the gaps are equal but the weights vary, each component encounters every inverse weight under the shifts. Strictness follows from the arithmetic-geometric mean inequality for those weights.

For an angle at a sample $`i`$, $`H_i=0`$ in all configurations. Cancellation gives

```math
H_j=\frac1{2\lambda_j}\prod_{k\ne i,j}|w_k-w_j|^{-1}
\qquad(j\ne i).
```

If $`N\ge3`$, one of the two neighbors of $`j`$ differs from $`i`$. The inverse chord to that neighbor has strictly convex logarithm in the intervening gap, which ranges over all gaps under the shifts. All other log terms are convex. Thus unequal gaps again give the required strict inequality at every positive component. For equal gaps and unequal weights use the same inverse-weight comparison.

There remains $`N=2`$ when the average has a maximizing angle at a sample. The dual value there is $`\Phi^*(e_1)/(2G)`$, where $`e_1`$ is the first coordinate vector. In the original configuration take the antipode of the sample of smaller weight. Its corresponding coordinate in (8) gives

```math
R_\Phi\ge\frac{\Phi^*(e_1)}{|w_1-w_2|\min_j\lambda_j}.
```

This exceeds $`\Phi^*(e_1)/(2G)`$ unless the two points are antipodal and the weights equal. This completes the proof.

## 7. Power norms on a regular polygon

Use unit weights and the unnormalized $`\ell^p`$ norm. For $`1\lt p\le\infty`$, take the conjugate exponent $`q`$, so $`q=1`$ for $`p=\infty`$. By (9) the sharp value is

```math
\frac{N}{(\max_{0\le a\le1}S_q(a))^{1/q}},
\qquad
S_q(a)=\sum_{k=0}^{N-1}|\sin(\pi(k-a)/N)|^q.
\tag{10}
```

Put $`r=q/2`$ and $`\sigma=(-1)^N\prod_{h=0}^{N-1}(r-h)`$. For $`\sigma>0`$, the maximum occurs exactly at the samples ($`a=0`$ modulo one). For $`\sigma\lt0`$ it occurs exactly at the gap midpoints ($`a=1/2`$ modulo one). For $`\sigma=0`$ the sum is constant.

This comparison for the fixed regular polygon is known. The chord power sum is $`2^qS_q`$. For $`0\lt q\lt 2N`$ see K. B. Stolarsky, Theorem 1.2, <https://msp.org/pjm/1975/59-1/pjm-v59-n1-p22-s.pdf#page=2>. For all $`q>0`$ see N. Nikolov and R. Rafailov, Theorem 1.2, <https://msp.org/pjm/2011/253-1/pjm-v253-n1-p10-s.pdf#page=4>. We include the derivation.

Write $`u=\cos(2\pi a)`$. For $`-1\lt u\lt1`$, the numbers $`y_k=\cos(2\pi(k-a)/N)`$ are the $`N`$ distinct roots in $`(-1,1)`$ of $`T_N(y)=u`$, where $`T_N(\cos v)=\cos(Nv)`$. Indeed any coincidence between distinct indices would force $`2a`$ integral. With $`f(y)=2^{-r}(1-y)^r`$, the sum $`S_q(a)=\sum_k f(y_k)`$ depends only on $`u`$. Implicit differentiation gives

```math
\frac{d}{du}\sum_k f(y_k)
=\sum_k\frac{f'(y_k)}{T_N'(y_k)}
=2^{1-N}[y^{N-1}]I(y),
```

where $`I`$ is the interpolant of degree at most $`N-1`$ to $`f'`$ at the $`y_k`$. The last equality follows by Lagrange interpolation since the leading coefficient of $`T_N`$ is $`2^{N-1}`$ by the cosine recurrence. Applying Rolle's theorem $`N-1`$ times to $`f'-I`$ yields

```math
[y^{N-1}]I(y)=\frac{f^{(N)}(\xi)}{(N-1)!}
=\frac{2^{-r}\sigma(1-\xi)^{r-N}}{(N-1)!}
```

for some $`-1\lt\xi\lt1`$. This gives the asserted sign throughout the open interval. Continuity at $`u=\pm1`$ proves the comparison. When $`r`$ is an integer with $`1\le r\lt N`$, the constant is $`N\binom{2r}{r}/4^r`$, since all nonconstant frequencies in the expansion of $`\sin^{2r}`$ cancel on the grid. In particular the sharp $`\ell^2`$ value is $`\sqrt{2N}`$.

### Recovering every minimizing polynomial

For $`1\lt p\lt\infty`$, choose any maximizing angle $`\theta`$ on the regular polygon as above. With $`s=(\theta+\pi)/2`$ put

```math
D_j=(-1)^{N-j}\cos(s-t_j/2),\qquad
b_j=\mathop{\mathrm{sgn}}(D_j)|D_j|^{q-1},
\qquad P=\frac{Q_b}{L(b)},
```

with $`\mathop{\mathrm{sgn}}(0)=0`$. Equality in Hölder's inequality gives exactly these data up to positive scaling for the chosen projection, since all $`|W'(w_j)|=N`$. The proof of (8) makes the normalized polynomial admissible. Conversely every minimizer supplies maximizing data by (3), and hence occurs this way.

Equal monic outputs imply that the two nonzero real data vectors are proportional, by evaluating the interpolants at the samples. Their $`V`$ vectors then have directions equal modulo $`\pi`$, so their angles $`\theta`$ agree modulo $`2\pi`$. Conversely a full turn just reverses all data. Thus there are exactly $`N`$ minimizers if $`\sigma\ne0`$, and a circle of minimizers if $`\sigma=0`$, with continuous dependence on $`\theta`$ since $`L(b)\ne0`$. For an angle at a sample, that sample is a zero. The $`N-2`$ gaps away from it give the other zeros by the sign argument in Section 2.

For $`p=1`$, the dual norm is the maximum coordinate magnitude. In (8) the largest possible sine magnitude is one, achieved at a sample antipode and on just that coordinate. Equality in the projection therefore forces the data to be supported on that coordinate. The value is $`N`$ and the minimizers are precisely $`W(z)/(z-w_j)`$ for $`1\le j\le N`$. For $`p=\infty`$, (1) and (6) give the value and all the minimizers.
