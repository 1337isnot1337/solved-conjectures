# Sparse orthogonal products on two prescribed sets

This is a tool for the [positive factorization problem](README.md). A single product works at once for exponentially many prescribed pairs. The sets must be fixed independently of that product.

**Lemma.** Let $`N=2^p`$ and fix $`0\lt\delta\lt1`$. There are positive constants $`C_1,C_2,c`$ depending only on $`\delta`$. Let $`m=\lceil C_1p^7\rceil`$ and let $`B`$ be the smallest power of two at least $`C_2p^{10}`$. For all sufficiently large $`p`$, take $`m`$ independent steps, each a uniform signed permutation followed by a fixed block diagonal orthogonal matrix. Each block is a normalized Walsh matrix of order $`B`$. Write $`U`$ for their product in time order. Given any two subsets of the real Euclidean unit ball with at most $`\exp(cN/p^8)`$ members each, with probability tending to one,

```math
 |\langle Ux,y\rangle|\le\delta
 \qquad\text{for every pair from the two sets}.
```

The failure probability bound is uniform in the sets. No assertion of convergence to Haar measure is needed.

## One step

Write $`h_s(x)`$ for the Euclidean norm of the $`s`$ largest absolute coordinates of $`x`$, with $`h_0=0`$. For any fixed $`z`$ of norm at most one and maximum coordinate modulus at most $`a`$, let $`F=h_s(Vz)`$ for one step $`V`$. We will use

```math
 \mathbb E F\le [3s(a^2/B+1/N)]^{1/4},
 \qquad
 \mathbb E \exp(\lambda(F-\mathbb E F))\le
 \exp(12\lambda^2a^2)\quad(\lambda\ge0).
 \tag{1}
```

For the first estimate, condition on the permutation. If a block receives squared mass $`w`$, each of its output coordinates has fourth moment at most $`3w^2/B^2`$ by expanding the fourth power in independent signs. The expected sum of the squared masses squared, $`\mathbb E\sum w^2`$, is at most $`a^2+(B-1)/(N-1)`$. The diagonal contribution is bounded by $`\sum z_i^4`$, and two distinct input positions land in the same block with probability $`(B-1)/(N-1)`$. Now $`F^4\le s\sum_i (Vz)_i^4`$.

Here are details of the concentration estimate. For positive $`Z`$ put $`\mathcal E(Z)=\mathbb E[Z\log Z]-\mathbb E[Z]\log\mathbb E[Z]`$, and put $`D(u,v)=u\log(u/v)-u+v`$. For a uniform permutation of $`N`$ objects and any positive function $`Z`$ of that permutation, write $`Z^{ij}`$ for the value after interchanging positions $`i,j`$. Then

```math
 \mathcal E(Z)\le \frac{2}{N}\sum_{i\lt j}\mathbb E D(Z,Z^{ij}).
 \tag{2}
```

Induct from $`N=1`$. Condition on the object at a given position $`i`$. The entropy splits into the mean conditional entropy and the entropy of the conditional means. Averaged over $`i`$, the first part is bounded by the sum in (2) with coefficient $`2(N-2)/(N(N-1))`$, by induction on the remaining positions. For the second part, if the conditional means are $`u_j`$ indexed by objects, concavity of the logarithm bounds their entropy by $`N^{-2}\sum_{j,k}D(u_j,u_k)`$. Couple the two conditional permutations by swapping the two objects. Joint convexity of $`D`$ (its Hessian is positive semidefinite) bounds this last average by $`N^{-1}\sum_l\mathbb E D(Z,Z^{il})`$ for the fixed position $`i`$. Averaging over positions adds $`2/N^2`$ to the coefficient, proving (2).

For independent signs and a permutation, the right side of (2) gains at most $`\sum_i\mathbb E D(Z,Z^{i})`$, where the superscript $`i`$ denotes changing sign $`i`$. Indeed condition successively on the signs, using the same two-term entropy splitting and joint convexity for the conditional means. For a single uniform sign the two-mean bound above is already sufficient.

Apply this to $`Z=\exp(\lambda F)`$. For any of these involutions, writing a prime for the transformed values, symmetry gives

```math
 \mathbb E D(Z,Z')=\tfrac12\mathbb E[(Z-Z')(\log Z-\log Z')]
 \le \lambda^2\mathbb E[Z(F-F')_+^2].
```

At the current signed permutation, $`F`$ is attained by a linear functional of norm at most one on the signed permuted vector, since $`h_s`$ is the supremum against unit vectors on at most $`s`$ coordinates. Write $`w`$ for its coefficient vector after absorbing the current signs. Using that same functional at each changed point, a transposition has positive drop at most $`2a|w_i-w_j|`$ and a sign change at most $`2a|w_i|`$. As $`\sum_{i\lt j}(w_i-w_j)^2\le N`$, the entropy is at most $`12\lambda^2 a^2\mathbb E Z`$. For $`\psi(\lambda)=\log\mathbb E Z`$ this bounds the derivative of $`\psi(\lambda)/\lambda`$ by $`12a^2`$. Integrating from zero gives (1).

## How often can a trajectory concentrate?

Let $`U_t`$ be the product through step $`t`$, starting with $`U_0=I`$. Fix an arbitrarily small constant $`\eta>0`$. We show that with probability tending to one,

```math
 \frac1m\sum_{t=0}^{m-1} h_K(U_t x)^2\le\eta
 \qquad(\|x\|_2\le1),
 \tag{3}
```

where $`K`$ is the largest power of two at most $`c_0N/p^8`$. Here $`c_0`$ is sufficiently small and $`C_1,C_2`$ sufficiently large depending on $`\eta`$.

Use each dyadic $`s\le K`$, put $`R=C_0p^2`$ and $`u=\lfloor s/R\rfloor`$. Call a flat test at scale $`s`$ a vector with $`s`$ nonzero entries, each $`\pm1/\sqrt s`$. Start at any time $`i\lt m`$ from a fixed such test $`v`$. Set $`x_t=U_t U_i^T v`$ for $`i\le t\le m`$. Remove the largest $`u`$ coordinates in modulus from $`x_t`$, getting $`z_t`$ with $`\|z_t\|_\infty^2\le1/(u+1)\le R/s`$. Set $`F_t=h_s(V_{t+1}z_t)`$, where $`V_{t+1}`$ is the next step. The triangle inequality gives

```math
 h_s(x_{t+1})^2\le h_u(x_t)^2+2F_t.
```

Indeed both norms are at most one and their difference is at most $`F_t`$. The conditional mean of $`F_t`$ is bounded by $`d=[3(R/B+K/N)]^{1/4}`$. Multiplying the conditional exponential bounds (1) and applying Markov's inequality gives, for $`r>0`$,

```math
 \Pr\left(\sum_{t=i}^{m-1} F_t>md+mr\right)
 \le \exp(-msr^2/(48R)).
```

Take $`r=20\sqrt{Rp/m}`$. The upper bound survives a union over all $`m`$ start times, all scales and all $`2^s\binom Ns\le(2N)^s`$ tests at each scale. Thus with probability tending to one, simultaneously,

```math
 \sum_{t=i}^{m-1}\big(h_s(x_t)^2-h_u(x_t)^2\big)\le 1+2m(d+r).
 \tag{4}
```

To pass to arbitrary inputs, choose **any** sequence of flat tests $`v_t`$ of scale $`s`$, even after seeing the matrices. The Gram matrix of $`U_t^T v_t`$ has entries above the diagonal given by the inner products of the trajectory starting at $`v_i`$ with the later tests $`v_t`$. A test has norm at most $`\sqrt{u/s}`$ on the top $`u`$ coordinates. Consequently

```math
 |\langle x_t,v_t\rangle|^2
 \le 2/R+2\big(h_s(x_t)^2-h_u(x_t)^2\big).
```

The last difference bounds the squared norm on the remaining test support **when the test uses the top $`s`$ positions**. For a general test first replace its inner product in absolute value by $`s^{-1/2}`$ times the sum of the largest $`s`$ moduli, then use that bound. By (4) and symmetry the squared Frobenius norm of the Gram matrix is at most $`m^2(4/R+4/m+8(d+r))`$. Its operator norm is at most its Frobenius norm. Hence for any unit $`x`$, taking the maximizing flat test at each time gives

```math
 \frac1m\sum_{t=0}^{m-1} g_s(U_t x)^2
 \le \sqrt{4/R+4/m+8(d+r)},
 \qquad g_s(z)=\frac1{\sqrt s}\sum_{j=1}^s |z|_{(j)},
```

where the moduli are listed in decreasing order. Indeed the squared operator norm of the matrix with rows $`v_t^T U_t`$ equals the norm of that Gram matrix.

Now $`h_K(z)^2\le 2\sum_{s\le K}g_s(z)^2`$ over dyadic scales, by bounding ranks $`s+1`$ through $`2s`$ by the mean of the first $`s`$ moduli and including the first rank separately. There are at most $`p+1`$ scales. First increase $`C_0`$, then decrease $`c_0`$ and increase $`C_2,C_1`$. Each of $`1/R,d,r`$ is then at most an arbitrarily small constant times $`p^{-2}`$. This proves (3).

## A cut with independent signs

Take $`\eta=\delta^2/16`$. Realize each step as an extra independent diagonal sign matrix followed by an independent step of the original law. This has the same distribution. For any fixed input of norm at most one, (3) supplies a time before an extra diagonal at which the top $`K`$ norm is at most $`\delta/4`$.

For a **fixed** time and pair $`x,y`$, condition on everything except the diagonal there. The input to that diagonal and the test transported back through the remaining steps are then fixed. If the top $`K`$ norm of the input is at most $`\delta/4`$, those coordinates contribute at most $`\delta/4`$ in absolute value. On the remaining coordinates the sum of squares of the sign coefficients is at most $`1/K`$. The probability of an absolute inner product above $`\delta`$ together with this top-norm condition is at most $`2\exp(-\delta^2 K/8)`$ by the sign exponential bound $`\cosh(t)\le e^{t^2/2}`$.

Sum this probability over the $`m`$ possible times and all pairs. The sum tends to zero for sufficiently small $`c`$. Add the failure probability of (3) only once. This proves the lemma.
