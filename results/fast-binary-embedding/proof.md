# A fast sign transform for angular distances

We prove the [binary embedding theorem](README.md). All constants are absolute. Constants $c,C$ in estimates can change from line to line. Take $m$ a sufficiently large power of two. The number $L$ used below is a fixed integer chosen in Section 4. Euclidean norms are used for vectors, and $`\|\cdot\|_F`$ denotes the Frobenius norm.

## 1. The random matrix

Use the [small-submatrix construction](https://github.com/1337isnot1337/solved-conjectures/blob/cf3305acf5d9b7d4652dccac7c29dd9014e266a9/research/fast-johnson-lindenstrauss/power.md) and the [amplification and sign lemma, (1)–(2)](https://github.com/1337isnot1337/solved-conjectures/blob/cf3305acf5d9b7d4652dccac7c29dd9014e266a9/research/fast-johnson-lindenstrauss/embedding.md) with order $m$. We specify the exact input we use from that proof.

* It samples an orthogonal circuit $Q$ of order $m$ with application cost $`O(m\log(2m))`$ in either direction. With probability tending to one, every submatrix on at most $k$ rows and $k$ columns has operator norm at most $`C(k/m)^a`$ for every $`1\le k\le m`$, where $`a=19683/65536\gt1/4`$. Call this event good.
* For any fixed good $Q$, take $`Z=D_2 Q^T D_3 Q D_1`$, where the $D_i$ are independent diagonals of independent uniform signs. Then for all real $t$ and deterministic $`u,v\in\mathbb R^m`$,

```math
 \mathbb E\exp(t\langle Zu,v\rangle)
 \le\exp(Ct^2\|u\|^2\|v\|^2/m).
 \tag{1}
```

Condition on such a $Q$ until the last step. Split the input into consecutive blocks $`x^{(k)}`$ of length $m$, padding with zeros. Even when $`d\le m`$ use a signed transform on the one block. Put

```math
 P x=\sum_k Z_k x^{(k)}
```

with independent copies of $Z$ conditional on $Q$. Let $`H=(h_{ij})`$ be the unnormalized Walsh matrix of order $m$, with entries in $`\{-1,1\}`$ and $`H^T H=m I`$. Independently take $`\xi_{j\ell}`$ uniform on $`[-\sqrt3,\sqrt3]`$ and $`g_i`$ standard Gaussian in $`\mathbb R^L`$, all independent. The output bit is

```math
 f(x)_i=\mathrm{sign}\left(\sum_{\ell=1}^L g_{i\ell}
       \sum_{j=1}^m h_{ij}\xi_{j\ell}(Px)_j\right).
 \tag{2}
```

Use the positive sign at zero. Every choice in (2) is fixed once for the whole set. The block transforms cost $`O((d+m)\log(2m))`$ operations, followed by $L$ Walsh transforms and $`O(Lm)`$ other operations. In the real arithmetic model with independent standard random draws the same bound suffices for setup, by the layer and permutation counts of the cited circuit. No search through candidate matrices is needed for the constant-success version.

We prove that, for a fixed pair of unit vectors and $`m^{-1/2}\le r\le r_0`$ with $r_0$ an absolute small constant, the error in normalized Hamming distance is at most $Cr$ except with probability at most $`C\exp(-c m r^2)`$. No lower bound on the angle or its distance from $`\pi`$ will occur.

## 2. Spreading a plane

Choose an orthonormal basis $`u_1,u_2`$ of a plane containing the two points. For collinear points extend their line, padding the ambient space to at least two dimensions if needed. Write the two unit coordinate vectors in this basis as $z,z'$. Set

```math
 a_j=\big((Pu_1)_j,(Pu_2)_j\big)^T,\qquad
 \Sigma=\sum_{j=1}^m a_j a_j^T .
```

Except with probability $`C\exp(-c m r^2)`$ we have both

```math
 \|\Sigma-I\|_{\mathrm{op}}\le C r,\qquad
 \sum_{j\in I}\|a_j\|^2\le C\left(r^2+\frac{k}{m}\log\frac{em}{k}\right)
 \quad(I\subseteq\{1,\dots,m\},\ |I|=k\ge1).
 \tag{3}
```

For the first bound apply the stopped-sum argument of the [block combination proof](https://github.com/1337isnot1337/solved-conjectures/blob/cf3305acf5d9b7d4652dccac7c29dd9014e266a9/research/fast-johnson-lindenstrauss/embedding.md#combining-the-blocks) to each of $`u_1,u_2,(u_1+u_2)/\sqrt2`$. Indeed, the successive errors in squared norm have increments $`2\langle S,Z_k u^{(k)}\rangle`$, with $S$ the previous partial sum. Stop at the first error of modulus at least $r$, retaining the crossing increment. Before each retained increment $`\|S\|^2\le2`$. By (1) the moment generating function of the stopped error is at most $`\exp(Ct^2/m)`$ by successive conditioning, since the input block energies sum to one. The two exponential tails give the assertion by polarization.

For the other bound, independence and (1) give the same moment generating function bound for $`\langle Pu_i,v\rangle`$ for any fixed unit $v$. For each support of size $k$ take a Euclidean $`1/2`$-net of its unit sphere with at most $`5^k`$ points by a disjoint-ball volume comparison. There are at most $`(em/k)^k`$ supports. The tail at a sufficiently large constant times $`(r^2+(k/m)\log(em/k))^{1/2}`$ pays for both nets of tests on the two inputs and leaves failure at most $`C\exp(-c m r^2-k)`$. The norm on a support is at most twice the largest absolute test there. Sum in $k$.

Fix a realization satisfying (3). For $`B\ge1`$ we will use

```math
 T(B):=\sum_{\sqrt m\|a_j\|>B}\|a_j\|^2
 \le C(r^2+e^{-c B^2}),\qquad
 \sum_j\|a_j\|^3\le C(r^3+m^{-1/2}).
 \tag{4}
```

Indeed if a fraction $x$ of the indices is in this sum, then $`B^2x\le T(B)`$. The maximum of $`Cx\log(e/x)-B^2x/2`$ on $`[0,1]`$ is $`C\exp(-B^2/(2C))`$, so (3) proves the first assertion. In decreasing order, the $k$-th squared norm is at most $`C(r^2/k+m^{-1}\log(em/k))`$. Sum the powers $`3/2`$ using the convergence of $`\sum k^{-3/2}`$ and integrability of $`(\log(e/x))^{3/2}`$ on the unit interval.

Choose an absolute $B_0$ sufficiently large, and then $r_0$ sufficiently small, so that $`T(B_0)\le1/4`$ and $`\|\Sigma-I\|_{\mathrm{op}}\le1/4`$. The light set $`J=\{j:\sqrt m\|a_j\|\le B_0\}`$ has covariance

```math
 \tfrac12 I\preceq\Sigma_J=\sum_{j\in J}a_j a_j^T\preceq 2I .
 \tag{5}
```

The choice of the plane and all coordinate classes is solely for the analysis.

## 3. Conditioning on the last hyperplanes

For an $`L\times2`$ matrix $R$ let $`\phi(R)`$ be the probability that one standard Gaussian in $`\mathbb R^L`$ separates $Rz$ and $Rz'$ by sign, with the zero convention of (2). If both are nonzero this is their angle divided by $`\pi`$, by rotational invariance. This bounded function is even on all matrices by symmetry of the Gaussian. Write

```math
 R_i=\sum_j h_{ij}\xi_j a_j^T,\qquad
 \xi_j=(\xi_{j1},\dots,\xi_{jL})^T,\qquad
 F=\frac1m\sum_i\phi(R_i).
```

Conditional on these matrices the separation indicators are independent with average expectation $F$. The probability of deviation by more than $r$ is at most $`2\exp(-2mr^2)`$ by Hoeffding's inequality. We must control the fluctuations of $F$ itself.

We use the following elementary concentration facts for the independent uniforms. An $M$-Lipschitz real function $G$ on their cube, with Euclidean distance, satisfies

```math
 \mathbb E e^{t(G-\mathbb E G)}\le e^{C t^2 M^2}.
 \tag{6}
```

Represent a uniform variable as $`\sqrt3(2\Phi(g)-1)`$ for a scalar standard Gaussian $g$ and its distribution function $`\Phi`$. This coordinatewise map has bounded Lipschitz constant. For a Lipschitz function $h$ of a standard Gaussian vector, first take it smooth by convolution with an approximate identity, preserving the Lipschitz bound. Jensen bounds its centered exponential moment by that of $`h(g)-h(g')`$ for independent Gaussian vectors. Use the path $`g'\cos v+g\sin v`$ on $`[0,\pi/2]`$, writing the difference as the integral of the derivative. Jensen with normalized interval measure bounds the exponential by the average of exponentials of $`t\pi/2`$ times the derivative. At each $v$ the velocity is an independent standard Gaussian relative to the position, so the gradient bound proves (6). Passing to the limit is valid by the uniform Lipschitz approximation in each fixed dimension.

Consequently the distance of the uniforms to any measurable set of probability at least $`1/2`$ exceeds $u$ with probability at most $`C\exp(-cu^2)`$. Indeed this distance is 1-Lipschitz, and its expectation is bounded by an absolute constant by applying the lower tail from (6) to the event of distance zero. Now apply the upper tail.

## 4. Light coordinates and small output rows

Fix the uniforms outside $J$ arbitrarily. We claim

```math
 \Pr_J\big\{|F-\mathbb E_J F|>C v\big\}
 \le C e^{-c m v^2},\qquad m^{-1/2}\le v\le1 ,
 \tag{7}
```

where the subscript means only the light coordinates vary. The constants are uniform over the fixed shifts and the pair.

First take $`w=z`$ or $`w=z'`$. Each of the $L$ columns of the $`m\times L`$ array with rows $`(R_i w)^T`$ is a fixed shift of the image of independent uniforms under

```math
 D=(h_{ij}\langle a_j,w\rangle)_{1\le i\le m,\ j\in J}.
```

Each row of $D$ has squared norm at least $`1/2`$ by (5). Its operator norm is at most $B_0$ by Walsh orthogonality. Thus every restriction to $k$ rows has at least $`k/(4B_0^2)`$ singular values of size at least $`1/2`$, by summing their squares, counting zeros up to $k$.

For any specified $k$ rows, if all $`\|R_i w\|\le\tau`$, then each of the $L$ columns restricted to those rows has norm at most $`\tau\sqrt k`$. Write $`d_*`$ for the number of such singular values in the restriction. For a single column project onto the $`d_*`$ left singular vectors with singular values at least $`1/2`$. In the corresponding right singular space the uniform input must project into a ball of radius $`2\tau\sqrt k`$ about a fixed center. By [Rudelson and Vershynin, Theorem 1.1](https://arxiv.org/pdf/1402.4492v2#page=2), its projection has density bounded by $`C^{d_*}`$, since the coordinates are independent with bounded densities. The ball volume gives a probability at most

```math
 (C\tau\sqrt{k/d_*})^{d_*}\le (C_0\tau)^{d_*}.
```

Here $C_0$ can depend on the fixed $B_0$. Choose the absolute integer $`L\ge48 B_0^2`$. Independence across the $L$ columns bounds the probability for the specified rows by $`(C_0\tau)^{12k}`$ for $`C_0\tau\le1`$. This argument requires no independence across Walsh rows.

Put $`t=mv^2\ge1`$. Write $`n_w(\tau)=\#\{i:\|R_i w\|\le\tau\}`$. For a sufficiently small absolute $`\tau_0>0`$ and $`\tau=2^{-j}\tau_0`$, $`j=0,1,\ldots`$, we have simultaneously

```math
 n_w(\tau)\le C(t+m\tau^4)
 \tag{8}
```

for both vectors except with probability $`C e^{-ct}`$. Indeed take $`k=\lceil t+m\tau^4\rceil`$. When $`k\le m`$ the union bound is at most

```math
 [(em/k)(C_0\tau)^{12}]^k
 \le [e C_0^{12}\tau^8]^k\le\tau^{4t}.
```

Sum this geometric series, with $`k>m`$ automatic. By rounding up the threshold and adjusting the constant, (8) holds for all $`0\lt\tau\le1`$, using the trivial bound above $`\tau_0`$.

On this event at most $`Cmv^2`$ indices have either length at most $v$. For the others, for each $w$,

```math
 \sum_{i:\|R_i w\|>v} \|R_i w\|^{-2}
 \le C(m+t/v^2)\le C' m .
 \tag{9}
```

To see this, sum over lengths between $`2^j v`$ and $`2^{j+1}v`$ up to one, using (8) on the upper endpoint. The $t$ terms sum to $`O(t/v^2)`$ and the fourth-power terms to $`O(m)`$. Lengths above one cost at most $m$.

Let $x$ denote the current point of the uniform cube and $y$ any other point. For a nonzero vector $u$ and any vector $u'$ the probability of a sign change under a common Gaussian hyperplane is at most $`C\|u-u'\|/\|u\|`$. This follows by normalizing and comparing angle with chord, with the zero case immediate. Coupling the two separation events, losing at most one on each exceptional row and using Cauchy–Schwarz and (9) elsewhere, gives

```math
 |F(x)-F(y)|\le C v^2+C m^{-1/2}\|x-y\|.
 \tag{10}
```

Indeed for each $w$ the sum of squared row displacements is at most $`B_0^2\|x-y\|^2`$ by the norm bound for $D$. Only $x$ has to satisfy (8).

Use the two sets where $F$ is respectively at most and at least its median. Each has probability at least $`1/2`$. Except on a set of probability $`Ce^{-ct}`$, the distance to both is at most $`\sqrt t`$ by Section 3. Taking infima in (10) proves (7) about a median. The argument holds at every $v$ for the same conditional law because it uses only (5) and the bound defining $J$. Integrating the tails gives a mean–median difference $`O(m^{-1/2})`$, proving (7).

## 5. A smooth expectation and its center

Let $`G`$ have $L$ independent centered Gaussian rows with covariance $`\Sigma_J`$ in the plane, and set

```math
 \psi(R)=\mathbb E_G\phi(R+G),\qquad
 S_i=\sum_{j\notin J}h_{ij}\xi_j a_j^T,\qquad
 M=\frac1m\sum_i \psi(S_i).
```

The function $`\psi`$ is even, with uniformly bounded first and second derivatives in Frobenius norm. Indeed differentiate the Gaussian density in the convolution. By (5) its first and second directional derivatives along unit vectors have bounded integrals in absolute value, as is seen by changing variables to a standard Gaussian and integrating a linear or quadratic polynomial against its density. In particular the gradient vanishes at zero. These properties, including the derivative bounds, persist after averaging translates by any symmetric random shift.

Uniformly over the nonlight coordinates,

```math
 |\mathbb E_J F-M|\le C m^{-1/2}.
 \tag{11}
```

For one row, first fix the unit direction $u$ of the final Gaussian hyperplane in $`\mathbb R^L`$. The vector in the plane that supplies the two sign tests is a fixed shift of

```math
 \sum_{j\in J} h_{ij}\langle u,\xi_j\rangle a_j .
```

Its independent terms are centered, its covariance is $`\Sigma_J`$ and their third absolute moments sum to at most $`C_L\sum_{j\in J}\|a_j\|^3\le C_L B_0\,\mathrm{Tr}(\Sigma_J)/\sqrt m`$. The separation event for this vector, including the shift, is a disjoint union of two convex Borel sets, each an intersection of two half-planes. Apply [Raič, Theorem 1.1](https://arxiv.org/pdf/1802.06475#page=2) in dimension two after whitening by $`\Sigma_J^{-1/2}`$, which has bounded norm. Replacing the sum by a Gaussian of the same covariance changes this probability by $`O(m^{-1/2})`$. That Gaussian has exactly the law of $`G^T u`$. Average in $u$ and the row index to obtain (11). This replacement is only in a one-row expectation.

The same argument applied to **all** coordinates with no shift, using (3) and (4) instead of the light bounds, gives

```math
 \left|\mathbb E_\xi F-\frac{\angle(\Sigma^{1/2}z,\Sigma^{1/2}z')}{\pi}\right|
 \le C(r^3+m^{-1/2}).
 \tag{12}
```

The covariance in this step is $`\Sigma`$. It is the covariance in the orthonormal plane, even for nearly parallel test vectors. We never invert the two-by-two Gram matrix of $z,z'$. By (3), $`\|\Sigma^{1/2}-I\|_{\mathrm{op}}\le Cr`$, so the angle in (12) differs from the original angle by at most $Cr$, using the unit-vector angle–chord comparison on each vector. Thus $`\mathbb E_\xi F`$ is within $Cr$ of the desired normalized distance.

## 6. Exposing the large coordinates in descending order

It remains to concentrate $M$. Take $`B_*`$ the first of $`B_0,2B_0,4B_0,\ldots`$ with $`e^{-c B_*^2}\le r^2`$, using the constant in (4). Thus $`B_*^2\le C\log(e/r)`$. Discard the coordinates above $`B_*`$ in $S_i$ temporarily and denote the resulting average by $`M_0`$.

For a set $I$ and coefficient vectors $x_j$ the Walsh identity reads

```math
 \frac1m\sum_i\left\|\sum_{j\in I}h_{ij}x_j a_j^T\right\|_F^2
 =\sum_{j\in I}\|x_j\|^2\|a_j\|^2.
 \tag{13}
```

Since $`\|\xi_j\|^2\le3 L`$, the omitted shifts have root mean square at most $Cr$ by (4). The uniform first derivative bound gives $`|M-M_0|\le Cr`$ for every realization. This is where bounded multipliers help.

For $`B=B_*/2,B_*/4,\dots,B_0`$ reveal successively the vectors $`\xi_j`$ with $`B\lt\sqrt m\|a_j\|\le2B`$. If $`B_*=B_0`$ there is nothing to reveal. Consider the martingale of conditional expectations of $M_0$. For a given class, with earlier choices fixed, the new conditional expectation is a row average. At each row, average $`\psi`$ over the sum of the still unrevealed shifts, and evaluate this function at the sum of the previously and currently exposed shifts. The remaining shifts are independent of what was exposed and symmetric at each row, so the averaged function is even with Hessian bounded by $C$. Its gradient at $R$ has norm at most $`C\|R\|_F`$.

Vary the current class along any segment in its uniform cube. The exposed shifts throughout the segment have root mean square at most

```math
 C_L\sqrt{T(B)}\le C(r+e^{-c B^2/2})
```

by (13) and the order of exposure. The root mean square of their derivatives along the segment is at most $`(2B/\sqrt m)\|x-y\|`$ by (13), where $x,y$ are the segment endpoints in the current class. By Cauchy–Schwarz in the row average, the new conditional expectation is Lipschitz on that class with constant at most

```math
 \frac{C B}{\sqrt m}(r+e^{-c B^2/2}).
 \tag{14}
```

The martingale increment is this function minus its mean over that class. Use (6) conditionally and multiply the exponential moment bounds by successive conditioning. The sum of squared Lipschitz constants is at most

```math
 \frac{C}{m}\left(r^2 B_*^2+\sum_{j\ge0}(2^j B_0)^2 e^{-c(2^j B_0)^2}\right)
 \le \frac{C'}m.
```

It follows that $`|M_0-\mathbb E M_0|\le r`$ except with probability $`2e^{-c m r^2}`$. Restoring the omitted shifts costs at most $Cr$ both in the value and its expectation. By (11), $`|\mathbb E_J F-\mathbb E_\xi F|\le Cr`$ with the same exceptional bound up to constants. No union bound over the number of classes is needed.

## 7. Conclusion

Combine (7) at $`v=r`$ with Sections 5–6 and the last-hyperplane bound from Section 3. All three conditional estimates are uniform in the points satisfying the indicated assumptions. Add the exceptional probability of (3). We obtain

```math
 \Pr\left\{\left|\frac{d_{\mathrm{Ham}}(f(x),f(y))}{m}
   -\frac{\angle(x,y)}{\pi}\right|>C r\ \middle|\ Q\right\}
 \le C' e^{-c m r^2}
```

for any fixed good circuit, with $d_{\mathrm{Ham}}$ the number of differing positions. Take $`r=\delta/C_1`$ for a sufficiently large absolute $C_1$ so that $`r\le r_0`$ and $`Cr\le\delta`$. Take $m$ the first power of two at least $`C_2\delta^{-2}\log N`$. For large enough absolute $C_2$, $`mr^2\ge1`$ and a union bound over fewer than $`N^2`$ pairs gives conditional failure at most $`C'N^2\exp(-c'\delta^2m)\le1/200`$. Increase $C_2$ so the single common circuit is good with probability at least $`199/200`$. The total failure probability is at most $`1/100`$, as claimed.
