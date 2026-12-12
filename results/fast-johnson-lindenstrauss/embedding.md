# From small submatrices to fast Johnson–Lindenstrauss embeddings

We prove the [embedding theorem](README.md) from [Proposition 1](power.md). All vectors and matrices are real. Write $`h_s(u)`$ for the Euclidean norm on the $`s`$ largest coordinates of $`u`$ in modulus, and $`u_j^*`$ for the $`j`$-th largest modulus. A sign matrix is a diagonal matrix of independent uniform signs. All new signs are fresh.

## Increasing the power

Suppose that an orthogonal matrix $`V`$ of order $`N`$ satisfies

```math
 R_V(s)\le C(s/N)^a,\qquad 1\le s\le N,
 \tag{1}
```

where $`R_V`$ is the largest norm of a submatrix with at most $`s`$ rows and $`s`$ columns. Start with $`a=1/128`$ from Proposition 1. For $`0\lt a\lt 1/4`$ replace $`V`$ by

```math
 V^T D V
```

with a sign matrix $`D`$. With probability tending to one (1) holds for the new matrix with exponent $`3a/2`$ and a new constant depending only on $`a,C`$.

Indeed fix $`s`$-sparse unit vectors $`x,y`$. For $`u=Vx`$, $`v=Vy`$, (1) gives

```math
 h_j(u),h_j(v)\le C(\max(j,s)/N)^a.
```

On the union of the top $`s`$ sets of $`u,v`$ the absolute contribution to $`\langle Du,v\rangle`$ is at most $`C^2(2s/N)^{2a}`$ by Cauchy–Schwarz. On the complement the squared sum of the sign coefficients is bounded by

```math
 \sum_{j>s}(u_j^*v_j^*)^2
 \le C^4 N^{-4a}\sum_{j>s}j^{4a-2}
 \le C_a (s/N)^{4a}/s .
```

Here we paired the remaining absolute coordinates in decreasing order, which maximizes the sum of products by swapping any inverted pair, and used $`u_j^*\le h_j(u)/\sqrt j`$. Subscripts on constants can also absorb $`C`$.

Consequently except with probability $`2\exp(-10s\log(9eN/s))`$ the pairing is at most $`C'_a(s/N)^{2a}\sqrt{\log(9eN/s)}`$ in modulus, by the sign tail bound. This pays for two $`1/4`$-nets as in the proof of Proposition 1. Summing over $`s`$ gives failure probability tending to zero, since $`s\log(9eN/s)`$ is increasing and is at least $`\log(9eN)`$. Approximation on each support costs at most a factor two. Absorb the logarithm by reducing the exponent from $`2a`$ to $`3a/2`$.

Nine such replacements give an orthogonal matrix $`Q`$ satisfying (1) with

```math
 a=(3/2)^9/128=19683/65536>1/4 .
```

All previous exponents are below $`1/4`$. The probability that the bound holds tends to one, by conditioning at each of the fixed number of stages. The same matrix and its transpose are used within each replacement. Its application cost at most doubles plus $`O(N)`$ each time, so $`Q`$ and $`Q^T`$ still take $`O(N\log(2N))`$ operations.

## A subgaussian orthogonal map

Fix any $`Q`$ satisfying this last estimate. The next probabilities are conditional on that fixed choice. Take independent sign matrices $`D_1,D_2,D_3`$. We claim that

```math
 Z=D_2 Q^T D_3 Q D_1
```

satisfies, for every fixed pair of unit vectors $`x,y`$ and every real $`t`$,

```math
 \mathbb E\exp(t\langle Zx,y\rangle)\le \exp(C_1 t^2/N).
 \tag{2}
```

First consider $`u=QD_1x`$. For any $`1\le r\le N`$, any fixed unit vector $`z`$ supported on at most $`r`$ coordinates and $`w=Q^Tz`$, we have $`h_r(w)\le C(r/N)^a`$, since $`R_{Q^T}=R_Q`$. In $`\langle u,z\rangle`$ the terms on the largest $`r`$ entries of $`x`$ contribute at most $`h_r(w)`$ in modulus. On the remaining coordinates the squared sign coefficients sum to at most $`h_r(w)^2/r`$. Indeed each remaining $`x_j^2`$ is at most $`1/r`$ and their sum is at most one. The maximum of the corresponding weighted sum of $`w_j^2`$ is obtained by placing weight $`1/r`$ on the largest $`r`$ squares. Thus

```math
 \Pr\{|\langle u,z\rangle|>C_2(r/N)^a\}\le 2 e^{-10r}
 \tag{3}
```

with $`C_2`$ absolute.

Fix an integer $`1\le h\le N`$. For each $`1\le s\le N`$ use

```math
 r=\lceil h+s\log(9eN/s)\rceil .
```

If $`r\le N`$ apply (3) to a $`1/4`$-net on all $`s`$-sparse supports, of size at most $`(9eN/s)^s`$, then extend by linearity in $`z`$. If $`r>N`$ use $`h_s(u)\le1`$. Choose a fixed $`b`$ with $`1/4\lt b\lt a`$. Since

```math
 (r/N)^a\le C_3\big(\max(h,s)/N\big)^b
```

by monotonicity of $`s\log(9eN/s)`$ and absorption of the logarithm, we obtain simultaneously

```math
 h_s(u)\le C_4\big(\max(h,s)/N\big)^b,\qquad 1\le s\le N,
 \tag{4}
```

except with probability $`C_5 e^{-c h}`$. The sum of the net failure bounds converges geometrically in $`s`$ after factoring out $`e^{-10h}`$. The same conclusion holds for $`v=QD_2 y`$.

Now condition on $`u,v`$ satisfying (4). Their top $`h`$ sets together contribute at most $`C_4^2(2h/N)^{2b}\le C_6\sqrt{h/N}`$ to the absolute value of $`\langle D_3u,v\rangle`$. Off these sets the squared sign coefficients sum to at most

```math
 C_4^4 N^{-4b}\sum_{j>h}^N j^{4b-2}\le C_7/N,
```

using the same rearrangement as above. This time the exponent exceeds $`-1`$. The remaining sign tail bound and (4) imply

```math
 \Pr\{|\langle Zx,y\rangle|>C_8\sqrt{h/N}\}\le C_9 e^{-c' h}.
```

The variable $`X=\langle Zx,y\rangle`$ is symmetric and bounded by one. Taking integer parts of $`Ns^2/C_8^2`$ for thresholds $`0\le s\le1`$ (with $`C_8\ge1`$), and increasing constants for values below one, gives $`\Pr(|X|>s)\le C_{10}e^{-c''Ns^2}`$ for all $`s\ge0`$. Integration gives $`\mathbb E X^{2j}\le C_{10}j!/(c''N)^j`$ for $`j\ge1`$. Expand the exponential and use $`(2j)!\ge(j!)^2`$, absorbing $`C_{10}`$ into a constant to the power $`j`$. This proves (2).

## Combining the blocks

Let $`n\ge2`$ and $`0\lt\varepsilon\lt1`$. Take $`N`$ to be the next power of two at least $`C_0\varepsilon^{-2}\log n`$, for a sufficiently large absolute $`C_0`$. If $`d\le N`$ take the identity. Otherwise pad a vector $`x\in\mathbb R^d`$ with zeros into successive blocks $`x_1,\ldots,x_m`$ of length $`N`$, where $`m=\lceil d/N\rceil`$. Use **one** sampled $`Q`$ and independent triples of signs across the blocks to form $`Z_1,\ldots,Z_m`$. Set

```math
 \Phi x=\sum_{j=1}^m Z_j x_j .
 \tag{5}
```

This is linear and uses $`O(mN\log(2N))=O(d\log(2N))`$ arithmetic operations per vector. The same signs and matrix are used on every vector of the dataset. Sampling requires no examination of the data or test of (1).

Choose $`C_0`$ so that $`Q`$ satisfies the needed estimate with probability at least $`11/12`$. Condition on any such $`Q`$. For a fixed unit input put

```math
 S_j=\sum_{i\le j} Z_i x_i,\qquad
 E_j=\|S_j\|_2^2-\sum_{i\le j}\|x_i\|_2^2,
 \qquad S_0=0,\quad E_0=0 .
```

By orthogonality the increments are exactly $`2\langle S_{j-1}, Z_j x_j\rangle`$. Stop at the first $`|E_j|\ge\varepsilon`$, keeping that increment and taking zero increments thereafter. Before each retained increment, $`\|S_{j-1}\|_2^2\le 1+\varepsilon\le2`$. By (2) the conditional exponential moment of the stopped increment at any real $`t`$ is at most

```math
 \exp(8 C_1 t^2\|x_j\|_2^2/N).
```

This also covers a zero vector. Multiply the bounds by successive conditioning. Since $`\sum_j\|x_j\|_2^2=1`$, optimizing the exponential Markov inequality on each side gives probability at most $`2\exp(-N\varepsilon^2/(32 C_1))`$ that the final stopped value has modulus at least $`\varepsilon`$. This includes every path on which the original final value has modulus at least $`\varepsilon`$.

Apply this to each nonzero normalized difference of the prescribed points. For large enough $`C_0`$ the sum of these probabilities over fewer than $`n^2`$ pairs is at most $`1/12`$. Zero differences are preserved identically. Adding the single exceptional probability for $`Q`$ gives success probability at least $`5/6`$. In particular, the squared norms and hence the norms are within the required relative error.

The output dimension $`k=\min(d,N)`$ is $`O(\min(d,\varepsilon^{-2}\log n))`$, and the per-vector cost is $`O(d\log(2k))`$. No bound relating $`n,d,\varepsilon`$ was imposed.
