# Counting blockers with perpendicular planes

We improve the [link argument](links.md) to the lifted problem for $r=5$ and the unpinned problem for $r=6$. In particular the predicted leading term for five-dimensional simplices is valid in twelve dimensions, and the pinned analogue holds in ten dimensions.

## Two kinds of blockers

Work in the lifted problem. Use the notation of the link argument and fix an eligible $i$. Let $`K_i\subseteq B_i`$ consist of blockers with $`U_j\perp U_i`$. They block by the offset of their center only. The following two restrictions concern edges on a pair-covered support.

* If $i$ lies in an edge as a nonsink, at least one member of $`K_i`$ belongs to the edge.
* If $i$ is absent, the number of blockers is at least two plus half the number of members of $`K_i`$ in the edge.

To prove the first restriction, for $`h>0`$ use the augmented unpinned product with the extra circle, whose plane is perpendicular to the entire original space and whose center is zero. For $`h=0`$ work directly with the pinned product. Write $A$ for the square matrix with blocks $`A_j`$ and $`\gamma_j=A^{-1}(c_j-c)`$, with $c$ the distinguished origin in the structure theorem. Thus $`\gamma_j`$ is supported on strict predecessors of $j$. In the pinned case $`c=0`$. In the augmented case $`\sum b_j\gamma_j=0`$.

For any vector $`v\in U_i`$, multiply the matrix identity on the left by $`A^{-1}`$ and on the right by $v$. In block $`k\ne i`$ we get

```math
b_k A_k^T v=\sum_{j>k} b_j(\gamma_j)_k \,c_j^T v ,
```

where $>$ refers to a linear extension. Indeed $`A^{-1}v`$ is supported on $i$, and in the augmented case the contribution of the common translation vanishes by the weighted sum. The center of $i$ projects to zero on $`U_i`$. If no center had nonzero projection there, then every other plane would be perpendicular to $`U_i`$, so $i$ would be a sink. Take the last $k$ whose center has nonzero projection. This is neither $i$ nor the extra circle. The display gives $`A_k^T v=0`$ for every $`v\in U_i`$, proving the first restriction.

For the second, if there are at least two planes not perpendicular to $`U_i`$, the conclusion follows. At least one such plane is needed since the planes span. Suppose just $`U_j`$ is not perpendicular. Then $`c_j-c`$ projects to zero on $`U_i`$, since all predecessor planes are perpendicular. If at most one other center projects nontrivially, the projections of all the centers span at most a line. Indeed in the pinned case the projection of $`c_j`$ is zero, and in the augmented case the weighted mean formula expresses its projection as a multiple of the other one. Now split the matrix identity along $`U_i\oplus U_i^\perp`$. As in the link argument, the first block of $`A_j`$ is invertible, while the off-diagonal block of the right side has rank at most one. This forces $`U_j\cap U_i\ne0`$, impossible by pair coverage. Thus in the one-plane case the number of members of $`K_i`$ is at least two, which proves the second restriction.

## The second derivative test

For distinct vertices on a maximizing support the probability of joint occurrence is at most $`d\,t_i t_j`$, where $`d=2(r-1)/r`$. Indeed, for real $`u_i`$ with $`\sum t_i u_i=0`$, replace $`p_i`$ by $`p_i(1+\epsilon u_i)`$. The coefficient of $`\epsilon^2`$ is nonpositive, so with $`Z_i`$ the indicator of incidence,

```math
\mathbb E\left(\sum_i u_i Z_i\right)^2\le\sum_i t_i u_i^2.
```

For arbitrary $u$, subtracting its weighted mean gives the positive semidefinite matrix with entries

```math
t_i\delta_{ij}+\frac{r-1}r t_i t_j-\mathbb E[Z_i Z_j].
```

Its diagonal entries are $`(r-1)t_i^2/r`$. The bound on joint occurrence follows from the two-by-two minors.

Put $`m_i=\sum_{j\in K_i}t_j`$. By the first restriction and the joint bound,

```math
t_i(1-x_i)\le\sum_{j\in K_i}\mathbb E[Z_i Z_j]\le d\,t_i m_i.
```

Hence the expected number of members of $`K_i`$ counted only on edges omitting $i$ is at least $`(1-d t_i)_+ m_i\ge(1/d-t_i)_+(1-x_i)`$, where $`z_+=\max(0,z)`$. Combining the second restriction with the usual bound when $i$ is present gives

```math
\sum_{j\in B_i} t_j\ge2(1-s_i)+\tfrac12(1/d-t_i)_+(1-x_i).
```

## Completing the calculation

Take $r=5$ in the lifted problem and assume $`\lambda>5^{-5}`$. The [link calculation](links.md#the-weight-calculation) applies by the result for lifted products at $r=4$. It gives $`x_i\lt81/256\lt1/3`$. Using the improved estimate in the same calculation yields

```math
x_i\lt \left(\frac{3-t_i(1-2x_i)-\tfrac12(5/8-t_i)_+(1-x_i)}4\right)^4 .
```

The subtracted terms total at least $`(t_i+(5/8-t_i)_+)/3\ge5/24`$. Thus $`x_i\lt(67/96)^4\lt1/4`$. This contradicts $`1\le S`$, $`S+T\ge2`$ and $`S\lt (5-T)/4`$.

For the unpinned problem at $r=6$, the lifted link bound at $r=5$ is now available. The original calculation applies with $a=2$ and $`5q_6=5(4/5)^5\lt2`$, proving the assertion.
