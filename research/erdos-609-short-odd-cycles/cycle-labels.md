# A linear obstruction for cycle labels

This note studies which lower constructions in [Erdős 609](README.md) could get close to the [quadratic upper bound](quadratic-upper.md). The extra hypothesis is that the graph of each colour admits a homomorphism to a long odd cycle. It holds for the [good-box constructions](https://arxiv.org/abs/2402.10025). No such hypothesis occurs in the full question.

**Theorem.** Let $`g_1,\ldots,g_k\ge3`$ be odd, and let $`V`$ consist of more than $`2^k`$ words in the product of the groups $`\mathbb Z/g_i\mathbb Z`$. Suppose that each pair differs by $`\pm1`$ in at least one coordinate. Then

```math
 \prod_{i=1}^k\left(1+2\sin\frac{\pi}{2g_i}\right)\ge 2.
```

In particular $`\sum_i g_i^{-1}\ge(\log 2)/\pi`$, by taking logarithms and bounding the logarithm and the sine by their arguments. This gives a bound on the first power of an odd cycle complement whose independence number exceeds the trivial one. If $`k\lt g(\log 2)/\pi`$ then

```math
 \alpha\left(\overline{C_g}^{\boxtimes k}\right)=2^k.
```

Indeed an independent set in this strong power has exactly the required pair property, and the binary words using two adjacent cycle vertices attain the lower bound. This concerns a finite power and leaves the Shannon capacity open.

## Proof

Choose $`m_i`$ to be the nearest integer to $`g_i/4`$, and write $`\theta_i=2\pi m_i/g_i`$. The distance of $`\theta_i`$ from $`\pi/2`$ is $`\pi/(2g_i)`$. Map a label $`t`$ to the unit vector

```math
 u_i(t)=(\cos(t\theta_i),\sin(t\theta_i)).
```

This is well defined modulo $`g_i`$. The inner product for adjacent labels is the constant $`\lambda_i=\cos\theta_i`$, of absolute value $`\sin(\pi/(2g_i))`$.

For $`S\subseteq [k]`$ let $`G_S`$ be the Gram matrix indexed by $`x\in V`$ of the tensor products $`\bigotimes_{i\notin S}u_i(x_i)`$. Thus $`S`$ lists the factors **removed**. Set $`G=G_\varnothing`$, $`M=\|G\|`$. The normalized partial trace argument in [Section 1 of the quadratic proof](quadratic-upper.md#1-a-dimension-bound-with-nonuniform-costs) gives $`\|G_S\|\le 2^{|S|}M`$. Explicitly, the sum of the rank-one projectors onto the full tensor products has norm $`M`$. Its normalized partial trace over $`S`$ is $`2^{-|S|}`$ times the corresponding sum for the shortened products. This latter sum has norm $`\|G_S\|`$.

Multiplying the differences of the individual inner products and the constants $`\lambda_i`$ gives zero off the diagonal and $`d=\prod_i(1-\lambda_i)>0`$ on the diagonal. Expansion gives

```math
 dI=G+\sum_{\varnothing\ne S\subseteq[k]}c_S G_S,
 \qquad c_S=\prod_{i\in S}(-\lambda_i).
```

As $`G`$ has rank at most $`2^k`$, it has a unit kernel vector $`z`$. It also has a unit eigenvector $`y`$ of eigenvalue $`M>0`$. Subtract the quadratic form on $`y`$ from the one on $`z`$. This yields

```math
 M=\sum_{S\ne\varnothing}c_S
 \big(\langle z,G_Sz\rangle-\langle y,G_Sy\rangle\big)
 \le M\sum_{S\ne\varnothing}2^{|S|}|c_S|.
```

The key point is that both forms in parentheses lie between zero and $`2^{|S|}M`$, so the same number bounds the absolute difference. Dividing by $`M`$ and adding one proves the product inequality.

## Graphs that become bipartite after deleting a vertex

The hypothesis on labels holds in particular in a colour graph $`F`$ of odd girth at least $`g`$ if deleting a single vertex $`v`$ makes it bipartite. To see this, send $`v`$ to zero. Let $`A,B`$ be the two sides of a bipartition of $`F-v`$ and let $`X=N(v)\cap A`$. Every neighbour of $`v`$ on side $`B`$ has distance at least $`g-2`$ from $`X`$ in $`F-v`$, since a shorter path would give a shorter odd cycle through $`v`$.

Send $`x`$ of distance $`r\le g-2`$ from $`X`$ to $`1+r`$. For greater or infinite distances send vertices on side $`A`$ to $`g-2`$ and those on side $`B`$ to $`g-1`$. Adjacent finite distances always differ by one, and $`g-2`$ is odd, so the rule continues correctly across the cutoff. Both sets of neighbours of $`v`$ map to neighbours of zero. This gives a homomorphism to $`C_g`$.

Consequently any colouring on $`2^k+1`$ vertices in which **each** colour becomes bipartite upon removing one vertex, possibly a different vertex for each colour, has a monochromatic odd cycle of length at most $`\pi k/\log 2`$. Such a cycle exists by the binary obstruction. Take its minimum length for $`g`$ and use all the homomorphisms above. The resulting word labels are distinct and meet the required condition for each pair.
