# Pair marginals in Hamming neighborhoods of near-extremizers

Use the [extended Hamming formulation](hamming-center-templates.md) in dimensions $n=2^m$. In this note there is no template or locality assumption on the square-free graph. Write $f_{ij}(c)$ for the retention indicator of a directed pair $(i,j)$ at center $c$, and write $`p_*=\lim_N p_N`$ for the limiting extremal cube density.

**In any sequence of square-free graphs, only $o(n^2)$ ordered pairs can have center-averaged retention above $`p_*+\epsilon`$ for any fixed $\epsilon>0$.** The same holds after fixing the bit $c_i$ of the row label and conditioning on any bounded number of shared linear measurements of the center, apart from a bounded set of labels. In a sequence of near-extremizers these conditional marginals tend to $`p_*`$ in mean absolute deviation over the pairs, uniformly over the choices of the shared measurements and their values.

## A grid is a union of coordinate faces

Take disjoint parallel affine flats $L=x+W$ and $R=y+W$, each of size $K=2^d$. In the cube, fix all coordinates outside $R$. On the odd vertices of this $K$-face, the parity of the bits in $R$ is fixed. Their syndrome varies over a single coset of $W$, taking each value equally often. Indeed, changing two bits in $R$ adds the sum of their labels, and these sums give all nonzero elements of $W$. Thus the face either has every odd-vertex syndrome in $L$ or has none. In the former case all its edges are encoded by pairs in $L\times R$, with each center given by the nearest codeword to the odd endpoint.

Every edge represented by $(c,i,j)$ with $i\in L,j\in R$ occurs in exactly one of these faces. Averaging their densities therefore bounds the average of $\mathbb E_c f_{ij}(c)$ on $L\times R$ by $p_K$. If a positive fraction of the pairs had marginal at least $`p_*+\epsilon`$, the [additive grid count](hamming-center-templates.md#a-finite-template-list-forces-many-full-squares) would place a grid of any fixed dimension in these pairs. Choose $K$ large enough that $`p_K<p_*+\epsilon`$ to get a contradiction.

## Conditioning on row bits and shared linear measurements

Let $`V\subseteq\mathcal C^*`$ be a space of linear functionals of bounded dimension $h$ and fix a value $g$ of their evaluations. Let $C_g$ be the affine coset defined by $g$. A bounded number of row bits are determined by these evaluations and can be omitted from the conditional claim. For the proof, fix a grid size $K$ and a value $s$ for the row bit. For each nonzero functional in $V$, if it has a representative in the ambient coordinate space supported on at most $2K$ labels, put the support into a set $P$. A representative of this size is unique for $n>8K$, because the dual code has minimum weight $n/2$. Thus $|P|\le2K(2^h-1)$. Any set of at most $2K$ bits outside $P$ is uniform and independent when sampling $c$ from $C_g$. Otherwise a nonzero sum of their coordinate functionals would belong to $V$. This would either contradict the dual minimum weight or provide a nonzero functional whose unique small representative lies outside $P$.

Extend a basis of $V$ as functionals on the ambient space. Color every label by their values on its unit vector. In a grid whose rows have one color and whose columns have one color, all centers of a $K$-face as above belong to the same coset of the kernel of $V$. In fact, the difference of two odd vertices in the face uses an even number of column labels. Passing to their centers adds their two row coordinate vectors, which have the same color and cancel in the evaluations.

Fix a grid of this type outside $P$. Among its faces choose those with center evaluations $g$ and with all outside bits on $L$ equal to $1-s$. For a pair $(i,j)$, the centers of its edges in these faces are exactly the centers in $C_g$ with $c_i=s$ and $c_\ell=1-s$ for every other $\ell\in L$. This follows because the odd vertex is $c+e_i$. Each pair has the same number of such centers, by independence of the $K$ bits on $L$. Consequently the mean density of the selected faces is

```math
\frac1{K^2}\sum_{i\in L,\ j\in R}
\mathbb E\bigl[f_{ij}(c)\mid c\in C_g,\ c_i=s,\ c_\ell=1-s\ \text{for }\ell\in L\setminus\{i\}\bigr]
\le p_K.
```

The point is to average this identity over many grids while retaining the conditioning on the individual row bit.

## Averaging over the other row labels

Suppose that at least $\delta n^2$ pairs satisfy

```math
\mathbb E[f_{ij}(c)\mid c\in C_g,\ c_i=s]\ge p_*+\epsilon.
```

Choose $K=2^d$ fixed with $`p_K<p_*+\epsilon/4`$. Discard the bounded set of labels $P$ and pass to a pair of colors with a positive fraction of the remaining pairs. The additive grid count gives a family $\mathcal G$ of at least $a n^{d+2}$ grids in this relation, with $a>0$ depending only on $\delta,K,h$. Count records of a grid and one of its $K^2$ pairs. For any $\gamma>0$, there are at most $\gamma n^{d+2}$ records involving a pair contained in fewer than $\gamma n^d$ grids. Thus choosing $\gamma$ small enough leaves at least a proportion $1-\epsilon/8$ of the records with pair multiplicity at least $\gamma n^d$.

Fix such a pair $(i,j)$. Choose a uniform grid in $\mathcal G$ containing it. For any other label $\ell$, at most $O(n^{d-1})$ of these grids have $`\ell\in L\setminus\{i\}`$, since then their direction space contains the nonzero vector $i+\ell$, and the direction space determines both cosets. Hence the additional row label sets of two independent such grids intersect with probability $O_{K,\gamma}(1/n)$.

Under the conditioning $c\in C_g,c_i=s$, let $Z(c)$ be the average over these grids of $2^{K-1}$ times the indicator that the other row bits all equal $1-s$. This has mean one. Extra row conditions from disjoint other-row sets are independent, since the two sets and $i$ together have at most $2K$ labels outside $P$. Their normalized indicators are bounded by $2^{K-1}$. The variance of $Z$ is therefore $O_{K,\gamma}(1/n)$. Cauchy–Schwarz shows that the average of the more strongly conditioned expectations, over grids containing this pair, differs from its original conditional expectation by $o(1)$. The error is uniform in the pair and the graph.

Averaging over all records, and bounding low-multiplicity contributions below by zero, gives a mean at least $`(1-\epsilon/8)(p_*+\epsilon-o(1))`$. For large $n$ this exceeds $p_K$, contradicting the face bound. This proves the conditional upper-tail claim.

For a near-extremizer, averaging the conditional marginals over all $g,s$ and all pairs outside $P$ gives total mean $`p_*+o(1)`$. The omitted pairs and the edges incident to codewords have vanishing density, and the conditioned states all have equal probability. The upper-tail claim bounds the mean positive deviation by $o(1)$, so the mean negative deviation is also $o(1)$. Since the number of states is bounded, the mean absolute deviation vanishes for each state uniformly. The common value remains the unknown limiting extremal density.
