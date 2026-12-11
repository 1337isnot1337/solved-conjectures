# The shortest monochromatic odd cycle has length at most a constant times the number of colours to the power five halves

**Research proof, 11 December 2026.** [Erdős and Graham, p. 526, question (iii)](https://users.renyi.hu/~p_erdos/1975-23.pdf#page=12) ask for the order of the guarantee at $`2^k+1`$ vertices. This improves the [cubic upper bound](polynomial-upper.md) in this project. It is an upper bound for unrestricted colourings. No matching construction, independent review or machine verification is claimed.

**Theorem.** Let $`N=2^k+1`$, $`k\ge1`$, and let $`g`$ be the least odd integer at least $`128k(\log(2N))^{3/2}`$. Every $`k`$-edge-colouring of $`K_N`$ contains a monochromatic odd cycle of length at most $`g`$. In particular, the bound is $`O(k^{5/2})`$.

Here is the main idea. Exact inner products on edges make an overlap of two Gaussians independent of the edge. Truncating the Gaussians changes that overlap very little, while forcing *all* vector labels present at a point to agree approximately after adjusting signs. This gives a norm estimate on entire rectangular parts of a Gram matrix. The estimate does not pay for the number of rows in a rectangle.

## Equal angles on edges

Suppose no colour contains such an odd cycle. Set

```math
 L=\log(2N),\quad \lambda=L/g,\quad
 c=\cosh\lambda,\quad \delta=\sqrt{2(1-1/c)}\le\lambda.
```

The inequality follows by integrating $`(\tanh u)/\cosh u\le u`$ from zero. In each colour graph we can assign real unit vectors $`v_x`$ to the vertices with

```math
 \langle v_x,v_y\rangle=-1/c,\qquad
 \|v_x+v_y\|_2=\delta\qquad(xy\text{ an edge}).
```

We include details of this use of the [Janzer–Yip Chebyshev argument, Lemma 2.8](https://arxiv.org/abs/2506.14910). For a positive semidefinite matrix $`B`$ supported on the diagonal and edges, discard zero diagonal positions, which have zero rows and columns. On the remaining indices write $`B=D(I+A)D`$, with $`D_{xx}=\sqrt{B_{xx}}`$ and $`A`$ symmetric with zero diagonal. The zero matrix needs no estimate. All eigenvalues of $`A`$ are at least minus one. Its odd traces through order $`g`$ vanish by the absence of short odd closed walks. Thus $`\mathrm{tr}\,T_g(A)=0`$ for the odd Chebyshev polynomial of the first kind. Since $`T_g(t)\ge-1`$ for $`t\ge-1`$ and $`T_g(c)=\cosh L>N-1`$, monotonicity above one gives $`\lambda_{\max}(A)\le c`$. Testing against $`D\mathbf1`$ shows

```math
 \sum_{x\ne y} B_{xy}\le c\,\mathrm{tr}\,B.
```

The cone obtained by projecting positive semidefinite matrices onto the diagonal and edge positions is closed. Indeed, a bounded diagonal bounds all entries of a positive semidefinite matrix, so a convergent sequence in the projection has a subsequence of lifts converging to a lift of its limit. If the prescribed diagonal one and edge values $`-1/c`$ lay outside, separation of this closed convex cone would give a symmetric functional supported on the retained positions, nonnegative on all positive semidefinite matrices and negative at the prescribed data. Its representing matrix $`B`$ would itself be positive semidefinite by testing on rank-one matrices. This contradicts the displayed inequality. A Gram decomposition gives the claimed vectors, taken in $`\mathbb R^N`$.

Use the [half-rank projections of Section 1](polynomial-upper.md#1-half-dimensional-subspaces) on each colour space $`H_i`$. For any unit vectors $`u,v`$, these satisfy

```math
 P(-v)=I-P(v),\qquad
 \|P(u)-P(v)\|=\tfrac12\|u-v\|_2.
```

## A localized overlap

For one colour let $`W=\{\pm v_x:x\in V\}`$. For $`w\in W`$ let $`f_w`$ be the positive square root of the Gaussian density with mean $`w`$ and covariance $`\delta^2 I`$. Completing the square gives

```math
 \int f_w(t)f_{w'}(t)\,dt
 =\exp\left(-\frac{\|w-w'\|_2^2}{8\delta^2}\right).
```

Put $`b=\sqrt{48L}`$ and $`\eta=b\delta\le\sqrt{48}/(128k)`$. Retain $`f_w(t)`$ only when

```math
 |\langle t-w,w'-w\rangle|\le\eta\|w'-w\|_2
 \quad\text{for every }w'\in W,
```

and set it to zero elsewhere. Denote the resulting function by $`a_w`$. Two facts will be used.

1. Each $`a_w`$ has $`L^2`$ norm at most one and $`\|f_w-a_w\|_2^2\le4N e^{-b^2/2}=2(2N)^{-23}`$. This is the union bound for at most $`2N`$ one-dimensional normal tails of a sample from $`f_w^2`$.
2. At each $`t`$, all signed labels $`w`$ with $`a_w(t)>0`$ have mutual distance at most $`2\eta`$. Subtract the two inequalities in the sense of bounding the difference of the corresponding inner products along $`w'-w`$. This gives $`\|w'-w\|_2^2\le2\eta\|w'-w\|_2`$.

Define the ordered-pair weights

```math
 M(x,y)=e^{1/8}\int a_{v_x}(t)a_{-v_y}(t)\,dt.
```

They lie in $`[0,2]`$ by Cauchy–Schwarz and vanish on the diagonal by fact 2. On every edge their untruncated value would be exactly one. By fact 1 and Cauchy–Schwarz,

```math
 |1-M(x,y)|\le 2e^{1/8}\sqrt{2(2N)^{-23}}\le N^{-9}
 \qquad(xy\text{ an edge}).
```

## Norm estimate

For a set $`J`$ of colours and a set $`U`$ of vertices on which those colours cover all pairs, write

```math
 Q_x=\bigotimes_{i\in J}P(v_{ix}),\qquad
 F:\bigoplus_{x\in U}\mathrm{ran}(Q_x)\to\bigotimes_{i\in J} H_i,
 \quad (z_x)_x\mapsto\sum_x z_x,\qquad G=F^*F.
```

As in the [cubic proof](polynomial-upper.md#3-an-estimate-stable-under-deleting-colours), we show $`\|G-I\|\lt1`$ by induction on $`|J|`$, retaining the same labels on all subsets. The empty case has at most one vertex. For smaller colour sets we may use $`\|\sum Q_x\|=\|FF^*\|\le2`$.

Use entrywise products of scalar arrays, with $`\odot`$ denoting multiplication of each block by its scalar. Since each block of $`G`$ has norm at most one,

```math
 \left\|\left(\prod_{i\in J}(1-M_i)\right)\odot G-I\right\|\le N^{-8}.
```

Indeed diagonal blocks agree. Each off-diagonal block has norm at most $`N^{-9}`$ since one of its colours is an edge and all other scalar factors have absolute value at most one. The norm of the scalar matrix of block norms is at most $`N`$ times its largest entry.

Fix a nonempty $`S\subseteq J`$ of size $`s`$. In the expansion of the product we must bound $`(\prod_{i\in S} M_i)\odot G`$. Introduce an integration point $`t=(t_i)_{i\in S}`$ and two block diagonal operators

```math
 D_+(t)_{xx}=\prod_{i\in S} a_{v_{ix}}(t_i)\,I_x,\qquad
 D_-(t)_{xx}=\prod_{i\in S} a_{-v_{ix}}(t_i)\,I_x.
```

The matrix in question is $`e^{s/8}\int D_+(t)G D_-(t)\,dt`$. Let $`A,B`$ be the supports of the positive and negative diagonals respectively at a fixed point. Inside each of $`A`$ and $`B`$, all pairs are covered by $`J\setminus S`$, since in a colour of $`S`$ their labels have distance at most $`2\eta`$ whereas an edge requires distance $`\sqrt{4-\delta^2}`$.

If both supports are nonempty, choose for each $`i\in S`$ any active signed label $`w_i`$ and put $`E_i=P(w_i)`$. By fact 2 the projections on $`A`$ are within $`\eta`$ of $`E_i`$ and those on $`B`$ within $`\eta`$ of $`I-E_i`$. Consequently

```math
 \|F_A^*F_B\|\le 2(2\eta)^s.
```

To see this, resolve the identity using all $`2^s`$ tensor products $`T`$ of $`E_i`$ or $`I-E_i`$, tensoring with the identity on the other factors. If $`h`$ choices are $`I-E_i`$, the positive operator $`T(\sum_{x\in A} Q_x)T`$ is bounded by $`\eta^{2h}`$ times the identity on the selected factors tensored with the sum of the remaining tensor projections over $`A`$. Thus $`\|T F_A\|\le\sqrt2\,\eta^h`$ by induction. For $`B`$ we obtain $`\sqrt2\,\eta^{s-h}`$. Summing the cross terms proves the estimate.

For either sign and every vector $`z`$, Fubini and fact 1 give $`\int\|D_\pm(t)z\|^2\,dt\le\|z\|^2`$. Apply the cross-block bound to the bilinear form on $`D_+(t)y,D_-(t)z`$ and use Cauchy–Schwarz in the integral. It follows that

```math
 \left\|\left(\prod_{i\in S}M_i\right)\odot G\right\|
 \le 2(2e^{1/8}\eta)^s\le 2(4\eta)^s.
```

The inclusion and exclusion expansion therefore gives

```math
 \|G-I\|\le N^{-8}+2(e^{4k\eta}-1)\lt1,
```

since $`4k\eta\le\sqrt{48}/32\lt1/4`$ and $`N\ge3`$. The induction is complete. For all vertices and colours this makes $`F`$ injective, contradicting the domain-to-target dimension ratio $`N/2^k>1`$.

The equal-angle estimate accounts for one factor of $`\log N`$ in the threshold. Localization of the Gaussian integrals costs another square root of that logarithm, and the expansion over colours costs $`k`$. This identifies where further savings would have to enter this proof.
