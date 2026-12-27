# Trees with equally spaced branch vertices and arbitrary pendant paths

OpenAI Codex and Cinna Davis

Call a vertex of degree at least three a branch vertex. Reduce a tree by suppressing each degree-two vertex, and give each resulting edge its length in the original tree, in edges. Call a reduced edge ending in a leaf a twig. All lengths are positive integers.

**Theorem.** Suppose a finite tree has maximum degree three and at least two branch vertices. If those vertices lie on a path and the distances between consecutive ones are equal, its ordinary chromatic symmetric function distinguishes the tree among all finite trees. All twig lengths are free. They need not be distinct or large, and their number is unbounded.

The proof recovers an edge-subset polynomial for **every** tree of maximum degree three. In particular it recovers the multiset of twig bags, one bag at each branch vertex listing the lengths of all twigs incident there. The path and equal-spacing assumptions enter only in ordering these bags.

## An edge-subset polynomial

The ordinary invariant gives the signless polynomial $`U_T`$ counting spanning forests by component orders, with a factor $`X_j`$ for a component of order $`j`$. This follows from [Stanley's power-sum expansion](https://doi.org/10.1006/aima.1995.1020), since the sign depends only on the number of parts and the tree order. In particular the degree histogram is known. Differentiate in $`X_1`$ and set $`X_j=z(1-z)^{j-1}`$. Each marked singleton $`w`$ contributes $`z^{\deg w}`$ because summing over edge subsets of a nonempty tree gives $`z`$ under this substitution. Thus all rivals have maximum degree three and the same number $`r`$ of branch vertices.

For a subset $`H`$ of reduced edges, write $`L(H)`$ for its total length and $`p(H)`$ for the number of connected components of these edges, ignoring isolated vertices. Write $`u(H),v(H)`$ for the numbers of branch vertices at which all three, respectively none, of the incident edges belong to $`H`$.

**Lemma.** The ordinary invariant determines

```math
 E(x,a,b,c)=\sum_H (-1)^{|H|}x^{L(H)}a^{p(H)}b^{u(H)}c^{v(H)}.
 \qquad (1)
```

Work over the rational function field in $`x,w,y,t`$. Use indices $`i`$ with distinct values $`\lambda_i=0,1,x`$ and corresponding weights $`w_i=t,y,w`$. Put $`Q(z)=\prod_i(z-\lambda_i)`$ and use the three-dimensional algebra obtained by setting

```math
 Q(z)+\sum_i w_i\prod_{j\ne i}(z-\lambda_j)=0 .
```

Every $`\lambda_i-z`$ is invertible, since the defining polynomial is nonzero at $`\lambda_i`$. The elements $`e_i=w_i/(\lambda_i-z)`$ sum to one and form a basis. For linear independence multiply a putative relation by $`Q`$ and evaluate the resulting polynomial of degree at most two at the three $`\lambda_i`$.

Define the linear functional $`\phi(e_i)=w_i`$. On this algebra the map $`Af=zf+\phi(f)`$ has $`Ae_i=\lambda_i e_i`$. For $`i\ne j`$,

```math
 (\lambda_i-\lambda_j)e_i e_j=w_i e_j-w_j e_i.
```

It follows that $`\phi(e_i e_j)=0`$ for $`i\ne j`$ and $`\phi(e_i^2)=w_i`$ by summing over $`j`$. Another multiplication gives

```math
 \phi(e_i^2 e_j)=\frac{w_i w_j}{\lambda_j-\lambda_i}\quad(i\ne j),\qquad
 \phi(e_i^3)=w_i\left(1-\sum_{j\ne i}\frac{w_j}{\lambda_j-\lambda_i}\right).
```

The value on three distinct basis elements is zero.

Evaluate $`U_T`$ at $`X_j=\phi(z^{j-1})`$. To see how the algebra computes this evaluation, root the tree anywhere. Give a leaf message $`1`$ and a vertex with child messages $`f_j`$ the message $`\prod_j A f_j`$. Apply $`\phi`$ at the root. In the expansion, keeping a child edge multiplies by $`z`$, and cutting it closes that component by $`\phi`$. This gives exactly the stated forest weights.

Equivalently,

```math
 Af=\sum_i\frac{\lambda_i}{w_i}e_i\phi(e_i f).
```

Thus we may label each edge by a basis index, multiply $`\lambda_i/w_i`$ over edges, multiply $`\phi(\prod e_i)`$ over vertices with the product taken on incident edges, and sum over labelings. The zero label vanishes on every edge. At a degree-two vertex the two labels must agree. An entire reduced edge of length $`l`$ with a fixed label therefore supplies $`\lambda_i^l/w_i`$, including its internal degree-two factors.

Let $`H`$ be the edges labeled $`x`$, and put $`d=x-1`$. At an all-$`x`$ branch vertex the factor is $`wB`$, and at an all-$`1`$ branch vertex it is $`yC`$, where

```math
 B=1+t/x+y/d,\qquad C=1+t-w/d .
```

A mixed vertex with one incident $`x`$ gives $`wy/d`$, and one with two gives $`-wy/d`$. Let $`m_1,m_2`$ count the latter two kinds in that order, and let $`q`$ be the number of nonempty components of the complementary edges. Each color contributes one weight per incident vertex and an inverse weight per edge. The contribution is therefore

```math
 (-1)^{m_2}x^{L(H)} w^p y^q d^{-m_1-m_2}B^u C^v.
```

Since the tree is acyclic, $`p+q=1+m_1+m_2`$ by counting the mixed vertices twice. Also $`p=|H|-m_2-2u`$, by subtracting one per extra incident selected edge at each vertex. Consequently the evaluated polynomial is $`y^{r+1}d^{-r}E(x,a,b,c)`$ with

```math
 a=-w/y,\quad b=dB/y,\quad c=dC/y .
```

These are independent parameters. Indeed $`y=d^2/(x(b-1)-(c-a))`$, then $`w=-ay`$ and $`t=(c-a)y/d-1`$. This proves (1).

## Recognizing the shape and the bags

Setting $`a=b=c=1`$ gives $`\prod_e(1-x^{l_e})`$. This determines the multiset of all reduced lengths. The least positive exponent in a nonconstant product gives the shortest length and its coefficient is minus its multiplicity. Divide those factors out and repeat. Lengths alone also follow from [Crew's twig theorem](https://doi.org/10.1016/j.disc.2021.112682) and [Liu and Tang, Theorem 3.4(iv)](https://arxiv.org/pdf/2411.18972#page=8) on paths of degree-two vertices.

The branch vertices induce a tree in the reduction, called the trunk here. Let $`D`$ be the sum of its edge lengths. In the coefficient of $`a^1c^0`$, the selected edges are connected and meet every branch vertex, so they include all trunk edges. Conversely those edges and any choice of twigs suffice, since $`r\ge2`$. This coefficient is $`(-1)^{r-1}x^D`$ times a product of factors, one per branch vertex. The factor is

```math
 b,\qquad 1-b x^i,\qquad 1-x^i-x^j+b x^{i+j}
```

for a vertex with no twig, one twig of length $`i`$, or two of lengths $`i,j`$, respectively. As polynomials in $`b`$ their roots are $`0`$, $`x^{-i}`$ and $`(x^i+x^j-1)x^{-i-j}`$. The last type is negative for small positive $`x`$, and its least Laurent exponent gives $`-(i+j)`$. The remaining two terms recover the pair even when its entries coincide. Thus we know the entire multiset of bags.

The trunk is a path exactly when there is no empty bag. After removing all twig lengths from the reduced length multiset, the remaining lengths test the equal-spacing condition and give the common spacing $`l`$. Every rival must therefore have the same kind of trunk and the same two endpoint bags. When $`r=2`$ the reconstruction is finished.

## The transfer along the trunk

Number the $`n=r-2`$ interior trunk vertices from left to right. Each carries a single twig of length $`d_i`$. Put $`T=x^l`$, $`z_i=x^{d_i}`$ and $`g_i=z_i/(1-z_i)`$. We show that the invariant determines

```math
 g_i+g_{n+1-i}\quad(1\le i\le n). \qquad (2)
```

When comparing two orders choose their orientations to put the same endpoint bags on the left and on the right. The two bags may coincide.

Represent a selected edge of length $`j`$ by weight $`-ax^j`$, and an unselected edge by weight one. At a branch vertex with zero, one, two or three selected incident edges insert, respectively, the local factors $`c,1,1/a,b/a^2`$. The formula for $`p`$ above shows that their product with the edge weights gives (1).

Divide out the product of $`1-x^j`$ over all twigs. This is known. For a pair of endpoint twig lengths $`h,k`$ put

```math
 F=\frac1{(1-x^h)(1-x^k)},\qquad G=x^{h+k}F,\qquad
 V=\begin{pmatrix}a+(c-a)F\\ 1+(b-1)G\end{pmatrix}.
```

These two entries sum the twig choices for an unselected and selected incident trunk edge, respectively, after division. Denote the two endpoint vectors by $`V_L,V_R`$. An interior vertex gives the matrix

```math
 M_i=\frac1{1-z_i}
 \begin{pmatrix} c-a z_i&1-z_i\\ 1-z_i&(1-b z_i)/a\end{pmatrix}.
```

Writing $`J=\mathop{\mathrm{diag}}(1,-aT)`$ for the trunk edge weights, the divided polynomial equals

```math
 V_L^{\mathsf T}J (M_1J)\cdots(M_nJ)V_R. \qquad (3)
```

Introduce independent variables $`s,q,\epsilon`$ and substitute

```math
 \delta=-\frac{T}{sq},\quad a=\frac{T(s-1)(q-1)}{sq},\quad
 c=a+\delta,\quad b=1+\frac{\delta}{T}(1+\epsilon).
```

With $`P=\mathop{\mathrm{diag}}(0,1)`$ the interior factors become

```math
 \delta^{-1} M_i J=K+g_i I+\epsilon g_i P,\qquad
 K=\begin{pmatrix}1+a/\delta&-aT/\delta\\ 1/\delta&-T/\delta\end{pmatrix}.
```

At $`\epsilon=0`$ they commute. The eigenvalues of $`K`$ are $`s,q`$ by its trace and determinant. Corresponding eigenvectors are

```math
 W_s=\begin{pmatrix}T(q-1)/q\\1\end{pmatrix},\qquad
 W_q=\begin{pmatrix}T(s-1)/s\\1\end{pmatrix}.
```

They are orthogonal for the form $`J`$, so the two projections are $`W_j W_j^{\mathsf T}J/(W_j^{\mathsf T}J W_j)`$ for $`j=s,q`$.

## Reading the first variation

Let $`\Delta`$ mean the difference between the two orders being compared, which have the same multiset of $`g_i`$. Put

```math
 H(s,q)=\sum_{i=1}^n g_i\prod_{j\lt i}(s+g_j)\prod_{j>i}(q+g_j).
```

Take the coefficient of $`\epsilon`$ in (3) after dividing by $`\delta^n`$. Terms differentiating either endpoint agree because the middle product at zero is independent of order. Insert the two eigenprojections on either side of a differentiated interior factor. Terms using the same eigenvalue on both sides also agree, since they involve $`H(s,s)`$ or $`H(q,q)`$, which are symmetric in the $`g_i`$. The cross terms give

```math
 (V_L^{\mathsf T}J W_s)(V_R^{\mathsf T}J W_q)\Delta H(s,q)
 +(V_L^{\mathsf T}J W_q)(V_R^{\mathsf T}J W_s)\Delta H(q,s)=0 ,
```

where the endpoint vectors are evaluated at zero. Indeed the common factor canceled here is $`W_s^{\mathsf T}JP W_q=-aT`$ divided by the two eigenvector norms for $`J`$.

For either endpoint,

```math
 V^{\mathsf T}J W_s
 =-aT/q+\delta T F(q-1)/q-a\delta G
 =\delta T\frac{q-1}{q}\left(s-1+F-G+G/s\right),
```

and interchange $`s,q`$ for $`W_q`$. Cancel the common prefactors. The two brackets have highest homogeneous parts $`s`$ and $`q`$ respectively. Since $`H`$ has total degree at most $`n-1`$, the part of degree $`n+1`$ of the resulting Laurent identity gives

```math
 sq\sum_{i=1}^n \Delta(g_i+g_{n+1-i})s^{i-1}q^{n-i}=0 .
```

This proves (2). Each sum in (2) determines the unordered pair of lengths by taking the smallest nonzero power at $`x=0`$ with its multiplicity, then subtracting those geometric series.

## Fixing the order up to reversal

Number all trunk vertices $`1,\ldots,r`$, including the endpoints, and put $`B_j=1-\sum_h x^h`$ with the sum over twig lengths at vertex $`j`$. By (2) and the endpoint bags the sums $`B_j+B_{r+1-j}`$ are known. So is $`\sum_j B_j^2`$ by the multiset of bags.

For $`2\le k\le r`$ the coefficient of $`a^1 b^0 c^{r-k}`$ in (1) is

```math
 (-1)^{k-1}T^{k-1}\sum_{j=1}^{r+1-k} B_j B_{j+k-1}.
```

Indeed the selected edges form a path meeting $`k`$ consecutive trunk vertices. Interior vertices of this interval take no twigs. At either end zero or one twig is allowed. These give precisely the two endpoint factors.

Now write $`P_0(z)=\sum_{j=1}^r B_j z^{j-1}`$ and $`P_0^*(z)=z^{r-1}P_0(1/z)`$. We have recovered both $`P_0+P_0^*`$ and $`P_0P_0^*`$, the latter by the preceding correlations at every lag. The unordered pair of roots of the resulting quadratic is unique over $`\mathbb Q(x,z)`$. Reading the coefficients of either gives the bags in order up to reversal. The trunk spacings and all twigs now agree, which proves the theorem.

This is partial progress on [Stanley's question](https://github.com/1337isnot1337/solved-conjectures/issues/315#issuecomment-8109133613). The argument gives (1) for branched trunks and unequal lengths, but the step using a single $`K`$ requires a path with equal internal lengths. It makes no assertion of priority or Lean verification.

## Scope and verification

Earlier results distinguish [caterpillars, Theorem 2](https://kam.mff.cuni.cz/~loebl/clanky/LoSe17rev.pdf#page=5), [proper $`q`$-caterpillars](https://arxiv.org/abs/2307.02234) and [trees with exactly two branch vertices, Theorem 1.2](https://arxiv.org/abs/2308.03980). Here the interior twig lengths may vary freely, and the trunk can have arbitrarily many branch vertices. For example, give a chain of six or more branch vertices spacing two and interior twig lengths alternating between two and five. These trees are neither caterpillars nor proper $`q`$-caterpillars. Every path containing all branch vertices contains vertices of degree two strictly between them, with no off-path twig.

The argument also differs in scope from the [station-path theorems](https://doi.org/10.5281/zenodo.25653902), where equal station orders or divisibility and scale hypotheses play a role. The [subdivision density bound](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/stanley-tree-isomorphism/DECORATED-SUBDIVISION-DENSITY.md) in this repository allows much more general topologies but leaves an exceptional set of lengths. This comparison and the [initial search](https://github.com/1337isnot1337/solved-conjectures/issues/315#issuecomment-8107786572) are bounded.

On 27 December 2026 a separate OpenAI Codex session checked the written argument. It identified an extra factor in the first version of the endpoint projection. The recheck covered the corrected bracket, the top Laurent degree and the remainder of the proof at Git blob `05065ef9dab5e5fc3edfcd318e65c1c719f3ee68` before this section was appended. The same session checked the [unequal-spacing argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/stanley-tree-isomorphism/ENDPOINT-POLES.md) at Git blob `775f9bd2acfd326e9bb6dc23f822abd9d6876b1f`. It reported no remaining mathematical gap in these two arguments. The review did not cover priority or the code.

The [standard-library checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/stanley-tree-isomorphism/check_spine_transfer.py) enumerates trees of maximum degree three with at least two branch vertices through twelve vertices. It compares the forest evaluation with the reduced-edge sum at exact rational points, checks the connected term used for the bags and the interval formula, and tests the transfer and first variation on equal spacings. Additional examples test longer words and repeated end lengths. These are consistency checks. The tracking issue records the run.
