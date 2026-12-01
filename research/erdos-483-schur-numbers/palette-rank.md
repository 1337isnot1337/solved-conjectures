# A degree bound for endpoint-dependent Schur witnesses

Consider the [linear word palettes](word-palettes.md). Choose the same inner index in every block at one stage. The representatives form an affine copy of a binary space $V$ of dimension $d$. For every pair of distinct representatives $x,y$, a colour eligible in the Ramsey recursion lies in $P_x\triangle P_y$, where the omitted palettes have size $t$. A transfer using sum-free difference sets $D_c$ must therefore satisfy

```math
 x+y\in D_c\quad\text{for some }c\in P_x\cup P_y .
```

Here each $D_c$ means its restriction to the direction space $V$ of the representatives. We allow arbitrary choices of witness for each pair, including overlaps between colours.

For $`D\subseteq V\setminus\{0\}`$, let $b(D)$ be the minimum degree of a binary multilinear polynomial $p$ with $p(0)=1$ and $p|_D=0$. This number exists because the point indicator at zero has degree $d$. It is zero for $D=\varnothing$. It is at most the critical number of $D$, the minimum codimension of a subspace disjoint from $D$. The indicator of a codimension-$`b`$ subspace is a product of $b$ affine linear factors.

**Endpoint bound.** Give each $x\in V$ any palette $P_x$. Assume the displayed pair condition. Put $w(x)=\sum_{c\in P_x} b(D_c)$. For $0\le b\le d$,

```math
 |\{x:w(x)\le b\}|\le \left(\sum_{i=0}^b\binom di\right)^2 .
```

Choose one minimizing polynomial $p_c$ for each $D_c$. Index a binary matrix $M$ by the set on the left of the bound, with entries $M_{xy}=\prod_{c\in P_x}p_c(x+y)$. On the diagonal these are one. For any distinct $x,y$, either $M_{xy}$ or $M_{yx}$ vanishes. Hence the entrywise product of $M$ and its transpose is the identity. For fixed $x$, the row is a polynomial function of $y$ of degree at most $b$. Its values lie in the evaluation space spanned by the square-free monomials of degree at most $b$. If $M$ has rank $r$, writing it as a sum of $r$ rank-one matrices expresses its entrywise product with its transpose as a sum of at most $r^2$ rank-one matrices. Combining these facts proves the bound. This uses the classical rank inequality for fooling-set matrices. [Friesen, Hamed, Lee and Theis](https://arxiv.org/abs/1208.2920)

Let $h_2$ be binary entropy and let $\alpha\in(0,1/2)$ satisfy $h_2(\alpha)=1/2$ (approximately $0.1100$). For $0<a<\alpha$, the fraction of vertices with $w(x)\le ad$ is at most $2^{-(1-2h_2(a))d}$. Thus for all but an exponentially small fraction the sum of the degrees in the palette exceeds $ad$. For $t$ colours per palette, a positive proportion of palettes of degree sum at most $Bt$ requires $Bt\ge (\alpha-o(1))d$ as $d\to\infty$. At the top stage $d\ge t\log_2 H-O(t)$. In particular even the relaxed single-colour witness condition fails if every restricted colour has degree $o(\log H)$. This includes any construction with boundedly many hyperplanes avoiding zero covering each restricted colour.

## Why high degree is possible for dense sum-free sets

For an explicit example use the Hamming-weight construction of Geelen and Nelson. Let $0\le r<n/3$ and let $T$ be the radius-$`r`$ ball about the all-ones vector in $\mathbb F_2^n$. It is sum-free: elements of $T$ have weight at least $n-r$, while the sum of two has weight at most $2r$. In fact $b(T)=r+1$. After translating the centre to zero, a polynomial of degree at most $r$ vanishing on the ball vanishes everywhere. Indeed evaluating successively on the indicator vectors of subsets of size at most $r$ forces each square-free coefficient to be zero, starting with the constant. Conversely $\prod_{i=1}^{r+1}(1+x_i)$ has value one at zero and vanishes on $T$.

In $\mathbb F_2\times\mathbb F_2^n$ let $D$ consist of $(0,x)$ for $x\in T$ and $(1,y)$ for $|y|\le\lfloor(n-r-1)/2\rfloor$, where $|y|$ denotes Hamming weight. Two elements in the second layer have sum of weight at most $n-r-1$ in the first layer. Together with sum-freeness of $T$ this excludes every triple in $D$. Restriction to the first layer gives $b(D)\ge r+1$. Multiplying the preceding product by $1+z$, where $z$ is the layer bit, gives $b(D)\le r+2$. For $r\to\infty$ with $r=o(\sqrt n)$ the second layer alone has ambient density tending to $1/4$, by symmetry and the $O(n^{-1/2})$ bound for the largest binomial mass. The first layer has density tending to zero. Thus even at density tending to $1/4$ the local degree can be unbounded. The cap construction and its critical-number bounds are due to Geelen and Nelson. [Lemma 3.3](https://arxiv.org/abs/1406.2588)

The endpoint bound gives a necessary degree distribution on the actual linear block indices. The Hamming construction supplies individual sets with high degree. Arranging such sets to serve all pairs and all recursive stages is still open, as is Erdős #483.
