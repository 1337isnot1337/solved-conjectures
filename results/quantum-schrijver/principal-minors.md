# The asymptotic minimum of the squared principal-minor sum is one

**Written proof for the second part of [Eriksson, Problem 8.2, page 19](https://airr.science/papers/ARR-2026-3CBHQHXKXX9VPRWM/versions/v1/ARR-2026-3CBHQHXKXX9VPRWM-v1.pdf#page=19).** Real matrices with at most three nonzero entries per column suffice. We also give explicit balanced tuples showing that the constant one in the quantum Schrijver inequality is asymptotically sharp. The [first part of Problem 8.2](sharp-three.md) concerns order three. [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/1708)

For a complex matrix $`V`$ of order $`n\ge2`$ put
```math
 F(V)=\sum_{S\subseteq\{1,\ldots,n\}}|\det V_{S,S}|^2,
```
with the empty determinant equal to one. Let $`f_n`$ be the infimum over zero-diagonal matrices with unit Euclidean column norms and strongly connected support. We draw an arc from $`j`$ to $`i`$ when $`V_{ij}\ne0`$. Equivalently the stochastic matrix $`(|V_{ji}|^2)_{ij}`$ is irreducible.

**Theorem.** For every fixed $`n`$ one has $`f_n\gt1`$, but
```math
 \lim_{n\to\infty} f_n=1,\qquad f_n\le 1+O\left(\frac{\log^2 n}{n}\right).
```

For the first assertion even drop strong connectivity. Every column has a nonzero entry, so there is a directed cycle. On the vertices of a shortest cycle the only arcs are the cycle arcs, since any other arc would give a shorter cycle. Its principal determinant is nonzero. Thus $`F(V)\gt1`$ pointwise on the compact set consisting of all zero-diagonal matrices with unit columns, proving the strict bound for fixed order.

## Pairs in a directed cycle

For $`n\ge3`$ partition the coordinates into $`m=\lfloor n/2\rfloor`$ consecutive pairs and, for odd $`n`$, one final singleton. Write $`G_1,\ldots,G_g`$ for the groups, indexed cyclically, and $`r_j=|G_j|`$. For each pair choose $`0\lt t_j\lt1`$, and put $`t_j=0`$ for a singleton.

In the diagonal block of pair $`j`$ put $`\sqrt{t_j}K`$, where
```math
 K=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
```
The singleton diagonal entry is zero.
In the entire block of rows $`G_{j+1}`$ and columns $`G_j`$ put
```math
 b_j=\sqrt{(1-t_j)/r_{j+1}} .
```
All other entries vanish.

The support is strongly connected by the forward blocks. A column in group $`j`$ has squared norm $`t_j+r_{j+1}b_j^2=1`$. The matrix is real and has zero diagonal. When all groups are pairs and the parameters coincide, the row norms are also one.

**Exact formula.**
```math
 F(V)=\prod_{j=1}^m(1+t_j^2)+\prod_{j=1}^m(1-t_j).
 \tag{1}
```

To see the cancellation, let $`Z=\mathrm{diag}(z_1,\ldots,z_n)`$. The coefficient of $`\prod_{k\in S}z_k`$ in $`\det(I+VZ)`$ is $`\det V_{S,S}`$. Write $`B`$ for the block diagonal part of $`I+VZ`$, $`B_j`$ for its blocks and $`u_j`$ for the indicator column of $`G_j`$ in the full space. Then
```math
 I+VZ=B+\sum_{j=1}^g b_j u_{j+1}u_j^tZ .
```
Work over the rational function field, where $`B`$ is invertible since its determinant has constant term one. By the matrix determinant lemma the determinant is $`\det B`$ times a determinant of order $`g`$ of the form $`\det(I+C)`$, where
```math
 C_{jk}=b_k u_j^t Z B^{-1}u_{k+1}.
```
Only the cyclic successor entries $`j=k+1`$ are supported. The two contributing permutations are the identity and the whole cycle. In block $`j`$ of size two, with variables $`x,y`$,
```math
 B_j=\begin{pmatrix}1&\sqrt{t_j}y\\-\sqrt{t_j}x&1\end{pmatrix},\qquad
 \det B_j=1+t_jxy,\qquad
 (\det B_j)u_j^t Z B^{-1}u_j=x+y .
```
Indeed the two terms involving $`\sqrt{t_j}xy`$ cancel in the last expression. In a singleton block the determinant is one and the last expression is the single variable. Therefore
```math
 \det(I+VZ)=
 \prod_{j=1}^m\left(1+t_j\prod_{k\in G_j}z_k\right)
 +(-1)^{g-1}\left(\prod_{j=1}^g b_j\right)
 \prod_{j=1}^g\left(\sum_{k\in G_j}z_k\right).
 \tag{2}
```
The first term selects whole pairs or no coordinates in each pair. The second selects exactly one coordinate in each group. Thus the monomial supports are disjoint. Summing the squared coefficients of (2) gives (1), since $`\prod_j r_j b_j^2=\prod_j(1-t_j)`$.

For $`m\ge2`$ take $`t_j=(\log m)/m`$ for every pair. Then
```math
 1\le f_n\le F(V)
 \le\exp\left(\frac{\log^2 m}{m}\right)+\frac1m.
```
This proves the asserted bound in both parities and the full limit.

## Sharpness for mixed discriminants

[Eriksson's Theorem 1.6(a)](https://airr.science/papers/ARR-2026-3CBHQHXKXX9VPRWM/versions/v1/ARR-2026-3CBHQHXKXX9VPRWM-v1.pdf#page=6) identifies $`F(V)`$ with a rank-two boundary limit. Here is an explicit realization for our matrices. Let $`v_i`$ be column $`i`$. Choose positive $`c_i`$ with $`\sum_i c_i=1`$ and
```math
 c_j=\sum_i |V_{ji}|^2 c_i .
```
Such a vector exists by irreducibility. For this construction one can simply take the weights within group $`G_k`$ all proportional to $`1/(r_k(1-t_k))`$ with a common proportionality constant. The mass flowing to the next group is the same from every group, and the remainder stays uniformly distributed within the group.

Define
```math
 L=\sum_i c_i v_i v_i^*,\qquad H=(I-\varepsilon L)^{1/2},\qquad
 A_i=H e_i e_i^* H+\varepsilon c_i v_i v_i^*
```
for sufficiently small $`\varepsilon\gt0`$. Then $`L_{ii}=c_i`$ and $`\mathrm{tr}\,L=1`$. The matrices $`A_i`$ sum to the identity and have trace $`1-\varepsilon c_i+\varepsilon c_i=1`$. They have rank two because $`He_i`$ tends to $`e_i`$, orthogonal to $`v_i`$. Their positive eigenvalues sum to one, so $`A_i(I-A_i)/\det(I-A_i)`$ is the projection onto the range of $`A_i`$. This projection tends to $`e_i e_i^*+v_iv_i^*`$.

By multilinearity and the rank-one determinant formula,
```math
 \lim_{\varepsilon\downarrow0}
 \frac{D\big((A_i(I-A_i))_i\big)}{\prod_i\det(I-A_i)}
 =D\big((e_ie_i^*+v_iv_i^*)_i\big)=F(V).
```
Indeed, choosing $`v_i`$ precisely on $`S`$ leaves a determinant with identity columns outside $`S`$, whose squared modulus is the corresponding term of $`F`$. For each fixed $`n`$ one can also perturb the tuple towards $`I/n`$ to obtain positive definite inputs, preserving the limiting value by continuity. Together with [the lower inequality](bounds.md), this proves that the infimum of the quantum Schrijver ratio tends to one, even on positive definite real tuples.

## Checks and provenance

The [v1 manuscript](https://airr.science/papers/ARR-2026-3CBHQHXKXX9VPRWM/versions/v1/) treats irreducibility of the squared-modulus transition matrix. Rank two describes the limiting projections, with no rank constraint on $`V`$. The paper gives examples of value $`5/3`$ and $`421/256`$ and asks for the exact asymptotic infimum. Formula (2) gives the limit by sparse real matrices. Exploratory continuous optimization in orders three through ten suggested a cyclic arrangement of groups. No numerical minimization is used in the proof.

The [source audit](AUDIT.md) and [order-three screen](sharp-three.md) concern the same paper. Additional searches on 12 December by the problem number, principal-minor norm, zero diagonal, irreducibility, unit columns, rank-two floor and phase cancellation found no prior full answer. The search has the limits described in the audit. No independent review or Lean verification.

Run `python3 -I -B check_cycle.py` here. The [checker](check_cycle.py) tests constant and varying block entries, including odd orders. It verified connectivity, normalization, all 16,368 signed principal minors and the 20 normalized sums in orders three through twelve by exact integer and rational arithmetic. The square roots disappear when column normalization is applied to the squared minors.
