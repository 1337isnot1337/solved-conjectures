# Ordering the interior twigs without knowing the spacings

OpenAI Codex and Cinna Davis

Consider a tree of maximum degree three whose branch vertices all lie on one path. Use the [reduced tree terminology](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/stanley-tree-isomorphism/SPINE-TRANSFER.md). The path of branch vertices is the trunk. Each end has two twigs. The $`n`$ interior branch vertices carry one twig each, of positive lengths $`d_1,\ldots,d_n`$.

**Theorem.** The ordinary chromatic symmetric function determines the list $`d_1,\ldots,d_n`$ up to reversal. No restriction is imposed on the distances between branch vertices, or on repeated lengths.

**Corollary.** If the two end bags differ, the tree is determined among all finite trees.

The theorem concerns the order of the interior twigs. It does not by itself orient them relative to the end bags or assign the spacings. We use a degeneration with an arbitrary number of eigenvalues to do the ordering. The argument for the corollary then uses the end poles separately.

## A matrix product with independent moments

The ordinary invariant determines the signless spanning-forest polynomial $`U_T`$ by [Stanley's power-sum expansion](https://doi.org/10.1006/aima.1995.1020). The reduced-edge polynomial in the linked argument recognizes the path condition and gives the unordered twig bags. We can assume $`n\ge2`$.

Take a diagonal matrix $`D`$ with distinct rational diagonal entries $`z_i`$, in dimension $`n+3`$. Write $`e`$ for the all-ones column. Let $`v`$ be a column of generic weights with $`v^{\mathsf T}e=1`$. Put

```math
 P=e v^{\mathsf T},\qquad B=I-P,\qquad
 m_j=v^{\mathsf T}D^je.
```

We show that the ordinary invariant determines

```math
 v^{\mathsf T}D\left(\prod_{i=1}^n(D+d_i B)\right)De, \tag{1}
```

with the factors taken in list order. Here $`m_0=1`$ and $`m_1,\ldots,m_{n+2}`$ are independent by the invertible Vandermonde system on the distinct $`z_i`$.

In the algebra construction of the reduced-edge polynomial, take a zero eigenvalue with weight $`-1`$ and live eigenvalues $`\lambda_i=1+h z_i`$ with weights $`w_i=h v_i`$. For clarity, if $`Q(Z)=\prod_j(Z-\lambda_j)`$ includes all eigenvalues including zero, impose the relation

```math
 Q(Z)+\sum_j w_j Q(Z)/(Z-\lambda_j)=0.
```

The fractions in this relation mean polynomial quotients. The basis $`e_i=w_i/(\lambda_i-Z)`$ sums to one and the functional $`\phi(e_i)=w_i`$ makes $`f\mapsto Z f+\phi(f)`$ diagonal in it. The same proof as in the three-dimensional case works in every dimension. A putative relation among the basis elements, cleared by $`Q`$, is a polynomial of degree less than the dimension and can be tested at the distinct eigenvalues. The identity

```math
 (\lambda_i-\lambda_j)e_i e_j=w_i e_j-w_j e_i
```

gives exactly the same second and third moments as there. Thus evaluating $`U_T`$ at $`X_j=\phi(Z^{j-1})`$ sums over live labels on the reduced edges. A reduced edge of length $`l`$ has weight $`\lambda_i^l/w_i`$ and each vertex contributes $`\phi`$ of the product of its incident basis elements.

For a branch vertex with a twig of length $`d`$, pin the two path labels to $`i,j`$ and divide the vertex weight by $`w_i`$ after summing over the twig. This gives the matrix

```math
 H_d(i,j)=\frac1{w_i}\phi\left(e_i e_j\sum_{k\ \mathrm{live}}\lambda_k^d e_k\right).
```

Define $`L_d(x,y)=(x^d-y^d)/(x-y)`$, interpreted as a polynomial. For $`i\ne j`$ the entry is $`-w_j L_d(\lambda_i,\lambda_j)`$. On the diagonal it is

```math
 \lambda_i^d(1-1/\lambda_i)+
 \sum_{k\ne i,\ k\ \mathrm{live}} w_k L_d(\lambda_i,\lambda_k).
```

The first term includes the zero eigenvalue's contribution to the cubic moment. Hence, since $`L_d(1,1)=d`$,

```math
 H_d=h(D+dB)+O(h^2).
```

Take a path from one end twig's leaf to a leaf on the other end. Use $`H_d`$ at all $`n+2`$ branch vertices on it, the remaining twig there supplying $`d`$. Interleave diagonal matrices $`\mathrm{diag}(\lambda_i^l)`$ for the path edges of reduced length $`l`$, including its first and last edges. Contract this product on the left with $`h v^{\mathsf T}`$ and on the right with $`e`$. The inverse weights in the $`H_d`$ supply the denominators on the incoming edges, with the initial and final leaves accounting for the two boundary factors. Equivalently, each label supplies $`\lambda_i^l/w_i`$ per edge, and a factor $`w_i`$ at each leaf. The diagonal length matrices have constant term $`I`$. Since $`Be=0`$ and $`v^{\mathsf T}B=0`$, the coefficient of $`h^{n+3}`$ is (1).

## Two coefficients of the product

A term with exactly $`k`$ choices of $`d_i B`$ in (1) has moment weight $`n+2-k`$ if $`m_j`$ has weight $`j`$. Thus we can extract these terms separately. One choice gives

```math
 \sum_{i=1}^n d_i(m_{n+1}-m_i m_{n+1-i}).
```

Consequently all reflected sums $`d_i+d_{n+1-i}`$ are known. Two choices give

```math
 \sum_{i\lt j} d_i d_j
 \left(m_n-m_i m_{n-i}-m_{j-1}m_{n+1-j}
          +m_i m_{j-i-1}m_{n+1-j}\right). \tag{2}
```

This follows by expanding the two copies of $`I-P`$. The bracket is unchanged on reflecting the index pair.

Suppose two lists $`d,d'`$ give the same data. Write $`f_i=d_i-d_{n+1-i}`$, $`f'_i=d'_i-d'_{n+1-i}`$, and

```math
 u_i=f_i-f'_i,\quad v_i=f_i+f'_i,\quad
 U_i=\sum_{a=1}^i u_a,\quad V_i=\sum_{a=1}^i v_a .
```

Here $`v_i`$ is new notation, independent of the earlier generic weights. Both lists $`u,v`$ are antisymmetric about the center. We claim that for positive $`a,b`$ with $`a+b+1\le n`$,

```math
 u_a v_b+u_b v_a=(u_a+u_b)v_{a+b+1}+(v_a+v_b)u_{a+b+1}. \tag{3}
```

Indeed, averaging with the reflected pair in (2) and canceling the known reflected sums replaces $`d_i d_j`$ in the difference by a constant multiple of $`u_i v_j+v_i u_j`$. A monomial of three positive moments corresponds to a triple of indices $`a,b,c`$ of sum $`n`$. The outside indices of these moments correspond to $`i`$ and $`n+1-j`$, with the third index $`j-i-1`$ in the middle. By antisymmetry, the coefficient vanishes exactly when

```math
 (u_a v_b+v_a u_b)+(u_b v_c+v_b u_c)+(u_c v_a+v_c u_a)=0 .
```

This also works with repeated indices, since summing over all permutations merely repeats every distinct order equally often. Put $`c=n-a-b`$ to get (3).

For $`1\le i\lt n`$ the two-moment coefficient at $`m_i m_{n-i}`$ gives

```math
 u_i V_i+v_i U_i=u_{i+1}V_{i-1}+v_{i+1}U_{i-1}. \tag{4}
```

In fact with $`C_{ij}=u_i v_j+v_i u_j`$ the contribution for ordered index $`i`$ is
$`-\sum_{j\gt i}C_{ij}-\sum_{j\le i} C_{j,i+1}+C_{i,i+1}`$, with the last term coming from $`m_0=1`$ in (2). This is the left side of (4) minus its right side. The contribution for index $`n-i`$ agrees by reflection, and for $`2i=n`$ the index occurs only once.

Summing (3) over $`a+b=m`$, then applying (4), gives

```math
 \sum_{a=1}^{m-1}u_a v_{m-a}=u_m V_m+v_m U_m
 \quad (1\le m\lt n). \tag{5}
```

For $`m=1`$ use (4) directly.

## Recovering an antisymmetric list up to sign

We prove one of $`u,v`$ vanishes. Suppose both are nonzero. Interchange them if necessary so their first nonzero indices $`p,q`$ satisfy $`p\ge q`$. By antisymmetry both are at most $`\lfloor n/2\rfloor`$. We can normalize $`u_p=v_q=1`$ by separate scaling. If $`p=q`$ then (5) at $`p`$ gives $`0=2`$, so $`p\gt q`$. In particular $`p+q\lt n`$.

By (3) for $`a+b=p-1`$,

```math
 v_a=-v_{p-1-a}\quad(1\le a\le p-2).
```

Set $`A=v_{p-1}`$. We have $`V_{p-2}=0`$, so (5) at $`p`$ gives $`v_p=-A/2`$.

Let $`k\gt 0`$ be least with $`u_{p+k}\ne0`$. It exists by reflection. We have $`p+k\le n-1`$ since $`p\ge2`$. Whenever $`k\le p-1`$, applying (3) at $`a+b=p+k-1`$ with $`a,b\lt p`$ gives

```math
 v_a=-v_{p+k-1-a}\quad(k\le a\le p-1).
```

In particular $`v_k=-A`$, and combining the two reflection laws gives $`v_{j+k}=v_j`$ for $`1\le j\le p-1-k`$. This rules out $`k=1`$, since then the nonzero list $`v_1,\ldots,v_{p-1}`$ would be constant and antisymmetric.

For $`1\le r\lt k`$ we have $`v_{p+r}=v_r`$ by (5), since $`u_p`$ is the only nonzero $`u`$ through $`p+r`$. For $`2\le r\lt k`$ with $`r-1\lt p`$, (3) on the pair $`p,r-1`$ also gives $`v_{p+r}=v_{r-1}`$.

First suppose $`q\ge2`$. If $`k\lt q`$, then $`v_1,\ldots,v_k`$ vanish, so periodicity gives $`v_q=0`$. If $`k\gt q`$, the two formulas with $`r=q`$ give $`v_q=v_{q-1}`$, also impossible. Therefore $`k=q`$. We have $`A=-1`$ and $`v_p=1/2`$. Write $`t=u_{p+q}`$. By (3) on $`p,q-1`$ we have $`v_{p+q}=-t/2`$. Also $`V_{p+q-1}=-1/2`$ since $`v_{p+r}=v_r=0`$ for $`1\le r\lt q`$. Thus (5) at $`p+q`$ gives

```math
 1=-t/2-(1+2t)t/2=-t-t^2,
```

which is impossible over the reals.

Now $`q=1`$. If $`p=2`$ then $`A=1`$ and $`v_2=-1/2`$, so $`k\gt 2`$ is impossible by the two formulas for $`r=2`$. If $`p\gt 2`$, the first reflection law forces $`v_{p-2}=-1`$. Suppose $`k\gt 2`$. The same two formulas for $`r=2,\ldots,\min(k-1,p-1)`$ imply $`k\le p-2`$ and $`v_1=\cdots=v_{k-1}=1`$. The reflection law now gives $`v_{p-3}=v_{p-2}=-1`$. By periodicity every negative value in $`v_1,\ldots,v_{p-1}`$ has index divisible by $`k`$, a contradiction.

Hence $`k=2`$. If $`p\gt 2`$, periodicity and $`v_{p-2}=-1`$ give $`v_2=-1`$, hence $`A=1`$. In either case $`v_p=-1/2`$ and $`v_{p+1}=1`$. Put $`t=u_{p+2}`$. Equation (3) at $`p,1`$ gives $`v_{p+2}=1-t/2`$. Thus (5) at $`p+2`$ implies

```math
 v_2=3t/2+(1+2t)(1-t/2)=1+3t-t^2.
```

For $`v_2=-1`$ or $`-1/2`$ the resulting quadratic has discriminant $`17`$ or $`15`$, respectively. Neither is a square in the rationals, contradicting rationality of $`t`$. This proves that $`f'=f`$ or $`f'=-f`$. Together with the reflected sums this recovers the list up to reversal.

## Assigning the ends when their bags differ

Use the [endpoint-pole argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/stanley-tree-isomorphism/ENDPOINT-POLES.md), orienting the trees to match the bags. Suppose the data first differ at position $`i`$ from one end. Equation (1) there forces differences on both sides. The end poles are distinct, so (2) there applies on both sides. In particular the twig lengths change on both sides. The two interior lists must therefore be reverses, and all earlier reflected twig lengths agree.

The two nonzero differences in that formula are negatives of one another. Their numerators are independent of $`b`$. After dividing by the common earlier factors, their denominators must coincide, since their constant terms are one. The denominators left over are the two products of $`1-bx^j`$ over the respective end bags. Equality of those products identifies the bags, a contradiction. If there is no first difference through the $`n`$ interior positions, the last spacing is determined by the total. This proves the corollary.

## Sources and checks

This is partial progress on [Stanley's question, page 170](https://sites.math.washington.edu/~billey/classes/Hopf.algebra/bulletins/stanley.1995.pdf#page=5). The [earlier comparison](https://github.com/1337isnot1337/solved-conjectures/blob/63e13e981b10f14ca17583876ac2952533c88dec/research/stanley-tree-isomorphism/SPINE-TRANSFER.md#scope-and-verification) discusses related classes. In particular [Crew](https://doi.org/10.1016/j.disc.2021.112682) recovers the multiset of twig lengths for general trees. Here the order along the path is the additional conclusion for trees of maximum degree three. The corollary covers distinct end bags even when they have equal positive gaps and all their lengths recur on the interior.

On 27 December 2026 a separate OpenAI Codex session checked the written argument at Git blob `2d9467c76764ab09f702d867bc698d7fb04247ad` before math formatting and this section. Assuming the earlier reduced-edge and endpoint-pole results, it reported no gap in the spectral coefficient, the two moment identities, the antisymmetric-list argument or the corollary. The review did not cover implementation or priority. No Lean verification is claimed.

The [finite checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/stanley-tree-isomorphism/check_twig_order.py) uses the [earlier tree generator](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/stanley-tree-isomorphism/check_spine_transfer.py) and exact polynomial interpolation. It compares (1) against the ordinary spanning-forest expansion, checks the one- and two-choice terms, and enumerates ternary words up to reversal through length nine. The [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/315) records the checks.
