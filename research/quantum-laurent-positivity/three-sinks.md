# A sharper bound from a quiver with three vertices on one side

We improve the [coefficient bound for divisors of six](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/six.md). Use the same notation and hypotheses. We also use the description of the Schur coefficients by the permutation action on thin quiver moduli in [Mıhcı, Section 5](https://github.com/firatmihci/quantum-positivity-skew-symmetrizable/blob/3247dc3c6a3d7c11e96824ac4cf9e92187aebdbc/main.tex). The result is conditional on the cited scattering and moduli inputs.

**Proposition.** In the sufficient condition of the previous note, the four vectors may be replaced by
```math
 (0,1,1,0),\qquad (15,1,0,2),\qquad
 (14,0,1,6),\qquad (29,0,0,8).
```
In particular, with just 1 and 6 the coefficient is positive whenever $r_1\le28$ or $r_6\le7$, including all total degrees up to 36.

The issue is what happens when a width-one letter meets a group of width $p=2$ or 3, with respective multiplicities $a,b$ satisfying $p\mid a$ and $q\mid b$ for $q=6/p$. At common width $p$ the two alphabets are $[p]_v$ and $[q]_v$ up to shifts. We show that some output alphabets still split into groups and letters of width one. This uses how the Schur terms in the output are related to each other.

## Local assertion

Write $N=2A$ with $A\ge1$ and $3\nmid A$. Consider the two-alphabet formula (2) of the previous note at the parameter $v^p$ with an arbitrary positive integer pairing $k$ in that formula. The alphabet $[2]_v$ occurs with multiplicity $N$ and $[3]_v$ with multiplicity 3, in either order. The two input types are arbitrary. Let $W$ be the resulting alphabet. Write
```math
 R=v^2-1+v^{-2}.
```
Then $RW\in\mathbb N[v^{\pm1}]$ if $p=2$, and also if $p=3$ and $N=2$. Monomial shifts of the input alphabets merely shift the result by homogeneity. Thus in these cases the dot argument of the previous note partitions $W$ into shifted copies of $[2]_v$ and $[3]_v$.

### The permutation modules

Use the complete bipartite quiver with $N$ sources and 3 sinks, with $k$ arrows for each pair, dimension one at each vertex, and slope equal to the proportion of sources. The moduli space $X$ of semistable representations is smooth and projective of complex dimension
```math
 D=3kN-N-2.
```
Indeed coprimality excludes a proper nonempty equal-slope subset. The stable quotient is by the vertex torus modulo its common scalar, acting freely as every stable support is connected. The opposite orientation with the two sides interchanged gives the same permutation modules, by dualizing and using the complement of a closed set. The product $G=S_N\times S_3$ acts by permutations.

Let $H_r=H^{2r}(X,\mathbb Q)$, graded here by $r$. The moduli formula of Mıhcı, Section 5, gives $W$ as the sum of the following contributions. Twist $H_r$ by the sign on each side whose input has type one. Each copy of the representation indexed by $\lambda,\mu$ in the twist contributes
```math
 v^{p(2r-D)}s_\lambda([2]_v)s_\mu([3]_v).                 \tag{1}
```
The convention reversing the cohomological exponent gives the same sum by Poincaré duality. In particular $W$ is symmetric in $v,v^{-1}$ for the unshifted inputs.

We will quotient the cohomology ring $H$ by degree-one differences at the three sinks. Use variables $x_i$ on the sources and $y_j$ on the sinks, normalized by $\sum_j y_j=0$. The presentation is by differences of vertex variables, modulo the products
```math
 \prod_{i\in I,\,j\notin J}(y_j-x_i)^k,\qquad
 3|I|>N|J|,                                                   \tag{2}
```
for subsets $I$ of the sources and $J$ of the sinks. Indeed such a subset $I\sqcup J$ has too large a slope to be closed. See [Franzen, Proposition 3.2](https://arxiv.org/pdf/1307.3066#page=11) for this presentation of the Chow ring. The cycle map gives cohomology for a smooth projective toric variety. Differences of vertex variables are canonical Chern classes of the character lines, so this presentation is equivariant. Our normalization is obtained by subtracting the mean sink variable from every variable over $\mathbb Q$.

Let $V$ be the standard two-dimensional representation of $S_3$, spanned by differences of the $y_j$. Write $J_r'$ for the image of multiplication $V\otimes H_{r-1}\to H_r$ and $U_r=H_r/J_r'$. Thus $U$ has $y_j=0$ in (2). It is the monomial quotient
```math
 \mathbb Q[x_1,\ldots,x_N]\Big/
 \left(\prod_{i\in I} x_i^{k(3-t)}:
     0\le t\le2,\quad 3|I|>Nt\right).                        \tag{3}
```
The surviving monomials give a permutation basis for $S_N$ with trivial $S_3$ action.

### Which Schur terms can cause a negative coefficient?

Multiply (1) by $R$. The nonzero Schur values on $[2]_v$ are $[2j+1]_v$ for $\lambda=(A+j,A-j)$. The three values on $[3]_v$ are
```math
 s_{111}=1,\qquad s_{21}=[5]_v+[3]_v,\qquad s_3=[7]_v+[3]_v .
```
These follow by evaluating on $v^{-2},1,v^2$. For $m\ge2$, $R[m]_v$ is positive since $[m]_v$ splits into shifted strings of length two or three and
```math
 R[2]_v=v^3+v^{-3},\qquad R[3]_v=v^4+1+v^{-4}.
```
The only possible negative contribution is therefore $-1$ at the central exponent $p(2r-D)$ of a copy with twisted labels $(A,A)$ and $(1,1,1)$. By symmetry it suffices to cover these deficits at $r\ge D/2$. We check a fixed such exponent at a time.

### Contributions from the ideal

By semisimplicity, compute (1) separately on $J_r'$ and $U_r$. After the sign twists, the multiplicity of the offending pair in $J_r'$ is at most the multiplicity of $(A,A)$ and $(2,1)$ in $H_{r-1}$. Indeed the multiplication map is onto its image, and tensoring the sign of $S_3$ with $V$ gives $V$. Each of the latter copies contributes to the desired exponent because
```math
 R([5]_v+[3]_v)=
 v^6+v^4+v^2+2+v^{-2}+v^{-4}+v^{-6}
```
has coefficient one at $v^{2p}$ for either $p$. There is no double use at this exponent with the next argument, since $U$ has no standard $S_3$ constituent before or after twisting.

### Contributions from the monomial quotient

If the three-sink side is untwisted the factor $s_3$ already suffices. Otherwise its factor is one. Take the orbit of a surviving monomial with $m_j$ source exponents equal to $j$, including zeros. Its permutation representation is induced from the trivial character of the product of the $S_{m_j}$. By the Frobenius characteristic rule, if the source side is untwisted its value on $[2]_v$ is a product of complete symmetric functions $\prod_j[m_j+1]_v$. Some $m_j>0$, so multiplication by $R$ is positive. If the source side is twisted this is instead a product of elementary symmetric functions. It vanishes if any $m_j>2$. Otherwise it is $[2]_v^s$ where $s$ is the number of singly occupied exponents, since the second elementary symmetric function on $v,v^{-1}$ is one.

Only the case of $A$ distinct exponents each occupied twice remains. Its contribution before the shift is just $R$. If $N=2$ the common exponent is less than $k$ by the generator with $t=2$ and both sources in (3). Its degree is at most $2k-2\lt3k-2=D/2$, so this case does not occur in the range being checked. This handles $p=3$ under the stated restriction.

For $p=2$, all exponents are less than $3k$ by (3) with $t=0$. Thus $A\le3k$, and in fact $A\le3k-1$ by $3\nmid A$. The degree of the first $A$ nonnegative integers each used twice is
```math
 A(A-1)\lt (3k-1)A-1=D/2,
```
since $A(3k-A)>1$. Hence at degree $r\ge D/2$ some occupied exponent $j>0$ has unoccupied predecessor $j-1$. Choose the smallest such $j$ and lower just one of its two occurrences by one. This remains a surviving monomial since the ideal is monomial. The new orbit in $U_{r-1}$ has two singly occupied exponents, $j-1,j$, and determines the original orbit by raising the smaller one. The correspondence is injective. Each new orbit gives
```math
 R[2]_v^2=v^4+v^2+v^{-2}+v^{-4}.
```
The term at $v^4$ after the common cohomological shift covers the deficit at the fixed exponent, since $2p=4$. This proves the local assertion.

## The improved bounds

In the crossing of widths 1 and $p$, the remaining case of the previous proof had $p\mid a$ and $q\mid b$ with a group as second input. If $q\mid a$ as well, width six is allowed and a group already supplies $r_6\ge1$. Otherwise use the following rules.

* For $p=2$ and $b=3$, use the local assertion with $N=a$. There is no new single letter of width two. The two sorts of strings give width one or a group of width two by the splitting identity of the previous note. In all other cases $b\ge6$, so a new single letter of width two has $r_1\ge a+2b\ge14$ and $r_6\ge b\ge6$.
* For $p=3$ and $(a,b)=(3,2)$ use the same assertion with $N=2$. Otherwise $a\ge9$ or $b\ge4$, since $a$ is an odd multiple of three. Hence a new single letter of width three has $r_1\ge a+3b\ge15$ and $r_6\ge b\ge2$.

All other operations preserve the stronger ancestry bounds for single letters, except possibly a meeting of two single letters of widths two and three. The sums of the revised alternatives for these two rows are precisely the four lower bounds in the proposition. Excluding them allows the same finite-box induction and completes the proof.
