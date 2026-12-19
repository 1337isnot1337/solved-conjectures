# Small flats and large cogirth in Stanley’s pure O-sequence conjecture

**Partial theorem in arbitrary rank.** Let $`M`$ be a finite matroid of rank $`r\ge 2`$. Delete loops and let $`n`$ count the remaining elements, including parallel copies. Use $`c`$ for the cogirth, the minimum size of a cocircuit. Equivalently, $`n-c`$ is the size of the largest hyperplane. Write

```math
 H_M(t)=\sum_{i=0}^r h_i t^i
       =\sum_{j=0}^r f_j t^j(1-t)^{r-j},
 \qquad
 g_i=h_i-h_{i-1}\quad(0\le i\le r),\qquad h_{-1}=0,
```

where $`f_j`$ counts independent sets of size $`j`$. Write $`K=\lfloor (r+2)^2/4\rfloor`$.

**Theorem.** Either of the following hypotheses suffices for $`(g_0,\ldots,g_r)`$ to be the degree counts of a monomial order ideal.

1. $`2r(n-c-r+1)\lt n`$.
2. $`c\ge 4r^4 K^r`$.

A second form of the small-flat condition only needs a [suitable restriction](#a-restriction-suffices). In particular, for every fixed rank, **all sufficiently large cogirths suffice**, with no representability, simplicity or bound on the ground-set size. In the first assertion assume $`n\ge r+1`$. This excludes the free matroid, for which $`H_M=1`$ and the desired purity is immediate.

Under either hypothesis [Stanley’s conjecture, p. 59](https://math.mit.edu/~rstan/pubs/pubfiles/34.pdf#page=9) holds for $`M`$. Indeed, for an order ideal $`U`$ with degree counts $`g_i`$ use a new variable $`z`$ and take

```math
 \{\,m z^a:\ m\in U,\ 0\le a\le r-\deg m\,\}.
```

The counts telescope to $`h_i`$ and every member divides a member of degree $`r`$. The general conjecture remains open here. For dependencies, earlier results and finite checks see the [source record](cogirth-sources.md).

## The local algebraic estimate

Work over the complex numbers. Write $`A`$ for the polynomial ring in variables $`x_1,\ldots,x_n`$ modulo the monomials with dependent support. Let $`t_i`$ be all the distinct $`n`$-th roots of unity. Define linear forms

```math
 L_b=\sum_i t_i^b x_i,\quad 0\le b\le r,\qquad
 B=A/(L_0,\ldots,L_{r-1}),\qquad C=B/(L_r).
```

The first $`r`$ forms give a system of parameters since their restriction to every basis has Vandermonde determinant different from zero. We use the classical result that a matroid complex is Cohen–Macaulay and level ([Stanley, Theorem 9 and corollary](https://math.mit.edu/~rstan/pubs/pubfiles/34.pdf#page=9)). Thus $`\dim B_i=h_i`$. If there are no coloops, the socle of $`B`$ is concentrated in degree $`r`$. Indeed the top coefficient is nonzero for a coloopless matroid, for example by ordering a basis last in the activity expansion. Each member of that basis can be exchanged for a smaller element, so it contributes to $`h_r`$. It follows directly from the quotient that

```math
 \dim C_s\ge g_s,
 \tag{1}
```

with equality precisely when multiplication by $`L_r`$ is injective from degree $`s-1`$ to $`s`$ in $`B`$.

For $`1\le s\le r`$, let $`b_s`$ be the largest nullity $`|F|-(s-1)`$ of a flat $`F`$ of rank $`s-1`$. Every smaller-rank flat has nullity at most $`b_s`$ by extending its basis. The key estimate is

```math
 s(r+2-s)b_s\lt n\quad\Longrightarrow\quad \dim C_s=g_s .
 \tag{2}
```

We prove it for $`n\ge r+1`$.

### Squarefree reduction

Let $`V=\mathbb C^n`$ with orthonormal basis $`e_i`$. Write $`E_j`$ for the span in $`\bigwedge^j V`$ of the increasing exterior monomials $`e_I`$ of independent support. Their direct sum is also the exterior algebra modulo the span of dependent monomials, with multiplication followed by projection. Put

```math
 d=r+2-s,\qquad
 u_b=n^{-1/2}\sum_i t_i^b e_i\quad(0\le b\lt d).
```

These vectors are orthonormal. Multiplication below takes place in the projected algebra. We have a surjection

```math
 E_s\Big/\sum_{b=0}^{d-1} u_b\wedge E_{s-1}
   \longrightarrow C_s,\qquad
 e_I\longmapsto \left(\prod_{i\lt j,\ i,j\in I}(t_j-t_i)\right)\prod_{i\in I}x_i .
 \tag{3}
```

First, every degree-$`s`$ monomial is a combination of squarefree ones in $`C`$. If an index $`i`$ is repeated, express one copy of $`x_i`$ by variables outside the support using the forms, possible by the Vandermonde property. Each surviving term has strictly larger support. Second, for $`|J|=s-1`$ the image of $`u_b\wedge e_J`$ before taking the quotient in (3) is, up to a common nonzero scalar,

```math
 \left(\prod_{j\in J}x_j\right)
 \sum_i t_i^b \left(\prod_{j\in J}(t_i-t_j)\right)x_i.
```

The wedge sign and the change of Vandermonde give the displayed product of differences. Terms with $`i\in J`$ or with dependent enlarged support vanish. The form in the sum has polynomial degree at most $`d-1+s-1=r`$ in the evaluation parameter and so is a combination of $`L_0,\ldots,L_r`$. This proves (3).

### Exactness by a norm estimate

Use variables $`y_0,\ldots,y_{d-1}`$ and put the inner product on homogeneous polynomials in which monomials are orthogonal and $`\|y^\alpha\|^2=\prod_b\alpha_b!`$. Hence $`\partial_b=\partial/\partial y_b`$ has adjoint multiplication by $`y_b`$. Consider the sequence of spaces

```math
 \mathcal C_a=E_{s-a}\otimes\mathbb C[y]_a\quad (s\ge a\ge0)
```

with differential to the next lower $`a`$ given by

```math
 D=\sum_b (u_b\wedge-)\otimes\partial_b.
```

Exterior anticommutation gives $`D^2=0`$. We show exactness at every $`a\ge1`$ under (2). Temporarily use **all** exterior monomials, writing $`D_0`$ for that differential and $`\epsilon_b`$ for wedging by $`u_b`$. By $`\epsilon_b^*\epsilon_c+\epsilon_c\epsilon_b^*=\delta_{bc}`$ and $`\partial_b y_c-y_c\partial_b=\delta_{bc}`$,

```math
 D_0^*D_0+D_0D_0^*
  = a\,\mathrm{id}+\sum_b \epsilon_b\epsilon_b^*\otimes\mathrm{id}
  \ \succeq\ a\,\mathrm{id}\qquad\text{on polynomial degree }a.
 \tag{4}
```

For a vector $`X`$ supported on independent sets, $`D_0^*X=D^*X`$ since contraction only takes subsets. We bound the part of $`D_0X`$ lost by projection to independent supports. Write $`m=s-a`$ and $`X=\sum_I e_I\otimes p_I`$. At a dependent set of size $`m+1`$ there are at most $`m+1`$ contributions. By Cauchy–Schwarz its squared norm is bounded by $`m+1`$ times the sum of their squared norms. For a fixed $`I`$ the lost contributions add an index $`i\in\mathop{\mathrm{cl}}(I)\setminus I`$. There are at most $`b_s`$ such indices. For each,

```math
 \left\|n^{-1/2}\sum_b t_i^b\partial_b p_I\right\|^2
 \le\frac{d}{n}\sum_b\|\partial_b p_I\|^2
 =\frac{da}{n}\|p_I\|^2 .
```

Consequently, for $`a\ge1`$,

```math
 \|DX\|^2+\|D^*X\|^2
 \ge a\left(1-\frac{s d b_s}{n}\right)\|X\|^2.
```

The common kernel is zero, proving exactness by taking the orthogonal complement of the image inside the kernel. The dimension of the source of (3) is now the alternating sum

```math
 \sum_{a=0}^s(-1)^a\binom{d-1+a}{a}f_{s-a}
   =[t^s](1-t)H_M(t)=g_s.
 \tag{5}
```

Together with (1) and (3) this proves (2).

For the first hypothesis in the theorem apply (2) at $`s=r`$, where $`b_r=n-c-r+1`$. The hypothesis forces $`c\ge2`$ for $`n\ge r+1`$. If a nonzero kernel of multiplication occurred in a lower degree, take a nonzero multiple of a kernel element of largest possible degree. It would be in the socle and hence have degree $`r`$. Along a monomial producing this multiple one gets a nonzero kernel element of degree $`r-1`$, a contradiction. Thus the dimensions of $`C`$ are the first differences through degree $`r`$. Its standard monomials give the required order ideal.

## A restriction suffices

There is a useful strengthening of the first hypothesis. Suppose there is a subset $`S`$ of $`m\ge2`$ elements such that

```math
  2r |S\cap H|\lt m
  \qquad\text{for every hyperplane }H.
 \tag{9}
```

Then the conclusion still holds, regardless of the number or positions of the other elements. In particular it holds whenever there is a uniform restriction of rank $`r`$ and size greater than $`2r(r-1)`$.

Indeed $`S`$ spans. There is no coloop, since a hyperplane missing only one element would meet $`S`$ in at least $`m-1`$ elements. Use the top complex $`s=r`$, $`d=2`$. In this complex first take $`u_0,u_1`$ to be the two Fourier vectors on $`S`$, zero elsewhere. In the norm estimate an independent support can lose at most $`\max_H|S\cap H|`$ contributions of nonzero weight, each with $`2/m`$ in place of $`d/n`$. Exactness at all positive positions therefore follows from (9).

Choose the evaluation points on $`S`$ to be the $`m`$-th roots of unity, and add arbitrary distinct evaluation points outside this set for the remaining variables. Give the outside columns the common multiplier $`\varepsilon`$ in the two Fourier vectors, using the same normalization $`m^{-1/2}`$ on all columns. At sufficiently small nonzero $`\varepsilon`$ the complex is still exact in positive positions. At zero the ranks of consecutive maps add to the intervening dimension, their nonvanishing minors persist, and their composition remains zero. The Vandermonde argument for (3) works with the forms $`L_b`$ weighted by those same nonzero column multipliers, now for every $`0\le b\le r`$. Thus equality in (1) at $`r`$, and the same socle argument, prove the assertion.

## Large flats and compression

Suppose now that $`c\ge 4r^4 K^r`$. The argument above gives the initial layers. We will handle any remaining layers using the growth of independence numbers. This comparison uses the method of [Wu and Peng, Sections 2–3](https://github.com/zxcipo753/stanley-pure-o-sequence-dense-graphs-matroids/blob/3e156db9840ef90338a9157090bf0af856df084c/main.tex), who use complete colex layers for dense graphs and dense subsets of projective geometries.

Set $`p_i=i! f_i/n^i`$. This is the probability that $`i`$ independent draws with replacement form an ordered independent set. The ratios

```math
 A_j=\frac{p_{j+1}}{p_j}=\frac{(j+1)f_{j+1}}{nf_j}
 \quad(0\le j\lt r)
```

are nonincreasing by [Mason’s inequality, Theorem 1.2 of Anari, Liu, Oveis Gharan and Vinzant](https://arxiv.org/pdf/1811.01600#page=2). Indeed their log-concavity for $`f_i/\binom ni`$ implies that for $`p_i`$ by multiplying by the log-concave sequence $`n(n-1)\cdots(n-i+1)/n^i`$. Also $`A_0=1`$ and $`A_j\ge c/n`$, since the closure of any independent set of size less than $`r`$ misses at least $`c`$ elements.

Put $`\eta=r^2/c`$. For all $`1\le i\le r`$,

```math
 (1-\eta) f_i\le g_i\le f_i.
 \tag{6}
```

Use the alternating expansion (5) with $`s=i`$, valid as a coefficient identity whether or not the complex is exact. The ratio of successive unsigned terms, from $`a`$ to $`a+1`$, is at most

```math
 \frac{r+2-i+a}{a+1}\frac{i-a}{c}\le\frac{r^2}{c}.
```

Here $`k(r+2-k)\le r^2`$ for $`1\le k\le r`$ and $`r\ge2`$. This proves (6).

Let $`s_0`$ be the last index through which $`b_s\lt n/K`$. It exists since $`b_1=0`$, and the $`b_s`$ are nondecreasing. For $`s\le s_0`$, (2) gives $`g_s=\dim C_s`$ because $`s(r+2-s)\le K`$. By [Macaulay compression](https://github.com/zxcipo753/stanley-pure-o-sequence-dense-graphs-matroids/blob/3e156db9840ef90338a9157090bf0af856df084c/main.tex) the first $`g_s`$ monomials in colex order in each of these degrees form an order ideal. In this order one compares nondecreasing lists of variable indices from the right, with smaller entries first. In particular the degree-$`j`$ monomials on the first $`u`$ variables form a prefix of length $`B_j(u)=\binom{u+j-1}j`$.

Take $`s=j+1\gt s_0`$. There is a flat of rank $`j`$ containing at least $`n/K`$ elements. If all $`s`$ draws fall there, independence is impossible. Thus $`p_s\le1-K^{-s}`$. Since $`p_j\ge A_j^{j-1}`$ and $`p_s\ge A_j^j`$ by monotonicity and $`A_0=1`$,

```math
 \frac{A_j}{p_j^{1/j}}\le A_j^{1/j}\le p_s^{1/j^2}
 \le 1-\kappa,\qquad \kappa=\frac{K^{-r}}{r^2}.
 \tag{7}
```

The last step uses concavity of the indicated power.

Let $`R_j=(j!g_j)^{1/j}`$. From (6), $`R_j\ge(1-\eta)n p_j^{1/j}\ge(1-\eta)c`$. Since $`\eta\le\kappa/4`$, (6) and (7) yield

```math
 \frac{(j+1)g_{j+1}}{g_j}
 \le R_j\frac{1-\kappa}{(1-\eta)^2}
 \le R_j-j .
 \tag{8}
```

Indeed the saving is at least $`R_j(\kappa-2\eta)/(1-\eta)^2\ge c\kappa/2\ge 2r^2`$. Let $`u`$ be largest with $`B_j(u)\le g_j`$. Then $`R_j\lt u+j`$ by $`g_j\lt B_j(u+1)`$. Thus (8) gives

```math
 g_{j+1}\le\frac{u}{j+1}g_j\le
 \frac{u}{j+1}B_j(u+1)=B_{j+1}(u).
```

Every divisor of degree $`j`$ of the next colex prefix belongs to the complete layer on the first $`u`$ variables. This proves closure at every remaining transition. The resulting order ideal has degree counts $`g_i`$, proving the second assertion.
