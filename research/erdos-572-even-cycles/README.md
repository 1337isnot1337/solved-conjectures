# A limit on the trace argument for even cycles

[Erdős problem 572](https://www.erdosproblems.com/572) asks whether, for every fixed $`k\ge 3`$ and all sufficiently large $`n`$, some simple graph on $`n`$ vertices has $`\Omega_k(n^{1+1/k})`$ edges and avoids a cycle of length exactly $`2k`$. The matching upper bound is known. This note concerns a sufficient condition used for the lower bound. It leaves the extremal problem open.

In [Korsky's construction](https://hexagonmath.org/2612.02113v1), a closed walk gives a product of polynomial matrices. The decisive coefficient is the degree-$`k`$ coefficient of the trace. The construction keeps it zero on a point stabilizer. We show that among **all subgroups** with this property, the exponent of the index in the construction is optimal. This includes subgroups without normality, centrality or field-linearity assumptions.

## Statement and application

Let $`q`$ be a power of two and put

```math
R_m=\mathbb F_q[t]/(t^{m+1}),\qquad
K_m=\{g\in {\rm SL}_2(R_m):g(0)=I\},\qquad
d=2\lfloor k/2\rfloor+\lfloor k/3\rfloor .
```

**Proposition.** If $`H\le K_k`$ and $`[t^k]\operatorname{tr}h=0`$ for every $`h\in H`$, then

```math
[K_k:H]\ \ge\ \frac{q^d}{2^{k-1}(k-1)!}.
```

There is such a subgroup of index exactly $`q^d`$. The constant in the lower estimate is inessential for the exponent.

Here is why the hypothesis arises. Use the right action on right cosets $`Hg`$. A step of direction $`y\in\mathbb F_q`$ and parameter $`b\in\mathbb F_q`$ multiplies by

```math
I+btN_y,\qquad
N_y=\binom{1}{y}\begin{pmatrix}y&1\end{pmatrix}.
```

For each direction the matrices form an additive one-parameter subgroup since $`N_y^2=0`$. Use its orbits as lines, retaining their direction labels. In a simple incidence cycle of length $`2k`$ the parameters $`b_i`$ are nonzero and consecutive directions $`y_i`$ differ cyclically. The product $`W`$ of the steps fixes the initial coset and so belongs to a conjugate of $`H`$. But multiplication of the rank-one factors gives

```math
[t^k]\operatorname{tr}W
=\prod_{i=1}^k b_i(y_i+y_{i+1})\ne 0,\qquad y_{k+1}=y_1 .
```

This contradicts the hypothesis by invariance of trace under conjugation. If $`m=[K_k:H]`$, the graph has $`m`$ points and $`qm`$ incidences. Thus its number of edges is at most $`O_k(n^{1+1/d})`$ in terms of its total number of vertices $`n`$. The argument also applies to lower-precision actions satisfying the hypothesis after pullback. An action of a smaller group, a selected subgraph, or an argument testing only products from possible cycles need not satisfy this bound for the same reason.

## Span and scalar coefficients

Put $`S^+=\operatorname{span}_{\mathbb F_q}\{h-I:h\in H\}`$ in $`M_2(R_k)`$. This is a nilpotent algebra, since

```math
(h-I)(g-I)=(hg-I)-(h-I)-(g-I)
```

and all its entries have zero constant coefficient. Write $`T^+=\operatorname{tr}(S^+)`$. All its elements vanish in degree $`k`$. We need two closure properties.

1. $`T^+I\subseteq S^+`$. In characteristic two, $`h+h^{-1}=(\operatorname{tr} h)I`$ and $`\operatorname{tr}(h-I)=\operatorname{tr}h`$.
2. $`\det X\in T^+`$ for every $`X\in S^+`$. This holds for $`h-I`$ by expanding $`\det h=1`$. The cross term for $`X,Y`$ is $`\operatorname{tr}(\operatorname{adj}(X)Y)`$, and $`\operatorname{adj}(X)=(\operatorname{tr}X)I-X\in S^+`$. The claim follows by expansion of the quadratic determinant on any linear combination.

Reduce $`S^+,T^+`$ modulo $`t^k`$ to $`S,T`$ in precision $`R_{k-1}`$. Denote the scalar part by

```math
D=\{u\in tR_{k-1}:uI\in S\}.
```

Thus $`T\subseteq D`$. If $`u\in D`$, lift $`uI`$ to $`S^+`$. Its determinant is $`u^2`$ through degree $`k`$, since any ambiguity in degree $`k`$ is multiplied by an entry with zero constant coefficient. Consequently

```math
u^2\bmod t^k\in T,\qquad [t^k]u^2=0,\qquad
[t^k](u^2v)=0\quad(u,v\in D).
```

For the last identity, if the lift of $`uI`$ is $`X`$ and that of $`vI`$ is $`Y`$, choose an element $`Z\in S^+`$ satisfying $`\operatorname{tr}Z=\det X`$. Then $`\operatorname{tr}(ZY)=v\det X`$ through degree $`k`$, since the ambiguity in $`Y`$ multiplies a matrix with zero constant coefficient.

Let $`J`$ consist of the possible least nonzero degrees of elements of $`D`$. By elimination $`|J|=\dim D`$. If $`1\le i\lt k/3`$, at most one of $`i,k-2i`$ belongs to $`J`$, by the last identity. These pairs are disjoint. If $`3\mid k`$ then $`k/3\notin J`$, by taking $`v=u`$. This excludes at least $`\lfloor k/3\rfloor`$ degrees.

If $`k`$ is even then $`k/2\notin J`$ by the square identity. When $`4\mid k`$, this degree already occurs in the pair with $`k/4`$. Both degrees in that pair are excluded since the square of an element with least degree $`k/4`$ would have least degree $`k/2`$ and its reduction would be in $`D`$. In all cases, with $`e=1`$ for even $`k`$ and zero otherwise,

```math
\dim D\le k-1-\lfloor k/3\rfloor-e .
```

## Off-diagonal entries

The space $`S_0=\ker(\operatorname{tr}:S\to T)`$ consists of matrices $`\left(\begin{smallmatrix}a&b\\c&a\end{smallmatrix}\right)`$. The projection to $`(b,c)`$ has kernel $`DI`$. Its image is totally isotropic for the alternating form

```math
((b,c),(b',c'))\longmapsto[t^k](bc'+cb')
```

on $`(tR_{k-1})^2`$, where products are computed before discarding degree $`k`$. Indeed this coefficient is the degree-$`k`$ trace of a product of any two lifts in $`S^+`$, so it is zero. The form is nondegenerate since degrees $`i`$ and $`k-i`$ are paired in opposite coordinates. It follows that

```math
\dim S-\dim T=\dim S_0\le \dim D+k-1.
```

## Counting group elements

The reduced subgroup $`\bar H`$ lies in the determinant-one kernel of the finite group $`1+S`$. Put $`a=\dim T\le k-1`$. The image of the determinant has at least $`q^a/(2^a a!)`$ elements, as follows.

Pick $`X_1,\ldots,X_a\in S`$ whose traces form a basis of $`T`$. In that basis, the coordinates of

```math
\det\left(I+\sum x_jX_j\right)-1\in T
```

are $`f_i(x)=x_i+Q_i(x)`$ with $`Q_i`$ homogeneous quadratic or zero. Put $`L=q/2-1`$. The monomials in the $`f_i`$ of total exponent at most $`L`$ are independent as polynomials, by looking at the lowest total degree in a putative relation. Their degrees in the $`x_j`$ are at most $`2L\lt q`$, so they remain independent as functions on $`\mathbb F_q^a`$ by the univariate root bound applied one variable at a time. They all factor through the image, hence its size is at least

```math
\binom{a+L}{a}=\prod_{i=1}^a\frac{L+i}{i}\ge\frac{q^a}{2^a a!}.
```

The result includes $`a=0`$. By the kernel formula,

```math
|\bar H|\le 2^a a!\,q^{\dim S-a}
\le 2^{k-1}(k-1)!\,q^{2k-2-\lfloor k/3\rfloor-e}.
```

Reduction from $`K_k`$ to $`K_{k-1}`$ has kernel of order $`q^3`$. In fact $`|K_m|=q^{3m}`$ since the two off-diagonal and upper left entries are free and the latter is a unit determining the lower right entry. Thus the index exponent is at least $`3k-3-(2k-2-\lfloor k/3\rfloor-e)=d`$, proving the lower estimate.

## Sharpness in the exponent

For clarity we recall the subgroup in [the lower-bound proof](https://hexagonmath.org/api/v1/works/2612.02113v1/source?path=EvenCycles.tex). Let $`r=\lfloor k/2\rfloor`$ and $`c=\lfloor k/3\rfloor`$. Use the inverse image under reduction to $`K_r`$ of the matrices

```math
(1+u)I+\beta t^r E_{12},\qquad
u=\sum_{k/3\lt j\lt k/2}u_jt^j ,
```

with $`\beta=0`$ for odd $`k`$. The terms added to the identity multiply pairwise to zero in $`R_r`$, and these matrices have determinant one there. They form a group of size $`q^{r-c}`$, giving index $`q^{2r+c}`$.

For any lift $`h\in K_k`$ of such a matrix, $`\det(h-(1+u)I)=0`$ through degree $`k`$ by the orders of the entries. Hence $`(1+u)\operatorname{tr}h=u^2`$, which equals $`(1+u)u^2`$ since $`u^3=0`$ through degree $`k`$. Therefore $`[t^k]\operatorname{tr}h=0`$ as claimed. In this example each orbit has size $`q`$ because a nonzero step has a nonzero coefficient of degree one, unchanged by conjugation in $`K_k`$, whereas all elements of the stabilizer are the identity through degree one. The construction attains the stated graph exponent. For $`k=4`$, for example, that exponent is $`1+1/5`$ and the conjecture asks for $`1+1/4`$.

## Further arguments

- [**Eight-cycles in generalized quadrangle lifts**](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/README.md), the complete proof on `main` for every proper extension of an odd prime field. The entries below on quadratic and arbitrary columns are the steps that led to it.
- [Five full directions generate the group](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/generation.md).
- [Stabilizers and equality cases at precision two](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/eight.md), using the earlier [matrix-orbits theorem](https://github.com/1337isnot1337/solved-conjectures/blob/2127aa4170c129ac28074568654dd8f446c18158/research/erdos-572-matrix-orbits/ORBITS.md).
- [Changing the direction subgroups by arbitrary additive functions](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/lifts.md).
- [Quadratic columns with additive perturbations in characteristic at least five](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/odd.md) and [the remaining characteristic-three case for fields larger than three](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/three.md).
- [Quadratic forms over the prime field and a missing permutation](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/form.md).
- [Arbitrary quadratic columns over every odd field larger than three](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/unrestricted.md), using [two scalar moment identities](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/moments.md) and [the characteristic-seven calculation](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/seven.md).
- [A restriction on leading powers of arbitrary columns](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/digits.md) and [a condition on the direction variable alone](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/dual.md).
- [Simultaneous restrictions on the leading point and direction powers](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/leading-pair.md).
- [Arbitrary columns for fields of orders 9 and 27](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/small.md).
- [A fourth-power moment in characteristic five and arbitrary columns at order 25](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/four.md).
- [Three required digits in characteristic three and arbitrary columns at order 81](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/ternary.md).
- [Five more field orders and a rotation test for arbitrary columns](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/medium.md), with an [integer checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/pair_check.py).
- [All first-coordinate columns over every ternary extension of order greater than three](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/all-three.md).
- [A last-run restriction for arbitrary odd characteristics above three](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/maximal.md).
- [Comparing the final direction run with the maximal point digits](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/covered.md).
- [Excluding maximal direction digits throughout the common final run](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/reverse.md).
- [One intersection digit and all proper extensions of characteristics five, seven, eleven and thirteen](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/overlap.md).
- [**Eight-cycles in every first-coordinate lift over odd fields**](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/parameters.md), the last step for characteristics seventeen and above, with an [integer checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/parameters_check.py). This settles the odd extension case left open after [Theorem 1 of Hughes](https://doi.org/10.5281/zenodo.25618738).
- [Five cases for the common final run](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/cases.md), a shorter route in characteristics five and above that avoids the theorem on maximal point digits.
- [Field checks for two ternary digits](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/ternary_check.py) and [for the all-orders argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/all_three_check.py).
- [Sources, prior work, written reviews and finite checks](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/SOURCES.md).
