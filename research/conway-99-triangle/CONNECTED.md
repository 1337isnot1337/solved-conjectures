# When the triangle exterior determines the whole graph

**Conditional reconstruction theorem.** This is a second approach to [Conway's 99-graph problem](README.md). The hypothesis and the recovery procedure here use just the graph on the 60 exterior vertices. No fiber assignment or residual incidence columns are supplied. We do not know that a hypothetical graph must have a triangle meeting the hypothesis.

Use $`T,U,W,B,E`$ as in the [setup](README.md), and let $`D`$ be adjacency on $`U`$. Set

```math
M=12I+J-E^2-E .
```

Let $`R`$ have rows $`e_i^\mathsf T-e_{60}^\mathsf T`$ for $`1\le i\le59`$. For an integer matrix of rank 33, write $`\Delta`$ for the gcd of the absolute determinants of **all** its 33-by-33 submatrices. Equivalently, take the product of the nonzero Smith factors.

Suppose $`E`$ occurs as a triangle exterior. Then $`\mathop{\mathrm{rank}} M=33`$ exactly when $`D`$ is connected. In this case

```math
\Delta(RMR^\mathsf T)=12^3 g^2
```

for a positive integer $`g`$. If $`g\in\{1,2,3\}`$, the exterior determines the entire graph with its distinguished triangle, up to a unique isomorphism fixing the labeled exterior. In particular **every automorphism of that exterior extends uniquely** to an automorphism stabilizing the triangle. A rank-33 exterior with two inequivalent completions must have determinantal divisor at least $`12^3\cdot16=27648`$.

## The metric

Let $`P=I-J/60`$ on the exterior and let $`V`$ be the space of vectors on $`U`$ with zero sum on each of the three fibers. Let $`Q`$ denote orthogonal projection onto $`V`$, and set $`H=PB=BQ`$. The equality follows from the two neighbors per fiber and ten points per column. The block equations from the [earlier exterior analysis](https://github.com/1337isnot1337/conway-99/blob/142736721631af16126eda0ad5b97322f12685f9/research/grids-and-triangles/triangle-exterior.md) give

```math
M=HH^\mathsf T,\qquad
(-I-E)H=HD,\qquad
H^\mathsf T H\big|_V=(3I-D)(4I+D)\big|_V .
```

Indeed $`BB^\mathsf T=M+J`$, $`EB=2J-B-BD`$, and on $`V`$ the terms from the triangle and the all-ones matrix vanish in $`B^\mathsf T B`$. The symmetric cubic matrix $`D`$ preserves $`V`$. Its eigenvalues are in $`[-3,3]`$, and the 3-eigenspace consists of the component constants. Each component meets the three fibers equally by the perfect matchings between fibers. Thus for $`h`$ components the kernel on $`V`$ has dimension $`h-1`$. This proves the rank criterion.

Assume henceforth that $`D`$ is connected. On $`\mathop{\mathrm{im}} M`$ use the inner product

```math
[u,v]=u^\mathsf T M^+v,
```

where the inverse is taken on the image and extended by zero. The map $`H:V\to\mathop{\mathrm{im}} M`$ is an isometry since $`H^\mathsf T M^+H=Q`$. Write $`O=-I-E`$. For a true incidence column $`x=B e_i`$, put $`z=Px`$. The following are necessary tests using only the exterior.

```math
\begin{aligned}
x&\in\{0,1\}^{60},\qquad \sum x_j=10,\qquad z\in\mathop{\mathrm{im}} M,
\\ [z,z]&=11/12,\qquad [z,Oz]=-1/12,\qquad [Oz,Oz]=11/4 .
\end{aligned}
```

In fact $`z`$ represents $`Q e_i`$. Each $`D e_i`$ has exactly one unit in each fiber, so $`QD e_i=D e_i-\mathbf1/12`$. Taking the three inner products proves the formulas.

## A computable lattice index

Inside this metric space consider the lattices

```math
L=H\mathbb Z^{36},\qquad
\Lambda=(P\mathbb Z^{60})\cap\mathop{\mathrm{im}} M.
```

The map $`R`$ identifies $`P\mathbb Z^{60}`$ with $`\mathbb Z^{59}`$, since differences from the last coordinate specify a centered vector uniquely. Delete one column per fiber from $`RH`$ to form a 59-by-33 matrix $`Z`$. The missing column in each fiber is minus the sum of the other eleven. Thus $`Z`$ is an integral basis matrix of $`RL`$ and

```math
RMR^\mathsf T=Z\,\mathop{\mathrm{diag}}(I_{11}+J_{11},I_{11}+J_{11},I_{11}+J_{11})\,Z^\mathsf T .
```

By the Smith normal form the gcd of the maximal minors of $`Z`$ equals $`[\Lambda:L]`$. Each maximal minor of the displayed matrix factors as a row minor of $`Z`$ times a column minor of $`Z^\mathsf T`$ times $`12^3`$. Taking the gcd proves $`g=[\Lambda:L]`$. In particular the index is intrinsic even though the calculation used one completion.

Both lattices are stable under $`O`$. For $`\Lambda`$ use integrality of $`O`$ and regularity of $`E`$. For $`L`$ use the intertwining equation. Also $`M\Lambda\subseteq L`$, since for an integral $`v`$ one has $`M Pv=HB^\mathsf T v`$. On the centered space $`O^2+O-12I=-M`$. Consequently if $`g`$ is 2 or 3, the induced operator on the cyclic quotient is a scalar $`\lambda`$ equal modulo $`g`$ to 3 or $`-4`$.

## Why the tests leave exactly the true columns

Fix a passing binary vector $`x`$. Let $`t`$ be the order of $`z=Px`$ modulo $`L`$. There is an integral vector $`a`$ with $`Ha=t z`$. Subtract the minimum in each fiber, making three nonnegative lists with a zero in each. Write $`S=\sum a_i`$. Then

```math
Ba=t x+\frac{S-t}{6}\mathbf1,\qquad
\sum_F\left(12\sum_{i\in F} a_i^2-\left(\sum_{i\in F}a_i\right)^2\right)=11t^2 ,
```

where $`F`$ runs over the fibers. The shift is integral. The second equation is the norm of $`Qa`$. At $`t=1`$ the cost of any nonconstant fiber is at least 11, since it is the sum of squared differences over its unordered pairs. Equality requires a single exceptional entry a unit away from eleven equal ones. The condition $`S\equiv1\pmod 6`$ leaves only one 1 among zeros, so $`x`$ is an original column.

For $`t>1`$ under the stated index hypothesis, $`t=g`$ is prime. The [small integer check](check_lift.py) eliminates both possibilities. Here are the full tests it applies.

1. Every entry is at most $`\lfloor t\sqrt{11/6}\rfloor`$. The square of any difference within a fiber is at most twice the squared norm of $`Qa`$. Enumerate the sorted lists with the required total cost, integral shift and $`\gcd(t,a_1,\ldots,a_{36})=1`$. Divisibility by $`t`$ would contradict minimality.
2. Reduce the labels modulo $`t`$ and subtract a modal residue in each fiber. Rows of $`B`$ see two points per fiber, so the new sum in every row is one fixed residue $`c`$. Call nonzero labels marked. If $`c\ne0`$, at least seven points are marked. Indeed six columns of weight ten could cover the sixty rows only by partitioning them. Their indicator sum would be constant, contradicting injectivity of $`H`$ on $`V`$, since a six-point set cannot be a union of fibers.
3. For a marked point with residue $`b\ne c`$, each of its ten incident rows needs at least one additional marked point. Give another marked point weight two if its residue is $`c-b`$ and weight one otherwise. Each row needs weight at least two. A pair from the same fiber occurs in at most one row, and a pair from different fibers in at most two rows. These bounds must permit total weight at least twenty.
4. Put $`u=Da`$. Since $`(O-\lambda I)z\in L`$, the coordinates of $`u-\lambda a`$ are constant modulo $`t`$ within each fiber. Indeed $`H(u-\lambda a)`$ belongs to $`tL`$ and the kernel of $`H`$ consists precisely of the fiber constants. In each fiber the sum of the entries of $`u`$ is $`S`$, and each entry is bounded by the sum of the three fiber maxima. The two remaining metric tests force

```math
4\sum_i u_i^2=S^2+11t^2,\qquad
12\sum_i a_i u_i=S^2-t^2 .
```

These follow by removing the fiber means $`S/12`$ from $`u`$. For each of the two scalars the verifier allows each fiber any residue offset and all neighbor sums in the stated ranges. Equal input labels can be sorted by their neighbor sums because only the two moments and the fiber totals matter. This is a relaxation, so an empty output excludes an actual configuration.

Run `python3 research/conway-99-triangle/check_lift.py`. For denominators 2 and 3 the respective numbers of normalized profiles are 2 and 64. The coverage tests leave 0 and 10. The moment tests leave 0 and 0.

## Reconstruction

The binary tests now give exactly the 36 original columns. They are distinct since their weights are ten and their pairwise overlaps are at most two. Between distinct recovered columns, $`[z_i,z_j]`$ is $`-1/12`$ in the same fiber and zero across fibers. Also $`[z_i,Oz_j]=D_{ij}-1/12`$. These formulas recover the fibers and all edges on the shell. Attach a triangle with one vertex per fiber. Every step is intrinsic on $`W`$, so exterior isomorphisms extend, and distinct columns force uniqueness. For a proposed exterior, one still checks the assembled graph directly. The argument supplies no candidate exterior and no general bound on $`g`$.
