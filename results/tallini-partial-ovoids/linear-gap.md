# A larger gap in the partial ovoid bound

**Theorem.** For every odd prime power $`q\ge7`$, a partial ovoid $`O`$ of $`W(3,q)`$ has size at most

```math
 q^2-\frac{3(q-1)}2 .
```

The proof uses the notation and the elementary results in the strictness proof. Write $`n=q^2-q+1-d`$ for the maximum size and take $`O`$ of that size. We have $`d\ge1`$. For a contradiction suppose $`d\le(q-3)/2`$. Every line still has at most three points of $`O`$ since $`n+qk\le(q+1)^2`$ for a line with $`k\ge2`$ points of $`O`$.

## If there is a trisecant

Call a section through a centre $`z\notin O`$ full if $`|O\cap z^\perp|=q+1`$. Each full section now contributes at least $`t=(q-1)/2`$ trisecants. To see this, dualize the section in its plane, taking the line dual to $`z`$ as the line at infinity. As every line through $`z`$ meets the section once, the $`q+1`$ dual lines have distinct directions. There is no fourfold intersection. If there are $`h`$ trisecants then there are $`h`$ triple intersections, and the union of the affine lines has size

```math
 q(q+1)-\binom{q+1}{2}+h=\frac{q(q+1)}2+h .
```

The planar Kakeya bound of Blokhuis and Mazzocca, Proposition 7 of https://arxiv.org/pdf/0911.4370#page=4 , gives $`h\ge t`$.

Choose a trisecant and use the split $`U\oplus W`$, with $`T,X,Y`$ and $`r=q-2,s=q+1`$ as in the strictness proof. Every point of $`O\setminus T`$ has both components nonzero, its $`U`$ component in a direction outside $`T`$ by nonorthogonality. Each cell contains at most one such point, since the line joining $`x,y`$ is totally isotropic. The array has exactly $`d`$ holes. Put $`a_x`$ and $`b_y`$ equal to the hole counts in the row and column, respectively. Their two sums both equal $`d`$. The section sizes are $`s-a_x`$ in $`x^\perp`$ and $`3+r-b_y`$ in $`y^\perp`$. Zero holes means a full section in either case.

For a cell $`(x,y)`$, let $`e_{xy}`$ indicate presence. The two nonzero projection lists from the strictness proof are still disjoint in support and have lengths

```math
 s-a_x-e_{xy},\qquad r-b_y-e_{xy}.
```

Over all cells their lengths sum to $`(r+s-2)(rs-d)`$. Let $`P,J`$ count all pairs and triples of equal entries, respectively, summing within each list. The lower bound on pairs from at most $`q-1`$ values in each cell gives

```math
 P\ge rs(q-2)-(r+s-2)d+J .
```

Write $`h_y`$ for the number of pairs in the affine column parallel to a direction in $`T`$. Counting pairs by direction instead gives

```math
 P=r\binom{s}{2}+s\binom{r}{2}-(r+s-2)d
 +\sum_x\binom{a_x}{2}+\sum_y\binom{b_y}{2}-\sum_y h_y .
```

Thus

```math
 J+\sum_y h_y\le \frac{rs}{2}+
 \sum_x\binom{a_x}{2}+\sum_y\binom{b_y}{2}.
```

If $`m`$ rows and $`l`$ columns have holes, the left side is at least $`(r-m)t+(s-l)(t-1)`$. Indeed, a full row contributes all its trisecants and a full column contributes all except the line at infinity, using $`h_y`$ to include those with one point at infinity. For each positive $`a_x`$ we have $`\binom{a_x}{2}\le(a_x-1)t`$, and for each positive $`b_y`$ we have $`\binom{b_y}{2}\le(b_y-1)(t-1)`$, since all counts are at most $`d\le t-1`$. Combining these estimates gives

```math
 \frac{q^2-4q+1}{2}=rt+s(t-1)-\frac{rs}{2}
 \le (2t-1)d \le \frac{(q-2)(q-3)}2 ,
```

which fails for $`q\gt5`$.

## If no three are collinear

The section at any outside point $`z`$ has size $`a_z\le q`$ by the elementary plane count in the strictness proof.

First handle $`q=7`$, so $`d=1`$ or $`2`$. Every outside point $`z`$ is perpendicular to some $`p\in O`$ by maximality. On the totally isotropic line $`pz`$, each member of $`O\setminus\{p\}`$ is perpendicular to exactly one point other than $`p`$. Hence the sum of the deficits $`q-a_w`$ over the $`q`$ points $`w\ne p`$ of that line equals $`q^2-q-(n-1)=d`$. In particular $`a_z\ge7-d`$. By the two polar counts in the strictness proof, using the $`400`$ points in the space,

```math
 \sum_{z\notin O}(7-a_z)=7(400-n)-56n=91+63d,\qquad
 \sum_{z\notin O}a_z(7-a_z)=8nd.
```

But $`(7-d)(91+63d)\gt8(43-d)d`$ for both values, impossible.

Now let $`q\ge9`$. Choose any secant and make the same array with $`|T|=2`$, $`r=q-1`$ and $`s=q+1`$. There are $`rs-(n-2)=q+d`$ holes. Each row and column is missing at least one entry since both corresponding sections have size at most $`q`$. Call a row or column complete if exactly one entry is missing. There are at least $`q-2-d`$ complete rows and $`q+2-d`$ complete columns, by counting excess holes over one per row or column. Each column has at most $`d`$ holes.

For a complete row, adjoining the centre $`x`$ gives $`q+1`$ points with no three collinear. Indeed each line through the centre is totally isotropic in this plane. By Segre's oval theorem, as stated in Theorem 2.1 of https://aeb.win.tue.nl/2WF02/ovals.pdf#page=2 , these form a nonsingular conic. In the affine chart $`x+v`$ it passes through the origin and has equation

```math
 Q_x(v)=L_x(v),
```

with $`Q_x`$ homogeneous quadratic and $`L_x`$ nonzero linear, by nonsingularity at the origin. As the conic has no point at infinity, $`Q_x`$ has no nonzero zero. The missing direction is $`L_x=0`$.

For a complete column, adjoining $`y`$ to the section including the two points of $`T`$ likewise gives a nonsingular conic. In the chart $`u+y`$ its equation is

```math
 P(u)=M_y(u),
```

with $`M_y`$ nonzero linear. The same quadratic $`P`$ works for every complete column after scaling, since its two distinct zeros at infinity are exactly $`T`$, and two binary quadratics with the same two distinct projective roots are proportional.

For a present cell in a complete row and complete column, its two normalizations have $`v`$ a multiple of $`y`$ and $`u`$ the reciprocal multiple of $`x`$. The scalar multiples are $`L_x(y)/Q_x(y)`$ and $`M_y(x)/P(x)`$ by the conic equations. It follows that

```math
 M_y(x)=P(x)Q_x(y)/L_x(y).
```

Choose any three complete rows, with distinct directions $`x_1,x_2,x_3`$. There are at least three since $`q-2-d\ge(q-1)/2`$. Take a nonzero relation $`\sum_i\lambda_i x_i=0`$ in $`U`$. All coefficients are nonzero. Linearity of $`M_y`$ shows that the binary quartic

```math
 \sum_{i=1}^3\lambda_iP(x_i)Q_{x_i}(y)
 \prod_{j\ne i}L_{x_j}(y)
```

vanishes at every complete column direction except possibly the three missing directions. There are at least $`q+2-d-3\ge(q+1)/2\ge5`$ directions where it vanishes, so the polynomial is identically zero. If one row missed a direction different from both the others, evaluating there would leave exactly one nonzero term, since $`Q_{x_i}`$ has no nonzero zero and $`P(x_i)\ne0`$. Thus all three miss the same direction. As the three rows were arbitrary, one column has at least $`q-2-d\gt d`$ holes, the final contradiction.
