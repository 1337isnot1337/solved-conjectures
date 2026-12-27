# Eight-cycles in arbitrary coset quotients at precision two

The first open length in [Erdős problem 572](https://www.erdosproblems.com/572) is eight. Its conjectured exponent is $`5/4`$. We show that in the following family the best possible exponent is $`6/5`$, even when no trace condition is imposed on the stabilizer.

Let $`F=\mathbb F_q`$ have characteristic two. Work in the determinant-one group $`K=K_2`$ congruent to the identity modulo $`t`$ over $`F[t]/(t^3)`$. For **any** subgroup $`H\le K`$ take the right cosets $`Hg`$ as points. Choose **any** subset $`Y\subseteq F`$. For each $`y\in Y`$ take the orbits of right multiplication by

```math
U_y(b)=I+btN_y,\qquad N_y=v_y(y,1),\qquad v_y=(1,y)^{\mathsf T},\quad b\in F,
```

as lines. Lines retain their direction labels. The incidence graph is simple and bipartite. The parameters range over the entire field in each retained direction. Neither freeness of the actions nor regularity on the line side is assumed.

**Theorem.** If this graph has no simple eight-cycle and has $`n`$ vertices, then it has at most $`16n^{6/5}`$ edges.

The exponent is attained by the construction recalled in [the trace note](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/README.md) for $`k=4`$, with $`K_2`$ itself and the order-$`q`$ stabilizer $`I+\beta t^2E_{12}`$. The theorem concerns complete direction orbits at this precision. It leaves open the extremal problem for unrestricted graphs.

## Scalar case

Write $`m=[K:H]`$ and $`s=|Y|`$. There are $`ms`$ edges. Suppose first that $`I+\zeta t^2 I\in H`$ for some $`\zeta\ne0`$. This element is central and fixes every point.

At a point $`P`$ let $`L_y,L_z`$ be its lines for distinct directions $`y,z`$ and put $`D=L_y\cap L_z`$. For any $`b\ne0`$ choose $`c=\zeta/(b(y+z)^2)`$. The steps $`A=U_y(b),B=U_z(c)`$ are involutions and $`ABAB=I+\zeta t^2I`$. If $`PA\notin D`$ and $`PB\notin D`$, then

```math
P,\ PA,\ PAB=PBA,\ PB,\ P
```

gives an eight-cycle with the four intervening lines. Indeed the two $`y`$-lines are disjoint, as are the two $`z`$-lines, and the four displayed points occupy their four distinct intersections. Thus one of the two points belongs to $`D`$. Since $`b\mapsto c`$ permutes the nonzero parameters, the orbit-stabilizer formula gives

```math
q-1\le |D|\left(\frac q{|L_y|}+\frac q{|L_z|}\right).
```

For $`q\ge8`$, any two lines through $`P`$ having sizes at least eight must therefore meet in at least four points. Four such lines would give an eight-cycle by choosing a distinct intersection point for each consecutive pair cyclically, possible greedily. Hence each point lies on at most three lines of size at least eight. Smaller lines contribute at most seven incidences each, giving at most $`7n`$ edges. When $`q\lt8`$ the point degrees already suffice.

## Consequences of excluding scalars

Henceforth assume that $`H`$ contains no nonidentity $`I+\zeta t^2 I`$. For $`g=I+tM+t^2L`$ in $`K`$, one has $`\operatorname{tr}M=0`$ and $`g^2=I+t^2(\det M)I`$. The additive set of first coefficients of $`H`$ thus consists of singular traceless matrices. All its nonzero members, if any, are multiples of a single rank-one nilpotent. Indeed each such matrix has equal kernel and image, and two with different image lines have invertible sum, as seen in a basis of their two image lines.

Discard from consideration the at most one direction $`y`$ for which $`Fv_y`$ is this common image. Write $`Y'`$ for the rest and $`r=|Y'|\ge s-1`$. Every retained direction acts freely on every point, since conjugation in $`K`$ preserves first coefficients. Two consecutive nonzero steps of distinct directions cannot return to their starting point since the sum of their first coefficients is invertible. Consequently a closed product of four nonzero steps from $`Y'`$ with distinct consecutive directions cyclically always gives a simple eight-cycle. Opposite points cannot agree by the two-step observation. If opposite lines agreed, the intervening step would join two distinct points also on a common line of a different direction, again giving a two-step return.

Let $`U=\{M:I+t^2 M\in H\}`$ and $`u=|U|`$. Its elements are traceless. Their off-diagonal pairs determine them by scalar exclusion, whence $`u\le q^2`$. The first-coefficient bound gives $`|H|\le qu\le q^3`$. Since $`|K|=q^6`$, if $`r\lt16\sqrt q`$ then $`s\le16\sqrt q+1`$ and $`m\ge q^3`$ suffice for $`s\le16m^{1/5}`$ (use $`q^{1/10}\ge2^{1/10}>17/16`$).

## The second coefficient as a projective involution

Assume $`r\ge16\sqrt q`$. A nonsingular $`M\in U`$ can interchange at most one unordered pair of distinct projective points $`Fv_y,Fv_z`$ from $`Y'`$. Indeed $`M^2=(\det M)I`$, so two such pairs would be disjoint. List their directions $`y_1,\ldots,y_4`$ with each pair opposite. There are nonzero $`b_i`$ with $`\sum_i X_i=0`$ for $`X_i=b_iN_{y_i}`$, since any three of the columns $`(1,y_i,y_i^2)^{\mathsf T}`$ are independent. Then

```math
\prod_i(I+tX_i)=I+t^2 B,\qquad
B=\sum_{i\lt j}X_iX_j=X_1X_2+X_1X_3+X_2X_3.
```

The last equality uses $`X_4^2=0`$. Thus $`Bv_{y_3}=X_1X_2v_{y_3}`$ is a nonzero multiple of $`v_{y_1}`$. A cyclic rotation leaves the product unchanged since it is central, so $`B`$ acts as prescribed on all four directions. It is invertible and agrees projectively with $`M`$, since a projective linear map of a line is determined by three distinct images. Rescale all $`b_i`$ together, using bijectivity of squaring, to get $`B=M`$. This gives a forbidden cycle through $`H`$.

For each direction in $`Y'`$ let $`a_y`$ count nonzero singular members of $`U`$ with image $`Fv_y`$. Taking sums of two such members for distinct $`y,z`$ produces invertible members interchanging the corresponding pair. Each sum identifies the unordered pair uniquely by the preceding paragraph, and then its summands uniquely by linear independence. Hence

```math
\sum_{\{y,z\}\subseteq Y'}a_y a_z\le u .
```

Remove one direction of maximum $`a_y`$, leaving $`Y''`$. For $`A=\sum_{y\in Y''}a_y`$ we have $`A^2\le2u`$, since $`\sum_{y\in Y''}a_y^2\le(\max a_y)A`$.

For a pair $`y,z\in Y''`$ the condition $`Mv_y\in Fv_z`$ is one field-linear equation. At least $`u/q`$ members of the additive group $`U`$ satisfy it, by the homomorphism to $`F`$. A nonzero singular solution has image $`Fv_y`$ or $`Fv_z`$, and a nonsingular solution interchanges the pair. Counting nonzero solutions over unordered pairs gives

```math
\binom{r-1}{2}(u/q-1)\le u+(r-2)\sqrt{2u}.
```

If $`u\ge2q`$, then $`r^2u/(8q)\le u(1+r/\sqrt q)`$, impossible for $`r/\sqrt q\ge16`$. As $`u`$ is a power of two, $`u\le q`$.

## Counting four-step products by their moments

There is an additive quotient of $`K`$ given by five coordinates. For

```math
g=I+t\begin{pmatrix}a&b\\c&a\end{pmatrix}+t^2L,\qquad
\pi(g)=\left(b,\sqrt{L_{12}+ab},a,\sqrt{L_{21}+ac},c\right)
```

multiplication adds the coordinates. This follows by expanding the two off-diagonal cross terms and using additivity of square roots. Its kernel is exactly the excluded scalar group. Thus $`P=\pi(H)`$ has size $`h=|H|`$. A step $`U_y(b)`$ maps to $`b w(x)`$ for $`x=\sqrt y`$ and $`w(x)=(1,x,x^2,x^3,x^4)`$.

Take ordered quadruples of distinct elements of $`X=\{\sqrt y:y\in Y'\}`$. Each corresponding four-column span contains at least $`h/q`$ elements of $`P`$, being a hyperplane by Vandermonde independence. Count nonzero elements of $`P`$ in these spans in two ways.

* For an element with zero first matrix coefficient, its coordinates have the form $`(0,p_1,0,p_3,0)`$. It belongs to the span exactly when $`p_1 e_3+p_3 e_1=0`$, using the coefficient vector of the polynomial with the four roots as the annihilator. Here $`e_i`$ denotes the elementary symmetric polynomial of degree $`i`$. This nonzero polynomial of degree at most three vanishes on at most $`3r^3`$ ordered quadruples by the polynomial root bound on a grid. There are at most $`u`$ elements of this type.
* For any other element, take the unique weights expressing it in the four columns. All four weights cannot be nonzero. Indeed the step product would have the same image as an element of $`H`$ with nonzero first coefficient $`M`$. They differ by a scalar kernel element. Conjugation by $`I+tC+O(t^2)`$ adds $`CM+MC=\operatorname{tr}(CM)I`$ to the second coefficient. This realizes every scalar since $`M`$ is nonzero nilpotent, and any traceless $`C`$ lifts to $`K`$. The product would therefore fix some coset and give a cycle. One or two nonzero weights are impossible by the discarded direction and the invertible sum property. Hence exactly three weights are nonzero. For a fixed element these representing triples are disjoint as sets unless equal, since any five columns are independent. At most $`r/3`$ triples are possible, each contained in at most $`24(r-3)`$ ordered quadruples.

Consequently

```math
r(r-1)(r-2)(r-3)(h/q-1)\le 3ur^3+8hr^2 .
```

If $`h\ge2q`$, the left side is at least $`hr^4/(4q)`$. Absorbing the last term on the right gives $`h\le24qu/r\le24q^2/r`$. This last inequality for $`h`$ also holds if $`h\lt2q`$. It follows that

```math
m=q^6/h\ge rq^4/24\ge sq^4/48\ge s^5/48.
```

Thus $`ms\le16m^{6/5}`$ also in this range, proving the theorem.
