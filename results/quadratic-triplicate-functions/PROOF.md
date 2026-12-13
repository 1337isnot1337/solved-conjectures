# Detecting an order-three symmetry after dropping two output bits

[Statement and scope](README.md) · [Direct checks](check.py) · [Budaghyan–Ivkovic–Kaleyski, Conjectures 1 and 2](https://link.springer.com/content/pdf/10.1007/s12095-022-00587-2.pdf#page=14)

Let $`V,W`$ be binary vector spaces of dimension $`2m`$. Write $`q=2^m`$, $`Q=q^2`$ and $`\sigma=(-1)^m`$. Let $`F:V\to W`$ be quadratic, with zero alone over zero and exactly three preimages for every other value it takes. A quadratic function here has algebraic degree at most two in binary coordinates. Let $`J:V\to V`$ be linear with $`J^2+J+I=0`$.

**Theorem.** For $`m\ge3`$ the dimension of
```math
 Z=\langle F(x)+F(Jx):x\in V\rangle
```
is either zero or at least three. For $`m=2`$ it cannot be one but can be two.

In particular, if any projection dropping two output bits admits such an input symmetry in dimension at least six, the original function has the same symmetry. In the terminology of the source the triples then have both the zero-sum and the triple summation properties. Indeed they are precisely $`\{x,Jx,J^2x\}`$ for nonzero $`x`$. For any $`x,y`$ in different triples the three matchings given by $`(J^i x,J^{i+j}y)`$ for fixed $`j=0,1,2`$ give triples of sums.

## The image and a bound on pairs

Write $`T=F(V)\setminus\{0\}`$, so $`|T|=(Q-1)/3`$. We use Theorems 1, 2 and 4 of [Triplicate functions](https://doi.org/10.1007/s12095-022-00587-2). In particular $`F`$ is almost perfect nonlinear (APN). Each sum of two distinct inputs, together with the sum of their outputs, determines their unordered pair uniquely. For $`c\ne0`$ put $`I(c)=|T\cap(T+c)|`$. The image parameters give
```math
 I(c)=
 \begin{cases}
 (Q-2\sigma q-8)/9 & c\in T,\\[2pt]
 (Q+\sigma q-2)/9 & c\notin T .
 \end{cases}
```

To see the signs directly, for each nontrivial binary character $`\chi`$ of $`W`$ the sum over inputs of $`\chi(F(x))`$ equals $`1+3\sum_{y\in T}\chi(y)`$ and by Theorem 2 is $`\sigma q`$ or $`-2\sigma q`$. Thus the two nonprincipal character sums of $`T`$ are $`r=(\sigma q-1)/3`$ and $`s=(-2\sigma q-1)/3`$. The convolution of the indicator of $`T`$ with itself, minus $`(r+s)1_T`$ plus $`rs1_{\{0\}}`$, is constant by Fourier inversion. Its value at zero is $`|T|+rs`$, giving the displayed counts.

We will need
```math
 I(c)\le Q/8.
```
For even $`m`$ this follows from $`(q-4)^2\ge0`$ and for odd $`m`$ from $`(q-8)^2\ge0`$. For $`m\ge3`$ equality is possible only at $`q=8`$ with $`c\in T`$.

## Input lines and Boolean components

Use $`J`$ as multiplication by $`\omega`$, where $`\omega^2+\omega+1=0`$. This turns $`V`$ into a space of dimension $`m`$ over $`\mathbb F_4`$. Below a **line** means the three nonzero vectors of a one-dimensional subspace over that field. Call it split if $`F`$ is nonconstant on it. Write
```math
 G(x)=F(x)+F(Jx)+F(J^2x),\qquad R(x)=F(x)+G(x).
```
Then $`G`$ is constant on each line and $`G(x)\ne0`$ for $`x\ne0`$, since otherwise the line with zero gives a forbidden APN quadruple. The values of $`R`$ span $`Z`$, and their sum on each line is zero.

For a binary component $`g`$ of $`R`$, define
```math
 h(x)=g(Jx)+\omega g(x).
```
Then $`h(Jx)=\omega^2h(x)`$ and $`g(x)=\mathop{\mathrm{Tr}}_{4/2} h(x)`$. In $`\mathbb F_4`$ coordinates $`h`$ is a homogeneous quadratic polynomial. Indeed binary linear coordinates are combinations of $`X_i`$ and $`X_i^2`$. Upon expanding and reducing $`X_i^4=X_i`$, only monomials of total degree two transform by $`\omega^2`$. The reduced monomials are linearly independent as functions, by interpolation. In particular the polar form of $`h`$ is alternating bilinear over $`\mathbb F_4`$.

Here are the weight facts used below. For nonzero $`g`$,
```math
 \mathrm{wt}(g)=3Q/8
 \qquad\text{or}\qquad
 \mathrm{wt}(g)\ge15Q/32 .
```
All weights are $`Q/2`$ or $`(Q/2)(1\pm4^{-j})`$ with $`1\le j\le\lfloor m/2\rfloor`$. In the smallest case $`3Q/8`$, the polynomial $`h`$ is a product of two independent linear forms over $`\mathbb F_4`$.

Indeed if the polar form of $`h`$ has rank $`2j`$, its trace has binary rank $`4j`$, since the two radicals coincide by nondegeneracy of trace. On the radical a nonzero linear restriction of $`g`$ makes it balanced. Otherwise squaring the sign sum and grouping pairs by their difference gives $`Q`$ times the radical size, so its magnitude is $`Q/4^j`$. Rank zero gives a linear function. In the minimum case $`j=1`$ the polynomial $`h`$ vanishes on the radical, because $`g`$ does and the radical is $`J`$-stable. On the two-dimensional quotient a line contributes two ones to the trace if $`h`$ is nonzero on it and none otherwise. Weight six on sixteen points means exactly two of the five lines are zeros. This gives the stated factorization.

If $`\dim Z=1`$, with nonzero element $`c`$, the number of split lines equals half the weight of the nonzero component of $`R`$. But the two labels on such a line must be $`t,t+c\in T`$. Each such unordered pair accounts for at most two lines, since the two fibres contain six inputs. Thus $`3Q/16\le I(c)\le Q/8`$, a contradiction.

## A two-dimensional change space

Suppose $`m\ge3`$ and $`\dim Z=2`$. For each coset $`D`$ of $`Z`$ let $`r_D=|D\cap T|`$. All labels of a line lie in one coset. The nonzero inputs above $`D`$ therefore form $`r_D`$ lines. Let $`S`$ count split lines and let $`N`$ count cosets with two labels and a split line. In such a coset both lines split, since each label occurs three times. For three or four labels, the number of lines is at most the number of pairs of labels. It follows that
```math
 S-N\le P:=\sum_D\binom{r_D}{2}
 =\frac12\sum_{0\ne c\in Z} I(c)\le\frac{3Q}{16}. \tag{1}
```

For $`0\ne b\in Z^\vee`$ set $`g_b=bR`$. On each line the weight of $`g_b`$ is twice the indicator that the two possible values of the test $`b`$ both occur on the labels. Here the test is applied after subtracting a representative of the corresponding coset. If a coset has $`r_0,r_1`$ labels on the two sides, at most $`2r_0r_1`$ lines meet both sides. This holds for two labels by the count of lines, and is strict with three or four labels since $`r_i\le2`$. Hence
```math
 \mathrm{wt}(g_b)\le2\sum_{c\in Z,\ b(c)=1} I(c). \tag{2}
```

We claim all three weights are $`3Q/8`$. For $`q\ge64`$, the right side in (2) is at most $`4(Q+2q-8)/9\lt15Q/32`$. The following checks close the three gaps.

* For $`q=8`$ the only other possible weight at most $`32`$ is $`32`$, by the rank restriction above. For $`q=32`$ the next weight is $`480`$ and (2) is at most $`480`$. In both cases equality requires the two selected directions in $`Z`$ to lie in $`T`$, and every coset to have at most two labels. Then $`2P\le|T|`$. But the image parameters give $`2P\ge 8+8+6=22>21`$ for $`q=8`$, and $`2P\ge120+120+110=350>341`$ for $`q=32`$.
* For $`q=16`$ the possible weights under (2) are $`96`$ and $`120`$. If any is $`120`$, equality forces every coset to have at most two labels. Write $`h_1,h_2`$ for the two homogeneous quadratics from a basis of the tests. On any split line there is then just one nonzero difference between labels. Thus the pair $`(h_1,h_2)`$ at every input is a scalar multiple of a binary vector. This follows also from the formula $`h_i(x)=g_i(Jx)+\omega g_i(x)`$. The polynomial $`h_1+\omega h_2`$ is nonzero on precisely the split lines. Its trace has weight $`2S`$. Exactly two of the three tests distinguish the two labels on each split line, so $`2S`$ is half the sum of the three weights. With at least one $`120`$ this gives $`156,168`$ or $`180`$, all excluded by the weight formula for a homogeneous quadratic trace.

Fix binary coordinates on $`Z`$ and write $`h=(h_1,h_2)`$, so $`R=\mathop{\mathrm{Tr}}_{4/2}h`$ componentwise. Each of $`h_1,h_2,h_1+h_2`$ is a product of two independent linear forms. A line is split precisely when $`h`$ is nonzero on it.

## Two-label cosets and directions

Each of the $`N`$ cosets has a label difference $`z\ne0`$ in $`Z`$. On each line pick its unique point of the less frequent label on that line. Call the two points $`x,y`$. The lines have opposite label frequencies. Thus $`F(Jx)=F(J^2x)=F(y)`$ and $`F(Jy)=F(J^2y)=F(x)`$. In particular
```math
 h(x)=h(y)=z,\qquad
 F(J^i x)+F(J^i y)=z\quad(0\le i\le2).
```
The first equality uses $`R(x)=R(y)=0`$ and $`R(Jx)=R(Jy)=z`$.

Put $`u=x+y`$. The three directions on its line are used by the three displayed pairs. For each such direction and output difference the pair is unique by APN. Also, the sum of distinct inputs with equal outputs cannot lie on an unsplit line, unless both inputs belong to that line. Indeed the other two points of that line already realize this sum with output difference zero. Applied to $`x,Jy`$ and $`x,J^2y`$, this shows
```math
 h(x+\omega y)\ne0,\qquad h(x+\omega^2 y)\ne0. \tag{3}
```
For any homogeneous quadratic with $`h(x)=h(y)=z`$, one has $`h(x+\omega y)=\omega(z+h(u))`$. In particular $`h(u)\ne z`$.

## Classifying the factorizations

If $`h_1,h_2`$ are proportional over $`\mathbb F_4`$, their ratio is outside the binary field. Then every split line has three distinct outputs, since $`R`$ does not vanish anywhere on it. Thus $`N=0`$, and $`S=3Q/16`$ by counting where both independent factors are nonzero. Equality in (1) requires $`q=8`$ and $`Z\setminus\{0\}\subset T`$. The coset $`Z`$ itself then has three labels and must have all three lines split to give equality. Each such line takes all three nonzero values of $`Z`$, giving $`G=0`$, impossible.

If $`h_1,h_2`$ have a common factor, write
```math
 h=(AB,AC)
```
with $`A,B,C`$ linear. Suppose the dimension of their span is $`d=2`$ or $`3`$. In the two-variable case write $`C=\alpha A+\beta B`$, where $`\alpha\ne0`$ by nonproportionality. There are $`3Q/4`$ inputs with $`A\ne0`$ and all of them give $`h\ne0`$. Thus $`S=Q/4`$. With three independent forms the count is $`S=(Q/3)(3/4)(15/16)=15Q/64`$.

For any of the $`N`$ pairs, $`A(x)`$ and $`A(y)`$ must agree. Otherwise a combination in (3) kills $`A`$. Their common value is nonzero, so $`B(x)=B(y)`$ and $`C(x)=C(y)`$. Thus $`u`$ lies in the common kernel. There are $`(Q/4^d-1)/3`$ lines in this kernel and each can account for at most three pairs of lines, one for each $`z\ne0`$. Consequently $`N\le Q/4^d-1`$, which gives $`S-N>3Q/16`$ for both values of $`d`$.

It remains to consider two quadratics with no common factor. Their four factors cannot be independent, since the polar form of the sum would have rank four over $`\mathbb F_4`$. They cannot span just two variables either. The three split quadratics would give six pairwise distinct zero points on the five-point projective line, as any common root would be a common factor. Hence the factors span three variables. Write
```math
 h_1=AB,\quad h_2=C(aA+bB+cC)
```
with $`A,B,C`$ independent. On setting $`C=0`$ in the factorization of the sum one obtains $`AB`$. Thus the sum factors as $`(A+bC)(B+aC)`$, with $`c=ab`$. Neither $`a`$ nor $`b`$ vanishes since the two factors of $`h_2`$ are independent. Replacing $`(A,B,C)`$ by $`(aA,bB,abC)/\sqrt{ab}`$ puts the pair in the form $`(AB,C(A+B+C))`$ in the new coordinates.

## The remaining three-variable case

Put $`L=A+B`$ and $`p=(A,C)`$. Squaring a vector componentwise, we have
```math
 h=p^2+Lp .
```
The map $`(p,L)`$ onto $`\mathbb F_4^3`$ has fibres of size $`Q/64`$. The zero condition gives one possibility for $`p`$ when $`L=0`$, and four for each nonzero $`L`$. Hence $`S=17Q/64`$.

For the chosen points of any two-label pair, the equation $`h(x)=z`$ forces $`L(x)=0`$ or $`1`$. Indeed for $`L\ne0`$ the value $`h/L^2`$ is binary. If $`L(x)=0`$, then $`p(x)=z`$. If now $`L(y)=1`$, adding $`x`$ to $`y`$ preserves $`h(y)`$, contradicting $`h(u)\ne z`$. So $`L(x)=L(y)`$, and
```math
 L(u)=0,\qquad p(u)=h(u)\in\mathbb F_2^2,\qquad p(u)\ne z .
```
Here if both $`L`$ values equal one, the difference of the two $`p`$ values solves $`t^2+t=0`$ componentwise. If both vanish the difference is zero.

The common kernel of $`L,p`$ accounts for at most $`Q/64-1`$ of the $`N`$ cosets, as before. Outside it, write $`p(u)=z'\ne0`$. On the line of $`u`$, it is only this representative that has binary $`p`$. We claim that **at most one** two-label coset under consideration can use that line.

Suppose two do, with pairs $`x,x+u`$ and $`v,v+u`$ and label differences $`z`$ and $`z''`$. These are distinct by APN, so $`z+z''=z'`$. Both $`L(x)`$ and $`L(v)`$ equal one. Let $`w=x+v+Ju`$. Then $`L(w)=0`$ and
```math
 p(w)^2+p(w)=z+z''+(\omega^2+\omega)z'=0.
```
Thus both $`p(w)`$ and $`p(w+u)`$ are binary. This implies $`R(w)=R(w+u)=0`$, so $`F(Jw)=F(J^2w)`$ and $`F(J(w+u))=F(J^2(w+u))`$.

For each $`i=1,2`$ consider the affine map $`D_{J^iu}F(t)=F(t)+F(t+J^iu)`$. At the inputs $`J^i x,J^i v,J^{i+1}u`$ its values are $`z,z''`$ and $`R(J^iu)=z'`$, respectively. The last equality follows from $`h(u)=z'`$ and the traces of $`\omega,\omega^2`$ being one. At their sum $`J^i w`$ its value is therefore zero. The four points $`Jw,J^2w,J(w+u),J^2(w+u)`$ all have the same image. They are distinct since $`w`$ cannot be a multiple of $`u`$. Indeed $`w=0,u`$ would contradict the singleton zero fibre, while $`w=Ju,J^2u`$ would contradict the binary value of $`p(w)`$. This contradicts the fibre sizes and proves the claim.

There are at most $`3Q/64`$ such lines outside the kernel, by counting $`u`$ with nonzero binary $`p(u)`$ and $`L(u)=0`$. Thus $`N\le Q/16-1`$, and again $`S-N>3Q/16`$. This finishes the exclusion of dimension two for $`Z`$.

## Sharp dimension cutoff

On $`\mathbb F_4^2`$ take
```math
 F(a,b)=(a^3,b^3,ab^2)\in\mathbb F_2^2\times\mathbb F_4,
 \qquad J(a,b)=(\omega a,\omega^2 b).
```
The first two entries specify which coordinates vanish. When both are nonzero the last specifies their ratio. Hence the fibre condition holds. This map is quadratic over the binary field, and its differences under $`J`$ span the last two bits.

## From local triple summation to a global symmetry

There is also a way to apply the theorem without specifying $`J`$. Call two fibres compatible if they satisfy [Definition 6 of the paper](https://link.springer.com/content/pdf/10.1007/s12095-022-00587-2.pdf#page=15). This is the condition in Conjecture 2 for the specified pair. Equivalently, write their elements as $`u_i`$ and $`x_i`$ in suitable cyclic orders. For each $`j`$ modulo three the three points $`u_i+x_{i+j}`$ must be a fibre.

**Local criterion.** Suppose $`m\ge3`$. If any one fibre is compatible with more than $`19Q/192-1`$ other fibres, then **all** fibres are orbits of one fixed-point-free linear order-three operator. In particular, in any counterexample to Conjecture 2 the proportion of compatible pairs among all pairs of distinct fibres is at most

```math
 \frac{19Q/192-1}{(Q-1)/3-1}.
```

Let $`B`$ denote the binary polar form of $`F`$. The kernel of $`B(a,\cdot)`$ is exactly $`\langle a\rangle`$ for every nonzero $`a`$ by APN. For a compatible pair, $`B(u_i,x_{i+j})`$ depends only on $`j`$, by expanding the three equal values of $`F`$. Hence $`B(u_i,\sum_j x_j)`$ is independent of $`i`$. Subtracting two rows shows that $`\sum_j x_j`$ lies in the kernels for two distinct nonzero pair sums of the $`u_i`$. Thus $`\sum_j x_j=0`$. Interchanging the two fibres gives $`\sum_i u_i=0`$. Even a single compatible pair already has this consequence.

Fix a fibre $`U=\{u_0,u_1,u_2\}`$ satisfying the numerical hypothesis and choose its cyclic order. The map

```math
 M(x)=(B(u_0,x),B(u_1,x),B(u_2,x))
```

is linear and injective by the same kernel argument. Its image $`D`$ lies in the subspace of triples summing to zero. On this subspace let $`C`$ shift entries so that $`(Cv)_i=v_{i-1}`$. Then $`C^2+C+I=0`$. The intersection $`D\cap CD`$ is $`C`$-stable, since shifting $`Cv\in D`$ with $`v\in D`$ gives $`Cv+v`$. Thus its binary dimension is even.

Each compatible neighbour of $`U`$ admits an order with $`M(x_{j+1})=CM(x_j)`$. The same holds for $`U`$ itself, since its three distinct pairs have the same polar value. All these inputs and zero therefore map into $`D\cap CD`$. Their number is greater than $`19Q/64`$, hence greater than $`Q/4`$. A proper intersection of even dimension has size at most $`Q/4`$, so $`CD=D`$. We may define $`J=M^{-1}CM`$ on all of $`V`$.

The lines of $`J`$ include $`U`$ and all its compatible neighbours as unsplit lines. If $`F`$ were not invariant, the theorem would give at least three independent binary components of $`R`$. Thus the corresponding homogeneous quadratics span at least two dimensions over $`\mathbb F_4`$, since one such dimension accounts for only two binary dimensions. Choose two independent forms. For every nonzero linear combination over $`\mathbb F_4`$, its binary trace is nonzero as a function, by scaling the input on a line where that combination is nonzero. Each of these fifteen traces has weight at least $`3Q/8`$ by the same rank argument. An input contributes to at most eight of the weights, by character orthogonality on $`\mathbb F_4^2`$. Thus at least $`45Q/64`$ inputs lie on split lines. The unsplit lines alone occupy more than $`19Q/64`$ points, impossible. This proves the criterion.
