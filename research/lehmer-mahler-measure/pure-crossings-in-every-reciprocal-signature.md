# Pure crossings in every reciprocal signature

Let $`P(X)=X^d p(X+X^{-1})`$ be a monic irreducible reciprocal integer polynomial with a nontorsion root $`\alpha`$. Write $`t=\alpha+\alpha^{-1}`$, $`F=\mathbb Q(t)`$, $`E=\mathbb Q(\alpha)`$ and $`R=\mathbb Z[t]`$. The involution $`\bar\alpha=\alpha^{-1}`$ fixes $`F`$, of index two in $`E`$. Let $`F_0`$ be the largest totally real subfield of $`F`$, and let $`R^\vee`$ be the trace dual in $`F`$.

Use multiplication by $`\alpha`$ as the isometry $`g`$ of the rational form $`J_v(x,y)=\mathop{\mathrm{Tr}}_{E/\mathbb Q}(v x\bar y)`$, with $`v\in F^\times`$. The mark is $`w=1`$. Identifying any nonzero rational mark with one multiplies the coefficient by the relative norm of the original mark.

Consider **maximal negative definite planes**. The Cartan involution $`s`$ of such a plane acts by minus one there and by plus one on its perpendicular. We range over planes for which $`g`$ is normal for the positive metric $`K(x,y)=J_v(sx,y)`$. A crossing means that one of these planes is perpendicular to the mark.

**A crossing exists precisely when $`v`$ is a totally positive element of $`F_0`$.** Among these models with $`J_v(1,1)=2`$, the least cyclic denominator, the least positive integer clearing all pairings of the mark with its translates, is

```math
 \delta_{\min}(P)=\min\{\mathop{\mathrm{Tr}}_{F/\mathbb Q}\eta :
              \eta\in R^\vee\cap F_0,\ \eta\gg0\}.
```

If $`F_0=\mathbb Q`$, this is $`d/\mathop{\mathrm{content}}(p')`$. If $`F`$ is totally real it is the least positive leading coefficient of a strict integral interlacer of $`p`$. [Salem specialization and its unit cusp](interlacers-and-the-exact-cyclic-denominator-of-a-crossing.md).

## The archimedean condition

The eigenvalues of $`g`$ are distinct. Normality makes their eigenspaces Hermitian orthogonal for the complexification of $`K`$. In particular the corresponding real lines and real planes are mutually orthogonal. On each real plane associated to a conjugate pair of nonreal eigenvalues, $`K`$ is a positive multiple of the usual Euclidean form in the natural complex coordinate. Indeed the real and imaginary parts of a complex eigenvector have equal lengths and are orthogonal, by orthogonality to its conjugate.

At a complex trace place with coefficient $`v_\sigma=\sigma(v)`$ the real local algebra is $`\mathbb C\times\mathbb C`$ and the field involution swaps its factors. The trace form and majorant are

```math
 J_v(x,y)=2\mathop{\mathrm{Re}}\bigl(v_\sigma(x_1y_2+x_2y_1)\bigr),
 \qquad K(x,x)=a|x_1|^2+b|x_2|^2 .
```

The two coordinates carry a nonreal expanding eigenvalue and its reciprocal. A nonreal trace precludes modulus one. The identity $`s^2=1`$ gives $`ab=4|v_\sigma|^2`$. Perpendicularity means $`sw=w`$, equivalently $`K(w,x)=J_v(w,x)`$ for all $`x`$. Testing this identity separately on the two factors forces $`v_\sigma`$ to be positive real and $`a=b=2v_\sigma`$. Conversely those choices give the involution $`s(x_1,x_2)=(\overline{x_2},\overline{x_1})`$ in ordinary complex coordinate conjugation, and it fixes $`w=(1,1)`$.

At a real split trace place the algebra is $`\mathbb R\times\mathbb R`$, with trace form $`v_\sigma(x_1y_2+x_2y_1)`$. The same calculation gives $`ab=v_\sigma^2`$ and the crossing condition $`a=b=v_\sigma>0`$. At a real compact trace place the algebra is $`\mathbb C`$ and the form is $`2v_\sigma\mathop{\mathrm{Re}}(x\bar y)`$, so $`v_\sigma>0`$ is again necessary and sufficient. Thus all embeddings of $`F`$ send $`v`$ to positive real numbers. This is equivalent to $`\mathbb Q(v)`$ being totally real and $`v`$ being totally positive, as claimed.

Every real split place contributes one negative direction and every complex trace place contributes two. The compact places contribute none at a crossing. These forms therefore have the minimum negative index for this archimedean type. The same block calculation gives the minimum over all the normal majorants of each fixed form:

```math
 \min_{K:\,g\ {\rm normal}} K(1,1)
     =2\sum_{\sigma:F\hookrightarrow\mathbb C}|\sigma(v)|.
```

At a split or complex trace place one minimizes $`a+b`$ at $`a=b`$ using the product above. At a compact place the positive metric is the absolute value of the definite trace form. Both embeddings of a complex trace place occur in the sum.

## The trace dual and the denominator

Let $`C_j(z+z^{-1})=z^j+z^{-j}`$. The pairings are $`\mathop{\mathrm{Tr}}_F(v C_j(t))`$, and norm two means $`\mathop{\mathrm{Tr}}_F v=1`$. The monic polynomials $`1,C_1,\ldots,C_{d-1}`$ give an integral basis of $`R`$ after evaluation at $`t`$. A positive integer $`k`$ therefore clears all pairings if and only if $`kv\in R^\vee`$. At a crossing this element belongs to the indicated positive cone and has trace $`k`$. Conversely divide any $`\eta`$ in the cone by its positive integral trace to obtain an admissible normalized form. This proves the minimum formula. The set of positive integer traces is nonempty because it contains the trace of one. A sufficiently divisible multiple of $`\mathbb Z[\alpha]`$ gives a stable even lattice with the mark in its dual.

When $`F_0=\mathbb Q`$, the permitted $`\eta`$ are the positive integer multiples of $`1/c`$, where $`c`$ is the gcd of the traces of all elements of $`R`$. The monogenic trace-dual identity $`R^\vee=p'(t)^{-1}R`$ shows that $`1/c'\in R^\vee`$ for a positive integer $`c'`$ precisely when $`p'(t)/c'\in R`$. Since $`p'`$ has degree below $`d`$, this means coefficientwise divisibility. Thus $`c=\mathop{\mathrm{content}}(p')`$ and the minimum is $`d/c`$. When $`F`$ is totally real, writing $`\eta=A(t)/p'(t)`$ with $`A\in\mathbb Z[Y]`$ of degree below $`d`$ gives strictly positive residues exactly for strict interlacers with positive leading coefficient. The trace is that leading coefficient by partial fractions.

## A mixed family of unbounded denominator

For each odd prime $`d\ge5`$ put

```math
 p(Y)=Y^d-2Y^{d-1}+2,\qquad P(X)=X^d p(X+X^{-1}).
```

The polynomial $`p`$ is Eisenstein at two. It takes negative values at $`-1`$ and $`3/2`$ and positive values at zero and two. Its derivative is $`Y^{d-2}(dY-2(d-1))`$. Thus the three sign-changing intervals contain all its real roots, and those roots lie strictly between minus two and two. The other trace roots are nonreal. At a real embedding the discriminant $`t^2-4`$ is negative, so $`X^2-tX+1`$ is irreducible over $`F`$. This proves irreducibility of $`P`$. A nonreal trace root yields a conjugate off the unit circle.

Since $`F`$ has prime degree and has nonreal embeddings, $`F_0=\mathbb Q`$. The derivative has content $`\gcd(d,2(d-1))=1`$, so the exact pure crossing denominator is $`d`$.
