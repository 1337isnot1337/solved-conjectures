# One prescribed sum misses a positive fraction

[Problem 1192](README.md) · [Several curves in general position](MIXED-CURVES.md) · [Checks](CURVE-REVIEW.md)

**Theorem.** Fix $`D\ge r\ge3`$. Let $`k=\mathbb F_q`$ have sufficiently large characteristic in terms of $`r,D`$. For each $`1\le i\le r`$ let $`P_i:\mathbb A^1\to\mathbb A^r`$ over $`k`$ have degree at most $`D`$ and image in no affine hyperplane. Suppose the map

```math
 t\longmapsto [P_i'(t)]\in\mathbb P^{r-1}
```

is birational onto its image, over the algebraic closure. Then, uniformly in these choices,

```math
 \left|k^r\setminus \left(P_1(k)+\cdots+P_r(k)\right)\right|
 \ge D^{-r}q^r-O_{r,D}(q^{r-1/2}).
 \tag{1}
```

This includes **arbitrary invertible affine images of the moment curve**, since their derivative directions parametrize rational normal curves. The linear transformations may coincide, be opposite or satisfy other dependencies. There is no condition on the relative leading coefficients. In particular one cannot implement the [power-saving transfer](VECTOR-TRANSFERS.md) using just this one prescribed choice of summands. Different choices could still complement one another. The [joint threshold theorem](MIXED-CURVES.md) addresses that question under separate hypotheses.

We prove that a simple critical point of the sum gives a whole component of distinct equal-sum pairs. The issue is to find such a point on a family defined over the ground field. In two dimensions opposite parabolas illustrate the difficulty. Their difference map $`(x-y,x^2-y^2)`$ covers every point with nonzero first coordinate and contracts the diagonal to a point. The proof below uses $`r\ge3`$ in two places.

## 1. From a simple critical point to collisions

Put $`F(x)=\sum_iP_i(x_i)`$ and let $`V(x)`$ have columns $`v_i=P_i'(x_i)`$. Write $`J(x)=\det V(x)`$. At rank $`r-1`$ use nonzero left and right null vectors $`\lambda,w`$. We call the point a fold when

```math
 \sum_i w_i^2\,\lambda P_i''(x_i)\ne0.
 \tag{2}
```

Indeed the adjugate is a nonzero multiple of $`w\lambda`$, so this says $`dJ_x(w)\ne0`$.

Suppose an absolutely irreducible family of critical tuples defined over $`k`$ has a nonempty open set of folds. A parametrizing family over $`k`$ suffices, since its image closure is also absolutely irreducible. Work on pairs $`(x,y)`$ and use the polynomial matrix $`L`$ whose $`i`$-th column is
$`(P_i(y_i)-P_i(x_i))/(y_i-x_i)`$, extended by the derivative. Consider

```math
 F(x)=F(y),\qquad \det L(x,y)=0.
 \tag{3}
```

Near a diagonal pair $`(x,x)`$ at a fold, a fixed minor of order $`r-1`$ is invertible. With the determinant equation imposed we need only the corresponding $`r-1`$ row equations of $`L(y-x)=0`$. At the diagonal their linearizations impose $`V(x)(\dot y-\dot x)=0`$. The linearized determinant condition is $`dJ_x(\dot x+\dot y)=0`$, after multiplying by two. Given $`\dot x`$, there is a unique $`\dot y=\dot x+c w`$ satisfying the latter condition by (2), and conversely. This proves smoothness of dimension $`r`$ and invertibility of the two projection differentials. The tangent space contains $`(w,-w)`$.

There is therefore a unique geometric component of (3) through the generic diagonal pair of this family. Frobenius fixes it by uniqueness. It has dimension $`r`$, is not contained in the diagonal and projects dominantly onto each copy of affine space. In particular $`J(x)J(y)`$ does not vanish identically on it. Its degree is bounded in terms of $`r,D`$ by Bézout on (3). The [Lang–Weil estimate](https://kskedlaya.org/weil-cohom/chapter-8.html) on this absolutely irreducible component gives at least $`q^r-O_{r,D}(q^{r-1/2})`$ rational pairs with $`x\ne y`$ and both Jacobians nonzero. Removing the indicated proper closed sets costs only $`O_{r,D}(q^{r-1})`$ by the degree bound.

For a given target with $`a`$ regular rational preimages there are $`a(a-1)`$ such pairs. Each regular point is isolated in its fiber, so $`a\le D^r`$ by Bézout even if the fiber also has a positive-dimensional component. If $`a\ge1`$, at least $`a-1`$ inputs are in excess of one at this target. The total excess equals the number missed, since domain and target both have $`q^r`$ points. This proves (1) given the family.

## 2. Coincident tangent directions

Write $`n=r-1`$ and let $`C_i\subset\mathbb P^n`$ be the projective closure of the curve of derivative directions. It spans $`\mathbb P^n`$, since the characteristic exceeds $`D`$ and the original curve is in no affine hyperplane. If $`C_i=C_j`$, the two parameters corresponding to the same direction are related by a fractional linear transformation $`x_j=\psi(x_i)`$ over $`k`$, by birationality. Write

```math
 P_j'(\psi(t))=\kappa(t)P_i'(t).
```

Take generic $`t`$ and all other parameters generic and independent. The displayed pair of columns is proportional. The other $`r-2`$ columns can complete $`P_i'(t),P_i''(t)`$ to a basis, since each derivative curve spans the space. The first two vectors are independent generically by separability of the parametrization of directions. Thus the full matrix has rank $`r-1`$ and $`\lambda P_i''(t)\ne0`$. The kernel vector supported on the pair has coordinates $`1,-1/\kappa`$. Differentiating the displayed proportionality and applying $`\lambda`$ shows that (2) becomes

```math
 \lambda P_i''(t)\left(1+\frac1{\kappa(t)\psi'(t)}\right)\ne0.
```

This gives the required family unless $`P_i(t)+P_j(\psi(t))`$ is constant. Here the degree of each rational coordinate is at most $`2D`$, so in characteristic greater than $`2D`$ a zero derivative implies constancy. In that exceptional case call the two parametrizations opposite. Matched parameters of an opposite pair give zero in (2) whenever the rank is $`r-1`$.

If three indices have the same direction curve, they cannot be pairwise opposite. Match the three to a common parameter. Two of them would then have the same nonzero derivative and opposite derivatives. We are left with distinct direction curves, each used once or in one opposite pair.

## 3. A generic hyperplane and the last two columns

Use the reduced union of the distinct $`C_i`$. A generic hyperplane section of this union has the full product of symmetric groups as geometric monodromy, acting separately on the distinct curves. We justify the application of [Entin, Theorem 2 and Proposition 2.1](https://arxiv.org/pdf/1805.05454#page=3). The characteristic is odd. Each parametrization of directions is obtained from the components of $`P_i'`$ by cancelling a common factor. Three independent coordinate combinations can be chosen with distinct degrees below the characteristic. Their Wronskian is nonzero, since its leading coefficient is the product of the three leading coefficients times the Vandermonde on these degrees. Thus the point, tangent and second derivative are generically independent in homogeneous coordinates. A generic point of each component is not a flex, giving reflexivity of the reduced union by Proposition 2.1. All components are geometrically irreducible and defined over $`k`$.

Let $`H=\ker\lambda`$ be the $`n`$-dimensional vector hyperplane for a generic normal. Each section spans $`H`$. In fact a second linear functional vanishing on the section gives, on the parametrizing line, a form of the same degree vanishing at all the distinct roots of the first. It must be proportional to the first, by nondegeneracy. The homogeneous parametrization here is base-point free after cancellation and homogenization to its actual degree. Generic section points have unique ordinary finite parameters, and $`\lambda P_i''`$ is nonzero there by transversality.

Choose the last two indices to be an opposite pair if one exists, and otherwise any two. Their direction curves do not occur among the first $`n-1`$ indices. Choose one vector from each of the first $`n-1`$ sections to form a basis of a subspace $`U\subset H`$ of dimension $`n-1`$, proceeding successively by the spanning property. If two are drawn from the same section they use different points. Write the chosen parameters as $`t_j`$ and their columns as $`v_j=P_j'(t_j)`$. For the last two indices every available direction in the generic section lies outside $`U`$. Indeed at least one does by spanning, and the symmetric group of its section acts transitively while fixing the earlier choices. This works also if the last two use the same section.

Choose a linear functional on $`H`$ with kernel $`U`$ and a vector $`v`$ of value one. A choice of the last two columns now has the form
$`a(v+x),b(v+y)`$ with $`a,b\ne0`$ and $`x,y\in U`$. The choices for each of $`x,y`$ affinely span $`U`$. They may at first be varied independently, including an equal choice for an opposite pair. For $`z=\sum_{j=1}^{n-1} z_j v_j`$ put

```math
 Q(z)=\sum_{j=1}^{n-1} z_j^2\,\lambda P_j''(t_j).
```

This form on $`U`$ is nonsingular. The kernel relation with last coefficients $`1/a,-1/b`$ has earlier coefficients those of $`y-x`$. If (2) failed for all choices we would have

```math
 Q(y-x)+A(x)+B(y)=0
```

on their Cartesian product, where $`A(x),B(y)`$ are the last two second derivatives paired with $`\lambda`$ and divided by $`a^2,b^2`$ respectively. Taking a difference in each variable gives orthogonality of every difference $`x-x'`$ to every difference $`y-y'`$ under the polar form of $`Q`$. Both sets of differences span $`U`$. This contradicts nonsingularity because $`\dim U=r-2\ge1`$.

We have found a fold. For an opposite pair the successful choices must be distinct by Section 2. The incidence over transverse hyperplanes of all our choices, requiring distinct points for each pair on the same section, is absolutely irreducible. Indeed it is a finite étale cover of an open set in the dual projective space, and the full product monodromy acts transitively on the choices, including ordered pairs of distinct points. All conditions and maps are defined over $`k`$. Restrict to the open set where the parameters are recovered by the birational inverses. The successful choice at the geometric generic point shows that the fold condition is nonempty there. This is the family required in Section 1 and proves the theorem.
