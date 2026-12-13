# The inverse is isolated under APN switching

Let $`K=\mathbb F_q`$, $`q=2^n`$, with $`n\ge 3`$ odd. Write $`\mathrm{Tr}:K\to\mathbb F_2`$ for absolute trace and $`I`$ for inversion with $`I(0)=0`$. All linear and affine maps use the binary vector space structure unless indicated otherwise.

**Theorem 1.** Fix $`u\in K^\times`$. For any Boolean function $`f:K\to\mathbb F_2`$, the map $`I+u f`$ is almost perfect nonlinear (APN) if and only if

```math
 f(x)=c+\mathrm{Tr}(A x+B I(x)),\qquad
 c\in\mathbb F_2,\quad A,B\in K,\quad \mathrm{Tr}(Bu)=0.
```

In particular the Boolean solution space has dimension $`2n`$. Every such switch is extended-affine (EA) equivalent to inversion.

## The constraints

A map $`F:K\to K`$ is APN when every derivative $`F(x+a)+F(x)`$, $`a\ne0`$, takes each value at most twice. Equivalently every four distinct inputs summing to zero have nonzero output sum. Indeed, two distinct unordered pairs giving the same derivative value yield just such a quadruple with zero output sum.

Inversion is APN. The pair $`\{0,a\}`$ gives $`1/a`$. The other pairs solve $`x(x+a)=a/w`$ for an output difference $`w\ne0`$. This is a quadratic, and when $`w=1/a`$ it reduces to $`t^2+t=1`$, impossible because $`\mathrm{Tr}(1)=1`$.

Consequently $`I+uf`$ is APN if and only if $`f`$ has even sum on every four distinct inputs of sum zero whose inverses sum to $`u`$. This is [Edel and Pott's switching test, Theorem 9](https://www.yvesedel.de/Papers/switch.pdf#page=11). It proves sufficiency in Theorem 1. Also, $`w\mapsto w+u\mathrm{Tr}(Bw)`$ is an involution when $`\mathrm{Tr}(Bu)=0`$. Applying it to the output and adding $`u(c+\mathrm{Tr}(Ax))`$ proves the EA assertion for the displayed family.

For necessity we may take $`u=1`$. Indeed $`u^{-1}(I(X/u)+uf(X/u))=I(X)+f(X/u)`$. Returning to $`X=ux`$ scales the coefficient of $`I(x)`$ by $`1/u`$, giving the stated trace condition.

Write $`g(y)=f(I(y))`$. We will use all quadruples of **nonzero** $`y`$ with sum one and reciprocal sum zero. Each has even $`g`$-sum. We recover the value at zero separately.

## A common parameter for two pairs

Choose $`a,b\ne0`$ with $`a+b=1`$. A pair with sum $`a`$ and product $`ap`$, $`p\ne0`$, has reciprocal sum $`1/p`$. It consists of the two roots of

```math
 y^2+ay=ap.
```

Thus it exists exactly when $`\mathrm{Tr}(p/a)=0`$, by the image of $`t\mapsto t^2+t`$. With $`b`$ in place of $`a`$ we obtain a second pair for the same $`p`$ if $`\mathrm{Tr}(p/b)=0`$. The two pairs cannot meet. A shared root would determine the other root from the reciprocal sum, forcing $`a=b`$.

Fix an integer $`k\ge1`$. Multiply each common-pair equation by $`p^k`$ and sum in $`K`$. In the first pair we may first sum over $`y`$, since it determines $`p=L_a(y)=y+y^2/a`$, then impose the trace condition for the second pair. Terms at $`p=0`$ vanish. We obtain

```math
 0=\sum_{y\in K} g(y)
 \left[L_a(y)^k\left(1+\mathrm{Tr}(L_a(y)/b)\right)
       +L_b(y)^k\left(1+\mathrm{Tr}(L_b(y)/a)\right)\right].
 \tag{1}
```

There is no division by two here. Each root supplies its own value of $`g`$.

## A coefficient that cannot cancel

Take $`z^2=b/a`$. Then $`1/a=1+z^2`$, $`1/b=1+z^{-2}`$, and

```math
 \mathrm{Tr}(L_a(y)/b)=\mathrm{Tr}\left(y(1+z^{-2}+z+z^{-1})\right).
```

Indeed $`\mathrm{Tr}(y^2/(ab))=\mathrm{Tr}(y/\sqrt{ab})`$ and $`1/\sqrt{ab}=z+z^{-1}`$. Exchanging $`a,b`$ inverts $`z`$. Every $`z\in K^\times\setminus\{1\}`$ arises this way by choosing $`a=1/(1+z^2)`$ and $`b=1+a`$. Define the Laurent polynomial

```math
 P_k(Z)=
 \sum_{y\in K}g(y)\big(y+(1+Z^2)y^2\big)^k
 \left(1+\sum_{s\in\{1,2,4,\ldots,q/2\}}
     y^s(1+Z^{-2s}+Z^s+Z^{-s})\right).
```

Equation (1) gives $`P_k(z)+P_k(z^{-1})=0`$ for every nonzero $`z`$, including $`z=1`$ by cancellation. Reducing exponents modulo $`q-1`$ in the sum gives a polynomial of degree at most $`q-2`$ with $`q-1`$ roots. Hence its coefficients vanish.

**Claim.** For $`1\le k\le q/4-2`$, the coefficient at $`e=2k+1`$ in this reduction is precisely

```math
 M_e=\sum_{y\in K^\times}g(y)y^e.
```

To see this, collect exponents congruent to $`e`$ or $`-e`$ in $`P_k`$. Before reduction each exponent has the form

```math
 E=2j+v,\quad
 v\in\{0,s,-s,-2s\},\quad
 s\in\{1,2,4,\ldots,q/2\},
```

where the one-bits of $`j`$ form a subset of those of $`k`$. This last assertion follows by expanding $`((y+y^2)+Z^2y^2)^k`$ one binary digit at a time. In particular $`0\le j\le k`$ and $`-q\le E\le q-4`$.

- For $`E=\pm e`$ the only odd offsets are $`\pm1`$. Since $`e\ge3`$, the sole possibility is $`j=k`$ and $`v=1`$. It contributes $`y^{2k}y`$ with coefficient one.
- For $`E=e-(q-1)\le-q/2-2`$ the only possible offset is $`-q`$. That requires $`j=k+1`$.
- For $`E=q-1-e\ge q/2+2`$ the offset must be a power of two $`s\ge 2`$ in the list. Then $`k+j=q/2-1-s/2`$. The right side has exactly $`n-2`$ one-bits. On the left $`k+j=(k-j)+2j`$, and removing the bits of $`j`$ from $`k`$ uses no borrow. Addition can only reduce the total number of one-bits, so $`k+j`$ has at most as many as $`k`$, at most $`n-3`$.
- No other representatives are in range.

This proves the claim. In particular all these $`M_e`$ vanish.

## Recovering the function

For $`0\le j\le q-2`$ use the same definition of $`M_j`$. As $`g`$ is Boolean, $`M_{2j}=M_j^2`$ with indices modulo $`q-1`$. Doubling rotates a binary word of length $`n`$. Every word with between $`2`$ and $`n-2`$ one-bits has a rotation beginning in zero and ending in one. The resulting odd integer is at least $`3`$ and at most $`q/2-3`$, since it cannot be $`q/2-1`$. The claim kills every such moment. For $`n=3`$ this range of weights is empty.

For nonzero $`y`$, the geometric sum over $`K^\times`$ now gives

```math
 g(y)=\sum_{j=0}^{q-2} M_j y^{-j}
     =c+\mathrm{Tr}(A/y+B y).
```

Indeed the surviving exponents are zero and the two doubling orbits of $`1`$ and $`-1`$. Here $`c=M_0`$, $`A=M_1`$ and $`B=M_{q-2}`$. The first equality uses that $`q-1=1`$ in $`K`$.

The two homogeneous trace equations on $`p`$ in the pair construction have a common nonzero solution since $`n\ge3`$. On the resulting quadruple the $`g`$-sum is $`\mathrm{Tr}(B)`$, so $`\mathrm{Tr}(B)=0`$.

Finally take $`t\ne0,1`$ and put $`h=1+1/t+1/(1+t)`$. This is nonzero since $`t^2+t=1`$ has no solution. The four original inputs $`0,h,ht,h(1+t)`$ sum to zero and their inverses sum to one. The equation on them forces $`f(0)=c`$. Uniqueness follows from the recovered moments and the normalization. This proves Theorem 1.

## An invariant of the generated switching relation

Following [Edel and Pott, Definitions 5 and 6](https://www.yvesedel.de/Papers/switch.pdf#page=11), a narrow switch adds an arbitrary Boolean function times a fixed nonzero output vector and both maps must be APN. EA equivalence permits invertible affine input and output changes and an affine summand. CCZ equivalence permits invertible affine maps of the ambient space taking one graph onto the other. In either switching equivalence one may alternate the specified equivalence steps and narrow switches arbitrarily.

**Theorem 2.** In every odd dimension $`n\ge5`$, the EA switching class and the CCZ switching class of inversion are both exactly its ordinary EA class. A nonconstant property preserved under both generated relations is the following graph symmetry.

> In some affine coordinates on $`K^2`$, the graph is stable under $`(x,y)\mapsto(\alpha x,\alpha^{-1}y)`$ for a generator $`\alpha`$ of $`K^\times`$.

Indeed, a narrow switch of an EA copy of inversion pulls back to a narrow switch of inversion. Precomposing permutes the input positions, and applying the inverse linear part of the output change sends the switch vector to a nonzero vector. Theorem 1 gives closure of this EA class under narrow switches. By [Kölsch, Theorem 7](https://arxiv.org/pdf/2008.08398), every map CCZ-equivalent to inversion in dimension at least five is EA-equivalent to it. This gives closure under every step.

The inverse graph has the displayed symmetry. Conversely, apart from the origin each orbit has size $`q-1`$. A stable set of $`q`$ points therefore consists of the origin and one such orbit. An orbit on a coordinate axis would make the whole set a linear subspace, impossible since an APN graph contains no four distinct points summing to zero, a condition preserved by affine changes. Any other orbit is $`\{(x,d/x):x\ne0\}`$ for some $`d\ne0`$. Scaling gives the inverse graph. Thus the property detects exactly the isolated class. Narrow switches are reversible, so the complement is also closed.

To see nonconstancy in each such dimension, the Gold cube $`x^3`$ is APN because its nonzero derivatives have linear part $`a x^2+a^2 x`$ with kernel $`\{0,a\}`$. Its algebraic degree is at most two, whereas inversion has degree $`n-1`$. For the upper bound write $`I(x)=x^{q-2}`$ as a product of $`n-1`$ linear Frobenius powers. For the lower bound, $`\sum_x x\mathrm{Tr}(I(x))=1`$ by the power sums. For a Boolean component of degree at most $`n-2`$, multiplication by a linear coordinate gives degree at most $`n-1`$ and hence zero sum over all inputs. EA equivalence preserves degrees above one, so the two examples differ in the property.

**Scope.** Theorem 2 supplies a separating invariant for [Edel and Pott's Problem 4](https://www.yvesedel.de/Papers/switch.pdf#page=13) in the sense of the discussion following it. It leaves open how to decide equivalence between two arbitrary maps outside this class. For [Budaghyan, Carlet, Helleseth, Li and Sun, Conjectures 1 and 2](https://opencryptology.org/2016/143/versions/20190225T172456Z.pdf#page=2), every map in this class has degree $`n-1`$ and a one-point change cannot remain APN. In fact such a change is itself a narrow switch and would give a nonzero output sum, impossible for maps of degree less than $`n`$. Neither unrestricted conjecture follows.
