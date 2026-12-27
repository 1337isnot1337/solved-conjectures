# An obstruction to arbitrary additive lifts of the conic directions

For the eight-cycle case of [Erdős problem 572](https://www.erdosproblems.com/572), a graph with two parts of size $`q^4`$ and degree $`q`$, free of eight-cycles for all large powers of two $`q`$, would suffice. We rule out one way to obtain it. We allow a different arbitrary additive function in each direction.

Write $`F=\mathbb F_q`$, $`q=2^m`$. Define a group $`G=F^3\times F`$ by

```math
(X,z)(X',z')=(X+X',z+z'+C(X,X')),\qquad
C((u,v,w),(u',v',w'))=vv'+uw'.
```

Bilinearity gives associativity. We call the last coordinate central and write $`Q(X)=C(X,X)=v^2+uw`$. Put $`P_y=(1,y,y^2)`$ for $`y\in F`$ and $`P_\infty=(0,0,1)`$. For each finite $`y`$, choose any additive function $`L_y:F\to F`$. Use the subgroup

```math
U_y=\{(bP_y,L_y(b)):b\in F\}.
```

Indeed $`Q(P_y)=0`$. Use the elements of $`G`$ as points and the sets $`gU_y`$ as lines, with their direction labels. This graph has exactly the part sizes and degrees above.

**Theorem.** For $`m\ge6`$, this graph always contains a simple eight-cycle.

The case $`L_y=0`$ comes from retaining the first coefficient and the upper left entry of the second in the [precision-two model](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/eight.md). The argument here allows independent changes to the subgroups themselves. It uses all $`q`$ finite directions. It does not exclude other constructions or settle the conjecture.

## 1. Two-step products

Suppose there is no eight-cycle. Every ordered product of nonidentity elements from two distinct directions must determine the two steps uniquely. In fact any three of the $`P_y`$, even allowing infinity, are independent. Thus two representations with a common direction either have the same two steps or are impossible. Reversing the order of the same two steps changes the central coordinate by

```math
bc\big(C(P_y,P_z)+C(P_z,P_y)\big)\ne0
```

for parameters $`b,c\ne0`$ and $`y\ne z`$. The parenthesis is $`(y+z)^2`$ for finite directions and one when one direction is infinity. Representations with disjoint direction pairs would give a simple eight-cycle by following one path and returning along the other. The intermediate points are distinct by independence, the opposite lines have distinct labels and none of the steps is stationary.

We will first show that uniqueness extends to a suitable choice of $`L_\infty`$. We will then contradict uniqueness for this completed set of directions.

Fix $`b\ne0`$. For fixed $`d\ne0`$ consider ordered products with parameters $`b,b`$ in directions $`x,x+d`$. Their projections are all $`(0,bd,bd^2)`$. After dividing the central coordinate by $`b^2`$ and omitting the common $`d^2`$ term, their last coordinates are

```math
f(x)+f(x+d)+dx,\qquad f(x)=L_x(b)/b^2.
```

They are distinct. Call a function on $`F`$ **planar** here if this expression permutes $`F`$ for every $`d\ne0`$. We need a fact about the same condition on the punctured field.

## 2. Completing a punctured planar function

**Lemma.** Suppose $`m\ge6`$ and $`f:F^\times\to F`$ is such that for every $`d\ne0`$ the displayed expression is injective on $`F\setminus\{0,d\}`$. Then it extends to a planar function by setting

```math
f(0)=\sum_{x\ne0} f(x).
```

Moreover every planar function satisfies

```math
\sum_{x\in F} x^{2^i} f(x)=0 \qquad(0\le i\lt m).
\tag{1}
```

**Proof.** For fixed $`d`$ pair the arguments $`x,x+d`$. The outputs differ by $`d^2`$. Each pair therefore gives a single value modulo the binary span of $`d^2`$, and the known pairs have distinct values there. The sum over *all* pairs of these quotient values is zero with the proposed extension. Indeed the two function terms sum to zero, and the sum of the representatives times $`d`$ is zero modulo $`\{0,d^2\}`$ since $`F/\{0,d\}`$ has binary dimension at least two and the sum of all its elements is zero. The same holds for the sum of all output classes. So the newly supplied pair takes the one missing class, as required.

We prove (1) directly. For a nonzero binary linear functional $`\ell:F\to\mathbb F_2`$, choose a binary basis $`e_j`$ of $`F`$. For $`x=\sum_j x_j e_j`$, put

```math
B(x)=\sum_j x_j\ell(e_j^2)
+2\sum_{j\lt k}x_jx_k\ell(e_je_k)\pmod4,
```

using zero and one representatives. Then $`B(x+d)-B(x)-B(d)=2\ell(xd)\pmod4`$. Let $`i_0=\sqrt{-1}`$ and $`h(x)=i_0^{B(x)+2\ell(f(x))}`$. Planarity gives

```math
\sum_x h(x+d)\overline{h(x)}
=i_0^{B(d)}\sum_x(-1)^{\ell(f(x+d)+f(x)+dx)}=0
\qquad(d\ne0).
```

For every binary linear functional $`a`$ the Gaussian integer $`W_a=\sum_x h(x)(-1)^{a(x)}`$ therefore has squared modulus $`2^m`$, by expanding the product with its conjugate. It is divisible by eight in the Gaussian integers. Indeed whenever the sum of two integer squares is divisible by four, both integers are even. Iterate three times.

On any affine binary hyperplane $`D`$ the sum of $`h`$ is $`(W_0\pm W_a)/2`$ for some nonzero $`a`$. Its real and imaginary parts are both divisible by four. Adding those parts gives

```math
\sum_{x\in D}(-1)^{\ell(f(x))+\lfloor B(x)/2\rfloor}\equiv0\pmod4 .
```

Here $`B(x)`$ is represented in $`\{0,1,2,3\}`$. Its high bit is a binary polynomial of degree at most two, since the carry from a sum of bits is the sum of pairwise products modulo two. That bit therefore has even sum over a hyperplane of dimension greater than two, by summing monomials in affine coordinates. Also $`4\mid |D|`$, so the number of negative terms above is even. This gives $`\sum_{x\in D}\ell(f(x))=0`$ in the binary field. Varying $`\ell`$ gives $`\sum_{x\in D}f(x)=0`$ in $`F`$. Apply this to the coordinate hyperplanes $`x_j=1`$ and use binary linearity of $`x\mapsto x^{2^i}`$ to get (1).

## 3. A common missing direction

For $`r\in F`$ consider the transformations

```math
T_r(u,v,w,z)=(u,v+ru,w+r^2u,z+ruv),\qquad
S(u,v,w,z)=(w,v,u,z+uw).
```

Both are involutory group automorphisms, by the multiplication formula. The composite $`ST_r`$ sends direction $`y\ne r`$ to $`x=1/(y+r)`$, sends $`r`$ to infinity and sends infinity to zero, leaving the parameter and central coordinate in direction infinity unchanged on passage to zero.

For a fixed transformed parameter $`b\ne0`$ in direction $`x\ne0`$, the old parameter was $`b x^2`$. Hence the transformed central function divided by $`b^2`$ is

```math
g_{r,b}(x)=b^{-2} L_{r+1/x}(b x^2)+r^2x^4+rx^3+x^2 .
```

The two-step uniqueness assumption gives exactly the punctured hypothesis in the lemma for $`g_{r,b}`$. Thus $`g_{r,b}(0)`$ is specified by its sum over $`x\ne0`$. To add one direction at infinity in the original coordinates we must ensure that $`b^2 g_{r,b}(0)`$ is independent of $`r`$ and additive in $`b`$.

Each additive map has a unique expansion

```math
L_y(B)=\sum_{j=0}^{m-1} a_j(y) B^{2^j}.
```

Indeed these powers are independent over $`F`$ by the polynomial root bound, and the space of binary linear maps has dimension $`m`$ over $`F`$, by specifying the images of a binary basis. Represent $`a_j`$ by its polynomial of degree at most $`q-1`$. Write $`s_j=2^{(j+1)\bmod m}`$. Applying (1) to $`g_{r,b}`$ and multiplying by $`b^2`$ gives, for every $`j,i,r`$,

```math
\sum_{t\ne0} t^{-s_j-2^i}a_j(r+t)=0.
\tag{2}
```

Here the three extra monomials have zero weighted sums, since their degrees after weighting are positive and less than $`q-1`$. We substituted $`t=1/x`$ and compared the independent powers $`b^{2^j}`$.

Fix $`j`$, write $`s=s_j`$, and take $`2^i\ne s`$. Then $`s+2^i\lt q-1`$. The left side of (2) is the coefficient of $`t^{s+2^i}`$ in $`a_j(r+t)`$, by summing powers over $`F^\times`$. It vanishes for every $`r`$ and is a polynomial of degree less than $`q`$ in $`r`$. Consequently no monomial of $`a_j`$ has an exponent whose binary expansion contains both the $`s`$ bit and any other bit. Indeed in expanding $`(r+t)^e`$ the coefficient at $`t^{s+2^i}`$ is $`r^{e-s-2^i}`$ whenever both bits are present, by factoring the power according to its binary digits. Distinct exponents give distinct powers of $`r`$.

It follows that $`[t^s]a_j(r+t)=[t^s]a_j(t)`$ is constant in $`r`$. Summing the formula for $`g_{r,b}`$ over the nonzero field elements now gives

```math
b^2 g_{r,b}(0)
=\sum_j b^{2^j}\sum_{t\ne0} t^{-s_j}a_j(r+t)
=\sum_j b^{2^j}[t^{s_j}]a_j(t).
```

Define $`L_\infty(b)`$ by the right side for all $`b`$. This is additive and supplies exactly the missing value in every transformed chart.

For completeness, consider now *all* two-step projections $`X=(u,v,w)`$ using the completed directions. A product from distinct directions with both parameters nonzero has $`Q(X)\ne0`$ by the cross term. Also $`(u,w)\ne(0,0)`$ since the projected pairs $`(1,y^2)`$ and $`(0,1)`$ represent distinct projective directions. Conversely, for every $`X`$ satisfying these two conditions, if $`u\ne0`$ choose $`r^2=w/u`$ and apply $`ST_r`$. This gives first coordinate zero with the other two nonzero. If $`u=0`$ we already have that form. Such a projection has exactly the ordered decompositions

```math
(0,bd,bd^2)=bP_x+bP_{x+d},\qquad x\in F,
```

where $`d,b`$ are uniquely determined and nonzero. No decomposition can use infinity in this chart. Planarity, now on the whole field, makes the central coordinates cover $`F`$ exactly once. Undoing the automorphism preserves that conclusion.

## 4. A spectral contradiction

Let $`A`$ act on complex functions on $`G`$ by summing right translations by every nonidentity element of all $`q+1`$ subgroups, including the new one. Restrict to functions satisfying

```math
h(g(0,z))=\chi(z)h(g)
```

for a fixed nontrivial additive character $`\chi`$ on $`F`$, where $`0`$ in $`(0,z)`$ denotes the zero vector. This invariant space has dimension $`q^3`$, with a basis supported on individual central fibers. Every step moves its supporting fiber, so $`A`$ has trace zero on this space.

In $`A^2`$, products within a single direction contribute $`(q^2-1)I+(q-2)A`$. By Section 3, products from different directions consist of whole central fibers with multiplicity one. Each such fiber contributes zero to the operator on this space because $`\sum_z\chi(z)=0`$. Thus every eigenvalue is a root of

```math
\lambda^2-(q-2)\lambda-(q^2-1)=0.
```

The discriminant is $`q(5q-4)=4q(5q/4-1)`$, whose odd part is $`7\bmod8`$ since $`m\ge6`$. Its square root is irrational. The two roots must therefore have equal multiplicities to give a rational trace. Their sum is $`q-2>0`$, contradicting trace zero. This proves the theorem.
