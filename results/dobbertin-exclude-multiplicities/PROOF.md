# The sharp leading term for the minimum Dobbertin exclude multiplicity

[Result and sources](README.md) · [Positive bounds for every dimension](FINITE.md) · [Checks and audit](AUDIT.md)

Put $`q=2^m`$, $`m\ge1`$, $`K=\mathbb F_q`$, $`E=\mathbb F_{q^5}`$ and $`Q=q^5`$. Write $`N=N_{E/K}`$, and define
```math
 F(x)=x^{q^4+q^3+q^2+q-1}.
```
Thus $`F(0)=0`$ and $`F(x)=N(x)/x^2`$ on $`E^\times`$. Let $`C(a,b)`$ count **ordered** triples $`(x,y,z)\in E^3`$ satisfying
```math
 x+y+z=a,\qquad F(x)+F(y)+F(z)=b. \qquad (1)
```
If $`b\ne F(a)`$, a repetition would cancel and leave the graph point $`(a,F(a))`$. Thus all three inputs are distinct and the exclude multiplicity of $`(a,b)`$ is $`C(a,b)/6`$.

**Theorem.** Uniformly for $`b\ne F(a)`$,
```math
 C(a,b)\ge Q-O(q^{9/2}).
```
Consequently the minimum exclude multiplicity is $`Q/6+O(q^{9/2})`$. Indeed, even counting all ordered triples of distinct inputs gives at most $`Q(Q-1)(Q-2)`$ triples for $`Q(Q-1)`$ off-graph targets. The mean multiplicity is at most $`(Q-2)/6`$.

The argument constructs one geometrically irreducible family of solutions for each target. It gives a lower bound and does not require the entire fiber of (1) to be irreducible. Only the norm formula for this power map is needed here. The [separate effective argument](FINITE.md) gives positivity even where the asymptotic error could exceed the main term.

## 1. A change of variables at infinity

If $`a\ne0`$, divide the inputs by $`a`$ and replace $`b`$ by $`b/F(a)`$. Hence we may take $`a=1`$ or $`a=0`$. Write $`\beta^2=b`$ in $`E`$.

View $`E`$ as a five-dimensional affine space over $`K`$. An equation in $`E`$ means five scalar equations. After base change to an algebraic closure of $`K`$, the five embeddings identify this algebra with five copies of the field with coordinatewise operations. In particular
```math
 N(1+vT)=1+v e_1(T)+v^2 e_2(T)+\cdots+v^5 e_5(T)
```
for a scalar $`v`$, where $`e_j`$ are the elementary symmetric polynomials in the five coordinates, $`e_1=\mathrm{Tr}_{E/K}`$ and $`e_5=N`$. We write $`\mathrm{Tr}`$ for this trace. In split coordinates, invertibility means that every coordinate is nonzero. The equations below are over $`K`$, including those with fixed coefficients such as $`\beta\in E`$, since multiplication by a fixed element of $`E`$ is a $`K`$-linear operator.

Use a scalar parameter $`t\ne0`$ and put
```math
 x=X/t^2,\qquad
 y=x(1+t^3T),\qquad Y=XT,\qquad z=a+tY.
```
We restrict to $`X,1+t^3 T,z`$ invertible. The first equation of (1) now holds. To express the second introduce scalars $`A,H`$ with
```math
 A^2=N(X),\qquad
 P:=\mathrm{Tr}(T)+t^3\big(H^2+e_2(T)+t^3 e_3(T)+t^6 e_4(T)+t^9 e_5(T)\big)=0. \qquad (2)
```
In fact $`t^3P=N(1+t^3T)+(1+t^3H)^2`$. Thus over finite fields
```math
 \sqrt{F(x)}+\sqrt{F(y)}
   =\frac{A}{t^3 X}\left(1+\frac{1+t^3 H}{1+t^3 T}\right)
   =\frac{A(T+H)}{X(1+t^3 T)}. \qquad (3)
```

We will extend the equations through $`t=0`$. This is an auxiliary boundary, where the inputs themselves need not be finite. In each case there will be two five-coordinate variables, four scalar variables including the parameter, and eight scalar equations. We show that a geometrically irreducible boundary of dimension five lies on a unique geometric component of dimension six. We count on the latter after removing the boundary.

## 2. First coordinate one and target outside the subfield

Here $`a=1`$ and $`\beta\notin K`$. The variables are $`X,T,A,H,C,t`$, where the scalar variable $`C`$ here denotes a square root, distinct from the counting function $`C(a,b)`$. Supplement (2) by
```math
 C^2=N(1+tY),\qquad
 A(T+H)(1+tY)=X(1+t^3T)\big(\beta(1+tY)+C\big). \qquad (4)
```
This is (3) with $`\sqrt{F(z)}=C/(1+tY)`$. Keep the invertibility conditions, which make sense also at $`t=0`$.

Put $`D=\beta+1`$. At $`t=0`$ we have
```math
 C=1,\qquad H_0=\mathrm{Tr}(XD)/A,\qquad T_0=XD/A+H_0 .
```
These are forced because $`\mathrm{Tr}(1)=1`$ and $`\mathrm{Tr}(T_0)=0`$. The reduced geometric boundary is therefore
```math
 \mathcal B=\{(X,A):N(X)=A^2,\ A\ne0\}.
```
This is a smooth geometrically irreducible five-dimensional variety. Over the algebraic closure it has independent invertible coordinates $`X_1,\ldots,X_4,A`$, with $`X_5=A^2/(X_1X_2X_3X_4)`$.

At a general boundary point the derivative of the first equation of (4) is $`\mathrm{Tr}(XT_0)\,dt`$, with nonzero coefficient. Indeed
```math
 A\,\mathrm{Tr}(XT_0)
 =\mathrm{Tr}(X^2 D)+\mathrm{Tr}(X)\mathrm{Tr}(XD)
 =\sum_{i\lt j}(D_i+D_j)X_i X_j.
```
The $`D_i`$ are not all equal. The displayed polynomial cannot vanish identically on $`\mathcal B`$ since every invertible $`X`$ admits a square root of its norm over the algebraic closure.

The six equations from $`P`$ and the vector equation (4) have independent derivatives in $`T,H`$ at the boundary. Up to units the linear map is $`(U,V)\mapsto(\mathrm{Tr}(U),U+V)`$, invertible because $`\mathrm{Tr}(1)=1`$. The norm equation for $`X`$ has nonzero derivative in $`X`$. Together with the derivative proportional to $`dt`$ these give rank eight. Thus the full variety is smooth of dimension six at a general boundary point.

## 3. First coordinate one and target in the subfield

Suppose $`a=1`$ and $`\beta\in K\setminus\{1\}`$. The preceding derivative in $`t`$ vanishes. We divide out the next powers of $`t`$ before taking the boundary.

Set $`D=\beta+1\ne0`$, $`\tau=\mathrm{Tr}(X)`$ and
```math
 H_0=D\tau/A,\qquad T_0=D(X+\tau)/A,\qquad Y_0=XT_0.
```
Both $`\mathrm{Tr}(T_0)`$ and $`\mathrm{Tr}(Y_0)`$ vanish, the latter since $`\mathrm{Tr}(X^2)=\tau^2`$. Use new variables $`U,V,J`$ via
```math
 T=T_0+tU,\qquad H=H_0+tV,\qquad C=1+tJ .
```
Here $`U\in E`$ and $`V,J`$ are scalars. Retain $`A^2=N(X)`$. Replace $`P=0`$ and (4) with the following system.
```math
\begin{aligned}
 0&=\mathrm{Tr}(U)+t^2\big(H^2+e_2(T)+t^3e_3(T)+t^6e_4(T)+t^9e_5(T)\big),
 \\ A(U+V)(1+tY)&=X\big(Y+J+t^2 T(D+t(\beta Y+J))\big),
 \\ J^2&=\mathrm{Tr}(XU)+e_2(Y)+t e_3(Y)+t^2 e_4(Y)+t^3 e_5(Y).
\end{aligned}
\qquad (5)
```
The first two equations are obtained by dividing by $`t`$. In the last one use $`\mathrm{Tr}(Y)=t\,\mathrm{Tr}(XU)`$ and divide by $`t^2`$. Thus for $`t\ne0`$ the systems are equivalent.

At $`t=0`$ the first two equations determine $`U,V`$ uniquely for each $`X,A,J`$. They give
```math
 A\,\mathrm{Tr}(XU)=\mathrm{Tr}\big(X(X+\tau)(Y_0+J)\big)=0,
```
because $`X(X+\tau)`$ and its square have trace zero and $`Y_0=(D/A)X(X+\tau)`$. Hence the boundary over $`\mathcal B`$ is defined by
```math
 J^2=(D/A)^2\big(e_2(X)^2+\tau e_3(X)\big). \qquad (6)
```
For the last identity expand $`e_2(X^2+\tau X)`$, using
$`\sum_{i\ne j}X_i^2X_j=\tau e_2(X)+e_3(X)`$ in characteristic two.

The right hand side of (6) is **not a square** in the geometric function field of $`\mathcal B`$. Remove the nonzero square factor. In $`\tau e_3(X)`$ the monomial $`X_1^2 X_2 X_3`$ has coefficient one. After eliminating $`X_5`$ as above no term containing $`X_5`$ can cancel it, since such a term acquires positive $`A`$-exponent. The square $`e_2(X)^2`$ has only even exponents. Thus the derivative with respect to $`X_2`$ of the resulting Laurent polynomial is nonzero.

It follows that the geometric boundary is integral of dimension five and smooth on a nonempty open set. In detail, the monic equation (6) is irreducible over the function field, and its derivative in a base variable is nonzero generically. Elimination of $`U,V`$ used an invertible linear system. The eight original equations of this chart with $`t=0`$ thus have rank eight in the thirteen remaining coordinates at a general boundary point. The full chart is smooth of dimension six there.

## 4. First coordinate zero

Now $`a=0`$ and $`\beta\ne0`$. Use a scalar $`w`$ in place of $`t`$, with $`t=w^2`$. Require $`T`$ invertible even at the boundary. For $`w\ne0`$ this makes $`z=w^2XT`$ invertible. Add a scalar $`B`$ with $`B^2=N(T)`$. Then $`\sqrt{F(z)}=w^3AB/(XT)`$. Use (2) and
```math
 B^2=N(T),\qquad
 A(T+H)T=(1+t^3T)(\beta XT+w^3AB). \qquad (7)
```
At $`w=0`$ the invertibility of $`T`$ gives
```math
 H=\mathrm{Tr}(\beta X)/A,\qquad
 T=(\beta X+\mathrm{Tr}(\beta X))/A.
```
Thus the boundary over $`\mathcal B`$ is given by
```math
 B^2=A^{-5}\prod_{i=1}^5\left(\sum_{j\ne i}\beta_j X_j\right).
```
Each factor is nonzero as a Laurent polynomial since every $`\beta_j`$ is nonzero. After substituting for $`X_5`$, every exponent of $`A`$ in the product before multiplication by $`A^{-5}`$ is even. The right side therefore has nonzero derivative in $`A`$. As in Section 3, the geometric boundary is integral and generically smooth of dimension five, and the full chart is smooth of dimension six at a general boundary point. Removing the zero locus of the product leaves a nonempty open set.

## 5. Counting the component

In each case the reduced geometric boundary is irreducible, defined over $`K`$, and has dimension five. A general point is smooth on the full chart of dimension six there. Consequently exactly one geometric irreducible component contains the boundary. Indeed an irreducible subset lies in some component, and two such components would meet at the smooth point. The unique component is stable under the $`q`$-power Frobenius, so descends to $`K`$. It has dimension six and cannot be contained in the boundary.

Delete the boundary and keep the stated invertibility conditions. The resulting component is geometrically irreducible of dimension six. All ambient dimensions, numbers of equations and degrees are bounded by absolute constants. One can clear denominators using $`A\ne0`$ and impose all nonvanishing conditions by adjoining an inverse to their product. Affine Bézout then bounds the degree of every component uniformly. The [Lang–Weil estimate](https://arxiv.org/pdf/1212.2586#page=28) gives at least
```math
 q^6-O(q^{11/2})
```
rational points on this component, uniformly in the target and field.

Each such point gives an ordered triple in (1). Conversely, for a fixed ordered triple and a fixed nonzero parameter $`t`$ (or $`w`$ in Section 4), $`X=t^2 x`$ and $`T=(y/x+1)/t^3`$ are forced. All square roots are unique in $`K`$, and all auxiliary variables are then forced by their definitions. Each ordered triple therefore has at most $`q-1`$ preimages. Dividing by $`q-1`$ proves the theorem.
