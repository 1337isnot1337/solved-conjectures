# A norm identity on each secant

We use the [notation and projection](README.md) of the four-valued Niho problem. This argument proves the second infinite case. It starts with a property of **all** the projected graphs, independent of the form of the two exponents.

## Product lemma

Let $`x\mapsto F(x)`$ be any of the projections in which a matched pair is placed at infinity. For a secant $`Y=cX+b`$ let $`D`$ be its set of $`t`$ abscissae. Put $`N=N_{\mathbb F_q/\mathbb F_t}`$. Then
```math
 N\left(\prod_{z\in D\setminus\{x\}}(x+z)\right)=1
 \qquad(x\in D).
```

**Proof.** Write the product inside the norm as $`P_x`$. Through $`(x,F(x))`$ every secant accounts for $`t-1`$ other points. Thus
```math
 \prod_{z\in\mathbb F_q\setminus D}
 \left(c+\frac{F(z)+F(x)}{z+x}\right)
 =P_x\prod_{z\in\mathbb F_q\setminus D}(F(z)+cz+b)
```
is a nonzero $`(t-1)`$-st power. The equality uses $`\prod_{z\ne x}(x+z)=1`$. The second product on the right is independent of $`x`$, so $`N(P_x)`$ is constant on $`D`$.

Now put a different matched pair on this same block at infinity, using $`X'=1/(X+a)`$, $`Y'=1/(Y+F(a))`$ for any $`a\in D`$. The old infinity becomes $`(0,0)`$ and the secant becomes $`Y'=X'/c`$. The new product at zero is $`1/P_a`$. At $`1/(x+a)`$, for $`x\ne a`$ in $`D`$, it is
```math
 \frac{P_x}{P_a(x+a)^{t-1}}.
```
The norm of the ratio is one by the constancy just proved in the new chart. This gives $`N(P_x)=1`$ as asserted. The product is unchanged by translating the affine chart. This also allows coordinates in $`x^q=x+1`$ in place of $`\mathbb F_q`$.

## When the exponent on the circle is Frobenius

Suppose $`r\equiv\pm 2^l\pmod{q+1}`$, $`0\le l\lt m`$. We may change its sign by conjugating the second coordinate of the original graph, interchanging the two rulings up to inversions. This preserves plane counts and the conclusion. Take $`r=2^l`$. The unit conditions exclude $`l=0`$ and imply $`m/\gcd(l,m)`$ is even.

The planes
```math
 u^r+u^{-r}=a(u+u^{-1}),\qquad u\in U,\quad a\in\mathbb F_q
```
always contain $`u=1`$. For $`u\ne1`$ put
```math
 x=\frac{1}{1+u},\qquad z=x^2+x=\frac{1}{u+u^{-1}} .
```
Then $`x^q=x+1`$ and $`z`$ ranges twice over the absolute-trace-one elements of $`\mathbb F_q`$. Each such element gives the two roots of $`X^2+X=z`$, interchanged by conjugation. The equation is $`a=z^{1-r}`$. Its nonzero fibres before the trace restriction are cosets of $`\mathbb F_{2^{\gcd(l,m)}}^\times`$. On a coset containing a trace-one element the trace condition selects exactly half the size of the subfield. Thus the large plane size forces
```math
 j=\gcd(l,m),\qquad m=jh,\qquad l=jD,\qquad
 r=t^D,\qquad h\ \text{even},\qquad \gcd(D,h)=1 .
```
If $`j=1`$, the prior classification on the [landing page](README.md) gives $`e=\pm2^k`$ modulo $`n=q+1`$. The equation $`(r-1)e=r+1`$ then forces $`r=\pm\sqrt q`$ by the elementary argument at the end. For now take $`t\ge4`$.

Write $`\tau=\mathop{\mathrm{Tr}}_{\mathbb F_q/\mathbb F_t}`$, $`T(V)=\sum_{i=0}^{j-1} V^{2^i}`$ and $`B=\{\lambda\in\mathbb F_t:T(\lambda)=1\}`$. For every $`y`$ with $`\tau(y)=1`$ take the plane $`a=y^{1-r}`$. Its points other than $`u=1`$ have $`z=y\lambda`$ for $`\lambda\in B`$. In the first ruling, move $`u=1`$ to infinity by taking the coordinate
```math
 p=\frac{1}{1+u^{r-1}}=\frac{x^r(x+1)}{x^r+x}.
```
Do likewise in the second ruling. The plane has $`t+1`$ matches, so is a projectivity through the pair at infinity, hence gives a secant. With
```math
 Y=\sum_{i=0}^{D-1} y^{t^i},\qquad H_\lambda(V)=\frac{\lambda}{T(\lambda V)}
```
one has
```math
 x^r+x=\sum_{i=0}^{l-1}z^{2^i}=T(\lambda Y),
 \qquad p^2+p=\frac{z^{r+1}}{(x^r+x)^2}
             =y^{r+1} H_\lambda(Y)^2 .
```
The denominators do not vanish since $`u^{r-1}\ne1`$. Also $`\tau(Y)=1`$ since $`D`$ is odd. As $`h`$ is even, $`Y\notin\mathbb F_t`$.

For each $`\lambda`$ the two abscissae are $`p,p+1`$. In the product lemma they contribute an internal factor one, and the two distances to the pair for $`\mu\ne\lambda`$ have product equal to the difference of the corresponding $`p^2+p`$ values. Hence
```math
 1=N\left(y^{(r+1)(t/2-1)}R_\lambda(Y)^2\right),
 \qquad R_\lambda(V)=\prod_{\mu\in B\setminus\{\lambda\}}
                 \big(H_\lambda(V)+H_\mu(V)\big).
```

### Evaluation of the product

We claim
```math
 R_\lambda(V)=\left(\frac{V(V+1)}{V^t+V}\right)^{t/4}.
```
Each denominator $`T(\lambda V)`$ has only simple roots, all in $`\mathbb F_t`$. A difference has no finite zero away from its poles or their cancellations. Indeed, $`T(\lambda V)/\lambda=T(\mu V)/\mu=W`$ would give $`\lambda W^2+W=\mu W^2+W=V^t+V`$, forcing $`W=0`$. At a common pole $`v`$ the expansion is $`H_\lambda(v+Z)=1/Z+\lambda+O(Z)`$, so the difference is regular and nonzero there.

For $`v\in\mathbb F_t\setminus\{0,1\}`$, the two trace functionals on $`\mathbb F_t`$ given by $`\mu\mapsto T(\mu)`$ and $`\mu\mapsto T(v\mu)`$ are independent. Exactly $`t/4`$ factors therefore have a pole there. No factor has a pole at zero or one. This proves the claim up to a constant, which is one by evaluation at $`V=1`$. Here $`\prod_{\mu\ne\lambda}(\lambda+\mu)=1`$ by the derivative of $`T(V)+1`$.

Since $`(r+1)(t/2-1)\equiv-1\bmod(t-1)`$, the norm identity says $`N(y)=N(R_\lambda(Y))^2`$. Squaring and using $`Y^t+Y=y^r+y`$ gives
```math
 N(y)N(y^r+y)=N(Y)N(Y+1).
```
Scaling $`y`$ by a nonzero element of $`\mathbb F_t`$ extends this to all $`y`$ with nonzero relative trace, with $`Y+1`$ replaced by $`Y+\tau(y)`$.

## The contradiction in degree at least four

Suppose $`h\ge4`$. Use variables $`X_i`$ indexed modulo $`h`$, with $`X_i=y^{t^{iD}}`$ on field elements, and put $`S=\sum_i X_i`$. Thus $`S=\tau(y)`$ there. Write $`Y_i`$ for the linear form giving $`Y^{t^{iD}}`$. All powers appearing in $`Y_i`$ are among the $`X_k`$, since $`D`$ is a unit modulo $`h`$. Multiplying the last identity by the trace, we get a homogeneous polynomial vanishing for all $`y`$,
```math
 S\left(L+\prod_i Y_i(Y_i+S)\right),
 \qquad L=\prod_i X_i(X_i+X_{i+1}).
```

Its image in the truncated polynomial ring $`A=\mathbb F_q[X_0,\ldots,X_{h-1}]/(X_i^t:0\le i\lt h)`$ is zero. To see this, reduce monomials on field elements by $`X_i^t=X_{i+D^{-1}}`$, with the inverse modulo $`h`$. Each reduction lowers total degree by $`t-1`$. Reduced monomials give distinct powers $`y^a`$ with $`0\le a\lt q`$ by base-$`t`$ expansion, so they are independent as functions. Thus every term of the original degree having all exponents below $`t`$ cancels. This proves the assertion in $`A`$.

The annihilator of $`S`$ in $`A`$ is $`(S^{t-1})`$, since one may use $`S`$ as a coordinate and $`t`$ is a power of two. Reducing the parenthesis modulo $`S`$ would therefore make $`L`$ a square in $`A/(S)`$.

To rule this out set $`b=h-1`$, $`X_b=S_0=\sum_{i=0}^{b-1}X_i`$. Then $`L`$ becomes $`\prod_{i=0}^{b-1}X_i`$ times
```math
 P=\left(\prod_{i=0}^{b-2}(X_i+X_{i+1})\right)
 S_0(S_0+X_{b-1})(S_0+X_0).
```
For $`b=3`$ the monomial $`X_0 X_1^2 X_2^2`$ in $`P`$ has coefficient one by expanding $`(X_0+X_1)^2(X_1+X_2)^2S_0`$. For $`b\ge5`$, the coefficient with exponents
```math
 (0,\underbrace{1,\ldots,1}_{b-5},2,1,2,2)
```
is one. Indeed the initial zero forces the first edge factor to choose $`X_1`$, and each successive initial one forces the next edge to choose its right endpoint. In the final four variables $`A_1,B_1,C_1,D_1`$ it remains to take the coefficient of $`A_1^2 B_1 C_1^2 D_1^2`$ in
```math
 A_1(A_1+B_1)(B_1+C_1)(C_1+D_1)
 (A_1+B_1+C_1+D_1)^2(A_1+B_1+C_1).
```
The square must supply $`D_1^2`$, leaving the coefficient of $`A_1 B_1 C_1`$ in $`(A_1+B_1)(B_1+C_1)(A_1+B_1+C_1)`$, which counts three choices. After multiplying by all the variables, the exhibited term of $`L`$ has an odd exponent and all exponents at most three. It survives truncation and cannot occur in a square. Thus $`h=2`$, proving the claim for $`t\ge4`$.

## The overlap of the two power cases

For completeness suppose both $`r`$ and $`e`$ are signed powers of two. Changing $`r`$ to $`-r`$ replaces $`e`$ by its inverse, and inverting $`r`$ changes the sign of $`e`$. We may therefore take $`r=2^l`$ with $`1\le l\le m/2`$, and $`e=\pm2^k`$ with $`1\le k\lt m`$. For $`m=2`$ the conclusion is immediate. For $`m\ge4`$ the congruence is
```math
 2^{k+l}-2^k\equiv\pm(2^l+1)\pmod{2^m+1}.
```
If $`k+l\lt m`$, both sides are too small in absolute value for a nonzero difference divisible by $`2^m+1`$, and their parities differ. Otherwise replace $`2^{k+l}`$ on the left by $`-2^{k+l-m}`$. The sum of absolute values is at most $`2^{m-1}+2^{m/2-1}+2^{m/2}+1\lt2^m+1`$. Equality as integers forces $`k+l=m`$ by parity, then $`k=l`$. Undoing the transformations gives $`r\equiv\pm2^{m/2}`$, as required.
