# Exact vertical multiplicities for the Dobbertin powers

[Problem and scope](README.md) · [Moment reduction](MOMENT.md) · [Pairing roots](PAIRING.md) · [Last correlation](CORRELATION.md) · [Audit](AXIS-AUDIT.md)

Let $`q=4^h`$ with $`h\ge1`$, $`K=\mathbb F_q`$, $`Q=q^5`$, $`g=-(-2)^h`$ and $`G=q^2g`$. Work on $`\mathbb F_Q`$ with

```math
 F(x)=x^{q^4+q^3+q^2+q-1}.
```

**Theorem.** The number of unordered triples of distinct graph points with sum $`(0,b)`$, for $`b\ne0`$, is

```math
 m_F(0,b)=
 \begin{cases}
 (Q-2+2G)/6 & b\text{ a cube},
 \\ (Q-2-G)/6 & b\text{ a noncube}.
 \end{cases}
```

In particular the stronger equality in [Kaleyski's conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/1906) holds throughout the Dobbertin family. Odd binary dimensions are covered by the [known odd case](ALL-POWERS.md#3-the-axes). The theorem here concerns every even binary dimension divisible by five, with the specified exponent.

It suffices to treat $`b=1`$. Scaling covers all cubes, squaring equates the two other classes, and the average over nonzero $`b`$ is $`(Q-2)/6`$. Indeed the ordered inputs with sum zero and no repetition are $`u,ux,u(x+1)`$ with $`u\ne0`$ and $`x\ne0,1`$. Their outputs cannot sum to zero by the APN property.

We use the [boxed third-moment identity](MOMENT.md#a-calculation-entirely-over-the-base-field) as the equivalent target. The proof replaces the degree-five extension by a product of a cubic and a quadratic count. Pairing the corresponding roots leaves a double sum. Its correlation with a second cubic count will reduce to a **singular** plane cubic.

## 1. A common character sum

Use the canonical binary character $`\psi`$ of $`K`$ and a cubic character $`\chi`$ of $`K^\times`$. Extend **every** multiplicative character by zero at zero, including the trivial character $`1`$. Fractions within characters contribute zero at a zero denominator. Put $`U=K\setminus\{0,1\}`$ and write

```math
 \begin{aligned}
 \mathcal G(\lambda)&=\sum_{u\ne0}\lambda(u)\psi(u),&
 J(\lambda,\mu)&=\sum_u\lambda(u)\mu(1+u),
 \\ T(x)&=\sum_u\chi\left(\frac{u(u+1)}{u+x}\right),&
 K_1(k)&=\sum_{u\ne0}\psi(u+k/u).
 \end{aligned}
```

We have $`\mathcal G(1)=-1`$, $`\mathcal G(\chi)=\mathcal G(\bar\chi)=g`$ as in the [moment reduction](MOMENT.md), and $`\mathcal G(\lambda^2)=\mathcal G(\lambda)`$ by squaring. For nontrivial $`\lambda`$, additive orthogonality gives $`\mathcal G(\lambda)\mathcal G(\bar\lambda)=q`$. When $`\lambda\mu\ne1`$, grouping the product of the Gauss sums by the sum of the inputs gives

```math
 J(\lambda,\mu)=\mathcal G(\lambda)\mathcal G(\mu)/\mathcal G(\lambda\mu).
```

Also $`J(\lambda,\bar\lambda)=-1`$ for $`\lambda\ne1`$, by substituting $`u/(1+u)`$. In particular $`J(\chi,\chi)=g`$.

The function $`T`$ is invariant under $`x\mapsto x+1`$ by translation. It is real and invariant under squaring. We prove these last assertions along with the identities

```math
 T(x)=\sum_{v\in U}\chi((1+v)/v)\psi(x(v^2+v)),
 \qquad T(x)=\psi(x)K_1(x^3(1+x))\quad(x\in U)
```

where the first formula holds for all $`x`$. Directly $`T(0)=T(1)=-1`$.

For the additive Fourier transform with kernel $`\psi(dx)`$, put $`H(x)=\chi(x(x+1))`$. Then

```math
 \widehat H(d)=g\sum_{v^2+v=d}\chi(v).
```

Indeed the transform vanishes for $`\psi(d)=-1`$ by translation by one. Otherwise write $`d=v^2+v`$. The phase equals $`\psi(v^2(x^2+x))`$. The map $`x\mapsto x^2+x`$ covers the trace-zero hyperplane twice, giving the two Gauss sums with parameters $`v^2`$ and $`v^2+1`$. Now $`T`$ is the additive convolution of $`H`$ and $`\bar\chi`$, so $`\widehat T(d)=g\chi(d)\widehat H(d)`$. Inverting gives the first formula. Pairing $`v`$ with $`1+v`$ proves reality, and squaring all inputs then gives invariance under squaring.

For $`d\ne0`$ the number of roots in $`K`$ of $`u^3+u=1/d`$ is $`1+\widehat T(d)/q`$. To see this, choose $`v^2+v=d`$ in the quadratic extension. The substitution $`u=t+t^{-1}`$ gives

```math
 t^3+t^{-3}=1/d,\qquad t^3=v/(v+1)\ \text{or}\ (v+1)/v.
```

For $`u\in K`$, the two possible $`t`$ are reciprocal and lie either in $`K^\times`$ or in the group of order $`q+1`$ of norm one. The two groups meet only at one, excluded here. If $`v\in K`$, use the first group and just one of the two reciprocal right sides. This gives $`1+\chi(v/(1+v))+\chi((1+v)/v)`$ roots. Otherwise use the second group, in which cubing is bijective, giving one root. These are the stated numbers.

For $`x\ne0`$, Fourier inversion therefore gives

```math
 T(x)=1+\sum_{u\in U}\psi\left(\frac{x}{u(1+u)^2}\right).
```

Decompose $`1/(u(1+u)^2)=1/u+1/(1+u)+1/(1+u)^2`$ and change variable to $`w=(1+u)/u`$. The resulting phase under $`\psi`$ is $`xw+(x+\sqrt x)/w+\sqrt x`$. The initial one supplies $`w=1`$. This gives $`\psi(x)K_1(x(x+\sqrt x))`$, equal to the second formula by squaring.

## 2. A cubic count and its correlation

For $`c\ne0`$ let $`N_c`$ count $`z\in\mathbb F_{q^3}^\times`$ with trace one and reciprocal trace $`\mathrm{Tr}(1/z)=c`$. All extension traces and norms below are to $`K`$. Put

```math
 x_c=\frac{c}{1+c},\qquad A_c=T(x_c),\qquad
 B_c=\bar\chi(x_c)T(1/x_c)\quad (c\in U),\qquad B_1=0.
```

We claim

```math
 N_1=1,\qquad N_c=q+1+A_c\ (c\in U),\qquad
 \sum_{c\ne0}N_c=q^2-q+1.
```

For a monic cubic, write $`R`$ for the number of distinct roots in $`K`$ and $`S`$ for the number of ordered triples of roots in $`K`$ giving the polynomial, with multiplicity. Its multiplicity as the characteristic polynomial of an element of the cubic extension is $`3-3R+S`$. For an irreducible, a linear times an irreducible quadratic, three distinct linear factors, a double and a simple root, or a triple root, this gives respectively $`3,0,0,0,1`$.

The polynomials here are $`X^3+X^2+cwX+w`$ with $`w\ne0`$. For $`c=1`$ they all have the root one and only the triple root contributes. Otherwise each root $`u\notin\{0,1,1/c\}`$ determines exactly one $`w`$, and the excluded values give none. The remaining two roots have sum $`1+u`$ and product $`u(1+u)/(1+cu)`$. Their number of orderings is

```math
 1+\psi\left(\frac{u}{(1+u)(1+cu)}\right).
```

Substitute $`t=(1+cu)/(1+u)`$ in the sum of signs and restore $`t=1,c`$, each of sign one. This gives

```math
 N_c=3(q-1)-3(q-3)+(q-3)-2+
 \psi(1/(1+c))K_1(c/(1+c)^4)=q+1+A_c
```

by Section 1 and translation by one. For the total, among the $`q+1`$ scalar lines of trace zero precisely two also have reciprocal trace zero. Indeed both conditions mean the characteristic polynomial is $`X^3+w`$, so the Frobenius ratio $`z^q/z`$ is a nonidentity cube root of unity. Each such ratio gives one line, since $`z\mapsto z^{q-1}`$ maps onto the norm-one group. By inversion there are $`q-1`$ lines of reciprocal trace zero and nonzero trace. Subtract these from the $`q^2`$ elements of trace one.

We will need

```math
 \sum_{c\ne0}N_c B_c=-g(q-1).
```

Write $`M(\lambda)=\sum_{x\ne0}\lambda(x)T(x)`$. The form $`T(x)=\sum_{u\ne0}\chi(1+u)\bar\chi(1+x/u)`$ gives

```math
 M(\lambda)=J(\lambda,\chi)J(\lambda,\bar\chi),\qquad
 M(1)=1,\qquad M(\chi)=M(\bar\chi)=-g.
```

Away from these three characters,

```math
 M(\lambda)=\frac{q\mathcal G(\lambda)^2}
 {\mathcal G(\lambda\chi)\mathcal G(\lambda\bar\chi)},\qquad
 M(\lambda)M(\lambda\chi)=q M(\bar\lambda\chi).
```

The second equality follows by pairing reciprocal Gauss sums. In particular

```math
 \sum_{x\in U}\chi(x)T(x)T(1/x)=-(g-1)^2.
```

Indeed including $`x=1`$ gives the average over $`\lambda`$ of $`M(\lambda)M(\lambda\chi)`$ by character orthogonality. Replacing the product by $`q M(\bar\lambda\chi)`$ gives $`qT(1)=-q`$. The three differences, for $`1,\chi,\bar\chi`$ respectively, are $`g(q-1),0,g(q-1)`$. Remove the term one at $`x=1`$. The same holds with $`\bar\chi`$ by inversion. Now $`\sum B_c=1-g`$, so the desired weighted sum is $`(q+1)(1-g)-(g-1)^2`$.

## 3. Transfer of the moment

With $`D`$ from the [base-field algebra](MOMENT.md#a-calculation-entirely-over-the-base-field), put

```math
 a(k)=\sum_{t\ne0}\chi(t)\psi(t)D(1+t,kt),\qquad
 K_3(k)=K_1(k)^3-3qK_1(k).
```

For $`k\ne0`$ we have $`K_3(k)=\sum_{c\ne0}N_c K_1(ck)`$. First, $`K_3(k)`$ is the Kloosterman sum over the cubic extension with parameter $`k`$. To see this, weight monic polynomials with nonzero constant term by $`\psi`$ of the sum of the roots plus $`k`$ times the sum of the inverse roots. The weight is multiplicative. The generating series is $`1+K_1(k)z+qz^2`$. In degree two the middle coefficient sums to zero unless the constant term is $`k`$, and in higher degrees the two relevant coefficients vary independently for fixed constant term. The third coefficient of the logarithmic derivative multiplied by $`z`$ gives the assertion by the Euler product. Now group the extension sum by scalar lines. A line where neither trace vanishes contributes $`K_1(ck)`$ after normalization to trace one. The two lines with both traces zero contribute $`2(q-1)`$. The $`2(q-1)`$ lines with exactly one zero trace each contribute $`-1`$.

For $`c\ne0`$ define

```math
 L_c=\sum_{\substack{X\in\mathbb F_{q^3}^\times,\ u\in\mathbb F_{q^2}^\times
 \\ \mathrm{Tr}(X)+\mathrm{Tr}(u)=1,\ N(u)=cN(X)}}
 \chi(e_2(X)+\mathrm{Tr}(u)+N(u)).
```

Here $`e_2`$ is the second elementary symmetric function of the conjugates in the indicated extension. We show

```math
 \sum_{k\ne0}a(k)K_1(ck)=q+1-gqL_c.
```

First $`\sum a(k)=gq^2-1`$. For this calculation alone, allow zero constant terms and keep only the trace coordinate in the twisted algebra. Its polynomial series becomes $`1+B_0z`$, where $`B_0=\sum_s[s]`$. From degree two on the free second coefficient sums to zero. The twist gives $`B_0^2=q[1]`$ since $`\sum_s\psi(s(s+t))=q`$ at $`t=1`$ and vanishes elsewhere. Thus $`B_0^5=q^2 B_0`$ and $`B_0^3=q\sum_s\psi(s)[s]`$. The fifth logarithmic coefficient gives $`q^2`$ on every trace fiber, with the zero element still included. Excluding zero subtracts one from the weighted sum. The third coefficient similarly gives

```math
 \sum_{\mathrm{Tr}(x)=p,\ x\in\mathbb F_{q^3}}\psi(e_2(x))=q\psi(p).
```

Return to the original algebra, writing $`D_3=B^3-3BC`$ and $`D_2=2C-B^2`$ for the cubic and quadratic logarithmic coefficients. They count extension elements by trace and norm with weight $`\psi(e_2)`$. Then $`D=-D_3D_2-BC^2`$. In $`C^2`$ the coefficient at $`[s,b]`$ is zero off $`s=1`$ and equals $`qK_1(b)`$ there. After multiplication by $`B`$ the contributing term of $`B`$ at trace $`1+t`$ of the product is $`[t,t]`$. The twist cancels $`\psi(t)`$, leaving a factor $`\sum_{t\ne0}\chi(t)=0`$ for each $`k`$.

Use the kernel $`K_1(ck)+1`$ temporarily. In $`D_3D_2`$, write $`p,v,w`$ for the trace, second coefficient and norm of $`x\in\mathbb F_{q^3}^\times`$. Write $`r,b`$ for the trace and norm of the quadratic element, so $`t=1+p+r`$ and $`k=wb/t`$. The phase is $`\psi(v+t(1+p)+b)`$ since $`\psi(pr+t)=\psi(t(1+p))`$. The multiplicity of a nonzero norm $`b`$ at trace $`r`$ in the quadratic extension is

```math
 n_2(r,b)=1-\mathbf1_{r\ne0}\psi(b/r^2),
```

with the second term omitted at zero. For $`d\ne0`$, summing the Kloosterman kernel first in $`b`$ gives

```math
 \sum_{b\ne0}\psi(l b)(K_1(db)+1)=
 \begin{cases}q\psi(d/l)&l\ne0,\\ q&l=0.\end{cases}
```

This follows by expanding the kernel and using additive orthogonality. Taking $`d=cw/t`$ and using $`n_2`$, the contribution of $`D_3D_2`$ divided by $`q`$ becomes

```math
 \sum_{x,t\ne0}\chi(t)\psi(v+t(1+p))
 \left[\psi(cw/t)-\psi\left(\frac{cw r^2}{t(1+r)^2}\right)
       +\mathbf1_{r=0}\right].
```

The second sign is one at $`r=1`$. The correction at $`r=0`$ contributes $`-1`$, since $`t=1+p`$ and the cubic trace-fiber formula gives zero before excluding $`x=0`$. At $`r=1`$, the sum multiplying the second sign is $`qg`$ by the same formula with $`t=p`$.

For the first sign set $`x=tX`$ with $`P,E,W`$ the three coefficients of $`X`$. Under $`\psi`$ the exponent becomes $`t^2(1+P+E+cW)`$. Use $`\sum_t\chi(t)\psi(t^2 A)=g\chi(A)`$.

For the second sign with $`r\ne1`$, put $`s=1+r`$, $`x=sY`$ and $`t=s(1+\mathrm{Tr}(Y))`$. Writing $`P',E',W'`$ for the coefficients of $`Y`$, the exponent under $`\psi`$ becomes

```math
 s^2\left(1+P'+E'+\frac{cW'}{1+P'}\right)+\frac{cW'}{1+P'}.
```

Summing $`s`$ gives the factor $`g\chi((1+P')(1+P'+E')+cW')`$ times the remaining sign. Substitute $`X=Y/(1+P')`$, a bijection on the elements of trace different from one. Dividing the argument of $`\chi`$ by the cube $`(1+P')^3`$ gives $`1+P+E+cW`$. The remaining sign is $`\psi(cW/(1+P)^2)`$. Subtracting from the first sum thus gives $`gL_c`$ by the formula for $`n_2`$.

Altogether the divided contribution of $`D_3D_2`$ is $`gL_c-1-qg`$. Negate, multiply by $`q`$ and subtract $`\sum a(k)`$ to remove the added one in the kernel. This proves the claimed transfer.

## 4. Completion

Write $`R(z)=z^3/(1+z)^2`$ on $`U`$ and put

```math
 V_c=\sum_{\substack{b,t,z\in U\\ t(1+b)=cb(1+t)}}
 \chi(t/z)\psi(tz+bR(z)).
```

The two remaining calculations are proved separately.

1. [Pairing roots](PAIRING.md) gives $`L_c=g(1-V_c)+2qB_c`$ for every $`c\ne0`$.
2. [The final correlation](CORRELATION.md) gives $`\sum_{c\ne0} N_c V_c=q+1`$.

Consequently

```math
 \sum_{c\ne0}N_cL_c
 =g(q^2-q+1-q-1)-2qg(q-1)=-gq^2.
```

This is exactly what the moment requires. Indeed

```math
 \sum_{k\ne0}a(k)K_3(k)
 =\sum_{c\ne0}N_c(q+1-gqL_c)
 =(q+1)(q^2-q+1)+q^4=q^4+q^3+1.
```

The [moment criterion](MOMENT.md#the-moment-criterion) proves the theorem.
