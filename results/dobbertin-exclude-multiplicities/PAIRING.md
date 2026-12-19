# Pairing roots of a cubic and a quadratic

[Exact vertical multiplicities](TRANSFER.md) · [Last correlation](CORRELATION.md)

We prove the pointwise identity in [Section 4 of the transfer](TRANSFER.md#4-completion),

```math
 L_c=g(1-V_c)+2qB_c,\qquad c\in K^\times.
```

We keep its notation, including $`U=K\setminus\{0,1\}`$. In this proof $`d`$ will be a field element. The two polynomials to be paired are

```math
 P(X)=X^3+pX^2+vX+w,\qquad Q(X)=X^2+(1+p)X+cw,\qquad w\ne0.
```

Write $`H=1+p+v+cw`$, $`R_P`$ for the number of distinct roots of $`P`$ in $`K`$, $`n_P`$ for its multiplicity as a characteristic polynomial in the cubic extension, and $`\sigma(Q)`$ for the number of distinct roots of $`Q`$ in $`K`$ minus one. Thus $`1-\sigma(Q)`$ is the characteristic-polynomial multiplicity in the quadratic extension. All sums indexed by $`P`$ include every $`p,v\in K`$ and $`w\in K^\times`$ exactly once. In particular

```math
 L_c=\sum_P n_P(1-\sigma(Q))\chi(H).
```

## 1. Removing two terms

First define

```math
 L_c^0=\sum_P n_P\chi(H),\qquad
 E_c=\sum_P R_P(1-\sigma(Q))\chi(H).
```

We will show

```math
 L_c^0=qB_c-1,\qquad E_c=-qB_c-g.
```

**The cubic term.** Write $`e=1+c`$, $`N`$ for the cubic norm and $`\eta=\chi\circ N`$ on the cubic extension. Then $`L_c^0=\sum_{X\ne0}\chi(N(1+X)+eN(X))`$. For $`c=1`$ this is $`-1`$. Otherwise remove $`X=1`$ and substitute $`Y=X/(1+X)`$. This gives

```math
 L_c^0=\chi(e)+\sum_{Y\ne0}\bar\eta(1+Y)\chi(1+eN(Y)).
```

The term $`Y=1`$ is zero. Consider the second summand as a function of all $`e\ne0`$. Summing against $`\lambda(e)`$ gives

```math
 J(\lambda,\chi)J(\bar\lambda,\bar\chi)^3.
```

Here the cubic lifting identity for the Jacobi sum follows from the Euler product. Give a monic polynomial $`f`$ weight $`\bar\lambda(f(0))\bar\chi(f(1))`$. Its series is $`1+J(\bar\lambda,\bar\chi)z`$, since the two evaluations vary independently from degree two on. The third logarithmic coefficient, using the derivative multiplied by $`z`$, gives the claimed cube.

Except at $`\lambda=1,\bar\chi`$ the product is $`qJ(\bar\lambda,\bar\chi)^2`$. At those two characters replace $`q`$ by one. Inverting, the corrections are $`-1-\chi(e)`$. Therefore

```math
 L_c^0=-1+q\sum_{u\ne0}\bar\chi((1+u)(1+1/(eu))).
```

For $`k=1/e`$, the substitution $`u=1+(1+k)y`$ evaluates this sum as $`\bar\chi(1+k)T(1/(1+k))`$. Since $`1+k=x_c`$ and $`T`$ is real, this is $`B_c`$.

**The marked root.** Fix a root $`z\ne0`$ and write $`r=1+p`$, $`b=cw`$. Then $`v=z^2+pz+w/z`$, and

```math
 H=z(z+1)+(z+1)r+l b,\qquad l=1+1/(cz).
```

Sum with $`r,b`$ the trace and norm of $`u\in\mathbb F_{q^2}^\times`$. Include $`u=0`$ for now. For $`l\ne0`$ complete the norm by replacing $`u`$ by $`u+(z+1)/l`$. The constant becomes $`z(z+1)(1+c)/(1+cz)`$. Every nonzero norm has $`q+1`$ preimages, so the sum is $`-q`$ times the character of that constant. For $`l=0`$ it is zero by the trace sum, or identically zero if $`z=1`$. Excluding zero subtracts $`J(\chi,\chi)=g`$ after summation over $`z`$. Thus

```math
 E_c=-q\sum_z\chi\left(\frac{z(z+1)(1+c)}{1+cz}\right)-g.
```

For $`c\ne1`$ the sum is $`\bar\chi(x_c)T(1/c)=B_c`$ by translation by one. For $`c=1`$ it vanishes.

## 2. The joint count

Put

```math
 D_c=\sum_P\chi(H)\sum_{\substack{z\in K\\P(z)=0}}
 \left(1+\sigma(P/(X+z))\sigma(Q)\right).
```

The inner sum marks a distinct root, so a double root can be marked only once. If $`S_P`$ is the number of ordered splittings of $`P`$ over $`K`$, then $`\sum_{z:P(z)=0}\sigma(P/(X+z))=S_P-R_P`$. Indeed a quadratic has $`1+\sigma`$ ordered splittings, also in the double-root case. Since $`n_P=3-3R_P+S_P`$ we get

```math
 L_c=L_c^0-D_c-2E_c.
```

Here $`\sum_P\sigma(Q)\chi(H)=0`$ by summing over $`v`$, and $`\sum_P R_P\chi(H)=0`$ by the marked-root formula for $`H`$ above. In the latter, sum first over $`p`$ for $`z\ne1`$ and over $`w\ne0`$ for $`z=1`$.

It remains to prove

```math
 D_c=g V_c+qB_c+g-1.
```

For the two quadratics at a marked root, take half the sum of the following two counts.

- Both ordered pairs of roots are in $`K`$.
- In each ordered pair the two entries are interchanged by the $`q`$-power map, allowing equality.

This gives the required weight because the two ordered counts for one quadratic are $`1+\sigma`$ and $`1-\sigma`$. Let the first triple consist of the two unmarked roots and the marked root $`z`$, and the second of the two roots of $`Q`$ and the element one. The sums of the triples agree and their product ratio is $`c`$.

Divide both triples by $`z`$, writing the results as

```math
 (X_1,X_2,1),\qquad (a X_1,b X_2,d),\qquad
 d=1/z,\quad ab=c/d,\quad (1+a)X_1+(1+b)X_2=1+d.
```

All entries are nonzero. The character becomes $`\chi(d F)`$, where

```math
 F=(1+ab)X_1 X_2+X_1+X_2+d(aX_1+bX_2)
```

is the sum of the two second elementary symmetric functions after scaling. Indeed $`z^2`$ and $`d`$ differ by a cube. Conversely every such pair with the indicated Frobenius action gives the required original data by scaling back.

## 3. Evaluating the quadratic sum

Temporarily **allow** $`X_1`$ and $`X_2`$ to vanish in this parametrization, keeping $`a,b,d`$ nonzero. Put $`h=ab`$, $`m=a+b`$, $`k=1+h`$. These parameters are in $`K`$.

When $`m=0`$ the two ratios are equal. Unless $`a=b=1`$, the linear constraint fixes $`X_1+X_2`$ and the average of the two ordered counts gives each $`X_1X_2\in K`$ once. Its coefficient $`1+a^2`$ in $`F`$ is nonzero, so this contributes zero. For $`a=b=1`$ we must have $`d=1`$ and then $`F=0`$.

For $`m\ne0`$ the two possible orders of $`a,b`$ belong to exactly one of the two counts. They absorb the factor one half. For each $`s=X_1+X_2\in K`$ the two linear equations determine $`X_1,X_2`$ uniquely with the correct Frobenius action. We have

```math
 X_1X_2=\frac{(1+d)^2+m(1+d)s+(k+m)s^2}{m^2},
 \qquad F=A s^2+B s+C,
```

where

```math
 A=\frac{k(k+m)}{m^2},\qquad
 B=\frac{(1+d)(k+m)}{m},\qquad
 C=\frac{k(1+d)^2}{m^2}+d(1+d).
```

If $`m=k`$ this is constant. Summing the contribution gives

```math
 q\sum_{h\in U}\chi\left(\frac{d(1+d)(1+c)}{1+h}\right)=qB_c,\qquad d=c/h.
```

Indeed put $`h=cu`$, discard the cube $`c^3`$ and use $`T(1/c)`$ as in Section 1. With $`m\ne k`$, the cases $`h=1`$ or $`d=1`$ give zero by a linear or a square bijection, or identically zero if both occur.

In all remaining cases summing over $`s`$ gives

```math
 g\chi(d B^2/A)\psi(AC/B^2).
```

This follows by scaling to the map $`s\mapsto s^2+s`$, whose multiplicity at $`u`$ is $`1+\psi(u)`$. Set

```math
 b_0=1/k,\qquad t=d/(1+d),\qquad z_0=k/(m+k).
```

As $`h,d,m`$ vary here, the resulting parameters run bijectively over $`b_0,t,z_0\in U`$ with $`t(1+b_0)=c b_0(1+t)`$. Now $`d B^2/A=d(1+d)^2/z_0`$, giving $`\chi(t/z_0)`$. Also

```math
 \frac{AC}{B^2}
 =\frac{k^2}{m^2(k+m)}+\frac{kd}{(k+m)(1+d)}
 =b_0\frac{z_0^3}{(1+z_0)^2}+tz_0 .
```

Thus the remaining contribution is $`g V_c`$.

Finally remove the added zero coordinates. In the interchanged case either both vanish or neither does. When both vanish the character is zero. In the split case the two choices of which one vanishes cancel the half. Taking $`X_1=0`$ gives $`X_2=(1+d)/(1+b)`$ for $`b\ne1`$. If $`b=1`$ we need $`d=1`$ and the character is zero. The surplus is therefore

```math
 \sum_{b,d\in U}\chi\left(d(1+d)\frac{1+bd}{1+b}\right)
 =-J(\chi,\chi)-J(\bar\chi,\chi)=1-g.
```

For fixed $`d\in U`$ the fraction covers $`K\setminus\{1,d\}`$ once. Subtraction proves the formula for $`D_c`$. Inserting the three evaluations into $`L_c=L_c^0-D_c-2E_c`$ proves the pointwise identity.
