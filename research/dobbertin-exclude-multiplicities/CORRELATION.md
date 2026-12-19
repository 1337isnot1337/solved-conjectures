# The final correlation

[Transfer and notation](TRANSFER.md) · [Pairing roots](PAIRING.md)

We prove $`\sum_{c\ne0}N_c V_c=q+1`$ over $`K=\mathbb F_q`$, $`q=4^h`$. As in the transfer, $`g=-(-2)^h`$, $`U=K\setminus\{0,1\}`$ and

```math
 \begin{aligned}
 R(z)&=z^3/(1+z)^2,\qquad
 T(x)=\sum_y\chi\left(\frac{y(y+1)}{y+x}\right),
 \\ V_c&=\sum_{\substack{b,t,z\in U\\t(1+b)=c b(1+t)}}
       \chi(t/z)\psi(tz+bR(z)).
 \end{aligned}
```

We use [Sections 1 and 2](TRANSFER.md#1-a-common-character-sum) for the transforms of $`T`$. Two identities used repeatedly are

```math
 R(z)+z=a^2+a,\quad a=z/(1+z),\qquad
 \psi(R(z))=\psi(z).
```

## 1. Extending the domain

At $`c=1`$ we have $`b=t`$. Substitution of $`a`$ for $`z`$ gives

```math
 V_1=\sum_{t\in U}\chi(t)T(t)=1-g.
```

Summing over every $`c\ne0`$ makes $`b,t`$ independent, so

```math
 \sum_{c\ne0}V_c
 =\sum_{z\in U}\bar\chi(z)(-1-\psi(z))(g\bar\chi(z)-\psi(z))
 =(1-g)(g-2).
```

For $`b\ne t`$ put $`A(b,t)=T(t(1+b)/(b+t))`$ and set $`A(t,t)=0`$. The sum to evaluate is

```math
 V=\sum_{z\in U}\bar\chi(z)
     \sum_{b,t\in K}\chi(t)\psi(tz+bR(z)) A(b,t).
```

Restricting $`b,t`$ to $`U`$ gives $`\sum_{c\in U} A_c V_c`$, since $`t(1+b)/(b+t)=c/(1+c)`$. The added nonzero contributions all have $`A(b,t)=-1`$. For $`b=0,\ t\in U`$, for $`b=1,\ t\in U`$, and for $`t=1,\ b\ne1`$, respectively, the totals are

```math
 \begin{aligned}
 -\sum_{z\in U}\bar\chi(z)(g\bar\chi(z)-\psi(z))&=2g-1,
 \\ -\sum_{z\in U}\bar\chi(z)\psi(z)(g\bar\chi(z)-\psi(z))&=-q+g-1,
 \\ \sum_{z\in U}\bar\chi(z)\psi(z)\psi(R(z))&=-1.
 \end{aligned}
```

We shall prove $`V=q(g-2)^2`$. This suffices, since $`N_1=1`$ and $`N_c=q+1+A_c`$ otherwise. In detail,

```math
 \begin{aligned}
 \sum_{c\ne0} N_cV_c
 &=1-g+(q+1)(-q+4g-3)+V+q-3g+3
 \\ &=q+1.
 \end{aligned}
```

## 2. A Fourier transform in two variables

Put $`H(y)=\chi(y(y+1))`$ and $`D(X,Y)=\chi((X+Y)/(XY))`$, zero when $`XY=0`$. Then

```math
 A(b,t)=\chi(b+t)+\sum_{y\in K} H(y)D(b+y,t+y)
 -q\,\mathbf1_{\{b,t\}=\{0,1\}} .
```

For $`b,t\in U`$ distinct, substitute $`u=y(1+b)/(y+b)`$ in the sum defining $`T`$, on the projective line with the value at infinity set to zero. The new term at infinity is $`\chi(b+t)`$. When $`b=t`$ both sides vanish. For the boundary, the formula is symmetric since interchanging $`b,t`$ changes the argument of $`T`$ by one. At $`b=0,\ t\in U`$ the finite sum reduces to the character of $`t(y+1)/(y+t)`$ with $`y=0`$ omitted. Its sum is $`-\chi(t)-1`$. At $`b=1,\ t\in U`$ use $`(1+t)y/(y+t)`$ with $`y=1`$ omitted, giving $`-\chi(1+t)-1`$. At $`b=0,t=1`$ the finite sum is $`q-2`$, giving the indicated correction.

Write $`r=R(z)`$. In $`V`$ the term $`\chi(b+t)`$ contributes

```math
 q\sum_{z\in U}\bar\chi(zr(r+z))=q\sum_{z\in U}\chi(z(1+z))=qg
```

by the variables $`b+t,t`$ and the two cubic Gauss sums. The correction contributes $`-q(g-1)`$.

Use the double Fourier transform with kernel $`\psi(rX+sY)`$. For $`r\ne0`$ one has

```math
 \widehat D(r,s)=
 \begin{cases}
 g\chi(r+s)T(r/(r+s)) & r\ne s,
 \\ q\chi(r) & r=s .
 \end{cases}
```

Indeed $`Y=vX`$ gives $`g\sum_{v\ne0}\chi((1+v)(r+sv)/v)`$. For $`s\ne0,r\ne s`$ put $`v=1+(1+r/s)u`$ and use translation invariance of $`T`$. For $`s=0`$ the sum before multiplication by $`g`$ is $`-\chi(r)`$. For $`r=s`$ it is $`\chi(r)J(\bar\chi,\bar\chi)`$.

Expand $`\chi(t)=g^{-1}\sum_l\bar\chi(l)\psi(lt)`$ in the convolution term of $`V`$. Translation by $`y`$ in both variables gives this contribution as

```math
 \frac1g\sum_{z\in U,l\in K}
 \bar\chi(zl)\widehat H(r+s)\widehat D(r,s),\qquad s=z+l .
```

At $`r=s`$, use $`\widehat H(0)=g`$ and $`r=z^2(r+z)`$. The contribution is $`q\sum_{z\in U}\chi(z)=-q`$, exactly cancelling the two terms outside the convolution.

For the rest, use $`\widehat H(r+s)=g\sum_{v^2+v=r+s}\chi(v)`$. Write $`h_u=u^2+u`$. Since $`r+z=h_a`$ and $`r=z^2 h_a`$, we obtain

```math
 \frac Vg=
 \sum_{a,v\in U}\bar\chi\left(
 \frac{a}{1+a}\frac{v}{1+v}(h_a+h_v)\right)
 T\left(\frac{a^2 h_a}{(1+a)^2 h_v}\right).
```

Here $`l=h_a+h_v`$ and $`\chi(v)\chi(h_v)=\bar\chi(v/(1+v))`$.

## 3. Three coordinates with sum one

Set

```math
 X=(1+a)/a,\qquad Y=v/a,\qquad Z=(1+v)/a,\qquad
 P=XYZ,\qquad \Delta=(1+X)(1+Y)(1+Z).
```

The coordinates are nonzero with sum one and $`X\ne1`$. Conversely recover $`a=1/(1+X)`$ and $`v=aY`$. We may include $`X=1`$ with zero weight. Since $`\Delta=(h_a+h_v)/a^3`$ and cubes are invisible to $`\chi`$, the sum becomes

```math
 \frac Vg=\sum_{\substack{X,Y,Z\ne0\\X+Y+Z=1}}
 \chi(PY/\Delta)\,T(1/P).
```

Fix $`P=p^2\ne0`$ and $`Y\in U`$. The two other coordinates have sum $`1+Y`$ and product $`P/Y`$. Put

```math
 w=\frac{Y+p}{Y(1+Y)}.
```

Their number of orderings is $`1+\psi(P/(Y(1+Y)^2))=1+\psi(pw)`$. In fact the two exponents differ by $`j^2+j`$ with $`j=p/(1+Y)`$. Also $`\Delta=(1+Y)(P+Y^2)/Y`$, so $`\chi(PY/\Delta)=\chi(p^2 w)`$ since the ratio is a cube when nonzero. This remains true at $`Y=p`$ under our zero convention.

The part with weight one in the number of orderings gives

```math
 \sum_{P\ne0}\chi(P) T(P) T(1/P)=1-(g-1)^2,
```

since $`\sum_{Y\in U}\chi(w)=\overline{T(p)}=T(P)`$.

For the part with the sign, count the preimages of $`w\ne0`$. The equation is $`wY^2+(1+w)Y+p=0`$. At $`w=1`$ there is one root, otherwise there are $`1+\psi(pw/(1+w)^2)`$. Zero is never a root. When $`p=1`$, one is a root for every $`w`$ and must be discarded, including for $`w=1`$. Therefore

```math
 \sum_{Y\in U}\chi(p^2 w)\psi(pw)
 =g\chi(p)+\bar\chi(p)\sum_{w\in U}\chi(w)\psi(pR(w))
 -g\,\mathbf1_{p=1}.
```

Multiplying by $`T(1/P)=T(1/p)`$ and summing gives $`-q+B+g`$, where

```math
 B=\sum_{p\ne0,w\in U}\bar\chi(p)\chi(w)\psi(pR(w))T(1/p).
```

We used $`M(\bar\chi)=-g`$ and $`T(1)=-1`$.

## 4. The singular cubic

By multiplicative inversion $`T(1/p)`$ is the average over the $`q-1`$ characters $`\lambda`$ of $`M(\lambda)\lambda(p)`$. Summing over $`p`$ and then $`w`$ shows $`B`$ is the average of

```math
 F(\lambda)=M(\lambda)\mathcal G(\lambda\bar\chi)
 J(\chi\bar\lambda^3,\lambda^2\chi).
```

Except at $`1,\chi,\bar\chi`$ this equals

```math
 F_0(\lambda)=\mathcal G(\lambda)^2
             \mathcal G(\lambda\bar\chi)\mathcal G(\chi\bar\lambda^3).
```

Indeed use the formula for $`M`$ from the transfer. The product of the two characters in the Jacobi sum is $`\overline{\lambda\chi}`$ and $`\mathcal G(\lambda^2\chi)=\mathcal G(\lambda\bar\chi)`$. This calculation works even if $`\chi\bar\lambda^3=1`$. The three exceptional evaluations are

```math
 \begin{array}{c|rrr}
 \lambda & 1&\chi&\bar\chi\\ \hline
 F(\lambda)&q&-g&q
 \\ F_0(\lambda)&q&-qg&q^2
 \end{array}
```

so the average correction is $`g-q`$.

Expand the four Gauss sums in $`F_0`$ with respective variables $`x,y,w,z`$. Averaging forces $`xyw=z^3`$. Set $`x=zu,\ y=zv,\ w=z/(uv)`$. The remaining character is $`\chi(uv)`$. Summing $`z\ne0`$ gives $`q`$ times the indicator of $`1+u+v+1/(uv)=0`$, minus one. The constant sums to zero. Thus the average of $`F_0`$ is

```math
 q\sum_{\substack{u,v\ne0\\u+v+1/(uv)=1}}\chi(uv)=q(g-1).
```

For the last equality fix $`t=uv`$. At $`t=1`$ only $`u=v=1`$ occurs. Else the sum $`u+v=1+1/t`$ gives $`1+\psi(t^3/(1+t)^2)=1+\psi(t)`$ orderings. The constant counts sum to zero against $`\chi(t)`$ and the signs give $`g-1`$.

We have proved $`B=q(g-1)+g-q`$. Adding the parts from Section 3 yields

```math
 V/g=1-(g-1)^2-q+B+g=g(g-2)^2.
```

This gives $`V=q(g-2)^2`$, completing the required correlation.
