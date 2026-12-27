# A cubic obstruction in characteristic three

Let $`F=\mathbb F_q`$ with $`q=3^m`$, $`m\ge2`$, and let $`B_y:F\to F`$ be additive maps, one for each $`y\in F`$, otherwise arbitrary.

**Proposition.** The graph with equations $`u+s=xy`$, $`v+t=xy^2`$, $`z+r=yx^2+B_y(x)`$ contains a simple eight-cycle.

This is used for the smallest digit sum in [the two leading exponents](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/ternary/START.md). Assume there is no simple eight-cycle and put $`g_y(x)=yx^2+B_y(x)`$.

## Paths between two directions

Fix distinct directions $`y,z`$. Start at a line of direction $`y`$. For a third direction $`w\notin\{y,z\}`$ use two successive line-to-line steps with intermediate line of direction $`w`$ and final line of direction $`z`$. Choose the first point coordinates

```math
x=\frac T{y-w},\qquad x'=\frac T{z-w},\qquad
T\in F^\times .
```

These are distinct. In the second and third line coordinates the total changes are

```math
(w-y)x+(z-w)x'=0,\qquad
(w^2-y^2)x+(z^2-w^2)x'=(z-y)T .
```

The negative of the last-coordinate change is

```math
(g_y-g_w)(x)-(g_z-g_w)(x')
=A_w T^2+L_w(T),\qquad
A_w=\frac1{y-w}-\frac1{z-w},
```

where

```math
L_w(T)=B_y\left(\frac T{y-w}\right)-B_w\left(\frac T{y-w}\right)
       -B_z\left(\frac T{z-w}\right)+B_w\left(\frac T{z-w}\right).
```

For fixed $`T`$ the $`q-2`$ values must be distinct. Indeed two paths with the same endpoint have four different line directions. The first points of these paths have different first coordinates, as do the second points. A first point cannot coincide with a second point from the other path, since that would give a point incident with the initial and final lines. Their equal second coordinate would force its first coordinate to be zero, which is impossible. Thus a collision gives a simple eight-cycle.


Any $`q-2`$ distinct values $`X_w`$ in $`F`$ satisfy $`h_3=0`$, where $`h_3`$ is the third complete homogeneous symmetric polynomial, the coefficient of $`S^3`$ in $`\prod_w(1-X_wS)^{-1}`$. Indeed if the missing values are $`a,b`$, this product is $`(1-aS)(1-bS)/(1-S^{q-1})`$, and $`q-1\gt3`$. We apply this to the values just found, for each pair $`y\ne z`$. It holds also at $`T=0`$, where all values are zero. Write $`B_y(X)=\sum_{j=0}^{m-1}b_j(y)X^{3^j}`$. The powers form a basis of the additive maps over $`F`$ by independence and dimension.

## Extracting the linear part of the perturbation

Write $`D(A;R)=[X Y^2]h_3(XA+YR)`$ for lists $`A,R`$. Average the vanishing identity at $`T`$ and $`-T`$ to obtain

```math
h_3(A)T^6+T^2D(A;L(T))=0.
\tag{1}
```

This is a polynomial identity since its degree is at most $`\max(6,2+2q/3)\lt q`$. Put $`b(y)=b_0(y)`$, represented by a polynomial of degree at most $`q-1`$. The coefficient of $`T^4`$ in (1) gives

```math
D(A;R)=0,\qquad R_w=\frac{b(y)-b(w)}{y-w}-\frac{b(z)-b(w)}{z-w}.
\tag{2}
```

We show that (2) forces $`\deg b\le2`$. Suppose the degree is $`N\ge3`$ and normalize the leading coefficient to one. Put $`d=N-2`$ and $`r=z-y`$. Divide $`R_w`$ by $`y-z`$ to form the second divided difference $`P(w)`$. It is polynomial in $`y,z,w`$ with top homogeneous part

```math
P_d(w)=\sum_{i+j+k=d} y^i z^j w^k.
```

Also put $`C_w=-r A_w`$. With $`v=(w-y)/r`$ this is $`1/(v(1-v))`$. We now have $`D(C;P)=0`$. Write $`S(U)=\sum_{w\ne y,z}U_w`$. Expanding the complete homogeneous polynomial gives, in particular without division by three,

```math
2D(C;P)=S(C)S(P)^2+2S(CP)S(P)+S(C)S(P^2)+2S(CP^2).
\tag{3}
```

Indeed differentiating the generating product one factor at a time gives $`D(C;P)=S(C)h_2(P)+S(CP)h_1(P)+S(CP^2)`$. Now use $`2h_2(P)=S(P)^2+S(P^2)`$.

## The highest total degree

Here $`S(C)=-2`$. For any polynomial $`U(w)`$ of total degree at most $`D_0`$ including $`y,z`$, we have

```math
\begin{aligned}
S(U)&=-U(y)-U(z)+\text{terms of total degree at most }D_0-(q-1),
\\ S(CU)&=-U(y)-U(z)-rU'(y)+rU'(z)
       +\text{terms of total degree at most }D_0-(q-1).
\end{aligned}
```

Primes denote derivatives in $`w`$. Indeed a sum over the full field kills the constant in $`w`$ as well as every power except positive multiples of $`q-1`$. For the second line, use $`C_w=r/(w-y)+r/(z-w)`$. In the first summand subtract $`U(y)`$ from the numerator and divide out $`w-y`$. Summing the resulting polynomial over the full field gives only lower terms. Removing the two endpoints gives $`-rU'(y)-U(z)+U(y)`$, and the constant numerator contributes $`-U(y)`$. The other summand is symmetric. These formulas represent both sums by polynomials in $`y,z`$ whenever $`y\ne z`$. Their diagonal values are immaterial.

Since $`\deg_w P\le q-3`$, $`S(P)=-P(y)-P(z)`$ exactly. Substitution in (3) shows that the polynomial representing $`D(C;P)`$ has total degree at most $`2d`$, with term of degree $`2d`$ equal to

```math
r\big(P_d(z)-P_d(y)\big)\big(P_d'(y)+P_d'(z)\big).
\tag{4}
```

Multiply the polynomial representing $`D(C;P)`$ by $`r`$. The resulting polynomial vanishes on all of $`F^2`$, including the diagonal.

## A coefficient that survives reduction

We need a monomial in $`r`$ times (4) with both individual degrees below $`q`$. Set $`y=X,z=1`$ in (4), so $`r=1-X`$. The two factors apart from $`r`$ are

```math
U(X)=\sum_{i=0}^d (d-2i)X^i,\qquad
V(X)=\sum_{i=0}^{d-1}\left(\binom{i+2}{2}+\binom{d+1-i}{2}\right)X^i.
```

In characteristic three the first coefficient in $`V`$ inside the parentheses is one exactly for $`i\equiv0`$ modulo three, and the second exactly for $`i\equiv d-1`$. Define $`J_k=1+X^3+\cdots+X^{3k}`$. Directly,

```math
\begin{array}{c|c}
d & (1-X)U(X)V(X)\\ \hline
3k & (X+X^2+2X^3+X^4+X^5)J_{k-1}^2
\\ 3k+1 & -(1-X)^2J_k^2
\\ 3k+2 & -(1-X^2)^2J_k^2
\end{array}
```

The first row has $`k\ge1`$. To see the effect of the extra factor $`1-X`$, let $`c_i`$ denote the coefficient in the table. For $`d=3k`$, $`c_d=2k`$ and $`c_{d-1}=2k-1`$. For $`d=3k+1`$, $`c_{d-1}=-(k+1)`$ and $`c_{d-2}=-k`$. For $`d=3k+2`$, $`c_d=-(k+1)`$ and $`c_{d-1}=-k`$. In all cases there is a nonzero coefficient of $`(1-X)^2UV`$ at $`d`$ or $`d-1`$. The corresponding monomial of total degree $`2d+1`$ has individual degrees at most $`d+2\le q-1`$.

Reduction by $`y^q=y`$ and $`z^q=z`$ lowers total degree whenever it changes a monomial. Thus this top-degree term cannot cancel, contradicting vanishing on $`F^2`$. This proves $`\deg b\le2`$.

## Finishing the obstruction

For a quadratic or lower $`b`$, the coefficient of $`T`$ in $`L_w(T)`$ is independent of $`w`$. Subtract this common linear term from every entry of the list. Distinctness is unchanged, so (1) still holds with each new $`L_w(T)`$ divisible by $`T^3`$. The coefficient of $`T^6`$ now forces $`h_3(A)=0`$.

In fact $`h_3(C)=-2`$ also in characteristic three. To avoid dividing by six, put $`U`$ for a formal variable and take $`h`$ with $`h(1-h)=U`$ and $`h(0)=0`$ in $`F[[U]]`$, determined recursively by $`h=U+h^2`$. Then

```math
\begin{aligned}
\prod_{v\ne0,1}\left(1-\frac{U}{v(1-v)}\right)
 &=\prod_{v\ne0,1}(1-h/v)^2
 \\ &=\left(\frac{1-h^{q-1}}{1-h}\right)^2.
\end{aligned}
```

The reciprocal through degree three is $`(1-h)^2=1-2U-U^2-2U^3+O(U^4)`$. This proves the claimed nonzero value, contradicting $`C=-r A`$. The proof is complete.
