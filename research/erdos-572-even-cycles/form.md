# Quadratic forms over the prime field

We work with the graph on two copies of $`F^4`$, $`F=\mathbb F_q`$, $`q=p^m`$, in which points $`(x,u,v,z)`$ and lines $`(y,s,t,r)`$ satisfy

```math
u+s=xy,\qquad v+t=xy^2,\qquad z+r=g_y(x).
```

[Hughes](https://doi.org/10.5281/zenodo.25618738) proved that over prime fields of order at least five, every choice of $`g`$ gives an eight-cycle. The unrestricted problem over proper odd extensions is open. We allow arbitrary extension degree but restrict the quadratic coefficients. This gives a partial result toward [the lift question](https://www.combinatorics.org/ojs/index.php/eljc/article/download/ds28/pdf/#page=15) related to [Erdős problem 572](https://www.erdosproblems.com/572).

**Theorem.** Let $`p\ge5`$ and $`D=\lfloor(p+1)/3\rfloor`$. Suppose

```math
g_y(x)=f(x)+c_y+B_y(x)+
  \sum_{0\le i\le j<m} a_{ij}(y)x^{P_i+P_j},\qquad P_i=p^i,
```

where $`B_y`$ is any additive map, $`f,c`$ are arbitrary, and each $`a_{ij}`$ has degree at most $`D`$ in prime-field coordinates. Then the graph contains a simple eight-cycle.

In particular this covers every quadratic form in the point coordinate over the prime field whose coefficients are themselves quadratic or lower in the line direction over the prime field. The previous [scalar-column theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/odd.md) allows completely arbitrary dependence on the direction in the single coefficient $`a_{00}`$ when no other quadratic terms occur.

A reduced polynomial in $`Y`$ has degree at most $`D`$ in prime-field coordinates exactly when all exponents have base-$`p`$ digit sum at most $`D`$. Indeed the powers $`Y^{P_i}`$ form a basis over $`F`$ of the additive functions by degree and dimension. Expand products of these linear forms in either basis. There is no carry in products of at most $`D<p`$ factors.

## A missing permutation

Absorb $`f,c`$ into the last point and line coordinates. Suppose there is no eight-cycle. A step of size $`b`$ along a line of direction $`y`$ moves the point by $`b(1,y,y^2)`$ in its first three coordinates, and by $`g_y(x+b)-g_y(x)`$ in its last. Any closed word with four nonzero steps and different directions at cyclically consecutive steps gives a simple eight-cycle. Opposite points would otherwise give a two-step return in independent directions. If opposite lines agreed, the intervening step would join two distinct points on the common line in a different direction, also impossible.

Fix $`M\in F`$ and $`T\ne0`$. Starting at first coordinate $`u`$, use the directions $`a=M+d/2,\ b=M-d/2`$ and step sizes $`T/d,-T/d`$, for $`d\ne0`$. The displacement in the first three coordinates is $`(0,T,2MT)`$. The last displacement is

```math
K_d(u)=(g_a-g_b)(u+T/d)-(g_a-g_b)(u).
```

These $`q-1`$ values are distinct for fixed $`u`$, since a collision gives a closed word as above by reversing the second path. For fixed $`d`$, $`K_d`$ is also a permutation of $`u`$. Indeed equality at $`u,u+c`$ with $`c\ne0`$ gives a closed word in alternating directions $`a,b,a,b`$ with steps $`T/d,c,-T/d,-c`$.

It follows by counting each output across all $`u,d`$ that the single missing value

```math
\mu(u)=-\sum_{d\ne0}K_d(u)
```

is a permutation of $`u`$. Each value occurs $`q-1`$ times and so is missing exactly once.

For a polynomial $`a`$ write $`a^{[k]}(M)=[R^k]a(M+R)`$, using the reduced representative of degree at most $`q-1`$. We claim that for every $`M`$ and every $`i\le j`$,

```math
a_{ij}^{[P_i]}(M)=a_{ij}^{[P_j]}(M)=0.
\tag{1}
```

This will contradict the permutation. The additive terms have increments independent of $`u`$. The terms depending on $`u`$ in the increment of $`x^{P_i+P_j}`$ are

```math
u^{P_i}(T/d)^{P_j}+u^{P_j}(T/d)^{P_i}.
```

In $`a_{ij}(M+d/2)-a_{ij}(M-d/2)`$ only positive powers of $`d`$ occur. Summation over $`d\ne0`$ against $`d^{-P_j}`$ leaves only the exponent $`P_j`$ because $`1\le P_j<q-1`$. Its coefficient vanishes by (1), and likewise for $`P_i`$. Thus $`\mu`$ would be constant.

## Keeping track of powers

We prove (1) with two families of paths. For a list of $`q-k`$ distinct values in $`F`$ the complete homogeneous symmetric polynomial $`h_{k+1}`$ vanishes if $`k+1<q-1`$. Indeed the reciprocal product $`\prod_v(1-vZ)^{-1}`$ for the list equals the product of the missing $`k`$ factors $`1-vZ`$ divided by $`1-Z^{q-1}`$. Take the coefficient of $`Z^{k+1}`$.

The two parameters $`R,T`$ below independently scale the directions about $`M`$ and the point coordinates about zero. With the common translation specified below, the last-coordinate polynomials vanish at $`R=0`$ or $`T=0`$. Thus the moment identities hold on all of $`F^2`$ and their reduced coefficients vanish. In each displacement an exponent of $`T`$ has digit sum two for a quadratic term and one for an additive term. Only quadratic terms can contribute to a coefficient of digit sum $`2s`$ in $`h_s`$. For such terms, each positive exponent of $`R`$ has digit sum at most $`D`$, since expansion at $`M`$ preserves the degree bound.

For $`s=2,3`$, a coefficient of $`R^{sP_i}`$ in these products can only arise by taking $`R^{P_i}`$ in each factor. To see this, reduction of positive exponents using $`R^q=R`$ is cyclic carrying in base $`p`$, replacing $`p`$ copies of $`P_\ell`$ by $`P_{\ell+1}`$ with indices modulo $`m`$. Each carry decreases the digit sum by $`p-1`$. Here $`sD<s+p-1`$, so no carry can lead to the required digit sum $`s`$. Each of the $`s`$ positive exponents must then consist of one copy of $`P_i`$. In applying this observation we use the total displacement, in which the constant term in $`R`$ cancels separately for each power of $`T`$.

## The diagonal terms

Choose $`h\in F^\times`$ with $`-h`$ nonsquare. Take point-to-point paths starting at first coordinate zero, with successive directions and step sizes

```math
M+Rw,\quad M-Rh/w,\qquad \tau T,\quad(1-\tau)T,\qquad
\tau=\frac{h}{w^2+h},\quad w\in F^\times .
```

For $`R,T\ne0`$ the steps are nonzero and the two directions distinct. The first three displacement coordinates are $`T(1,M,M^2+R^2h)`$. The initial directions are all different, as are the final ones. Thus the last displacements form a list of $`q-1`$ distinct values. Subtract $`g_M(T)`$ from every last displacement. This translation gives zero in each entry when $`R=0`$, and leaves $`q-1`$ distinct values when $`R,T\ne0`$. Their $`h_2`$ is zero.

Take the coefficient of $`R^{2P_i}T^{4P_i}`$. In $`T`$ the required digit sum four forces all four powers to be $`P_i`$, since $`p\ge5`$. In $`R`$ use the observation above. The coefficient is therefore

```math
\big(a_{ii}^{[P_i]}(M)\big)^2 h_2((V_w)_w)^{P_i},
\qquad V_w=w\tau^2-(h/w)(1-\tau^2)=-\frac{hw}{w^2+h}.
```

In fact $`h_2((V_w)_w)=h/16`$. The sum of the entries is zero by oddness. For $`b^2=-h`$ in the quadratic extension, $`b^q=-b`$. The logarithmic derivative of $`X^q-X`$ and its derivative give

```math
\sum_{w\in F}\frac1{w-b}=-\frac1{2b},\qquad
\sum_{w\in F}\frac1{(w-b)^2}=\frac1{4b^2}.
```

Apply these at $`b,-b`$ to the square of $`w/(w^2+h)=((w-b)^{-1}+(w+b)^{-1})/2`$. The cross product sums to $`\sum_w(w^2-b^2)^{-1}=-1/(2b^2)`$. Hence $`\sum_w V_w^2=-h^2/(8b^2)=h/8`$, and $`w=0`$ contributes zero. This proves (1) on the diagonal.

## The mixed terms

Fix $`i<j`$. For $`R,T\ne0`$, start at a line of direction $`M`$, go through a line of direction $`M+Rw`$ and finish at direction $`M+R`$. Use first point coordinates $`-T/w,T/(1-w)`$, with $`w\ne0,1`$. The net changes in the second and third line coordinates are $`0,R^2T`$. The negatives of the last changes are

```math
(g_M-g_{M+Rw})(-T/w)-(g_{M+R}-g_{M+Rw})(T/(1-w)).
```

There are $`q-2`$ distinct values. In a collision the four line directions would be distinct, as would be the two initial points and the two final points. A coincidence between an initial and a final point would put it on both outer lines, which have equal second coordinate and different directions. This would force first point coordinate zero, impossible. Thus a collision gives a simple eight-cycle.

For $`k\in\{i,j\}`$ take the coefficient of $`R^{3P_k}T^{3P_i+3P_j}`$ in the vanishing $`h_3`$. The $`T`$ exponent has digit sum six, so the three pairs of indices must give three copies of $`i`$ and three copies of $`j`$, without carries. Each $`R`$ exponent is $`P_k`$. Either all pairs are mixed or one of them is $`(k,k)`$. The latter contribution vanishes by the diagonal case. With $`\ell`$ the other index the remaining coefficient is

```math
-\big(a_{ij}^{[P_k]}(M)\big)^3 h_3((C_w)_w)^{P_\ell},
\qquad C_w=\frac1{w(1-w)}.
```

Indeed the coefficient of the mixed term in each displacement after extracting $`R^{P_k}T^{P_i+P_j}`$ is $`-a_{ij}^{[P_k]}(M)(w^{-P_\ell}+(1-w)^{-P_\ell})`$. The list satisfies $`h_3((C_w)_w)=-2`$, as computed in [the two missing values argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/odd.md). This is nonzero. We have now proved (1) and the contradiction to the missing permutation, completing the proof.
