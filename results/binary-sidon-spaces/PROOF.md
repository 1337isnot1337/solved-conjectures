# Binary Sidon spaces at half dimension

[Overview](README.md) · [Sources and verification](REVIEW.md) · [Exact checks](check.py)

**Theorem.** Let $`k\ge4`$ and let $`V`$ be any $`k`$-dimensional binary subspace of $`E=\mathbb F_{2^{2k}}`$. There exists $`t\in E\setminus\{0,1\}`$ with
```math
\dim_{\mathbb F_2}(V\cap tV)\ge2.
```

Thus there is no binary Sidon space of dimension $`k`$ at this ambient dimension. The threshold is exact. We give the cyclic code consequences and the small examples at the end.

## 1. The missing ratios

Write $`q=2^k`$, $`N=q^2-1`$ and $`V^*=V\setminus\{0\}`$. Assume to the contrary that the intersections have dimension at most one. Then each ratio $`v/w\ne1`$ of elements of $`V^*`$ occurs for exactly one ordered pair if it occurs at all. Indeed for a fixed ratio $`t`$, the possible numerators are precisely the nonzero elements of $`V\cap tV`$. Equivalently, a product of two nonzero elements of $`V`$ determines the unordered pair of factors, by cross multiplication. This is the binary Sidon space condition.

Define
```math
M=E^\times\setminus(V^*/V^*).
```
There are $`(q-1)(q-2)`$ represented ratios other than one. Consequently
```math
|M|=N-1-(q-1)(q-2)=3q-4.
```
The set $`M`$ is invariant under inversion and under addition of one. For the latter assertion, a represented ratio $`v/w\ne1`$ is taken to $`(v+w)/w`$, another represented ratio different from one. The complement within $`E\setminus\{0,1\}`$ is therefore preserved too.

For an integer $`j`$ put $`p_j=\sum_{m\in M}m^j`$ in $`E`$. We have
```math
p_{-j}=p_j,\qquad p_{j+N}=p_j,\qquad p_{2j}=p_j^2 .
```
For $`0<j<N`$ there is a strong restriction,
```math
p_j=0\quad\text{unless the binary expansion of }j\text{ has exactly }k\text{ ones}.
\tag{1}
```
Indeed the sum of the $`j`$-th powers over $`E^\times`$ is zero. The ratio one occurs $`q-1`$ times, which is odd, and the other represented ratios occur just once. In characteristic two this gives
```math
p_j=\left(\sum_{v\in V^*}v^j\right)
     \left(\sum_{v\in V^*}v^{N-j}\right).
```
In binary coordinates of $`V`$, the map $`v\mapsto v^j`$ is a product of as many linear forms as there are ones in $`j`$, by Frobenius. If there are fewer than $`k`$, each monomial omits a coordinate and sums to zero on the whole binary cube. We may include zero since the exponent is positive. The $`2k`$ bits of $`N-j`$ complement those of $`j`$, so one factor vanishes unless (1) holds.

## 2. A reciprocal polynomial with very few terms

Set
```math
F(X)=\prod_{m\in M}(X+m).
```
This square-free polynomial has degree $`3q-4`$. Its constant term is one by inversion, since inversion pairs up the members of $`M`$ with no fixed points. Hence $`F`$ is reciprocal, meaning $`X^{3q-4}F(1/X)=F(X)`$. Also $`F(1+X)=F(X)`$.

At zero the logarithmic derivative has formal expansion
```math
F'(X)/F(X)=\sum_{j\ge1}p_j X^{j-1},
```
using inversion. The first possible exponent is $`q-2`$ by (1). At infinity the expansion is $`\sum_{j\ge0}p_j X^{-j-1}`$, with $`p_0=0`$. Thus $`\deg F'\le (3q-4)-(q-1)-1=2q-4`$. Translation gives a zero of order at least $`q-2`$ at one as well as at zero. Since $`F'\ne0`$, we conclude
```math
F'=c X^{q-2}(1+X)^{q-2},\qquad c=p_{q-1}\ne0.
\tag{2}
```

Define the reciprocal polynomial $`J=(1+X)^2 F`$ of degree $`3q-2`$ and the series
```math
U=\sum_{j\ge0}\frac{p_{q-1+j}}c X^j .
```
By (2), $`JU=(1+X)^q=1+X^q`$.

We compute modulo $`X^{2q}`$. From (1),
```math
U\equiv1+B+C,\qquad
B=\sum_{i=0}^{k-1} b_i X^{q-2^i},\qquad
C=\sum_{i=0}^{k-1} d_i X^{2q-2^i}.
```
Indeed between $`q`$ and $`2q-1`$ an exponent of weight $`k`$ must be $`2q-1-2^i`$ with $`0\le i<k`$. Between $`2q`$ and $`3q-2`$ the possibilities are $`3q-1-2^i`$ for the same indices. In particular
```math
b_i=p_{2q-1-2^i}/c,\qquad b_0=c.
```
The orders of $`B,C`$ are at least $`q/2,3q/2`$, respectively. Expanding the inverse series yields
```math
J\equiv 1+B+(X^q+B^2)(1+B)+C\pmod{X^{2q}}.
\tag{3}
```

Below degree $`q`$, (3) is just $`1+B`$. In the middle range from $`q`$ through $`2q-2`$ the coefficient at $`q`$ is $`a=1+b_{k-1}^2`$. Every other possible term there has degree at least $`3q/2`$. This follows for $`B^2`$ because squaring doubles each exponent separately and the second smallest possible exponent of $`B`$ is $`3q/4`$. But reciprocity reflects the middle range into itself, and a degree at least $`3q/2`$ there is reflected to at most $`3q/2-2`$. Only the two endpoints can survive, both with coefficient $`a`$. All degrees above that middle range are determined by those below it.

Multiplying by $`X^2`$, we have proved the polynomial identity
```math
\begin{aligned}
G(X)&=X^2(1+X)^2F(X)
\\ &= X^2+X^{3q}+a(X^{q+2}+X^{2q})
\\ &\quad+\sum_{i=0}^{k-1}b_i
   \big(X^{q+2-2^i}+X^{2q+2^i}\big).
\end{aligned}
\tag{4}
```

## 3. Translation removes the intermediate terms

Write $`\Delta R=R(X+1)+R(X)`$. We have $`\Delta G=0`$. For every index $`2\le i\le k-2`$ the leading term of $`\Delta X^{q+2-2^i}`$ is $`X^{q-2^i}`$ with coefficient one. The exponent of the monomial before differencing is twice an odd integer, so this follows by squaring the difference at half the exponent.

Take the indices in increasing order. The indicated degrees decrease strictly and lie strictly between $`q/2`$ and $`q`$. All terms of (4) other than these low members of the indexed pairs have differences supported outside that open interval. Indeed a monomial of exponent $`2^r+2^s`$ has difference $`X^{2^r}+X^{2^s}+1`$ and a power of two gives a constant. The low members for $`i=0,1,k-1`$ also have this property. Reading leading coefficients successively therefore gives
```math
b_i=0 \qquad (2\le i\le k-2).
```
With $`b=b_{k-1}`$ and $`d=b_1`$, the polynomial now reads
```math
\begin{aligned}
G(X)={}&X^2+X^{3q}+c(X^{q+1}+X^{2q+1})
       \\ &+d(X^q+X^{2q+2})+b(X^{q/2+2}+X^{2q+q/2})
       \\ &+a(X^{q+2}+X^{2q}).
\end{aligned}
\tag{5}
```
The coefficients at $`X^q`$ and $`X^{2q}`$ in $`\Delta G`$ give
```math
1+c+a=0,\qquad 1+c+d+b=0.
```
Since $`a=1+b^2`$, we obtain $`b^2=c\ne0`$. Also $`c^q=p_{q^2-q}=p_{q-1}=c`$. Thus $`a,b,c,d`$ all lie in $`\mathbb F_q`$, using uniqueness of the square root.

We will need $`d\ne0`$. The congruence
```math
(2q-3)q/2 \equiv -(3q/2-1)\pmod N
```
gives
```math
(dc)^{q/2}=p_{2q-3}^{q/2}=p_{3q/2-1}=bc\ne0.
\tag{6}
```

## 4. Too many zeros for a ten-row determinant

Set
```math
\begin{aligned}
T(x,y)={}&x^4+y^6+c(x^2y^2+x^2y^4)
         \\ &+d(y^2+x^4y^4)+b(x^4y+y^5)+a(x^4y^2+y^4).
\end{aligned}
```
For $`x\in E`$ and $`y=x^q`$, (5) gives $`T(x,y)=G(x^2)`$. Raising to the $`q`$-th power exchanges $`x,y`$ and fixes the coefficients. Hence whenever $`x^2`$ is a root of $`G`$ in $`E`$, both $`T(x,y)`$ and $`T(y,x)`$ vanish.

Form a matrix with columns indexed by $`1,y,\ldots,y^9`$. Its rows are the coefficient vectors in $`y`$ of
```math
y^j T(x,y)\quad (0\le j<4),\qquad
y^j T(y,x)\quad (0\le j<6).
```
Let $`R(x)`$ be the determinant. A common zero makes the column vector of powers of $`y`$ a nonzero null vector, so $`R(x)=0`$.

We show $`R`$ has degree exactly 48 and leading coefficient $`d^6`$. The two row types have the following coefficients, before the shifts.

| power of $`y`$ | $`T(x,y)`$ | $`T(y,x)`$ |
| --- | --- | --- |
| 0 | $`x^4`$ | $`x^6+d x^2+b x^5+a x^4`$ |
| 1 | $`b x^4`$ | $`0`$ |
| 2 | $`c x^2+d+a x^4`$ | $`c x^2+c x^4`$ |
| 3 | $`0`$ | $`0`$ |
| 4 | $`c x^2+d x^4+a`$ | $`1+d x^4+b x+a x^2`$ |
| 5 | $`b`$ | $`0`$ |
| 6 | $`1`$ | $`0`$ |

The crude sum of row degree bounds in $`x`$ is $`4\cdot4+6\cdot6=52`$. Columns 8 and 9, numbering from zero, each cost at least two degrees. A first-type row reaching either column uses a constant coefficient in $`x`$ and loses four. A second-type row reaching either column uses its $`y^4`$ coefficient and loses two. Thus the degree is at most 48.

Equality requires the second-type rows shifted by four and five to use the $`y^4`$ coefficients in columns 8 and 9. The other four second-type rows must use the $`y^0`$ coefficient, the only one with degree six. This fills columns 0 through 3. In the first-type rows only powers through $`y^4`$ can give degree four. To fill columns 4 through 7 they must all use $`y^4`$, starting with the unshifted row. The unique top product has coefficient $`d^6\ne0`$ by (6).

Furthermore both columns 0 and 1 are divisible by $`x^2`$. Hence $`x^4`$ divides $`R`$ and $`R`$ has at most $`48-4+1=45`$ distinct roots. But $`G`$ vanishes at every member of $`M`$ as well as zero and one. Squaring permutes $`E`$, so we have at least
```math
|M|+2=3q-2\ge46
```
distinct roots of $`R`$. This contradiction proves the theorem.

## 5. Exact consequences for cyclic codes

A binary cyclic code of $`k`$-spaces in $`E`$ is a nonempty collection closed under all nonzero field scalars, equivalently under multiplication by a primitive element. The subspace distance between $`U,W`$ is $`2k-2\dim(U\cap W)`$. A full-length orbit has $`2^{2k}-1`$ members.

**Maximum size at distance at least $`2k-2`$.** For $`k\ge4`$ this size is exactly $`2^k+1`$, and the only such code is the spread consisting of all scalar copies of $`\mathbb F_q`$.

Indeed a full-length orbit is impossible at this distance by the theorem. For any member $`V`$, its scalar stabilizer with zero adjoined is a field. It is the set of all scalars $`t`$ with $`tV\subseteq V`$, closed under addition and multiplication, and every nonzero such scalar gives equality by cardinality. Its order is $`2^e`$ with $`e>1`$, and $`e`$ divides $`k`$ since $`V`$ is a vector space over it. Every pair of distinct scalar translates of $`V`$ intersects in dimension at most one, necessarily zero since the dimension is a multiple of $`e`$. Thus
```math
\frac{2^{2k}-1}{2^e-1}(2^k-1)\le 2^{2k}-1.
```
This forces $`e=k`$. Hence $`V`$ is a scalar copy of the unique subfield of order $`q`$. All such copies make up one orbit, and their nonzero elements partition $`E^\times`$.

**Maximum distance for a full-length orbit.** For $`k\ge4`$ this is exactly $`2k-4`$. Our theorem gives the upper bound. The matching construction is known, see [Castello, Gluesing-Luerssen, Polverino and Zullo, Proposition 6.6](https://arxiv.org/pdf/2501.03802#page=15). For completeness, take $`\gamma\in E\setminus\mathbb F_q`$ and use their case
```math
V=\{u+\gamma u^2:u\in\mathbb F_q\}.
```
Writing $`\gamma^2=A+B\gamma`$ over $`\mathbb F_q`$ gives $`A\ne0`$. For $`t=r+s\gamma\ne0,1`$, membership of $`t(u+\gamma u^2)`$ in $`V`$ requires
```math
(r u+s A u^2)^2=s u+(r+s B)u^2.
```
This is a nonzero polynomial condition of degree at most four, using the linear coefficient if $`s\ne0`$ and $`r^2\ne r`$ otherwise. There are at most four solutions. The intersections have dimension at most two and the stabilizer is trivial.

**Small dimensions.** The existence side for $`k=2,3`$ was already known. Here are concrete boundary checks. For $`k=2`$ take the binary span of $`1,\alpha`$ where $`\alpha^4=\alpha+1`$. For $`k=3`$ take the span of $`1,\alpha,\alpha^4`$ where $`\alpha^6=\alpha+1`$. The two polynomials are primitive. This can be checked by multiplying by the residue class of $`X`$ until all nonzero binary polynomials of smaller degree have appeared. The nonzero elements of the two spans have exponents
```math
\{0,1,4\}\pmod{15},\qquad
\{0,1,4,6,16,24,33\}\pmod{63},
```
respectively. The distinct ordered nonzero differences number 6 and 42, as required. The one-dimensional case is immediate. The [verifier](check.py) includes these calculations.
