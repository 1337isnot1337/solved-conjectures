# A candidate for the eight-band minimum

Let $`L_4`$ be the minimum of the largest of the eight half-unit lag averages on $`[-2,2]`$. The [four-band equality cases](four-bands.md) give the strict lower bound below. An explicit three-interval profile supplies the upper bound.
```math
\frac{11}{32}\lt L_4\le\frac{148-3\sqrt{11}}{392}=0.3521686878\ldots .
```
This brackets the eight-band relaxation. The Erdős constant is the limiting peak over all shifts and has stronger known numerical bounds. [Definition of the relaxation](lag-bands.md) · [Bounds ledger](https://teorth.github.io/optimizationproblems/constants/1b.html)

## The trial profile

For $`0\le b\le1/8`$ take the second color $`g`$ to be the indicator of two length-half intervals
```math
[1/2-b,1-b]\quad\text{and}\quad [1+b,3/2+b].
```
The complementary first color occupies the two ends and a central interval of length $`2b`$. Both colors are symmetric about 1, so their overlap $`C`$ is even. The four band averages at positive shifts, starting at zero, are
```math
P_0=1/4+2b-5b^2,\qquad P_1=1/2-3b+9b^2,\qquad
P_2=1/4+b-5b^2,\qquad P_3=b^2.
```

To compute them, write $`T(s)=(1/2-\lvert s\rvert)_+`$ and $`d=1/2+2b`$ for the distance between the two interval centers. For positive $`s`$,
```math
C(s)=\int_s^2 g(v)\,dv-2T(s)-T(s-d)-T(s+d).
```
The first term integrates the second color against the whole support of the first. The three tent terms subtract its autocorrelation. For the first half-unit band the average of the first term is $`1-b^2`$ and the average of the tents is $`1/2+(1/2-2b)^2`$. For the second band the two averages are $`1/2+(1/2-b)^2`$ and $`1/2-(1/2-2b)^2-4b^2`$. On the third band they are $`1/2-(1/2-b)^2`$ and $`4b^2`$. On the last band the remaining mass averages $`b^2`$ and the tents vanish. This gives the displayed polynomials.

Here $`P_0\ge P_2`$ and $`P_1>P_3`$. The first polynomial is increasing and the second decreasing on the stated range of $`b`$. The smallest maximum in this family is therefore their common value at
```math
14b^2-5b+1/4=0,\qquad b=(5-\sqrt{11})/28.
```
Substitution gives the announced upper bound. A search over finite grids and over moving interval endpoints suggested this family. The bound follows from the construction and exact integration. Optimality among arbitrary profiles is open. [Rational checks](check_bands.py)

## How two cells contribute to eight or more bands

For cell profiles $`f_i`$ on the unit phase interval write $`a_i=\int f_i`$, $`m_i=\int_0^1 u f_i(u)\,du`$ and
```math
X_{ij}=\int_{u\lt v} f_i(u)(1-f_j(v))\,du\,dv,\qquad
Y_{ij}=\int_{u\lt v}(1-f_i(u))f_j(v)\,du\,dv.
```
The phase triangle identities give
```math
Y_{ij}=a_j(1-a_i)-X_{ji},\qquad
X_{ij}-Y_{ij}=a_i-m_i-m_j.
```
For each $`k`$ set $`H_k=\sum_i X_{i,i+k}`$ and $`P_k=\sum_i a_i(1-a_{i+k})`$, including only pairs inside the support. Splitting according to the order of the two phases gives
```math
b_k/h=H_k+P_{k+1}-H_{k+1}.
```
The [exact two-cell range](two-cell-inequalities.md) describes the feasible pair $`(X_{ij},Y_{ij})`$ at fixed means for distinct cells. For a repeated cell $`X_{ii}=a_i-a_i^2/2-m_i`$ by symmetry of the product on the two triangles. Different pairs must use the same first moments and the same actual cell profiles. Determining which additional constraints on three or more cells force the eight-band lower bound is the next problem.

The [joint first-moment constraints](joint-cell-moments.md) give a six-row example where all isolated pairs and the moment equations pass, yet the resulting band values cannot occur. They give an exact convex constraint on the means-fixed data of a pair that also retains both individual moments.

The [uniform certificate](uniform-eight-bands.md) gives a lower bound of $`44/125`$ on the largest band average of any balanced measurable profile, allowing the four cell means to vary. The remaining gap to this construction is less than $`0.000169`$.
