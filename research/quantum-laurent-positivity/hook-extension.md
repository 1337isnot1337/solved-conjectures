# A finite comparison for fixed multiplicities

We continue the [hook-length argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/hooks.md) in the [quantum Laurent positivity question](https://github.com/1337isnot1337/solved-conjectures/issues/3042), with the same hypotheses and notation. We use both sign twists. The objective is positivity of $`RW`$ at either common width $`p=2,3`$. A single sign twist or no twists is covered by the current algebra argument and cyclic quotient.

## Reflection

The output $`W`$ is unchanged by either of
```math
 (A,B)\longmapsto(3kB-A,B),\qquad
 (A,B)\longmapsto(A,2kA-B)                               \tag{1}
```
when the new entries are positive. If one is nonpositive then $`W=0`$.

Here is a direct check of this familiar rank-two rule in our conventions. Denote the two torus generators by $`X=Z_{1,0},Y=Z_{0,1}`$ with $`XY=w^{2k}YX`$ and $`w=v^p`$. Write $`E_X,E_Y`$ for the incoming factors of type one on the alphabets $`[2]_v,[3]_v`$ respectively, as in the [two-alphabet formula](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/shuffle.md).

Conjugate $`E_X`$ by taking $`E_Y^{-1} E_X E_Y`$. Its ordered factorization consists of the mixed rays in increasing $`a/b`$, followed by $`E_X`$. In this conjugation $`X`$ becomes
```math
 X\prod_{y\in\{v^{-2},1,v^2\}}\prod_{i=0}^{k-1}
       (1+yw^{2i+1-2k}Y)
 =\sum_{j=0}^{3k} f_j Z_{1,j}.
```
Indeed $`E_Y^{-1}X E_Y=X E_Y(w^{-2k}Y)^{-1}E_Y(Y)`$, and the ratio follows by taking logarithms. Passing to normalized monomials multiplies each coefficient by $`w^{kj}`$. Thus $`f_j`$ is the elementary symmetric polynomial of degree $`j`$ in $`yw^{2i+1-k}`$. This list is invariant under inversion with product one, so $`f_{3k-j}=f_j`$.

The conjugate has support in the cone $`0\le b\le3ka`$. Its ordered factors also lie there by comparison of coefficients in increasing total degree. The linear map $`(a,b)\mapsto(a,3ka-b)`$ has determinant minus one, so permuting the normalized monomials by this map is an algebra anti-automorphism of the cone completion. It reverses the order of the rays and fixes the conjugated $`X`$, hence the whole conjugate. Each factor maps to one with the same type, since $`kab+a+b`$ changes by an even integer. Uniqueness gives equality of the alphabets of corresponding factors. Indeed comparing by degree determines the linear term of each remaining factor after accounting for lower ones, including their multiple covers on the same ray. On the horizontal axis there is only the factor at $`a=1`$, so reflection to that axis gives zero for $`a=2A`$. This proves the second rule in (1). For the first, exchange the two inputs and reverse products, using the anti-isomorphism $`(a,b)\mapsto(b,a)`$. The new second alphabet has length two and the same inversion property.

These transformations reduce the total when applied at $`2A>3kB`$ or $`B>kA`$, respectively. A reduction to $`A=1`$ or $`B=1`$ is covered by the [two-sink](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/equal-slopes.md) and [three-sink](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/three-buckets.md) results and the coprime cases there.

## A bound after the first cut

Write $`L=(A,A), M=(B+1,B,B-1)`$. In each of these five blocks of lengths $`l_i`$ fix a selected count $`c_i`$ with $`0\le c_i\le l_i`$. Use $`u=c_1+c_2`$, $`w_0=c_3+c_4+c_5`$. Sum below over choices satisfying $`u,w_0\ge1`$ and $`bu+aw_0\ge ab`$. Put
```math
 s_c=kuw_0-\sum_i c_i(l_i-c_i),\qquad
 P_c(z)=\frac{1-z}{\prod_i (z)_{c_i}(z)_{l_i-c_i}},\qquad
 (z)_j=\prod_{m=1}^j(1-z^m).
```
Then a lower bound for $`\gamma_{\delta+t}`$ is
```math
 V_t-\sum_c [z^{t-1-s_c}]P_c(z),                       \tag{2}
```
using zero for coefficients with negative index.

Indeed we may overestimate the ideal by imposing each balanced term separately in addition to the strictly forbidden products. Each copy of $`(L^T,M^T)`$ in the ideal contributes at least one dimension after alternation within the five original blocks. For fixed selected counts all the products are in one orbit under the five permutation groups. After alternation one representative therefore suffices, with arbitrary multipliers. As in the hook-length argument, the multiplier can first be alternated in the selected and unselected parts. After removing their Vandermondes it is separately symmetric in the ten parts. The Hilbert series after removing the common mean is exactly $`P_c`$. To see the last assertion directly, multiplication by the mean is injective in the polynomial ring, commutes with alternation and has degree one. Subtracting this estimate for the ideal from the free multiplicity gives (2).

In the lower half, a lower bound at one index also holds at all later indices up to the middle, by numerical hard Lefschetz. For $`r=\delta+t`$ the needed estimate is
```math
 2\gamma_r+\gamma_{r+1}\ge U_t .                            \tag{3}
```
At $`t=n`$ use duality, so $`\gamma_{r+1}`$ is $`\gamma_r`$ for odd $`D`$ and $`\gamma_{r-1}`$ for even $`D`$. If $`C\ge1`$ in the hook-length argument, the earlier proof already covers $`0\le t\le C`$. For the remaining $`t`$ one may use any combination of (2), monotonicity and duality in (3).

## An explicit cutoff in the number of arrows

Set
```math
 N=2A+3B-2,\qquad m=A+B-2,\qquad
 h=\prod_{s\in L}h(s)\prod_{s\in M}h(s),\qquad
 g=k(\min(a,b)-\mathbf1_{a=b})-1-\sum_i\lfloor l_i^2/4\rfloor .
```
Suppose
```math
 g>0,\qquad
 2 g^N m!\, A!\, B!\ \ge\ (3kAB)^m N!\, h .                 \tag{4}
```
Then $`RW`$ is positive at this $`k`$ and every larger one, for fixed $`A,B`$.

Indeed $`uw_0\ge\min(a,b)-\mathbf1_{a=b}`$ for every cut. When $`a\le b`$ we have $`u+w_0\ge a`$ and, more precisely, $`w_0\ge b(1-u/a)`$. For $`1\le u\lt a`$ this implies $`uw_0\ge b(a-1)/a`$, which suffices by integrality if $`b>a`$. For $`a=b`$ the cut $`(1,a-1)`$ attains the lower bound. The case $`a>b`$ follows by symmetry. With this convention $`C-1\ge g`$.

After cancellation of a unit factor and reserving another unit to fill the balance, each series counts lattice points in a simplex with positive integer weights. For $`V_C`$ there are $`N`$ weights with product $`h`$ and capacity $`C-1`$. The boxes obtained by adding $`[0,1)^N`$ to the feasible points cover that simplex by flooring coordinates. Hence $`V_C\ge g^N/(N!h)`$. For $`U_n`$ there are $`m`$ weights of product $`A! B!`$ and capacity $`n`$. The corresponding boxes lie inside the simplex with capacity increased by the sum of the weights. That increased capacity is at most $`3kAB`$ because
```math
 n=3kAB-A^2-\lfloor3B^2/2\rfloor,\qquad
 \text{sum of weights}=A(A+1)/2+B(B+1)/2-1 .
```
For $`n\ge0`$ this gives $`U_n\le(3kAB)^m/(m! A! B!)`$. The case $`n\lt0`$ is automatic. Thus (4) implies the hook-length test. Finally $`g/k`$ increases and $`N>m`$, so (4) persists as claimed.
