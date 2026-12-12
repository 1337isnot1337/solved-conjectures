# Five short powers of a small Mahler unit extend to an integral basis

Let $`\alpha`$ be an algebraic unit of infinite multiplicative order, $`K=\mathbb Q(\alpha)`$, $`d=[K:\mathbb Q]`$ and $`h=\log M(\alpha)`$. Choose at most five distinct integer exponents in an interval of width $`E`$. If
```math
                  \max(h,Eh/d)\lt 1/1600,                              \tag{1}
```
their powers of $`\alpha`$ extend to a single integral basis of the maximal order $`O_K`$. In particular, at **every** rational prime the selected powers are linearly independent in $`O_K/pO_K`$. This includes ramified primes and primes dividing the index of $`\mathbb Z[\alpha]`$ in $`O_K`$. There is no condition on the signature. The integral basis can depend on the selected powers.

Write $`L=Eh/d`$. Translating the exponents so that their minimum is zero multiplies the whole lattice by a unit. We use the following two estimates for the angular projections $`u_z=z/|z|`$ of the conjugates $`z`$ of $`\alpha`$. A rational relation on $`s`$ powers in width $`E`$ implies $`L\ge1/(64s^2)`$. For every $`1\le |k|\le E`$, writing $`L_*=\max(h,L)`$, one has
```math
     \left|\frac1d\sum_z u_z^k\right|\le \tfrac{15}2\sqrt{L_*}+2L_* .
```
The first assertion follows by taking the largest coefficient in the relation. The second uses the angular estimate with exponent window $`\max(d,E)`$, allowing degree losses under powering. [Coefficient bound (1) and one angular coefficient](a-coefficient-correlation-bound-for-every-multiple-of-a-small-measure-factor.md#one-angular-coefficient-at-the-degree-of-the-actual-power).

## A lattice bound at every width

For any rationally independent $`s`$ powers write $`\Lambda`$ for their integer span and $`\widetilde\Lambda=(\mathbb Q\Lambda)\cap O_K`$ for its saturation. In the coordinates of the powers, $`\widetilde\Lambda`$ has covolume $`1/I`$, where $`I=[\widetilde\Lambda:\Lambda]`$. Every nonzero integral combination with rational coordinates $`c=(c_i)`$ representing an element of $`O_K`$ has
```math
        1\le\left|N_{K/\mathbb Q}\sum_i c_i\alpha^{e_i}\right|^{1/d}
           \le e^L\|c\|_1 .
```
The last bound follows by dividing each evaluation by $`\max(1,|z|)^E`$. The open cross-polytope of radius $`e^{-L}`$ therefore contains no nonzero lattice point. Its volume and the convex body theorem give
```math
                           I\le s!\exp(sL).                             \tag{2}
```
Consequently a rational prime larger than this bound preserves the rank of these columns in the maximal order. For a dependent list of at most $`s`$ columns the same holds by selecting a rational column basis. Reduction of its integral relation lattice then gives all the relations in characteristic $`p`$, since that lattice is saturated in the free group of coefficient vectors.

## Odd primes

Under (1) any $`s\le5`$ selected columns are independent in characteristic zero. If an odd prime $`p`$ divides the saturation index, an element of exact order $`p`$ in $`\widetilde\Lambda/\Lambda`$ has coordinates with denominator $`p`$. Multiply it in turn by $`1,\ldots,p-1`$ and center the coordinates modulo $`\mathbb Z`$ in $`[-1/2,1/2]`$. Each nonzero coordinate runs once through the nonzero centered multiples of $`1/p`$. If there are $`k`$ nonzero coordinates then the average of $`\|c\|_2^2`$ is $`k(p+1)/(12p)`$. In particular some lift has $`\|c\|_2^2\le5/9`$.

For $`F=\sum_i c_i X^{e_i}`$, set $`V_z=F(z)/\max(1,|z|)^E`$. Each term differs from its value at $`u_z`$ by at most $`|c_i|E|\log|z||`$ after normalization. Both sums have modulus at most $`\|c\|_1`$. Thus the average squared norms of $`V_z`$ and $`F(u_z)`$ differ by at most $`4L\|c\|_1^2`$, using $`\sum_z|\log|z||=2h`$. The angular estimate bounds the off-diagonal terms in the second average. Arithmetic-geometric mean and integrality now give
```math
 1\le e^{2L}\frac1d\sum_z |V_z|^2
 \le e^{2L}\|c\|_2^2
 \left(1+(k-1)(\tfrac{15}2\sqrt{L_*}+2L_*)+4kL\right).                \tag{3}
```
Indeed the centered lift is a nonzero algebraic integer by independence. For $`k\le5`$ and (1), the last expression is less than one: replace $`\|c\|_2^2`$ by $`5/9`$, both width parameters by $`1/1600`$ and $`e^{1/800}`$ by $`800/799`$. This excludes every odd prime divisor.

## Two and the five-sign product

A binary dependence has $`1\le k\le5`$ nonzero terms. Every signed sum of these $`k`$ powers then belongs to $`2O_K`$. All signed sums are nonzero by rational independence. For complex variables in the closed unit disk put
```math
       F(w)=\prod_{\epsilon\in\{-1,1\}^{4}}
                 (w_1+\epsilon_2w_2+\epsilon_3w_3+
                        \epsilon_4w_4+\epsilon_5w_5).
```
The exact coefficient length of $`F(1,X_2,X_3,X_4,X_5)^2`$ is $`C=2\,837\,008\,385`$. The calculation expands the sixteen linear forms over the integers, squares the resulting polynomial and adds the absolute values of its coefficients. By the maximum modulus principle in each variable and homogeneity, this gives $`|F(w)|^2\le C`$ on the entire polydisk. On its distinguished boundary one can divide all coordinates by $`w_1`$ before applying the coefficient bound. Zero padding includes lists with fewer terms. [Exact sign-product verifier](verify_primitive_short_power_lattices.py).

At each embedding substitute $`w_i=z^{e_i}/\max(1,|z|)^E`$, with zeros in unused coordinates. Each of the sixteen unnormalized signed sums has norm of absolute value at least $`2^d`$. Multiplying over all signs and embeddings gives
```math
                        2\le e^L C^{1/32}.                             \tag{4}
```
Since $`C e^{32/1600}\lt 2^{32}`$, (4) contradicts (1). Together with (3) and (2), this gives $`I=1`$. A saturated subgroup of a finitely generated free abelian group is a direct summand, proving the integral basis assertion.

The pointwise sign test changes at six terms. Take three copies of $`1`$ and three copies of $`i`$. The squared modulus of the randomly signed sum is $`2,10,18`$ with probabilities $`9/16,6/16,1/16`$. Since $`2^9 10^6 18>4^{16}`$, its geometric mean modulus exceeds two. Further progress by sign averaging at six terms would have to use information about the algebraic phases or their distribution.

## A lower bound on the dimension of the residue algebra

Take $`N`$ consecutive powers starting at exponent zero with $`N-1\lt d/(1600h)`$ and $`h\lt1/1600`$. Let $`r_p`$ be the dimension of $`\mathbb F_p[\bar\alpha]`$ inside $`O_K/pO_K`$. Coefficient vectors on these powers with at most two nonzero entries all have distinct images, by applying (1) to the difference of two such vectors. This proves simultaneously for every rational prime
```math
            p^{r_p}\ge 1+(p-1)N+(p-1)^2\binom N2 .                    \tag{5}
```
In characteristic two even a sum of three distinct powers cannot coincide with a sum on at most two other sites, unless cancellation gives identical formal words. The ring in (5) retains its nilpotents. Replacing it by a product of residue fields would require a separate ramification argument. For example, with $`\alpha=3+2\sqrt2`$ the two powers $`1,\alpha`$ are already dependent modulo $`2O_{\mathbb Q(\sqrt2)}`$ whereas they remain independent modulo $`2\mathbb Z[\alpha]`$. This unit lies outside (1).

For each fixed $`p`$, (5) gives $`r_p\ge2\log_p(d/h)-O_p(1)`$ along any hypothetical sequence with measure tending to one. The available upper bound $`r_p\le d`$ is compatible with this growth. To deduce a Mahler gap by (1) one still needs to force a modular dependence on at most five sites in a width comparable to the degree at some prime, or replace that condition by a stronger argument.
