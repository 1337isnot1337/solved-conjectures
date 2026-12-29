# How many large coefficients a small-energy filter requires

Let $`P\in\mathbb Z[X]`$ have degree $`n\ge1`$, without zero or root-of-unity roots, and put $`h=\log M(P)>0`$. Fix $`s`$ distinct nonnegative integer shifts. Write $`A`$ for the matrix with the shifted coefficient vectors of $`P`$ as columns, padding with zeros. Put
```math
                   k=\left\lceil(64s h)^{-1/2}\right\rceil .
```
For every complex hyperplane through the origin of $`\mathbb C^s`$, at least $`k`$ rows of $`A`$ lie outside it. This holds for all frequency gaps at once. In particular, after deleting any $`d\lt k`$ rows and writing $`B`$ for the remaining matrix, we have
```math
                  \det(B^*B)\ \ge\ {s+k-d-1\choose s}.
                  \tag{1}
```
For $`H\ge1`$ let $`J_H`$ count the coefficients of $`P`$ of absolute value greater than $`H`$. Then
```math
        k\ \le\ sJ_H+s(sH)^{2s-2}\,\sigma_{\min}(A)^2 .
        \tag{2}
```
In particular, bounded coefficient heights force the least singular value to diverge along every sequence $`h\to0`$, for arbitrary frequencies. If $`s\ge2`$ and $`\sigma_{\min}(A)\le C`$, choose $`H=s^{-1}(k/(2s C^2))^{1/(2s-2)}`$ when this is at least one. At least $`k/(2s)`$ coefficients exceed that height. Both the threshold and the number of required large coefficients diverge, even when the frequency gaps occur on arbitrarily different scales.

## The support bound in every direction

For a nonzero vector $`v\in\mathbb C^s`$ the output $`Av`$ is the coefficient vector of $`P`$ times a filter. In the ordered support of that filter, split at gaps larger than $`n`$. Different groups yield products on disjoint intervals, and any one group, after translating down its first exponent, gives a nonzero multiple $`Q`$ of degree at most $`sn`$. If it has $`b`$ terms, the ratio of its largest coefficient magnitude to its coefficient length is at least $`1/b`$. The coefficient bound for arbitrary complex multiples gives
```math
            h\ge \frac{n}{64\deg Q}
                    \left(\frac{\max_i|[X^i]Q|}{\sum_i |[X^i]Q|}\right)^2
              \ge \frac1{64s b^2}.
```
Thus $`Av`$ has at least $`k`$ nonzero entries. A vector annihilating any chosen proper subspace gives the assertion about rows outside it. [Coefficient bound, equation (1)](a-coefficient-correlation-bound-for-every-multiple-of-a-small-measure-factor.md).

## Counting independent row sets

Consider any list of vectors of rank $`s`$ over a field with at least $`q`$ rows outside every hyperplane, where $`q\ge1`$. There are at least $`{s+q-1\choose s}`$ unordered bases in the list, counting row indices. For $`q=1`$ one basis suffices, and rank zero has one empty basis. For larger $`q`$, choose any nonzero row. Deletion leaves at least $`q-1`$ outside all hyperplanes and hence preserves rank. Contraction, projecting to the quotient by that row, leaves at least $`q`$ outside every hyperplane because each lifts to a hyperplane containing the row. Bases partition according to whether they contain the chosen row. Induction and Pascal's identity give the count, including rank one. After $`d`$ deletions in $`A`$ use $`q=k-d`$. Every nonzero maximal minor of $`B`$ is an integer of absolute value at least one. Cauchy–Binet now proves (1).

Remove all rows containing an entry of magnitude greater than $`H`$, at most $`sJ_H`$ rows. While fewer than $`k`$ rows in total have been removed, the remaining rows still have full rank. Repeatedly select a square basis among them and set it aside. If $`k>sJ_H`$, this produces at least $`(k-sJ_H)/s`$ disjoint bases. Each basis matrix has operator norm at most $`sH`$ and absolute determinant at least one, so its least singular value is at least $`(sH)^{1-s}`$. Its output on any unit vector has at least this norm. Squaring and summing over the disjoint row sets proves (2). For $`k\le sJ_H`$ the inequality already holds.

## Finite differences and factors of an integral host

More generally take a nonzero integral host $`U`$ of degree $`N`$ divisible by the above $`P`$, and form $`A`$ from the shifts of $`U`$. Use
```math
                    k=\left\lceil\sqrt{n/(64sNh)}\right\rceil
```
and count the large coefficients in $`U`$. All proofs apply verbatim with group product degree at most $`sN`$, since each product still has $`P`$ as a factor. In particular take $`U=P\prod_{i=1}^r(1-X^{m_i})`$ with $`1\le m_i\le n`$. Its degree is at most $`(1+r)n`$. A fixed normalized filter of energy at most $`C`$ on $`P`$ has energy at most $`2^r C`$ on every such $`U`$. Thus for fixed $`r,s,C`$, as $`h\to0`$ the large-coefficient conclusion holds simultaneously for every choice of the $`r`$ finite-difference strides. A general bound excluding these coefficient distributions for minimal polynomials of small measure would be needed to obtain a uniform gap by this route.

## When the filter approaches a rational coefficient vector

Suppose the same $`s`$ exponents lie in an interval of length $`T\le A n`$, after a monomial shift. Let $`R`$ be a filter on them with $`\|RP\|_2\le C`$. Let $`D\ne0`$ be an integral filter on those exponents with $`\ell(D)\le L`$ for fixed $`L\ge2`$, and put $`\eta=\ell(D-R)<1`$. No integrality of $`R`$ is required. For any integer $`p\ge1`$, if $`0<\eta<1`$ put $`H_p=1/(2\eta^p)`$. Then
```math
 \binom{p+s-1}{s-1} J_{H_p}\ge
      \frac1{8\sqrt{(1+Ap)h}}-4C^2\left(\frac{L^p-1}{L-1}\right)^2 .
 \tag{3}
```
Indeed $`B=D-R`$ satisfies $`\ell(B^p)\le\eta^p`$, with at most $`{p+s-1\choose s-1}`$ distinct exponents. Outside the shifts of the coefficients of $`P`$ exceeding $`H_p`$ by those exponents, all coefficients of $`B^pP`$ have absolute value at most one half. The identity for the difference of two powers gives
```math
         \|(D^p-B^p)P\|_2
          \le C\sum_{j=0}^{p-1}L^{p-1-j}\eta^j
          \le C\frac{L^p-1}{L-1}.
```
At an unexceptional nonzero coefficient of $`D^pP`$ the output on the left has magnitude at least one half by integrality. The number of nonzero coefficients of $`D^pP`$ is at least $`1/(8\sqrt{(1+Ap)h})`$ by the degree and support bound. This gives (3). For $`\eta=0`$, already $`DP`$ is integral with at most $`C^2`$ terms, giving $`h\ge 1/(64(1+A)C^4)`$.

In particular fix $`s,A,C,L`$ and put $`p=\lfloor\log(1/h)/(8\log L)\rfloor`$ as $`h\to0`$. The subtracted term is $`O(h^{-1/4})`$. At least
```math
       \gg_{s,A,C,L}\frac{h^{-1/2}}{(1+\log(1/h))^{s-1/2}}
```
coefficients of $`P`$ must exceed $`1/(2\eta^p)`$ in magnitude. When $`\eta\to0`$ this threshold grows faster than every fixed power of $`1/h`$ and every fixed power of $`1/\eta`$. For a normalized real four-term filter with four nonzero limiting coefficients and bounded energy along a near-one sequence, the [cluster theorem](a-mahler-gap-for-sparse-filters-at-all-separated-frequencies.md#the-necessary-cancellation-when-frequencies-cluster) gives absolute limiting coefficients one half. Apply (3) to twice the filter and take the four coefficients of $`D`$ to be their limiting signs. Its span is $`o(n)`$, so one can take $`s=L=4`$ and $`A=1`$ eventually. This conclusion concerns the actual coefficients of a noncyclotomic minimal polynomial whenever it admits such a filter.

In fact the large-tail conclusion applies to **every** bounded-energy four-frequency filter on a sequence of such $`P`$. Since the shift Gram matrix is real symmetric, choose a real unit minimizing vector, and extract coefficient limits. The cluster theorem also excludes exactly three active limiting sites. If two survive, their magnitudes are both $`1/\sqrt2`$. In that case multiply the filter by $`\sqrt2`$ and use the two limiting signs and two zeros as the coefficients of $`D`$. If four survive, use the preceding scaling by two. Thus in either case $`\eta\to0`$ with $`s=L=4`$. In particular if the coefficient height of $`P`$ is $`O(h^{-B})`$ for any fixed $`B`$, the least singular value for four arbitrary shifts tends to infinity, uniformly in the exponents. More strongly, bounded energy would force at least a constant times $`h^{-1/2}/(1+\log(1/h))^{7/2}`$ coefficients above $`h^{-B}`$ for every fixed $`B`$ and all sufficiently small $`h`$ along the sequence. The subsequence argument gives the full sequential statement by applying it to any alleged violating subsequence.

For four real coefficients there is an exact gap even with arbitrary cyclotomic factors in $`P`$ if the coefficients match in magnitude within each of two pairs with distinct exponent sums. The common magnitudes of the two pairs may vary independently. Write the normalized filter as
```math
     R=\alpha(z_1+z_2)+\beta(z_3+z_4),\qquad
     z_i=\epsilon_i X^{t_i},\quad \epsilon_i\in\{1,-1\},
```
choosing the pair order so $`\alpha\ge1/2`$ is the larger magnitude. With $`R^\dagger(X)=\overline{R(1/\overline X)}`$ there is the exact identity
```math
 R-z_3z_4 R^\dagger
     =\alpha(z_1+z_2)\big(1-z_3z_4/(z_1z_2)\big).
 \tag{4}
```
The two factors on the right, after monomial shifts, are cyclotomic products times signs. Both are nonzero since the sites are distinct and $`t_1+t_2\ne t_3+t_4`$. Since $`|R^\dagger|=|R|`$ on the circle, their product times $`P`$ has coefficient norm at most $`4C`$. This integral multiple has at most $`16C^2`$ terms and exactly the same Mahler measure as $`P`$. Dobrowolski's fixed-term theorem gives a gap independent of all four exponents and of the two magnitudes. This applies to pairing the first two ordered sites and the last two, regardless of their widths. [Fixed-term Mahler gap](https://www.impan.pl/shop/publication/transaction/download/product/83526).

For approximate pairing let $`R_0`$ be the real filter obtained by averaging the two magnitudes within each pair while keeping all signs. In (4) use $`R_0`$ for the exact identity, with the larger averaged magnitude $`\alpha`$. After dividing by $`\alpha`$ and applying a common monomial shift, the integral binomial product is a polynomial $`D`$ of length at most four and degree $`O(T)`$. The actual filtered operator $`(R-z_3z_4R^\dagger)/\alpha`$ after the same shift has output norm at most $`2C/\alpha`$ and coefficient distance from $`D`$ at most $`2\ell(R-R_0)/\alpha`$. A sufficiently large monomial shift makes both polynomials ordinary with degree at most $`3T`$ when the original minimum shift is zero. The difference has at most eight terms. The proof of (3) now applies with that support bound on the difference. Thus when $`T=O(n)`$ and $`P`$ has no cyclotomic or zero roots, the coefficient tail estimate uses just the within-pair mismatch. The two different pair magnitudes need not be close for this estimate.

## The smallest frequency gap relative to the input degree

Let $`m`$ be the smallest gap between consecutive frequencies of a normalized $`s`$-term filter, $`s\ge2`$. For every complex input polynomial of degree $`n\ge1`$,
```math
                \|P\|_2\le C_s(1+n/m)^{s-1}\|RP\|_2 .
                \tag{5}
```
This gives a scale restriction on a bounded-energy four-term filter along a near-one sequence with no cyclotomic or zero roots. With the rescaling by two or by $`\sqrt2`$ described above, let $`\eta`$ be the coefficient length of the difference from the limiting sign pattern on the actual frequencies. Along a subsequence with that pattern one has $`\eta>0`$ eventually and
```math
       \log(1+n/m)\gg_C \log(1/h)\log(1/\eta).
       \tag{6}
```
In particular $`m/n=o(h^B)`$ for every fixed $`B`$ along the full sequence, irrespective of which real minimizing vector is chosen. Indeed the lower bound on the coefficient height from (3) and the upper bound from (5) give (6), and every subsequence admits a further one with a limiting pattern. For $`\eta=0`$ the positive gap following (3) applies.

For the proof of (5), in an interval of length $`L_s/m`$ the mean of $`|R|^2`$ is at least one half for a sufficiently large constant $`L_s`$. The diagonal contributes one. For distinct frequencies the absolute mean of their character difference is at most $`2/L_s`$, and $`(\sum|a_i|)^2\le s`$. Tile the circle into intervals of equal lengths comparable to $`1/m`$. Enclose any tile in an interval of length $`L_s/m`$. The measurable-set Turán–Nazarov inequality gives within that tile a relative measure at most $`C_s t^{1/(s-1)}`$ where $`|R|\le t`$, by comparison with the supremum on the enclosing interval. This works on the real line using periodicity even if the enclosing interval is longer than a period. [Nazarov's inequality](https://www.mathnet.ru/eng/aa397).

Use the Poisson kernel at radius $`\rho=\exp(-1/n)`$, centered at any angle. For these tiles the sum of their lengths times their individual kernel suprema is $`O(1+n/m)`$. Indeed upper Riemann sums differ from the integral by at most the maximum tile length times the total variation, which is $`O(n)`$ for the unimodal periodic kernel. The Poisson probability of $`|R|\le t`$ is consequently at most $`\min(1,C_s(1+n/m)t^{1/(s-1)})`$. Integration at $`t=e^{-u}`$ over $`u\ge0`$ bounds the Poisson average of $`\log^-|R|`$ by $`(s-1)\log(1+n/m)+O_s(1)`$. The outer polynomial $`R_o`$ with boundary modulus $`|R|`$ thus has modulus at least $`c_s(1+n/m)^{1-s}`$ on the circle of radius $`\rho`$. Radial contraction of the coefficient norm gives $`\|(R_oP)(\rho X)\|_2\le\|RP\|_2`$. Divide on that circle and use $`\rho^i\ge e^{-1}`$ for every input index to obtain (5).
