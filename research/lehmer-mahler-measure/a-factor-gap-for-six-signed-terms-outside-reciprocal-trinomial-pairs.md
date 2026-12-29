# A factor gap for six signed terms outside reciprocal trinomial pairs

Let $`P`$ have at most six nonzero coefficients, each $`1`$ or $`-1`$. Remove its initial monomial, put $`N=\deg P`$, and let $`f`$ be any irreducible noncyclotomic factor of degree $`d`$. With the reversal $`P^*(T)=T^NP(1/T)`$, one has
```math
    P^*\ne \pm P
        \quad\Longrightarrow\quad
    M(f)\ge1+\eta,\qquad \eta=\frac{0.31}{70\cdot12!}.
```
More generally, the only inputs that can have a factor below this bound are
```math
            P(T)=A(T)\ \pm\ T^m A^*(T),
```
where $`A`$ is a nonreciprocal signed trinomial with nonzero constant coefficient. Its three terms are the three lowest terms of $`P`$. Writing $`D=\deg A`$, such a factor requires $`D\le35d`$, $`m>40D`$, and at least two zeros of the upper trinomial $`A^*`$ outside the unit circle, counted with multiplicity. These are necessary conditions. The unrestricted six-term factor gap remains open here.

## The widths of the two triples

Inputs with at most five terms already have the larger bound $`M(f)\ge1+31/840000`$, so take six distinct exponents. If the three highest are $`N,N-s,N-t`$, then $`d\ge t/35`$. Here are the changes needed in the five-term proof. Write $`f(T)=g(T^K)`$ for the largest possible dyadic $`K`$. For $`y=x^K`$ with $`f(x)=0`$, the conjugate squares of $`y`$ are distinct and $`e=\deg g=d/K`$. Fourier inversion of the equations $`P(\zeta x)=0`$ over $`\zeta^K=1`$ gives a vanishing sum separately in each exponent residue. Take the class containing $`N`$ and divide the exponent differences by $`K`$. If $`K\nmid s`$ the top term is separated from the others by at least $`t/K`$, and their number is at most four. Hence $`R^{t/K}\le4`$ for every exterior conjugate of $`y`$ of modulus $`R`$. Dimitrov's house bound $`e\log R\ge(\log2)/4`$ for one such conjugate gives the claim in this case.

If $`K\mid s`$, put $`b=s/K`$ and $`U=t/K`$. Writing $`z`$ for any exterior conjugate of $`y`$ and $`R=|z|`$, the remaining four terms give
```math
             R^{U-b}|z^b-\lambda|\le4,\qquad
             R^U(1-R^{-b})\le4,\qquad \lambda\in\{1,-1\}.
```
As in the five-term proof, $`U\log R\le\log(10U/b)`$, using $`1-e^{-v}\ge v/2`$ for $`0\le v\le1`$. For $`U\le40b`$, Dimitrov and $`400^4<2^{35}`$ give $`e\ge U/35`$. For $`U\ge40b`$ the second inequality forces $`R^b<5/4`$. Factoring at $`z^b=\lambda`$ gives $`R^{U-b}|1-z^{jb}|\le4(9/4)(41/16)<32`$ for $`j=2,4`$. The deformed slit inequality with exponent $`4/(U+3b)`$ then gives $`e\ge(U-17b)/20\ge23U/800>U/35`$. The estimates at conjugates inside or on the circle are bounded by two, as in the five-term proof. Reversing the input and the factor gives the same bound for the lower three exponents. [Five-term proof and deformation argument](a-uniform-gap-for-factors-of-signed-five-term-polynomials.md). [Dimitrov, Theorem 1](https://arxiv.org/abs/1912.12545).

Fourier inversion gives a separate restriction on a factor below the stated bound. For any integer $`K>1`$ with $`f(T)=g(T^K)`$, every nonempty exponent residue gives a vanishing signed sum at $`x`$. Such a sum has at least three terms, since one term cannot vanish and two force torsion. Thus if more than one residue occurs, there are exactly two signed trinomial relations on $`y=x^K`$ after subtracting the common residue in each class and dividing by $`K`$. The trinomial factor bound applies to $`g`$, and $`M(f)=M(g)`$. Consequently at a smaller measure all six exponents are in one residue for every such $`K`$. After removing the initial monomial, $`K`$ divides every exponent.

## Eliminating the gap between the triples

Write $`P=A+T^m B`$ with the three lowest terms in $`A`$ and the three highest terms in $`T^mB`$, so $`A(0),B(0)\in\{1,-1\}`$. Both $`D_A=\deg A`$ and $`D_B=\deg B`$ are at most $`35d`$. If $`f`$ divides either trinomial then it divides both, since its constant coefficient is nonzero. The five-term bound then applies directly to $`f`$ as a factor of a trinomial. If $`f`$ is nonreciprocal, Smyth's theorem gives $`M(f)\ge\theta`$ where $`\theta>5/4`$ is the plastic number. We can therefore assume that $`f`$ is reciprocal and neither trinomial vanishes on its roots. [Smyth's bound](https://doi.org/10.1112/blms/3.2.169).

For a root $`x`$ of $`f`$, the equation for $`x^{-1}`$ is also valid. Multiplying the two equations $`A(x)=-x^mB(x)`$ and $`A(x^{-1})=-x^{-m}B(x^{-1})`$ gives
```math
             H(x)=0,\qquad
             H(T)=A(T)A(T^{-1})-B(T)B(T^{-1}).
```
The constant terms of these two Laurent products are both three. Each product contains at most six further monomials, at the ordered differences of two distinct exponents. If $`H\ne0`$ it thus gives an integer relation of at most twelve terms and exponent width at most $`2\max(D_A,D_B)\le70d`$. Dobrowolski's sparse-factor inequality yields $`M(f)\ge1+0.31/(70\cdot12!)`$. [Dobrowolski, Lemma 1](https://www.impan.pl/shop/publication/transaction/download/product/83526#page=3).

## The identical Laurent products

Suppose $`H=0`$. Normalize the signs of $`A,B`$ independently so that both constant terms are one. The highest Laurent exponent of either product is its trinomial's degree, and its coefficient is that trinomial's leading sign. Hence $`D_A=D_B=D`$ and the leading signs agree, say $`\epsilon`$. For $`A=1+cT^a+\epsilon T^D`$, the two interior positive frequencies are $`a,D-a`$, with respective coefficients $`c,c\epsilon`$ when they are distinct. In that case the frequencies determine the unordered pair of adjacent spacings, and the coefficient at the first spacing of $`B`$ determines its middle sign. Thus $`B=A`$ or $`B=\epsilon A^*`$ after normalization.

For $`a=D/2`$ there is one possible interior frequency. Its coefficient is $`c(1+\epsilon)`$. A trinomial with unequal spacings would exhibit two distinct nonzero interior coefficients, so $`B`$ also has equal spacings. If $`\epsilon=1`$ its middle sign is determined. If $`\epsilon=-1`$ either middle sign has the same product, and normalization of the reversal interchanges those two signs. Restoring the initial signs gives precisely $`B=\pm A`$ or $`B=\pm A^*`$.

When $`B=\pm A`$, the factors come from $`A`$ and $`1\pm T^m`$, giving the trinomial bound for all nontorsion roots. In the second case $`P^*=\pm P`$. If $`A^*=\pm A`$ this again reduces to the first case. This proves the asserted unconditional bound for all inputs with $`P^*\ne\pm P`$.

## The dominant trinomial in the reciprocal case

Let $`P=A+T^mB`$ with $`B=\pm A^*`$ and $`A^*\ne\pm A`$. For $`m\le40D`$, the inequalities $`N=m+D\le41D\le1435d`$ and Dobrowolski's lemma give $`M(f)\ge1+0.31/(1435\cdot6!)>1+\eta`$.

Suppose $`m>40D`$. The nonreciprocal monic trinomial $`B`$, after a possible change of overall sign, has measure at least $`\theta`$ by Smyth: it must have a nonreciprocal irreducible factor. If it has exactly one exterior zero $`\beta`$ counted with multiplicity, then $`|\beta|=M(B)>5/4`$. All its other roots lie in the unit disk. On $`|z|=9/8`$ we therefore have $`|B(z)|\ge8^{-D}`$ and $`|A(z)|\le3(9/8)^D`$. Since $`(9/8)^{40}>32>27`$, the term $`z^m B(z)`$ strictly dominates $`A(z)`$ on that circle. Rouché's theorem shows that $`P`$ has one zero outside that circle, counted with multiplicity.

In fact $`P`$ has at most one exterior zero in total. Every common zero of $`A,B`$ is torsion. Indeed after normalization $`A=1+cT^a+\epsilon T^D`$ the difference $`A-\epsilon A^*`$ is $`c(T^a-\epsilon T^{D-a})`$, a nonzero binomial or monomial. Any unit-circle root of either trinomial occurs in both with equal multiplicity, by real coefficients and reversal. Cancel their monic greatest common divisor $`Q`$ and put $`A_0=A/Q,\ B_0=B/Q`$. Then $`|A_0|=|B_0|>0`$ on the unit circle. For $`0<r<1`$, Rouché gives the same number of exterior zeros for $`r A_0+T^m B_0`$ as for $`T^m B_0`$, namely one. As $`r\uparrow1`$, any strictly exterior zeros of the limit persist with multiplicity in disjoint small disks outside the circle. Reinstating the cyclotomic factors of $`Q`$ preserves that upper bound. Thus every noncyclotomic factor contains the unique zero of modulus greater than $`9/8`$, since a monic nontorsion unit has an exterior conjugate. This proves the stated restriction on the number of exterior zeros of $`B`$.

There is also a degree restriction throughout the residual case. If $`A(x)B(x)\ne0`$, the identity $`x^m=-A(x)/B(x)`$ and the absolute projective height bound give
```math
                (m-D)\,\log M(f)\le d\log3 .
```
Indeed $`\mathrm h(A(x)/B(x))\le D\mathrm h(x)+\log3`$ by taking the larger of the two evaluations at each place. The finite-place coefficient bound is one and the archimedean coefficient lengths are three. In particular, for $`m>40D`$ the degree is at least a constant times $`N(\log\log N/\log N)^3`$ for sufficiently large $`N`$, by the classical Dobrowolski bound and $`d\le N`$. To see the logarithmic comparison, the function $`(\log\log t)/\log t`$ decreases for $`t>e^e`$. Bounded $`d`$ is excluded as $`N`$ tends to infinity, by the same inequality and bounded-degree finiteness. [Dobrowolski, *On a question of Lehmer and the number of irreducible factors of a polynomial*](https://doi.org/10.4064/aa-34-4-391-401).

## How many exterior zeros the dominant trinomial must have

A nonreciprocal signed trinomial $`B`$ of degree $`D`$ with nonzero constant coefficient has at least $`D/5`$ exterior zeros. This fraction is sharp: $`T^5-T^4-1=(T^2-T+1)(T^3-T-1)`$ has exactly one. Consequently for any fixed integer $`S`$ the reciprocal six-term inputs whose upper trinomial has at most $`S`$ exterior zeros have a uniform factor gap, with arbitrary separation and a constant depending on $`S`$.

To count, normalize the sign, extract the greatest common divisor $`g`$ of the positive exponents, and write the reversal as $`B^*(T)=\pm b(T^g)`$. Here $`b`$ is a signed trinomial of degree $`n=D/g`$ and its middle exponent $`r`$ satisfies $`0<r<n`$, $`\gcd(n,r)=1`$. Its interior zeros correspond, with $`g`$ lifts each, to the exterior zeros of $`B`$. At radius one Bohl’s trinomial formula counts the integers in an open interval of length $`(n+r)/3`$. This gives at least $`(n-2)/3`$ interior zeros. When $`n\ge5`$ this is at least $`n/5`$. When $`2\le n\le4`$ there is at least one, since the nonreciprocal monic unit polynomial has positive measure. This proves the fraction after lifting. [Bohl’s formula, Theorem 3 and its unit-radius specialization](https://epublications.vu.lt/object/elaba%3A205039699/205039699.pdf#page=3).

If the exterior count is bounded by $`S`$, then $`D\le5S`$, leaving finitely many possible pairs $`A,B=\pm A^*`$. For each such pair, the fixed plane curve $`A(X)+Y B(X)`$ has a uniform factor gap in all sections $`Y=X^m`$. Taking the minimum over those finitely many curves proves the assertion. In particular, a sequence of six-term factors with measure tending to one would force both the separation ratio $`m/D`$ and the number of exterior zeros of the dominant seed to tend to infinity. The first assertion follows from $`D\le35d`$ and Dobrowolski’s $`d/N`$ bound. [Fixed-curve section theorem](a-factorwise-mahler-gap-for-every-fixed-curve-section.md).
