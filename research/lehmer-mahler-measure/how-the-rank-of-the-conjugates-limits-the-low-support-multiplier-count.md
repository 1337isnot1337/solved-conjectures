# How the rank of the conjugates limits the low-support multiplier count

Let $`n=\lceil\log_2p\rceil`$, $`Q=\ln p`$ and $`B=\log_2(1.176280818\ldots)`$, where the number in parentheses is Lehmer's Salem number $`\tau`$. Count $`x\in\mathbb F_p^\times`$ of order greater than $`\sqrt p`$ for which the original $`n`$ powers have at most $`p^B`$ binary subset sums. On each sufficiently large dyad $`X<p\le2X`$, discard the at most $`X^{0.46847}`$ exceptional primes of the low-support census. The census assigns every counted mark a unique label from its catalogue, a reciprocal monic irreducible unit polynomial $`P`$ of degree $`d\le n`$. Its root $`\alpha`$ has logarithmic Mahler measure $`H<0.16237`$. Reduction preserves the complete binary partition at this root. All estimates below use these same retained primes. [Low-support census and numerical bounds](how-many-multipliers-can-have-binary-support-below-the-lehmer-number-threshold.md)

Group the conjugates of $`\alpha`$ by equality up to multiplication by a root of unity. Write $`e`$ for the common size of a class, $`t=d/e`$ for the number of classes and $`r`$ for the multiplicative rank of all the conjugates modulo torsion. For every fixed integer $`E\ge1`$, and all sufficiently large retained primes, the counts with $`e\ge E`$ satisfy

```math
 \#\{x:e\ge E\}\le p^{0.00472/E},\qquad
 \#\{x:e\ge E,\ H\ge\ln\tau\}\le p^{0.00000173/E}.                     \tag{1}
```

In particular, any restriction $`e\ge E(p)\to\infty`$ leaves $`p^{o(1)}`$ marks. For each fixed $`r_0`$, the count $`N_{r_0}(p)`$ with $`r\le r_0`$ is $`O_{r_0}(n^2)`$ at every retained prime. Its dyadic tail on the scale $`Q`$ satisfies

```math
 \limsup_{X\to\infty}
 \frac{\#\{X\lt p\le2X:p\text{ retained},\ N_{r_0}(p)>A\ln p\}}
      {\#\{X\lt p\le2X\}}
 \le \exp\!\left[-\left(\frac{2}{\ln2}-o_{r_0}(1)\right)
                   \ln A\,\ln\ln A\right]\qquad(A\to\infty).             \tag{2}
```

Both cardinalities in the fraction count primes. The proof gives (2) also under any fixed bound on $`t`$. A fixed amount of multiplicative dependence can therefore be used directly in the catalogue, while a bound on the rank gives a finite list of families of radicals.

## Preserving the measure when the degree drops

Put $`K=\mathbb Q(\alpha)`$. Take $`m`$ divisible by all orders of the torsion ratios between conjugates, and let $`K_0=\mathbb Q(\alpha^m)`$. The distinct $`m`$th powers of the conjugates are indexed by the $`t`$ classes. Transitivity gives $`[K_0:\mathbb Q]=t`$ and $`[K:K_0]=e`$. In particular $`e`$ is the largest relative degree of a subfield of the form $`\mathbb Q(\alpha^j)`$ in $`K`$, as two equal $`j`$th powers must lie in one torsion class. The relative norm is a unit

```math
 \beta=N_{K/K_0}(\alpha)=\zeta\alpha^e,\qquad
 \zeta\in\mu(K),\qquad \mathbb Q(\beta)=K_0,\qquad
                         \ln M(\beta)=H.                                 \tag{3}
```

Indeed the norm multiplies precisely the members of the class of $`\alpha`$, and $`\beta^m=(\alpha^m)^e`$. Distinct classes still have distinct $`me`$th powers. Thus $`\beta^m`$ has degree $`t`$, forcing $`\beta`$ to generate $`K_0`$. Its absolute logarithmic height is $`eH/d`$, which proves the measure identity. In particular $`\beta`$ is nontorsion and its minimal polynomial $`P_\beta`$ is reciprocal by Smyth's bound. [Smyth's nonreciprocal measure bound](https://doi.org/10.1112/blms/3.2.169)

Let $`w`$ be the order of $`\zeta`$. Then $`\varphi(w)\le d`$ and $`w\le2d^2`$. For fixed $`P_\beta,e,w`$, all the original marks are roots of the integral polynomial

```math
                   \prod_{\xi:\,\mathop{\mathrm{ord}}(\xi)=w}
                                P_\beta(\xi T^e).                         \tag{4}
```

Its degree is $`et\varphi(w)\le d^2`$ and its leading coefficient is a unit in $`\mathbb Z`$. Its coefficients are rational algebraic integers by Galois invariance. It vanishes at $`\alpha`$ and hence is a multiple of $`P`$ over $`\mathbb Z`$. This charges repeated or ramified reductions without any choice of a prime in a splitting field.

Consequently a catalogue for the normalized polynomials $`P_\beta`$ counts all the marks with only a polynomial factor in $`n`$ for $`e,w`$ and the roots. More explicitly, for any fixed real $`a\ge0`$, the portion with $`dH/(2eQ)\le a`$ contains at most $`p^{a+o(1)}`$ marks. To see this, at a fixed positive height cap $`h`$ the reciprocal polynomial count in degree $`t`$ is at most $`\exp[(1/2+o_h(1))th]`$. Cover $`[0,0.16237]`$ by a fixed mesh of width $`\eta>0`$, apply the count at the upper endpoints and use $`t\le n`$. The mesh contributes $`O(\eta Q)`$ to the logarithm, bounded degrees contribute a constant for that mesh, and then $`\eta\downarrow0`$ gives the assertion. The underlying census proves $`dH/(2Q)<0.004717+o(1)`$ for all labels and $`d/n<0.00001472`$ for $`H\ge\ln\tau`$. In the latter range $`0.00001472\cdot0.16237/(2\ln2)<0.00000173`$. These strict margins absorb the counting errors for fixed $`E`$ and prove (1). [Dubickas–Konyagin, reciprocal count (ii)](https://matwbn.icm.edu.pl/ksiazki/aa/aa86/aa8643.pdf#page=3) · [Degree and measure estimates](how-many-multipliers-can-have-binary-support-below-the-lehmer-number-threshold.md#counting-labels-by-the-product-of-degree-and-measure)

## A finite list even after allowing roots of unity

First bound $`t`$ by a fixed integer. The monic polynomials $`P_\beta`$ then form a finite list, since their height cap bounds every coefficient by $`2^t e^{0.16237}`$. Fix one root $`\beta`$ and its field $`K_0`$. We show that only finitely many values of $`\alpha^e`$ arise, even as $`e`$ varies. For $`F=K_0(\mu_{ew})`$, choose an $`e`$th root of $`\zeta`$ in $`F`$. Equation (3) gives $`F(\alpha)=F(\beta^{1/e})`$. The uniform rank-one Kummer degree theorem for $`e\mid ew`$ bounds this extension degree from below by $`e/C_\beta`$, with $`C_\beta`$ independent of both integers. On the other hand $`K_0(\zeta)\subset K`$ and $`K_0(\zeta)\subset F`$, so adjoining $`\alpha`$ to $`F`$ costs at most $`[K:K_0(\zeta)]=e/[K_0(\zeta):K_0]`$. Therefore

```math
       [K_0(\zeta):K_0]\le C_\beta,\qquad
       \varphi(w)\le t C_\beta,\qquad \alpha^e=\beta/\zeta.              \tag{5}
```

Only finitely many roots of unity occur in (5). For this finite list of nontorsion units $`\gamma=\beta/\zeta`$, every counted $`x`$ satisfies $`P_\gamma(x^e)=0\bmod p`$ for some $`e\le n`$, where $`P_\gamma`$ is the minimal polynomial. This follows from divisibility of $`P_\gamma(T^e)`$ by $`P`$ over the integers. Each fixed $`\gamma`$ supplies at most $`(\deg P_\gamma)n(n+1)/2`$ roots, by summing the degrees over all exponents. Its dyadic upper tail for counts exceeding $`A\ln p`$ has logarithm at most $`-(2/\ln2-o_\gamma(1))\ln A\ln\ln A`$. A finite union and scaling $`A`$ by the list size preserve the leading coefficient. [Perucca–Sgobba–Tronto, cyclotomic Kummer degree](https://orbilu.uni.lu/handle/10993/42470) · [Dyadic tail for one fixed unit](the-density-tail-of-multipliers-coming-from-one-algebraic-unit.md)

Finally, the Galois group of the splitting field acts on the lattice generated by the conjugates modulo torsion. Its image in $`\mathrm{GL}_r(\mathbb Z)`$ is finite and the orbit of the class of $`\alpha`$ has size $`t`$. In particular $`t\le\exp[O(r\ln(2r))]`$ by Minkowski's finite subgroup bound. This proves (2) for every fixed $`r_0`$. More quantitatively, for each fixed $`\varepsilon>0`$, at most $`p^{\varepsilon/2+o(1)}`$ marks have $`tH\le\varepsilon Q`$ by the preceding catalogue bound. If a retained prime has at least $`p^\varepsilon`$ counted marks, all but this many satisfy $`t\gg_\varepsilon Q`$, and hence $`r\gg\ln Q/\ln\ln Q`$. The argument leaves open the count for labels of unbounded conjugate rank. [Serre, Minkowski's theorem](https://www.college-de-france.fr/media/jean-pierre-serre/UPL3821667391778701726_6___Bounds_for_the_orders.pdf#page=4) · [Finite subgroup order estimate, Lemma 5.8](https://arxiv.org/pdf/1511.02212#page=30)

## Excluding all normalized degrees through 54

Every label at a passing mark has $`t\ge56`$ and $`r\ge4`$. The polynomial $`P_\beta`$ is primitive in the sense of the degree tables: a polynomial in $`T^j`$ with $`j>1`$ has two roots with torsion ratio, whereas the conjugates of $`\beta^m`$ are all distinct. Its degree is even by reciprocity and noncyclotomicity. In degrees $`2,4,6`$ the exhaustive list with measure below $`1.3`$ is empty. Among even degrees from eight through 54 the certified minima all exceed $`e^{0.16237}<1.177`$ except in degree ten. There the second entry exceeds $`1.216`$, so up to sign on the variable the only possible polynomial is Lehmer's. Since a finite subgroup of $`\mathrm{GL}_3(\mathbb Q)`$ has order dividing $`48`$ by Minkowski's formula, rank at most three already excludes degree ten and all degrees exceeding 48. It remains to exclude the degree-ten possibility at every rank. [Mossinghoff–Rhin–Wu, Theorem 1 and Table 1](https://doi.org/10.1080/10586458.2008.10128872) · [Mossinghoff's complete degree-ten list](https://raw.githubusercontent.com/mossinghoff/Mahler-Measure-Database/main/AllSmallMeasures_200.txt)

Choose an embedding sending $`\beta`$ to the exterior real root up to sign, absorbing any minus sign into $`\zeta`$. Thus $`K_0=\mathbb Q(\tau)\subset\mathbb R`$, $`[K:K_0]=e`$ and $`\alpha^e=\tau/\zeta`$. The field $`K_0`$ has no nontrivial abelian subfield. Its totally real trace field $`T=\mathbb Q(\tau+\tau^{-1})`$ has degree five. Its polynomial $`Y^5+Y^4-5Y^3-5Y^2+4Y+3`$ follows by dividing Lehmer's polynomial by its middle power and has nonsquare discriminant $`36497`$. Thus $`T`$ is not cyclic. A real quadratic subfield would compose with $`T`$ to make $`K_0`$ totally real, contrary to its nonreal embeddings. An imaginary quadratic subfield is excluded by the real embedding. A cyclic quintic distinct from $`T`$ would give a degree-five extension of $`T`$ inside $`K_0`$, although $`[K_0:T]=2`$. These cases exhaust the prime-degree cyclic subfields of an abelian extension of degree dividing ten.

Let $`w`$ be the order of the adjusted $`\zeta`$, and put $`F=K_0(\mu_{ew})`$. The extension $`F(\tau^{1/e})/F`$ has cyclic Galois group of order $`D\mid e`$, acting by multiplication by $`D`$th roots of unity. Thus $`b=\tau^{D/e}>0`$ lies in $`F`$. The group of $`F/K_0`$ is abelian, so all conjugates of $`b`$ over $`K_0`$ are fixed by complex conjugation. As real roots of $`Y^{e/D}-\tau`$ they belong to $`\{b,-b\}`$, hence $`b^2\in K_0`$. This nontorsion unit has degree at most ten and measure at most $`\tau^{2D/e}`$ by its absolute height. The certified degree bound gives $`M(b^2)\ge\tau`$, so $`e/D\le2`$. As in (5), $`[K_0(\zeta):K_0]\le e/D`$. The trivial abelian intersection gives $`\varphi(w)\le2`$. For $`w\in\{1,2,3,4,6\}`$ some $`1\le v\le3`$ satisfies $`\zeta^v=\pm1`$.

Now $`\alpha^{ev}=\pm\tau^v`$ and $`1<\tau^v<2`$. In a lane of $`l`$ positions spaced $`ev`$ apart the support has at least $`\tau^{vl}`$ elements. For a positive ratio $`a\in(1,2]`$, the successive gaps between distinct binary sums are at most one: at each step the new translate starts within one of the preceding maximum or below it, since $`a^{l-1}-(a^{l-1}-1)/(a-1)\le1`$. The total span is $`(a^l-1)/(a-1)`$, giving at least $`a^l`$ sums. For a negative ratio, complementing the odd digits translates the support to the positive-ratio case. Partition the $`ev`$ residue lanes into $`v`$ groups of $`e`$ consecutive residues. In each group the lane directions are independent over $`K_0`$ by the degree $`[K:K_0]=e`$. Some group contains at least $`n/v`$ actual sites, so its product of support sizes is at least $`\tau^n>p^B`$. The exact native partition rules this out at a passing mark.
