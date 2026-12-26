# Which relations of cost six can occur at a slow multiplier?

Fix $`C,D,\kappa>0`$, put $`n=\lceil C\ln p\rceil`$, and let $`x\in\mathbb F_p^\times`$ have order at least $`\kappa n`$. A relation is a nonzero integer polynomial $`F`$ with $`F(x)=0`$. Its cost is $`\sum_j|F_j|`$ after collecting its coefficients. Remove the lowest power of $`T`$ to measure its exponent span. If **one relation of cost at most five** has span at most $`Dn`$, then, at every sufficiently large prime,

```math
 \max_z\Pr\!\left(\sum_{i=0}^{n-1}\xi_i x^i=z\right)\le e^{-c n},
 \qquad |S_n(x)|\ge e^{c n},                                           \tag{1}
```

where the digits are independent fair bits, $`S_n(x)`$ is their sumset and $`c=c(C,D,\kappa)>0`$. The same conclusion holds at cost six except for the following two forms, up to a monomial and an overall sign.

- A pair $`A(T)\pm T^m A^*(T)`$ of disjoint signed trinomials, where $`A^*(T)=T^{\deg A}A(1/T)`$, $`A(0)=\pm1`$, $`A^*\ne\pm A`$, $`m>40\deg A`$, and $`A^*`$ has at least two roots outside the unit circle, counted with multiplicity.
- A four-term relation with two repeated coefficients,

```math
       1+\epsilon T^{a+b}+2sT^a(1+\epsilon T^{b-a}),
       \qquad 0\lt a\lt b,\quad s,\epsilon\in\{-1,1\}.                      \tag{2}
```

The two forms are necessary conditions for a small exponent in (1). Their appearance alone gives no upper bound on binary growth.

## Factors of the integer relation

Let $`P`$ be a primitive irreducible nontorsion factor of the trimmed host. Its Mahler measure is at least two if a leading or constant coefficient of $`P`$ has absolute value greater than one. For nonreciprocal units Smyth gives the larger-than-one bound of the plastic number. It suffices to consider a reciprocal unit root $`\alpha`$ of degree $`d`$. Two quantitative facts will be used. Some conjugate has modulus $`R`$ with $`d\ln R\ge(\ln2)/4`$. Also, an integer relation on $`k`$ sites of span $`N`$ at $`\alpha`$ gives $`M(\alpha)\ge1+0.31d/(k!N)`$. [Dimitrov, Theorem 1](https://arxiv.org/abs/1912.12545) · [Dobrowolski, Lemma 1](https://www.impan.pl/shop/publication/transaction/download/product/83526#page=3) · [Smyth’s theorem](https://doi.org/10.1112/blms/3.2.169)

At cost at most six, the gap from the highest to the second-highest site is at most $`10d`$. At an expanding conjugate the root equation gives $`R^{\mathrm{gap}}\le5`$. Reversal gives the same estimate at the bottom. With three or fewer sites the whole span is at most $`20d`$ whenever there is a relation. We also use the sharper estimate that if the two highest coefficients are both signs, the third-highest exponent is within $`35d`$ of the highest. The proof for six signed terms uses only the two leading signs and a total remaining coefficient length at most four. In the dyadic residue class containing the leading exponent the triangle bound stays four, including when an individual lower coefficient has magnitude greater than one. The two inequalities for the expanding conjugates and the ensuing degree bound are therefore identical. [Top-three bound and its numerical constants](a-factor-gap-for-six-signed-terms-outside-reciprocal-trinomial-pairs.md#the-widths-of-the-two-triples)

**Four occupied sites.** Write the trimmed relation as $`U+T^m V`$ with two binomials $`U,V`$ of nonzero constant terms. Both degrees are at most $`10d`$. Since $`\alpha^{-1}`$ is a conjugate, $`\alpha`$ annihilates

```math
                U(T)U(T^{-1})-V(T)V(T^{-1}).                           \tag{3}
```

If (3) is nonzero, it has at most five sites and span at most $`20d`$, giving $`M(\alpha)\ge1+0.31/(20\cdot5!)`$. If (3) vanishes identically, its extreme exponents, extreme coefficients and constant coefficient show that the two binomials have equal degrees, equal products of coefficients and equal sums of squared coefficients. Thus $`V=\pm U`$ or $`V=\pm U^*`$. In the first case any unit root is torsion since a rational power of it is a rational unit. This also handles the second case if the two coefficients have equal magnitude. Otherwise the cost is even and at least six. At cost six the reciprocal host has endpoint magnitude $`|A|`$ and interior magnitude $`|B|`$ with $`\{|A|,|B|\}=\{1,2\}`$. At any exterior conjugate $`z`$ its equation gives

```math
            |z|^b=\frac{|A+Bz^a|}{|B+Az^a|}.
```

The denominator is nonzero since $`A^2\ne B^2`$. When $`|A|>|B|`$, the squared denominator minus the squared numerator is $`(A^2-B^2)(|z|^{2a}-1)>0`$. Thus only (2) survives. In particular the four coefficients of magnitudes $`2,1,1,1`$ have the uniform gap just proved. They also give $`N\le45d`$ for a nontorsion unit factor. Orient the host so the highest two coefficients are signs. The distance from the top to the third site is at most $`35d`$, and the first gap from the bottom is at most $`10d`$. The general nonreciprocal quadrinomial theorem also gives a gap at bounded coefficient height. [Primitive-width bound for nonreciprocal hosts](a-degree-bound-in-the-coefficient-height-for-reciprocal-factors-of-quadrinomials.md)

**Five occupied sites.** With five signs the known degree bound is $`d\ge N/70`$, giving $`M(\alpha)\ge1+31/840000`$. The other possibility has magnitudes $`2,1,1,1,1`$. Orient the host so its two highest coefficients are signs. Split off its two lowest terms as $`U`$ and write the three others as $`T^m V`$. Then $`\deg U\le10d`$, $`\deg V\le35d`$, and (3) again vanishes at $`\alpha`$. Its constant coefficient is nonzero. The two squared coefficient lengths are five and three, or two and six, according to the location of the doubled coefficient. The difference has at most nine sites and span at most $`70d`$. It follows that $`M(\alpha)\ge1+0.31/(70\cdot9!)`$. [Signed five-term degree bound](a-uniform-gap-for-factors-of-signed-five-term-polynomials.md)

With six occupied sites all coefficients are signs. The signed six-term theorem gives $`M(\alpha)\ge1+0.31/(70\cdot12!)`$ outside the first displayed family. In that family a factor below this bound must have $`\deg A\le35d`$. Thus the two uniform measure floors for the preceding classification are $`1+31/840000`$ at cost five and $`1+0.31/(70\cdot12!)`$ outside the two exceptions at cost six. [Signed six-term factor gap](a-factor-gap-for-six-signed-terms-outside-reciprocal-trinomial-pairs.md)

## Transfer at the original prime and width

Let $`E`$ be minus the natural logarithm of the largest atom. For small $`E/n`$, the observed-atom lift supplies a monic algebraic unit $`\alpha`$ with a reduction to this $`x`$ and

```math
     d\ll_C E/\ln(2+n/E),\qquad H=\ln M(\alpha)\ll_C E/n.
```

If the label is cyclotomic the same proof gives $`E\gg\min(n,\mathop{\mathrm{ord}}_p x)`$, already enough for (1). Otherwise each modular relation of cost at most six and span at most $`Dn`$ holds at this one nontorsion label once $`E/n`$ is sufficiently small. Indeed a nonzero native value would have nonzero integral norm divisible by $`p`$ and bounded by $`6^d e^{DnH}<p`$. Taking $`c`$ small in terms of the two measure floors now gives (1). In particular, among multipliers with $`E\le cn`$ there are at most $`O_D(n^4)`$ marks per prime admitting any cost-six relation of this width. The first exceptional family has three free exponents, the second has two, and each polynomial has degree at most $`Dn`$. [Observed-atom lift and norm separation](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom)

The smaller exponent in (2) obeys two restrictions if $`H\to0`$ along a sequence of nontorsion factors,

```math
             \frac{a}{a+b}\ll H^2,\qquad \liminf aH\ge\ln 2.            \tag{4}
```

The first is the sparse end-gap bound, since both extreme gaps equal $`a`$. For the second suppose $`e^{aH}\le2-\varepsilon`$ on a subsequence with fixed $`\varepsilon>0`$. Every exterior conjugate then has $`|z|^a\le2-\varepsilon`$. The ratio above gives $`|z|^b\le5/\varepsilon`$. Dimitrov implies $`d\gg_\varepsilon b`$, whereas Dobrowolski applied to (2) gives $`d\ll(a+b)H=o(b)`$. This proves (4). [End gaps for arbitrary rational coefficients](coefficient-independent-end-gaps-for-factors-of-sparse-polynomials.md)

## Consequence for quadruples of polygon vertices

Give distinct exponent sites in the original window arbitrary signs and suppose the signed steps sum to zero. For a random cyclic order of these $`m`$ steps, the partial-sum vertices form a $`B_4`$ set if all their unordered four-term sums, allowing repetitions, are distinct. At $`n=\lceil\log_2p\rceil`$ and $`\mathop{\mathrm{ord}}_p x>\sqrt p`$, the random-order theorem gives probability $`1-O(1/m)`$ when there are no relations of cost at most four and no forbidden adjacent pairs. Such a pair has same-sign coefficients in a relation of cost $`w\le8`$, each of magnitude at least $`w-4`$. At a slow mark there are no relations through cost five. For $`w=7,8`$ the pair leaves at most one unit of cost for other sites, so the relation uses at most three sites. The same applies at $`w=6`$ unless its magnitudes are $`2,2,1,1`$. The native lift works with eight in place of six, and the end-gap argument with $`R^{\mathrm{gap}}\le7`$ rules out all of these shorter lists. Consequently the only possible forbidden pair is formed by the two interior sites of (2) in a translate of its support. At each prime at most $`O(n^3)`$ slow marks permit such a pair, before testing the signs or choosing the polygon. At every other slow mark the $`B_4`$ probability is $`1-O(1/m)`$ on every signed zero support of growing size. [Random cyclic orders and forbidden neighbors](when-a-random-order-of-geometric-steps-has-sidon-vertices.md)
