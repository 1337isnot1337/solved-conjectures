# How often powers visit a fixed-rank progression at every prime

Let $`p`$ be prime, $`x\in\mathbb F_p^\times`$ and $`1\le n\le\mathop{\mathrm{ord}}_p(x)`$. Fix an integer $`r\ge1`$. For any progression

```math
  P=y+\sum_{j=1}^{r}[0,L_j-1]a_j\subseteq\mathbb F_p,\qquad
  V=\prod_{j=1}^{r}L_j,\qquad D=\log(2V),
```

let $`m`$ count the powers $`x^i\in P`$ for $`0\le i\lt n`$. The lengths are positive integers. The representation may have repeated steps and need not be proper. At every prime,

```math
   \frac mn\ll_r
        \left(\frac{D}{n}\right)^{1/4}
          +\left(\frac{D}{\log p}\right)^{1/2}.                         \qquad (1)
```

In particular, at $`n\asymp\log p`$ every fixed-rank progression of volume $`p^{o(1)}`$ receives $`o(n)`$ jumps, uniformly in its translate and steps. This holds for jumps from any starting vertex by translating $`P`$. The one-dimensional theorem gives the sharper order $`O(D)`$ for the number of visits at logarithmic width. [Sharp interval bound](how-often-geometric-powers-visit-short-arithmetic-progressions.md)

## A short relation with bounded coefficients

Write $`Q=\log p`$ and $`B=\log(C_rV)`$, where $`C_r=(r+2)(r+1)!`$, so $`B\asymp_r D`$. We can assume $`m\ge2(r+2)`$ and $`B<Q/4`$, since otherwise (1) follows directly. Partition the $`n`$ sites into $`\lfloor m/(r+2)\rfloor`$ intervals of lengths differing by at most one. One contains at least $`r+2`$ hits and has length $`O_r(n/m)`$.

At every hit choose coordinates $`u_{ij}\in[0,L_j-1]`$. Among any $`r+2`$ columns $`(1,u_{i1},\ldots,u_{ir})`$ there is a nonzero integer relation with coefficient absolute sum at most $`C_rV`$. Indeed, choose a minimally dependent subset of size $`s+1`$ and restrict to $`s`$ independent rows. Its signed $`s`$-row minors give a relation valid on all rows. Each minor has size at most $`s!V`$ by expansion of the determinant, including when its rows contain the initial row of ones. The relation therefore holds among the powers $`x^i`$ modulo $`p`$. Applying this inside the selected interval gives a nonzero polynomial vanishing at $`x`$, of degree $`O_r(n/m)`$ and coefficient absolute sum at most $`C_rV`$, after shifting its smallest exponent to zero.

The reduction is nonzero because its coefficient bound is less than $`p`$. Choose a primitive irreducible integer factor $`F`$ vanishing at $`x`$ modulo $`p`$, of degree $`d`$ with root $`\alpha`$. Write $`H=\log M(F)`$ and $`h=H/d`$ for its absolute logarithmic height. We have

```math
                  d\ll_r n/m,\qquad H\le B .                           \qquad (2)
```

Indeed integer factors have Mahler measure at least one and the measure of the host polynomial is bounded by its maximum magnitude on the unit circle. If $`dB>Q/4`$, (2) gives $`m/n\ll_r B/Q`$, which suffices. Henceforth $`dB\le Q/4`$.

If $`\alpha`$ is a root of unity of order $`j`$, then $`x^j=1`$ since $`F`$ divides $`T^j-1`$. Thus $`n\le j\le2\varphi(j)^2=2d^2`$, since factoring $`\varphi(j)^2/j`$ over prime powers shows that every odd prime factor contributes at least one and the factor from two contributes at least one half. By (2), $`m\ll_r\sqrt n`$, proving (1) in this case.

## Transfer on windows adapted to the height

Assume $`\alpha`$ is nontorsion, so $`H>0`$. Partition all sites into intervals of length $`T=\lfloor Q/(2H)\rfloor`$, allowing a shorter final interval. There are at most $`1+4nH/Q`$ such intervals since $`H\le B\le Q/4`$. Every determinant relation above within any one interval gives an integer polynomial $`G`$, after subtracting its smallest exponent, with $`\deg G<T`$ and $`\log\|G\|_1\le B`$. It vanishes at $`\alpha`$. Otherwise $`p`$ divides the nonzero integer resultant $`\mathop{\mathrm{Res}}(F,G)`$, since both reductions vanish at $`x`$. The product over the complex roots gives

```math
       \|G\|_1^d M(F)^{\deg G}
       \le \exp(dB+TH)\lt p .                                         \qquad (3)
```

The leading coefficient of a nonmonic $`F`$ is included in $`M(F)`$ in the product over its complex roots.

Let $`g`$ be the gap between the largest two nonzero exponents of any integer relation $`G(\alpha)=0`$. Then

```math
                          g h\le\log\|G\|_1.                            \qquad (4)
```

Write $`a`$ for the leading coefficient and $`S`$ for the sum of the absolute values of the remaining coefficients. At every expanding archimedean place, comparison with the leading monomial gives $`|\alpha|^g\le S/|a|`$. At finite expanding places the ultrametric inequality gives $`|\alpha|_v^g\le |a|_v^{-1}`$. In the usual local-degree average defining the height, the archimedean contribution to $`g h`$ is at most $`\log(\max(|a|,S)/|a|)`$ and the finite contribution at most $`\log|a|`$. This proves (4).

Take $`s=\lfloor B/h\rfloor+1`$. A single interval of length $`T`$ cannot contain $`r+2`$ hit indices at successive distances at least $`s`$. Any nonzero determinant relation on them has at least two nonzero coefficients, since its coefficients sum to zero. Applying (3) and (4) would give $`s h\le B`$. Greedily selecting hit indices at that spacing therefore gives at most $`r+1`$ selections, each accounting for at most $`s`$ hits. Combining the number and occupancy of the intervals gives

```math
       \frac mn\ll_r \frac{B}{nh}+\frac{dB}{Q}.                        \qquad (5)
```

Here $`B/h\ge1`$ by (2). The dependence of the window length on $`H`$ cancels the reciprocal height in the second term.

For completeness, $`h\gg d^{-3}`$ by an elementary power-sum argument. A nonintegral algebraic number or an integral nonunit has $`M(F)\ge2`$ from the leading or constant coefficient. For an algebraic unit take a prime $`4d<q\le8d`$ by Bertrand's postulate and let $`R`$ be the largest conjugate modulus. If $`R^{8d^2}\le2`$ then all power sums $`s_j,s_{qj}`$ for $`1\le j\le d`$ are integers of magnitude at most $`2d`$, and $`s_{qj}\equiv s_j\bmod q`$ by the Frobenius congruence. They are consequently equal. Newton's identities give the same conjugate multiset after raising to the $`q`$th power. This permutes a finite set of nonzero numbers, which forces every member to be a root of unity. For a nontorsion unit we obtain $`h\ge(\log R)/d>(\log2)/(8d^3)`$. Inserting this and $`d\ll_r n/m`$ into (5), at least one of its two terms is at least a constant times $`m/n`$. The first gives the fourth-root term of (1), the second its square-root term.

A stronger quantitative estimate follows from Dobrowolski's theorem. Put $`f(v)=(\log(e^e+v)/\log\log(e^e+v))^3`$ and assume $`D\le n`$. The lower bound $`H\gg1/f(d)`$ for nontorsion units also holds for nonunits since $`H\ge\log 2`$. With $`\theta=m/n>0`$, (2) and (5) imply $`\theta^2\ll_r (D/n)f(1/\theta)+D/Q`$. If $`\theta\ge\sqrt{D/n}`$ then $`f(1/\theta)\le f(\sqrt{n/D})`$, since $`f`$ is increasing. Consequently in (1) its fourth-root term may be replaced by $`\sqrt{(D/n)f(\sqrt{n/D})}`$. The torsion bound already has this strength. [Dobrowolski's measure bound](https://doi.org/10.4064/aa-34-4-391-401)

## Sets with many additive quadruples

In the additive graph on $`\mathbb F_p`$ with $`2n`$ equally likely labeled jumps $`\pm x^i`$, let $`\Phi(A)`$ be the probability of leaving a nonempty set $`A`$ from a uniformly chosen point of $`A`$. Write $`E(A)=\#\{(a,b,c,d)\in A^4:a+b=c+d\}`$. For any fixed $`c_0>0`$ and $`D_0\ge1`$ there are $`\eta,\delta>0`$ such that, for **every** sufficiently large prime,

```math
  c_0\log p\le n\le\mathop{\mathrm{ord}}_p(x),\qquad
  |A|\le p^\eta,\qquad E(A)\ge |A|^3/D_0
          \quad\Longrightarrow\quad \Phi(A)\ge\delta .                 \qquad (6)
```

Let $`\mu`$ be uniform on $`A`$ and $`T\mu`$ its law after one signed jump. The total variation distance of $`\mu`$ from a translate by $`g`$ equals the fraction of points leaving $`A`$ under that jump. Convexity gives $`\|\mu-T\mu\|_{\mathrm{TV}}\le\Phi(A)`$. If the right side of (1), including its constant, is $`u`$ for a fixed progression $`P`$, then $`T\mu(P)\le u`$ because the same occupation bound applies to both signs from every starting point. Hence

```math
                 \frac{|A\cap P|}{|A|}\le\Phi(A)+u .                   \qquad (7)
```

Balog–Szemerédi–Gowers gives a subset $`A'\subseteq A`$ of size at least $`\rho |A|`$ and doubling at most $`C`$, with $`\rho>0`$ and $`C`$ depending only on $`D_0`$. Green–Ruzsa puts $`A'`$ inside a proper coset progression of rank at most $`r=r(D_0)`$ and size at most $`C'|A|`$. For $`\eta<1/2`$ and $`p`$ large the subgroup is trivial, since the only nontrivial subgroup of the additive prime field is the entire field. Properness makes the volume equal to the size, and a singleton admits one length-one coordinate. [Balog–Szemerédi–Gowers, Theorem 1.6](https://arxiv.org/pdf/math/0701585#page=2) · [Green–Ruzsa, Theorem 1.1](https://arxiv.org/pdf/math/0505198#page=2)

For $`V\le C'p^\eta`$ and $`n\ge c_0\log p`$ the bound $`u`$ in (7) is at most $`O_r((\eta/c_0+o(1))^{1/4}+(\eta+o(1))^{1/2})`$. Choose $`\eta=\eta(c_0,D_0)>0`$ so small that this is less than $`\rho/2`$ at all sufficiently large primes. Since $`A\cap P`$ contains $`A'`$, (7) proves (6) with $`\delta=\rho/2`$. In particular, along any such sequence with $`|A|=p^{o(1)}`$ and $`\Phi(A)\to0`$, the normalized additive energy $`E(A)/|A|^3`$ tends to zero. [A stronger bound on progression intersections outside a small set of primes](how-much-of-a-small-cut-can-lie-in-arithmetic-progressions.md)

For the binary support itself, (1) also controls how many shifts preserve a given fraction of the support. At logarithmic width, tracking the progression rank gives a bound on all higher overlap moments with the zero shift removed. [Overlap estimates and their dependence on rank](tensor-overlap-moments-for-the-original-binary-support.md#a-scale-dependent-expansion-factor).

## Testing cuts of prescribed size and small energy

Let $`A`$ have $`k`$ points in any labeled additive Cayley graph on $`\mathbb F_p`$ with $`p`$ odd. Given integers $`k=o(M)`$ and $`M=o(p)`$, on the same graph there is a set $`B`$ of **exactly** $`M`$ points with

```math
 \Phi(B)\le\Phi(A)+o(1),\qquad
 E(B)\ll \frac{M^4}{p}+\frac{M^2}{k^2}E(A)
      \ll \frac{M^4}{p}+M^2 k.                         \qquad (8)
```

The error is uniform as $`k/M,M/p\to0`$. Put $`s=(M/p)^{1/3}`$, $`L=\lceil(1+s)M/k\rceil`$, and take $`U`$ to be the union of $`L`$ independent uniformly random translates of $`A`$. The expected overlap loss $`Lk-|U|`$ is at most $`\binom{L}{2} k^2/p`$. Since $`Lk-M\ge s M`$, we have $`|U|\ge M`$ with probability tending to one. Count additive quadruples with multiplicity in the translates. At most $`2L^2`$ ordered choices of four centers have the same multiset of indices on both sides, each contributing $`E(A)`$. For any other choice the signed sum of centers is uniform, since one coefficient is $`\pm1`$ or $`\pm2`$ modulo the odd prime. Its expected contribution is $`k^4/p`$. Markov's inequality gives an outcome with $`|U|\ge M`$ and $`E(U)\le4[(Lk)^4/p+2L^2E(A)]`$. Delete $`|U|-M`$ points. Before deletion the average number of escaping points per jump is at most $`Lk\Phi(A)`$. For any jump, each deleted destination creates at most one more escaping point. Division by $`M`$ and $`Lk/M\le1+s+k/M`$ give (8).

For the power graph, subpower cuts with $`k=p^{o(1)}`$ and $`\Phi(A)\to0`$ would therefore produce, at those same primes and multipliers, cuts of size $`M=\lfloor p^\eta\rfloor`$ with $`\Phi(B)\to0`$ and $`E(B)=M^{2+o(1)}`$ at each fixed $`0\lt\eta\lt1/2`$. Here the exponent two is minimal since $`E(B)\ge M^2`$. When the escape fraction tends to zero, the $`n`$ distinct differences $`x^i`$ alone force a factor growing with the width. They contribute at least $`n|B|^2(1-\Phi(B))^2`$ by Cauchy–Schwarz, as the escape fractions for opposite jumps agree. More quantitatively, fix $`\eta`$ in this range and $`\theta,c>0`$. If all $`M`$-point sets with $`E(B)\le M^{2+\theta}`$ have $`\Phi(B)\ge c`$ at a given large prime and multiplier, then all $`A`$ of size at most $`p^\xi`$ have $`\Phi(A)\ge c/2`$ for any fixed $`0\lt\xi\lt\min(\eta,\eta\theta)`$. This follows pointwise from (8), so any exceptional-prime count for the former test also bounds that of the latter.

A converse estimate holds for a multiplier whose first $`n`$ powers contain a dissociated list of $`b`$ sites, meaning all their binary subset sums are distinct. If $`\Phi(A)`$ is sufficiently small in absolute terms, then

```math
                         E(A)\ge |A|^2\exp(c_1 b)                       \qquad (9)
```

for an absolute $`c_1>0`$. Indeed, at least $`(1-\sqrt{\Phi(A)})n`$ indices have escape fraction at most $`\sqrt{\Phi(A)}`$. Translate the $`b`$ indices by each of the $`2n-1`$ possible differences of positions. Counting pairs gives a translate meeting this good set on $`v\ge b(1-\sqrt{\Phi(A)})n/(2n-1)`$ sites. The retained powers are still dissociated since index translation multiplies all values by one common scalar. Let $`S`$ be the walk holding with probability $`1/2`$ and otherwise jumping uniformly by either sign of one of these powers. Its spectrum lies in $`[0,1]`$, and its one-step escape from $`A`$ is at most $`\sqrt{\Phi(A)}/2`$. Spectral Jensen's inequality for the indicator of $`A`$ with the counting inner product, followed by Cauchy–Schwarz on the difference multiplicities, gives for integers $`t\ge1`$

```math
 |A|^2(1-\sqrt{\Phi(A)}/2)^{2t}
 \le \langle 1_A,S^t1_A\rangle^2
 \le E(A) S^{2t}(0,0)
 \le E(A)\left(\frac{1+e^{-2t/v}}2\right)^v .
```

The last inequality is the lazy return estimate for a dissociated list. Take $`t=v`$ to get (9). In particular, a lower bound $`b\ge\beta n`$ at $`n\ge c_0\log p`$ excludes low escape for the $`M`$-point test above as soon as $`\eta\theta<c_1\beta c_0`$. [Lazy return estimate, equation (2a)](which-graph-measures-growth-of-binary-sums-in-a-prime-cycle.md)
