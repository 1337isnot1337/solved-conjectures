# When a random polynomial shares a root with its reversal

Let $`F(T)=\sum_{i=0}^{N-1}c_iT^i`$ have independent coefficients uniform on $`\{-1,0,1\}`$, and take its reversal at the same width, $`F^*(T)=T^{N-1}F(1/T)`$. Let $`R_N`$ be the probability that $`F,F^*`$ share a nonzero complex root other than a root of unity. The zero polynomial counts. Then

```math
 \inf_{\alpha}\log M(\alpha)>0
 \quad\Longleftrightarrow\quad
 R_N\le e^{-cN}\ \text{for some }c>0\text{ and all sufficiently large }N,       \tag{1}
```

where the infimum is over nontorsion algebraic units. This is Lehmer's conjecture. Unconditionally, for an absolute $`c>0`$ and all sufficiently large $`N`$,

```math
                 R_N\le\exp\!\left[-cN
                    \left(\frac{\log\log N}{\log N}\right)^3\right].             \tag{2}
```

Both upper bounds also apply to independent fair signs $`c_i\in\{-1,1\}`$. In particular (2) bounds the probability that a random Littlewood polynomial has a non-root-of-unity zero exactly on the unit circle. Such a zero $`\alpha`$ satisfies $`\alpha^{-1}=\bar\alpha`$, and the coefficients are real. The converse in (1) uses ternary coefficients.

## Two binary fibers

Let $`f,g`$ be homomorphisms from $`\mathbb Z^r`$ into abelian groups. Suppose $`x\mapsto(f(x),g(x))`$ is injective on $`\{0,1\}^r`$. For any fibers $`A,B`$ of $`f,g`$ on that cube, respectively, the map $`(x,y)\mapsto x+y`$ from $`A\times B`$ into $`\{0,1,2\}^r`$ is injective. Indeed, equal sums give $`x-x'=y'-y`$ in both kernels, and hence $`x=x'`$. Thus for independent uniform binary vectors $`X,Y`$,

```math
 \sup_a\Pr(f(X)=a)\,\sup_b\Pr(g(Y)=b)\le(3/4)^r.                             \tag{3}
```

When the targets lie in the same group, every atom of $`f(X)+g(Y)`$ is bounded above by the smaller of the two maximum atoms, and therefore by $`(\sqrt3/2)^r`$.

## Conditioning on the reflected coefficients

Write $`H(\alpha)=\log M(\alpha)`$. For either coefficient law, the probability of a common root which is a nontorsion unit with $`H(\alpha)\ge h>0`$ is at most

```math
                         C N e^{-cN\min(1,h)}                                 \tag{4}
```

with absolute constants. To prove this, first reveal the sums $`a_i=c_i+c_{N-1-i}`$ for $`0\le i<\lfloor N/2\rfloor`$ and the middle coefficient when $`N`$ is odd. This determines $`S=F+F^*`$. The probability $`S=0`$ is at most $`2^{-\lfloor N/2\rfloor}`$. Otherwise there are at most $`N-1`$ candidate roots. Only consider the nontorsion algebraic units among them. A root of $`S`$ need not be a unit, since its leading coefficient can have magnitude two. Every nonzero root of a nonzero $`F`$ is a unit, since trimming its initial zeros and multiplying by its leading sign gives a monic polynomial with constant coefficient $`\pm1`$. The case $`F=0`$ was included in $`S=0`$.

For ternary digits call a site visible when $`|a_i|\le1`$, an event of probability $`7/9`$. For fair signs use $`a_i=0`$, of probability $`1/2`$. Among the disjoint pairs of sites $`(0,1),(2,3),\ldots`$ in the revealed half, let $`K`$ be the set of starts of pairs with both sites visible. These tests are independent, so $`|K|\ge c_1N`$ except with probability $`Ce^{-c_1N}`$ for an absolute $`c_1>0`$.

Fix any candidate $`\alpha`$ after this revelation. There exists $`I\subseteq K`$ of size at least $`c_2|K|\min(1,H(\alpha))`$ on which the powers $`\alpha^i`$ have distinct binary subset sums. Indeed the ordinary length-$`N`$ interval contains a set of at least $`c_0N\min(1,H(\alpha))`$ such powers. Its $`2N-1`$ translates with shifts between $`1-N`$ and $`N-1`$ cover every site of $`K`$ with multiplicity equal to the size of that set. One translated intersection gives the claim, since multiplying by a power of $`\alpha`$ preserves distinct sums. [Uniform dissociation bound for powers](periodic-dissociated-powers-and-the-mahler-gap.md#erasing-positions-from-prescribed-supports)

The remaining differences $`b_i=c_i-c_{N-1-i}`$ are independent conditional on the sums. At a visible ternary site with $`|a_i|=1`$, $`b_i`$ is a fair choice from $`\{-1,1\}`$. With $`a_i=0`$ it is uniform on $`\{-2,0,2\}`$, which can be sampled as a fair choice from $`\{-2,0\}`$ with probability $`2/3`$, and as $`2`$ otherwise. Thus each visible site supplies, with probability at least $`2/3`$, a fair binary digit of spacing two and a known translation. In the sign model every visible difference is uniform on $`\{-2,2\}`$ and the common spacing is four.

Now reveal these mixture choices, and retain a pair in $`I`$ when both sites supply a fair digit. Given the earlier sums, these events are independent with probabilities at least $`4/9`$. Write $`J`$ for the retained starts. Condition on all differences outside their pairs. At $`\alpha`$ the remaining randomness in $`F-F^*`$ is a translation of a common nonzero scalar times the sum of two independent binary sums, with weights $`w_i,w_{i+1}`$ for $`i\in J`$, where

```math
 w_i=\alpha^i-\alpha^{N-1-i},\qquad
 w_{i+1}-\alpha^{-1}w_i=(\alpha-\alpha^{-1})\alpha^i.                         \tag{5}
```

The two corresponding sums with the *same* input bits give a jointly injective map. Equality in both would give equality of the binary sums of $`\alpha^i`$ on $`J\subseteq I`$ by (5), since $`\alpha^2\ne1`$. Applying (3) to the two independent inputs actually sampled bounds the chance of hitting zero by $`(\sqrt3/2)^{|J|}`$. Averaging the mixture choices gives at most $`[1-(4/9)(1-\sqrt3/2)]^{|I|}`$. A common root of $`F,F^*`$ must make $`F-F^*`$ vanish. Summing over the candidates and adding the two exceptional probabilities proves (4).

A uniform Mahler gap gives the upper implication of (1). Without a gap, every candidate unit still has degree below $`N`$. Dobrowolski's lower bound gives $`H(\alpha)\ge c(\log\log N/\log N)^3`$ uniformly in these degrees for large $`N`$, treating bounded degrees by Northcott finiteness. Insert this in (4) and absorb the factor $`CN`$ to obtain (2). [Dobrowolski's degree bound](https://doi.org/10.4064/aa-34-4-391-401)

## A fixed source for the converse

If Lehmer's conjecture fails, there are nontorsion units with $`H(\alpha)`$ arbitrarily small and reciprocal minimal polynomial, by Smyth's lower bound for nonreciprocal polynomials. For such a fixed $`\alpha`$, $`F(\alpha)=0`$ implies $`F(\alpha^{-1})=0`$. Let $`s_N(\alpha)`$ count the distinct binary sums of its first $`N`$ powers. The ternary zero-return bound gives

```math
 R_N\ge\Pr(F(\alpha)=0)\ge s_N(\alpha)^{-2}
     \ge (CN)^{-2d}e^{-2(N-1)H(\alpha)},\qquad d=[\mathbb Q(\alpha):\mathbb Q].  \tag{6}
```

For the last inequality put the binary sums in the conjugate embedding box with bounds $`N\max(1,|\sigma\alpha|)^{N-1}`$. Partition each real coordinate, including the two coordinates at each complex place, into intervals of length $`1/2`$. Distinct integral values in a single cell would have a nonzero difference of absolute norm less than one. The number of cells is at most $`(CN)^d e^{(N-1)H(\alpha)}`$. First let $`N\to\infty`$ in (6) with $`\alpha`$ fixed, and then let $`H(\alpha)\to0`$. This gives $`-\log R_N=o(N)`$ and proves the converse. [Smyth's nonreciprocal bound](https://doi.org/10.1112/blms/3.2.169) · [Ternary zero-return inequality and the independent-polynomial comparison](when-almost-all-signed-words-return-to-zero.md#counting-distinct-signed-words)

Breuillard and Varjú bound the probability of a noncyclotomic factor of small Mahler measure by $`2\exp(-cN^{4/5})`$ under broader coefficient hypotheses. The conditioning in (4) also treats factors of large measure and the dependence between a polynomial and its reversal. [Breuillard and Varjú, Proposition 38](https://intlpress.com/site/pub/files/_fulltext/journals/acta/2019/0223/0002/ACTA-2019-0223-0002-a001.pdf#page=41)

As a finite check, factoring all $`3^N`$ words at widths $`3,4,5,6,7`$ gives respectively $`1,1,5,13,45`$ words sharing a nontorsion root with their reversal, including the zero word. At width five, $`T^4-T^3-T^2-T+1`$ is itself reciprocal and has a root between one and two.
