# When almost all signed words return to zero on the exponential scale

For a list $`a_0,\ldots,a_{N-1}`$ in any abelian group, let $`s_N`$ be the number of distinct binary subset sums. Let $`Z_N`$ count the words in $`\{-1,0,1\}^N`$ whose sum is zero, including the zero word. Then

```math
                      Z_N\ge \frac{3^N}{s_N^2}.                       \tag{1}
```

Along any sequence of lists of increasing length, $`Z_N=3^{N-o(N)}`$ holds **if and only if** $`s_N=e^{o(N)}`$. The exponential normalization allows the fraction of returning words to tend to zero. For geometric lists, the shortest span of an actual low-weight relation determines exactly when this many returning words can also avoid every small relation within their own supports.

For two independent uniform ternary polynomials, the probability that they share any nonzero root other than a root of unity decays exponentially in the word length **if and only if Lehmer’s conjecture holds**. The unconditional estimate is (4).

## Counting distinct signed words

Choose fair binary words $`U,V`$ independently across coordinates, with single-coordinate probabilities $`1/6`$ each for $`00,11`$ and $`1/3`$ each for $`01,10`$. Then $`U-V`$ is a uniform signed word. For any two sets $`A,B`$ of binary words, with uniform binary measure $`\mu`$,

```math
       \Pr(U\in A,\,V\in B)\ge\mu(A)^{3/2}\mu(B)^{3/2}.              \tag{2}
```

Here is the two-point proof. Write the two values of a nonnegative function $`f`$ as $`m(1\pm a)`$. Its normalized $`2/3`$ quasinorm satisfies $`\|f\|_{2/3}^2\le m^2(1-a^2/3)`$. Indeed, writing the two values as $`u^3,v^3`$, the right side minus the left side, multiplied by 24, is $`(u-v)^4(u^2+4uv+v^2)`$. For another function with values $`n(1\pm b)`$, their coupled expectation is $`mn(1-ab/3)\ge\|f\|_{2/3}\|g\|_{2/3}`$, since $`(1-ab/3)^2-(1-a^2/3)(1-b^2/3)=(a-b)^2/3`$. Zero functions satisfy the same inequality. Induct on the number of coordinates in (2). Conditional on the first two bits, apply the induction hypothesis to the two fibers. The two-point inequality applied to their measures to the power $`3/2`$ completes the induction. This is the relevant two-point case of the reverse Bonami–Beckner inequality. [Mossel, O’Donnell, Regev, Steif and Sudakov, Corollary 3.3](https://cims.nyu.edu/~regev/papers/beckner.pdf#page=9)

Let $`\mu_z`$ be the fair binary measure of the fiber with sum $`z`$. Apply (2) to each fiber paired with itself. The fibers partition the cube, so $`Z_N/3^N\ge\sum_z\mu_z^3\ge s_N^{-2}`$. This proves (1).

For the converse let $`b`$ be the largest number of sites whose binary sums are all different. Condition on the digits outside such a set. At each of its sites generate a uniform signed digit by choosing a fair bit in $`\{-1,0\}`$ with probability $`2/3`$ and choosing $`+1`$ otherwise. Given the set of fair sites, their binary sums are distinct, so the conditional probability at any target is at most $`2^{-{\#\text{ fair sites}}}`$. Averaging gives $`Z_N/3^N\le(2/3)^b`$. Bedert’s bound for finite multisets in abelian groups gives $`s_N\le(4N/b)^{2b}`$ for $`b>0`$. If $`b=0`$ then all sites are zero. Thus $`Z_N=3^{N-o(N)}`$ forces $`b=o(N)`$ and $`\log s_N=o(N)`$. [Bedert, *On Unique Sums in Abelian Groups*, Corollary 1](https://doi.org/10.1007/s00493-023-00069-w)

## Two random polynomials with a common root

Let $`P_N,Q_N`$ be independent polynomials of degree less than $`N`$ whose $`N`$ coefficients are independent uniform ternary digits. Let $`p_N`$ be the probability that they have a common complex root which is nonzero and is not a root of unity. The root is selected after both polynomials are drawn. Then

```math
 \text{Lehmer's conjecture}\quad\Longleftrightarrow\quad
 \exists c>0,\ N_0:\quad p_N\le e^{-cN}\quad(N\ge N_0).               \tag{3}
```

For a nontorsion algebraic unit $`\alpha`$ write $`H(\alpha)=\log M(\alpha)`$ for its logarithmic Mahler measure. Lehmer's conjecture says that these $`H(\alpha)`$ have a positive infimum. Use the all-width dissociation bound: among the first $`N`$ powers of each such unit there are at least $`c_0N\min(1,H(\alpha))`$ sites with distinct binary sums, for an absolute $`c_0>0`$. [Dissociation bound for prefixes by passing to a dyadic power](periodic-dissociated-powers-and-the-mahler-gap.md#erasing-positions-from-prescribed-supports)

Condition on $`P_N`$. The event $`P_N=0`$ costs $`3^{-N}`$. Otherwise, after removing an initial power of $`T`$ and multiplying by its leading sign, it is monic with unit constant coefficient. Each nonzero root is therefore an algebraic unit of degree below $`N`$. At a nontorsion root the ternary atom bound above gives $`\Pr(Q_N(\alpha)=0)\le(2/3)^{c_0N\min(1,H(\alpha))}`$. Sum over at most $`N-1`$ roots. A uniform Mahler gap gives the right side of (3). Unconditionally Dobrowolski's lower bound in degree below $`N`$ gives, after absorbing the factor $`N`$ and adjusting constants for bounded degrees,

```math
            p_N\le \exp\!\left[-c_1 N
                 \left(\frac{\log\log N}{\log N}\right)^3\right]
                  \qquad(N\text{ sufficiently large}).               \tag{4}
```

Here the degree function decreases for all sufficiently large degrees; the bounded-degree nontorsion units have a gap by Northcott's theorem. [Dobrowolski, Theorem 1](https://doi.org/10.4064/aa-34-4-391-401)

Conversely fix one nontorsion unit $`\alpha`$. Independence and (1) give $`p_N\ge s_N(\alpha)^{-4}`$. In degree $`d`$ the embedding box gives $`s_N(\alpha)\le (C N)^d M(\alpha)^{N-1}`$: at embedding $`\sigma`$ every word has modulus at most $`N\max(1,|\sigma\alpha|)^{N-1}`$. Partition the box in real coordinates into cubes of side $`1/2`$, counting each complex embedding pair once with two coordinates. Distinct sums in one cube would have nonzero integral norm of absolute value less than one. Thus $`\limsup_N(-\log p_N)/N\le4H(\alpha)`$ for every fixed source. If Lehmer fails, this exponent tends to zero, proving the converse. Kozma and Zeitouni proved a high-probability common-root bound for independent polynomials with coefficients uniform on $`\{-1,1\}`$. Their univariate theorem counts roots of unity as well. Formula (3) asks for exponential decay after removing these roots in the uniform ternary model. [Kozma and Zeitouni, Theorem 2](https://doi.org/10.1093/imrn/rns164)


At $`N=3`$ the only monic quadratic factors with nontorsion roots available are $`T^2+T-1`$ and $`T^2-T-1`$. Each occurs as a polynomial with either leading sign. This gives eight ordered pairs of nonzero polynomials, eight pairs with exactly one polynomial zero and one pair with both zero, hence $`p_3=17/729`$.

## Short relations inside the support

Take $`a_i=x^i`$ for a nonzero field element $`x`$, which may vary with $`N`$. The **span** of a nonempty set of positions is its last position minus its first, plus one. For $`t\ge1`$ let $`w_t`$ be the minimum span of a nonzero signed return of weight at most $`t`$ in the window, or $`N+1`$ if there is none. Let $`G_t`$ count signed returns whose support contains no support of a nonzero signed return of weight at most $`t`$. The signs of a contained relation can be arbitrary. Then

```math
          G_t\ \ge\ \frac{3^{w_t-1}}{s_N^2}.                          \tag{5}
```

Indeed, use (1) on the first $`w_t-1`$ positions and set all remaining digits to zero. If $`w_t\le N`$, take a minimizing support $`A`$, shifted to start at zero, and put $`s=|A|\le t`$. Its $`N-w_t+1`$ translates in the window are all supports of returns. One translate intersects at most $`|A-A|`$ translates counting itself. A greedy selection therefore produces at least $`(N-w_t+1)/|A-A|`$ disjoint translates. A uniform signed word contains each such support with probability $`(2/3)^s`$, independently. Consequently

```math
 \frac{G_t}{3^N}\le
 \left(1-(2/3)^s\right)^{(N-w_t+1)/|A-A|},
 \qquad |A-A|\le s(s-1)+1.                                            \tag{6}
```

If only contained relations whose signs agree with the ambient word are forbidden, (5) still holds, and (6) holds with $`2/3^s`$ in place of $`(2/3)^s`$ by testing a fixed signing and its negative.

Suppose $`s_N=e^{o(N)}`$. There exist integers $`t_N\to\infty`$ with $`G_{t_N}=3^{N-o(N)}`$ **exactly when** $`w_t/N\to1`$ for every fixed $`t`$. For sufficiency choose $`t_N`$ increasing slowly enough that $`w_{t_N}\ge(1-o(1))N`$, then apply (5). For necessity, a fixed $`t`$ with $`w_t\le(1-\varepsilon)N`$ along a subsequence makes the right side of (6) exponentially small, also for every larger weight cutoff. The same equivalence holds with sign agreement required. For arbitrary signs there is a finite ceiling: every $`\lfloor\log_2 s_N\rfloor+1`$ sites contain a relation by binary pigeonholing, so no nonzero return survives this weight cutoff. This identifies the restriction imposed by the original multiplier even when auxiliary conditions are available.

## Moment constraints on the same words

Apply (1) to an enlarged additive label. If the supplementary label takes at most $`B`$ values on binary words, at least $`3^N/(B s_N)^2`$ signed returns obey its zero condition too. This applies after the truncation in (5).

- Recording the number of selected sites forces exactly as many positive as negative coefficients at cost $`B\le N+1`$. Recording the number in each residue class modulo $`b\le N`$ costs $`B\le(1+N/b)^b`$ by the arithmetic–geometric mean inequality. The resulting signed polynomial $`F`$ is divisible by $`T^b-1`$ in $`\mathbb Z[T]`$.
- Recording $`\sum_{j<N}\binom ji U_j`$ for $`0\le i<r\le N`$ costs at most $`B=\prod_{i=0}^{r-1}(1+\binom N{i+1})`$ by the hockey-stick identity. The signed word then satisfies $`(T-1)^r\mid F`$. Its nonzero terms number at least $`r+1`$ unless $`F=0`$, since the first $`r`$ binomial polynomials evaluated on any $`r`$ distinct exponents give an invertible Vandermonde matrix up to a change of basis. Here $`\log B=O(r^2\log(2N))`$.

Thus if $`s_N=e^{o(N)}`$, one may impose both constraints with $`b=o(N)`$ and $`r=o(\sqrt{N/\log N})`$ and still retain $`3^{N-o(N)}`$ distinct signed zero polynomials. One may impose the same constraints on the supports counted in (5) when its span condition holds. Each population of this size contains $`3^{N-o(N)}`$ words of weight $`(2/3+o(1))N`$ and span $`(1-o(1))N`$. Indeed a uniform ternary word has binomial weight $`\mathop{\mathrm{Bin}}(N,2/3)`$, and the number supported in an interval of length $`(1-\varepsilon)N`$ is at most $`N3^{(1-\varepsilon)N}`$. Choose the relative errors decreasing sufficiently slowly using the binomial tail bound. Pigeonholing the interval and its two nonzero endpoint signs loses at most a factor $`4N^2`$.

For example, at $`p=61`$ and $`x=17`$, direct enumeration in width seven gives $`s_7=50`$ and $`Z_7=37`$. Seven returns have equal positive and negative counts, including zero. The smallest weight-three span is three. Excluding every support containing a return of weight at most three leaves nine words, and raising the cutoff to four leaves three.
