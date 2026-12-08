# Recovering a sparse set of powers beyond the logarithmic window

Let $`p`$ be prime, $`Q=\ln p`$, and $`x\in\mathbb F_p^\times`$ have order at least $`2m`$. Choose a uniform $`k`$-subset $`I`$ of the integers from $`0`$ through $`m-1`$. Write $`P_k`$ for the probability that the residue $`\sum_{i\in I}x^i`$ also has a representation by a different multiset of $`k`$ exponents in the same window. Put $`U=\max(1,m/Q)`$. For an absolute $`c>0`$, all sufficiently large $`m`$ and $`2\le k\le c(\ln m/\ln\ln m)^{1/4}`$, every such prime and multiplier satisfy
```math
 m\le Q^{3/2}
 \quad\Longrightarrow\quad
 P_k\ll\frac{k^2U^3}{m}.                                             \tag{1}
```

In particular $`P_k=o(1)`$ uniformly for $`m\to\infty`$ with $`m\le Q^{3/2-\epsilon}`$ and fixed $`0<\epsilon<1/2`$. At least $`(1-P_k)\binom{m}{k}`$ distinct residues then have a unique representation even allowing repetitions. This extends the [logarithmic-window sparse decoding estimate](sparse-subsets-in-the-original-prime-cycle-window.md).

There is a further range where one can measure the remaining obstruction. For $`A=\{1,x,\ldots,x^{m-1}\}`$ let $`E^+(A)`$ count ordered quadruples from $`A`$ with $`a+b=c+d`$ and put $`\Delta_4=E^+(A)-(2m^2-m)`$. In the same range of $`k`$, after decreasing the absolute $`c`$ if necessary,
```math
 m\le Q^{5/3}
 \quad\Longrightarrow\quad
 P_k\ll k^2\left(\frac{\Delta_4}{m^2}+\frac{U^2}{m}\right)
                 +\frac{k^3U^5}{m^2}.                                 \tag{2}
```

Consequently, if $`m\le Q^{5/3-\epsilon}`$ and the ambiguity probability stays bounded below as $`m\to\infty`$, then $`\Delta_4\gg m^2/k^2`$, with a constant depending on that lower bound. Both statements apply simultaneously to every starting exponent of a consecutive window, since translating all exponents multiplies every represented residue by the same nonzero scalar.

## The count with one marked occurrence

A minimal zero list is an ordered list of signed powers that sums to zero and has no nonempty proper zero sublist. Repeated exponents are allowed. The number $`Z_s`$ of such lists of length $`s\ge2`$ in the window satisfies, without a restriction on $`m/Q`$,
```math
 Z_s\le m U^{s-1}\exp\!\big(C s^5\ln(2s)\big).                       \tag{3}
```

Indeed fix the signs and the exponent of the first occurrence. Move its term to the right to give a prescribed nonzero target. The other $`s-1`$ terms form a nondegenerate solution because no sublist of them sums to zero. For a prescribed target and intervals of lengths $`n_i`$ at most the order of $`x`$, the finite-field unit-equation bound is $`\exp(C_0 j^5\ln(2j))\prod_{i=1}^j(1+n_i/Q)`$ for $`j`$ free exponents. Its proof partitions each interval into short cells, lifts the coefficient equations in one choice of cells to characteristic zero, and uses the nondegenerate solution bound in rank at most $`j`$. Here $`j=s-1`$ and each factor is at most $`2U`$. The $`2^s`$ sign choices are absorbed in the exponential. [Finite-field prescribed-sum bound (4)](how-much-two-minimal-signed-relations-can-overlap.md#a-prescribed-sum-of-powers) · [Amoroso and Viada, Theorem 6.2](https://doi.org/10.1215/00127094-2009-056)

Every nontrivial ordered quadruple counted by $`\Delta_4`$ is a minimal signed zero list. A vanishing opposite-sign pair would make the two unordered pairs equal. A same-sign pair cannot vanish because the difference of its exponents has absolute value less than half the order of $`x`$. A vanishing triple would leave a zero singleton. Hence at every width,
```math
             0\le\Delta_4\le Z_4\ll m U^3.                             \tag{4}
```

## The cost of an alternative representation

Subtract an alternative multiset from the selected subset and cancel common sites with multiplicity. The remaining signed occurrences have equal positive and negative counts. Partition them into minimal zero lists. At least one list of length $`s\le 2k`$ has $`a\ge s/2`$ positive terms. These $`a`$ positions are distinct and lie in $`I`$. No length-one or length-two list remains by cancellation and the order assumption. In particular $`a\ge2`$. A prescribed set of $`a`$ sites lies in $`I`$ with probability at most $`(k/m)^a`$. Thus we can sum (3) against this probability over the possible list sizes.

For (1), the sizes three and four cost $`O(k^2U^3/m)`$. For $`s\ge5`$ the ratio of its bound to $`k^2 U^3/m`$ is at most
```math
   \exp\!\big(C s^5\ln(2s)\big)
                \big(U\sqrt{k/m}\big)^{s-4}.
```
In this range $`U\le m^{1/3}`$ and $`k=m^{o(1)}`$. Choose $`c`$ sufficiently small that $`C s^5\ln(2s)\le (s-4)\ln m/20`$ for $`5\le s\le 2k`$. This holds uniformly since $`s/(s-4)\le5`$. The ratios are bounded by $`m^{-(s-4)/12}`$ for all large $`m`$. Summing proves (1).

For (2), a length-three list costs $`O(k^2 U^2/m)`$. A length-four list with exactly two positive occurrences is counted, up to a bounded number of orders, by $`\Delta_4`$. A list with at least three positive occurrences at length four costs $`O(k^3U^3/m^2)`$, which is absorbed in the length-three bound. The contributions of lengths five and six are $`O(k^3U^5/m^2)`$ since each uses at least three selected sites. For $`s\ge7`$, divide its bound by this last quantity. The resulting ratio is bounded by $`\exp(C s^5\ln(2s))(U\sqrt{k/m})^{s-6}`$. Now $`U\le m^{2/5}`$. Choose $`c`$ small enough for $`C s^5\ln(2s)\le (s-6)\ln m/40`$ throughout $`7\le s\le2k`$. The ratios are at most $`m^{-(s-6)/20}`$ for large $`m`$, which finishes (2).
