# Independent triangular blocks in one prime-field subset-sum list

Can the *same* list contain independent factors of sizes $`\exp(c),\exp(2c),\ldots,\exp(tc)`$? For the following list the largest universally available rate tends exactly to twice the infimum of the logarithmic Mahler measures of nontorsion units.

For an integer $`t\ge3`$, put $`n=t^2`$, $`D=4^t-1`$. Take a prime $`p>2^{4t^3}`$ and $`x\in\mathbb F_p^\times`$ of order greater than $`2t^2`$. Order the $`2t^3`$ binary entries $`2^j x^i`$, $`0\le i<n`$, $`0\le j<2t`$, first by $`i`$ and then by increasing $`j`$. An ordinary subset of these entries represents a word with digits from zero to $`D`$. Denote the number of distinct sums by $`B`$.

Partition the ordered list into $`t`$ consecutive blocks. From the actual subset sums of block $`j`$ choose a nonempty set $`Y_j`$ so that the map $`(y_1,\ldots,y_t)\mapsto\sum_j y_j`$ is injective in $`\mathbb F_p`$. Define $`c_t(x)`$ as the maximum, over these choices, of $`\min_{1\le j\le t}j^{-1}\log |Y_j|`$. Thus $`c_t(x)\ge c`$ means that there are at least $`\lceil e^{cj}\rceil`$ choices in *each* factor, all usable simultaneously. Unused bits within a block may be set to zero.

Write $`H_*=\inf_\alpha\log M(\alpha)`$ over nontorsion algebraic units. Then

```math
 \lim_{t\to\infty}\ \min_{\substack{p>2^{4t^3}\\ \mathop{\mathrm{ord}}_p(x)>2t^2}} c_t(x)=2H_* .       \tag{1}
```

The factor two comes from $`1+\cdots+t=t(t+1)/2`$. In particular a single positive constant allowing this product at every eligible mark for all sufficiently large $`t`$ is equivalent to Lehmer's conjecture. The choices are finite and use only the prime field. The same sharp limit holds when block $`j`$ is prescribed to occupy power sites $`(j-1)^2`$ through $`j^2-1`$, independently of the mark. The stopping argument below gives the additional measured-degree gain (5) when the cuts can vary. [Finite digit estimates](#volume-bounds-for-the-finite-digit-support)

## Stopping the blocks on the original bits

Let an arbitrary ordered list of $`N`$ binary entries have prefix supports $`A_i`$ after $`i`$ bits, with $`A_0=\{0\}`$. Suppose $`|A_i+A_i-A_i|\le K|A_i|`$ at every prefix for some $`K>1`$. For positive integer targets $`q_1,\ldots,q_t`$, a sufficient condition to realize an injective product of those sizes is

```math
                    |A_{N}|\ge (2K)^t\prod_{j=1}^t q_j.       \tag{2}
```

Starting from a prefix $`A`$, end block $`j`$ at the first later prefix $`A+C`$ with $`|A+C|\ge Kq_j|A|`$, where $`C`$ is the support of the bits just read. Adding a bit at most doubles support, so this stopping prefix has size at most $`2Kq_j|A|`$. Inductively at most $`(2K)^j\prod_{i\le j}q_i`$ prefix values have been consumed by the $`j`$th stop. Condition (2) ensures each threshold is reached within the original bit budget. More explicitly, if there are $`N`$ bits and the $`j`$th stop is at bit $`i_j`$, the binary growth bound gives

```math
 i_j-i_{j-1}\ge\lceil\log_2(Kq_j)\rceil,\qquad
 N-i_j\ge\sum_{l=j+1}^t\log_2(2Kq_l).
```

For the second bound, use (2) and the upper bound at the stopping prefix to bound $`|A_{N}|/|A_{i_j}|`$ below, and $`2^{N-i_j}`$ bounds this ratio above. In particular every block advances and the remaining bits cover all subsequent stops.

Choose a maximal family of disjoint translates $`A+y`$ with $`y\in C`$. Its centers $`Y`$ satisfy $`C\subseteq Y+A-A`$, hence $`|Y|\ge |A+C|/|A+A-A|\ge q_j`$. Keep any $`q_j`$ centers. All combinations selected in earlier blocks lie in $`A`$, so adjoining the new center preserves injectivity. Associate one witnessing subset of the current block with each kept center. Trailing unused bits can be placed in the final block. For $`q_j=\lceil e^{cj}\rceil`$, condition (2) holds whenever

```math
              c\frac{t(t+1)}2+t\log(4K)\le\log |A_{N}|.       \tag{3}
```

The choice $`c=0`$ always works by using zero in each block.

## A tripling bound at every bit prefix

Let $`\alpha`$ be a root of a monic unit polynomial $`P`$ of minimal degree $`d`$, and set $`R=\sum |P_j|`$. Assume $`D>2R+1`$. Consider a prefix of the bit list in characteristic zero, including its possible partial final power site. If $`A`$ is the support of that prefix, then

```math
             |A+A-A|\le
                 \left(\frac{3D+1}{D-2R-1}\right)^d |A|.              \tag{4}
```

Write $`M`$ for the number of completed sites and $`h`$ for the partial digit ceiling, with $`h=0`$ at a boundary. The set $`A+A-A`$ is a translate of $`3A`$ because $`-A`$ is a translate of $`A`$. For $`M<d`$ all occupied power sites are independent, so each of the at most $`d`$ digit intervals grows by a factor at most three.

Suppose $`M\ge d`$. In the integral power basis use the vectors $`v_i`$ representing $`\alpha^i`$ and the centered segments $`L_i=[-v_i/2,v_i/2]`$. Put $`Z_M=\sum_{i<M} L_i`$. Its first $`d`$ segments give the coordinate unit cube. All points of $`3A`$ with their disjoint unit cells lie in a translate of $`(3D+1)Z_M+3hL_M`$.

For the lower bound on $`|A|`$, center the digit intervals and translate the output lattice by the same center. Every point of that translated lattice in $`(D-2R)Z_M+hL_M`$ is attained. Indeed round its last coefficient to the nearest point of $`(\mathbb Z-h/2)\cap[-h/2,h/2]`$. By the monic relation $`T^{M-d}P(T)`$, the rounding error times $`v_M`$ uses the preceding $`d`$ sites with coefficient magnitudes at most $`R/2`$. The remaining lattice point therefore has, upon uncentering the old digits, a real polynomial representative with coefficients in $`[R/2,D-R/2]`$. Subtract it from its integral representative of degree less than $`d`$. The difference is a real polynomial multiple of $`P`$. Rounding the cofactor to integral coefficients produces an integral word in $`[0,D]`$, changing each coefficient by at most $`R/2`$. This also works at $`M=d`$, when the cofactor is zero.

Each point of $`(D-2R-1)Z_M+hL_M`$ is within one unit cell of such a translated lattice point. Its volume thus bounds $`|A|`$ below. Dilating this lower body by $`(3D+1)/(D-2R-1)`$ contains the upper body for $`3A`$, proving (4). The same bound holds after reduction wherever the original prefix support size is preserved, since reduction can only decrease its tripling numerator.

## Volume bounds for the finite digit support

Let $`s_{k,D}(\alpha)`$ count the distinct values of length-$`k`$ words with digits from zero through $`D`$. Write $`C`$ for multiplication by $`\alpha`$ in the integral power basis of $`\mathbb Z[\alpha]`$, and $`Z`$ for the image of the centered unit cube in $`\mathbb R^k`$ under the linear map whose columns are the coordinates of $`1,\alpha,\ldots,\alpha^{k-1}`$ in that basis. Normalize volume so that the coordinate unit cube in $`\mathbb R^d`$ has volume one. For any $`k\ge2d`$ and $`D>R+2`$ there are uniform bounds
```math
 (D-R-2)^d\,M(P)^{k-d}
 \le (D-R-2)^d\,\mathrm{vol}(Z)
 \le s_{k,D}(\alpha)
 \le (D+1)^d\,\mathrm{vol}(Z).                                       \tag{V}
```

For the lower count, each integer point in $`(D-R-1)Z`$ has a real polynomial representative $`F`$ of degree less than $`k`$ and coefficient magnitudes at most $`(D-R-1)/2`$. Its integral representative $`g`$ of degree less than $`d`$ satisfies $`g-F=PQ`$ by polynomial division in power-basis coordinates. Rounding the coefficients of $`Q`$ changes those of $`PQ`$ by at most $`R/2`$. The integer word $`g-P\,\mathrm{round}(Q)`$ still represents the same point and has coefficients bounded by $`(D-1)/2`$. One fixed translation puts all such words in the digit box. Every point of $`(D-R-2)Z`$ rounds coordinatewise to one of the indicated integer points because $`Z`$ contains the coordinate unit cube, from its first $`d`$ powers. The unit cells have volume one. In the other direction the digit words lie in a translate of $`DZ`$, and their distinct lattice points have disjoint unit cells up to boundaries, all inside a translate of $`(D+1)Z`$.

The first and last $`d`$ power columns show that $`Z`$ contains the Minkowski sum of the unit cube and its image under $`C^{k-d}`$. The zonotope volume formula sums the absolute determinants of all selections of $`d`$ columns. For the last Minkowski sum these include, with one term for every choice of rows and columns, all the absolute minors of $`C^{k-d}`$. For each order $`j`$ their sum bounds the spectral radius of the $`j`$th exterior power of that matrix. Maximizing over $`0\le j\le d`$ gives the product of the eigenvalue moduli above one, namely $`M(P)^{k-d}`$. This proves the lower bound.

An independent upper bound is $`s_{k,D}\le(1+2kD)^d M(P)^{k-1}`$. In the embedding coordinates, scale each radius by $`\max(1,|\sigma\alpha|^{k-1})^{-1}`$. The integer norm bounds the separation between distinct scaled word values below by $`M(P)^{-(k-1)/d}`$ in maximum norm. Comparing the disjoint balls of half this radius with the enlarged digit box proves the bound, using complex dimension with weight two.

## Slow and fast marks

If all $`2^n`$ ordinary binary words at $`1,x,\ldots,x^{n-1}`$ are distinct, those $`n`$ actual bits are dissociated. A dissociated sublist of $`b`$ ordered bits realizes any targets with $`\sum_j\lceil\log_2 q_j\rceil\le b`$ by grouping the bits consecutively. Equivalently, targets $`|Y_j|\ge e^{cj}`$ use at most $`c\,t(t+1)/(2\log2)+t`$ of these bits. In particular $`b\ge t^2/2-O(t)`$ gives $`c_t(x)\ge\log2-O(1/t)`$.

Otherwise there is a signed collision of width $`n`$. Trim initial zeros and normalize the leading sign. An irreducible factor of the resulting monic unit polynomial has a root $`\alpha`$ reducing to $`x`$, with $`d=\deg\alpha<n`$ and $`M(\alpha)\le\sqrt n=t`$. Every nonzero difference of native $`D`$-digit words has absolute norm with base-two logarithm at most

```math
       d\log_2(nD)+(n-1)\log_2 M(\alpha)
           \le 2t^3+3t^2\log_2 t <4t^3.
```

Thus the *entire* digit partition lifts, including the cardinalities at partial bit prefixes. This argument uses the signed collision even if the full digit count is at least $`2^n`$.

**Slow marks.** If $`B<2^n`$, independence of the first $`d`$ power sites gives $`d<t/2`$. The order condition excludes cyclotomic $`\alpha`$ since $`\varphi(m)\ge\sqrt{m/2}`$. Write $`H=\log M(\alpha)`$. The coefficient bound is $`R\le 2^d M(\alpha)\le2^d t`$ by the product formula for the coefficients. At full width $`n`$, (V) gives

```math
                B\ge (D-R-2)^d e^{(n-d)H}.
```

Since $`D-R-2>M(\alpha)`$ for large $`t`$, this also gives $`H<\log2`$. For $`K`$ from (4), $`t\log K=td\log3+o(1)`$ uniformly, because $`R/D\le t2^{-3t/2}(1+o(1))`$. Insert these estimates in (3) to obtain

```math
            c_t(x)\ge 2H+\frac{2d}{t}\log(4/3)-O(1/t).                \tag{5}
```

The constants are absolute for all sufficiently large $`t`$. If the right side becomes negative the rate zero suffices.

**Fast marks.** Suppose $`B\ge2^n`$. The dissociated ordinary case was handled above. For a signed lift with $`d\ge t/4`$, the first $`d`$ full power sites contain $`2td\ge t^2/2`$ independent bits by the partition transfer. If $`d<t/4`$, apply (3)–(4), now using only $`B\ge 2^{t^2}`$ and $`R\le t2^{t/4}`$. This gives $`c_t(x)\ge 2\log2-(\log3)/2-O(1/t)>\log2`$ for large $`t`$. Thus every fast mark has rate at least $`\log2-O(1/t)`$.

Since the plastic unit, the positive root of $`T^3-T-1`$, has measure below $`\sqrt2`$, the fast-mark bound exceeds $`2H_*`$ eventually. Equation (5) proves the lower limit in (1). Conversely fix any nontorsion algebraic unit $`u`$ with $`H_u=\log M(u)`$. At each $`t`$, Schur's prime-divisor theorem gives arbitrarily large primes with a linear reduction $`x`$ of $`u`$. Only finitely many have order $`\le2t^2`$ at such a reduction, by the nonzero norms of $`u^j-1`$. A native embedding box gives $`\log B\le t^2 H_u+O_u(t+\log t)`$ at every such reduction. The product in the definition requires $`c_t(x)t(t+1)/2\le\log B`$. Taking the upper limit and then the infimum over $`u`$ proves (1). [Fixed-source embedding bound](#volume-bounds-for-the-finite-digit-support)

## The sharp rate with all block boundaries prescribed

Give block $`j`$ exactly $`2j-1`$ consecutive power sites, including all $`2t`$ binary entries at each site. The lengths sum to $`t^2`$. Denote the largest available rate on this fixed partition by $`c_t^{\mathrm{fix}}(x)`$. For all sufficiently large $`t`$ and every eligible mark one has $`c_t^{\mathrm{fix}}(x)\ge2H_*`$. Consequently

```math
 \lim_{t\to\infty}\min_{\substack{p>2^{4t^3}\\ \mathop{\mathrm{ord}}_p(x)>2t^2}}
          c_t^{\mathrm{fix}}(x)=2H_*,
 \qquad
 c_t^{\mathrm{fix}}(x)\gg
            \left(\frac{\log\log t}{\log t}\right)^3.                 \tag{6}
```

The lower bound uses the lowest $`t`$ binary positions at each site to distinguish residues and the highest $`t`$ positions to distinguish values at expanding embeddings. The alphabets below are subsets of the actual block sums. [Complementary result for ordinary, single-bit power sites](independent-alphabets-in-consecutive-binary-blocks.md)

If the $`t^2`$ ordinary binary powers are dissociated, each block admits all $`2^{2j-1}`$ ordinary choices. Otherwise take the signed lift already proved, with $`d<t^2`$, $`H=\log M(\alpha)\le\log t`$ and exact reduction on the full digit list. Let $`s_j=\min(d,2j-1)`$. In block $`j`$ use bit position $`j-1`$ at each of its first $`s_j`$ power sites, giving $`2^{s_j}`$ choices on this layer. These layers are mutually independent modulo $`2^t O`$ in $`O=\mathbb Z[\alpha]`$. Indeed the unscaled binary choices at $`s_j`$ consecutive powers are distinct modulo $`2O`$ because every $`d`$ consecutive powers are an integral basis. Reduce modulo two to recover the choice in block one. Subtract it and divide by two, then continue through all $`t`$ blocks. Any further choices made in $`2^tO`$ preserve this recovery. If $`\alpha`$ is torsion its degree exceeds $`t`$ by the order cutoff, so $`s_j\ge j`$ and these layers alone give rate at least $`\log2`$.

Suppose now that $`\alpha`$ is nontorsion. Let $`\theta`$ denote the plastic unit and put $`h=\min(H,\log\theta)`$. We construct at least $`e^{2hj}`$ independent choices in every block. Use the orientation $`\beta=\alpha`$ or $`\alpha^{-1}`$ for which the real dimension $`r`$ of the expanding embeddings is smaller, counting a complex pair twice. Since $`\alpha`$ is a unit, $`1\le r\le d/2`$ and the expanding determinant is $`e^H`$ in either orientation. Replacing $`\alpha`$ by $`\alpha^{-1}`$ multiplies the entire word by one common unit and reverses the physical exponent sites. Each block retains its original label $`j`$ and length $`2j-1`$.

On the expanding real space let $`T`$ act by multiplication by the inverses of the expanding conjugates of $`\beta`$. Thus $`|\det T|=e^{-H}`$. Let $`v`$ be the embedding vector of one and define the compact, centered convex bodies

```math
 K_l=\sum_{s=1}^l T^s[-v/2,v/2],\qquad
 K=\sum_{s=1}^\infty T^s[-v/2,v/2]=K_l+T^lK .
```

The series converges because $`T`$ contracts in embedding coordinates. The body $`K`$ has interior because the projected powers span this space, by the native power basis. We need the dimension-explicit containment

```math
                          K\subseteq r e^{lH} T^lK.                    \tag{7}
```

Let $`R_0`$ be the largest ratio of support functions of $`K`$ and $`T^lK`$. In a unit direction realizing the ratio write $`b`$ for the support of $`K`$, and $`A`$ for the central section area perpendicular to that direction. Symmetry and Brunn–Minkowski make this a largest parallel section. The two cones from the section to the supporting hyperplanes give $`|K|\ge 2bA/r`$. The subset $`T^lK\subseteq K`$ lies in the central slab of thickness $`2b/R_0`$, so $`|T^lK|\le 2bA/R_0`$. Hence $`e^{-lH}\le r/R_0`$, proving (7), including on a line.

Use the upper $`t`$ bits at each active site. After removing their common factor $`2^t`$, their integer digit interval is $`0,\ldots,D'`$, $`D'=2^t-1`$. Divide by $`D'`$ and center it, operations that preserve comparisons of words. In block $`j`$, read in descending exponent order for $`\beta`$ and activate only the first

```math
               l_j=\min(2j-1,\lceil2hj/H\rceil)
```

sites. Set the other upper bits to zero. For $`l=l_j`$, let $`S`$ be the discrete set of vectors in $`K_l`$ from these centered digits. Rounding each coefficient shows $`K_l\subseteq S+K_l/D'`$. By (7),

```math
 K\subseteq S+(1+\delta)T^lK,\qquad
 \delta=\frac{r e^{lH}}{D'}\le O\!\left(t^3(\theta^2/2)^t\right)=o(1).
```

Here $`lH\le2hj+H`$, $`r\le t^2`$ and $`e^H\le t`$. Choose a maximal subset $`Y\subseteq S`$ for which the closed sets $`y+T^lK`$ are pairwise disjoint. Maximality gives $`S\subseteq Y+2T^lK`$, hence $`K\subseteq Y+(3+\delta)T^lK`$. Volume yields

```math
                         |Y|\ge e^{lH}(3+\delta)^{-r}.                 \tag{8}
```

Choose one actual upper-bit word per center. These choices are jointly independent over all prescribed blocks. To see this, compare two words starting at their highest differing block in the chosen orientation. After dividing by the common power that normalizes the active positions to $`T^1,\ldots,T^l`$, all lower centered digits contribute a vector in $`T^lK`$. Unused positions contribute zero. Common centering constants for the active sites cancel from the comparison. The disjoint closed sets therefore preclude equality. Returning to the original bit values restores the same common scaling and translation at every comparison.

Combine the upper choices with the independent lower layers. The latter can be recovered modulo $`2^tO`$ before testing the former. If $`2j-1<d`$, the lower layer alone has $`2^{2j-1}\ge e^{2hj}`$ choices because $`\theta<\sqrt2`$. Otherwise (8) and $`lH\ge 2hj-h`$ give at least

```math
                     e^{2hj-h}\,\frac{2^d}{(3+\delta)^r}
                          \ \ge\ e^{2hj}
```

for all sufficiently large $`t`$. Indeed $`r\le d/2`$, $`d\ge2`$, and $`4/(3+\delta)>\theta`$ eventually since $`\theta<4/3`$. The bound on $`\delta`$ makes the cutoff independent of the mark. The exact partition transfer then gives the same Cartesian product in $`\mathbb F_p`$.

For a nontorsion lift, $`h\ge H_*`$. The torsion and ordinary dissociation cases give at least $`\log2>2\log\theta`$ per unit of $`j`$. This proves the sharp lower bound with prescribed cuts, and their upper limit follows from the fixed-source total count used in (1). For the second assertion of (6), Dobrowolski's estimate applied to $`d<t^2`$ gives $`h\gg(\log\log t/\log t)^3`$. The degree-dependent bound decreases for all sufficiently large degrees, and coefficient finiteness gives a positive minimum in bounded degree. [Dobrowolski, *On a question of Lehmer and the number of irreducible factors of a polynomial*](https://doi.org/10.4064/aa-34-4-391-401)

For an exact example take $`t=3`$, $`p=2^{110}+27`$ and $`x=184279698003475230462207227031872`$. This prime and multiplier satisfy the stated cutoffs and $`x^2=x+1`$. The three blocks have $`1,3,5`$ power sites. With $`I=\{0,1,2,3\}`$ take $`Y_1=I`$, $`Y_2=4(Ix+Ix^2)`$ and $`Y_3=16(Ix^4+Ix^5)`$. Direct enumeration gives cardinalities $`4,16,16`$ and $`1024`$ distinct joint sums. Each digit in $`I`$ uses only the two designated bit positions among the six at its site.

Both layers contribute in a second finite example. Take $`t=4`$, $`p=2^{260}+223`$ and a reduction of the golden ratio $`\phi=(1+\sqrt5)/2`$. The active lengths are $`1,3,4,5`$. Here the upper digits range from zero to $`15`$. In each native block, order the distinct values $`\sum_{i<l}c_i\phi^i`$ and keep the least remaining value whose gap from the last kept exceeds $`15/(\phi-1)=15\phi`$. This makes the closed intervals for the remaining tail disjoint. The upper alphabets have $`1,4,6,11`$ values. The binary residue layers give $`2,4,4,4`$ choices, so the four physical blocks supply $`2,16,24,44`$ choices and $`33\,792`$ distinct joint sums modulo $`p`$.

The degree correction for adaptive cuts also bounds the least prime preserving an entire minimizing word partition. [Least prime for a minimizing partition](the-smallest-prime-realizing-an-optimal-triangular-block-partition.md)
