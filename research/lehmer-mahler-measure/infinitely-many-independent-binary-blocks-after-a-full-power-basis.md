# Keeping a full power basis before infinitely many ordinary binary blocks

Let $`\alpha`$ be a nontorsion algebraic unit of degree $`d`$ and logarithmic Mahler measure $`H`$. Split its ordinary powers into consecutive blocks of exactly $`d`$ positions, starting at exponent zero. Keep **all** $`2^d`$ words of the first block. For all sufficiently large $`d`$, there are alphabets $`B_j\subseteq\{0,1\}^d`$ on every later block, periodic in $`j`$ with period at most $`8d^{10}`$, for which every finite concatenation is uniquely recoverable from its one algebraic sum. The same alphabets work for all stopping times. Along any sequence with $`H\to0`$ they satisfy, uniformly over signatures,
```math
              \log |B_j|\ \ge\ (\tfrac12-o(1))\,dH,\qquad j\ge1.       \tag{1}
```
The error in the coefficient is $`O(1/\log(1/H)+\log(2d)/(dH))`$ near zero. In particular one can prescribe any smaller cardinality separately in each block. The first block accounts for its full $`d\log2`$ in addition to the contributions in (1). A fixed source has asymptotic binary support rate at most $`H`$, so an infinite construction with a common block alphabet size can have at most $`dH`$ nats per late block. [Upper bound for native support](binary-entropy-at-small-mahler-measure.md#stable-companion-and-entropy). [Finite products after a full basis](a-strict-collision-bound-for-two-consecutive-power-bases.md#keeping-all-choices-in-the-first-block).

## Three estimates for short collisions

Write $`A`$ for multiplication by $`\alpha`$ on the integral power basis and $`E=\{-1,0,1\}^d`$. Consider $`s\ge1`$ distinct late blocks and a fixed pair of different labels at each one. For now assign each label an independent uniform binary word. The resulting difference is a sum of independent terms $`A^{jd}(Y_j-Y'_j)`$. Its probability of belonging to $`E`$ is at most
```math
   \exp(-sd\psi),\qquad
   \psi=\inf_{s\ge1}\frac1s
    \max\left\{\frac1{4000},-\log(3b_s),sI-\log3\right\},
   \quad b_s=4^{-s}\binom {2s}s.                                    \tag{2}
```
Here $`I=v\,\mathrm{arctanh}(v)-H`$ with $`v=\sqrt{1-e^{-2H}}`$. In particular $`I=H+O(H^2)`$ at zero. Three separate bounds give (2).

- Condition on all but one block. Its multiplication matrix has rational rank distance greater than $`d/8`$ from every signed permutation, since $`\alpha^{jd}\ne\pm\alpha^u`$ for $`j\ge1`$ and $`|u|<d`$. The translated ternary cube estimate gives probability at most $`e^{-d/4000}`$, independently of its translate. [Rank estimate](a-strict-collision-bound-for-two-consecutive-power-bases.md#rank-distance-of-a-multiplication-matrix). [Translated cube estimate](rank-distance-and-the-largest-fiber-of-two-binary-cubes.md#keeping-the-entire-first-cube).
- The characteristic function of one difference in its own basis is $`\prod_{i=1}^d\cos^2(\pi t_i)`$. The unimodular basis changes preserve Haar measure on the torus. Fourier inversion and Hölder with $`s`$ equal exponents give at most $`b_s^d`$ per target, by integrating $`\cos^{2s}(\pi t)`$ in each coordinate. There are $`3^d`$ targets.
- Conditional on the second word at each block, the first words occupy a mask of $`sd`$ fair digits. The largest atom is at most $`e^{-sdI}`$, at any offsets. [Largest atom on an arbitrary mask](independent-alphabets-in-consecutive-binary-blocks.md#a-uniform-factor-in-every-block-at-high-degree).

We also use (2) for a pure-late return to zero after normalizing its first changed block to start at exponent zero. Multiplying the return by $`\alpha^d`$ lets the first bound apply with all blocks late. As $`I\to0`$,
```math
           I\big(1-O(1/\log(1/I))\big)\le\psi\le I.                   \tag{3}
```
Indeed set $`s_0=\lceil\log(1/I)/(4I)\rceil`$. At $`s\ge s_0`$ use the last term in (2). At sufficiently large absolute $`s\le s_0`$ the middle term divided by $`s`$ exceeds $`(\log s)/(3s)`$, by the central binomial coefficient estimate. Its minimum there is attained at $`s_0`$ and exceeds $`I`$ for small $`I`$. At bounded $`s`$ use the first term. The upper bound follows by taking $`s\to\infty`$. For every $`H>0`$, $`\psi\gg I`$, by (3) near zero and the positive first and last terms on any remaining range $`I_0\le I\le\log2`$.

## A collision is detected in a polynomial number of blocks

If any conjugate has modulus at least two, its last nonzero signed digit strictly dominates the preceding digits, so all words are distinct. We may therefore assume that all conjugate moduli are less than two. Put $`M=d^6`$, $`G=d^4`$. In an exact collision choose one with as few changed late blocks as possible. This minimum is positive because the first block is a basis. Every proper nonempty upper suffix with fewer changed late blocks has a nonzero value, since a zero suffix would itself give a smaller collision. If the first block changes, the sum of all the late differences is nonzero as well.

Suppose a suffix of at most $`M`$ changed blocks starts at block $`j`$, and write $`y`$ for its difference divided by $`\alpha^{jd}`$. This is an algebraic integer. If there are $`g`$ empty blocks immediately before it, earlier digits end by exponent $`jd-gd-1`$. On an embedding with $`r=|\sigma\alpha|`$, the collision gives
```math
  |\sigma y|\ \le
  \ \begin{cases}
       r^{-gd}/(r-1),&r>1,
       \\ (1-r)^{-1},&r<1,
       \\ Md,&r=1.
  \end{cases}                                                        \tag{4}
```
The expanding bound uses earlier digits, the other bounds use the suffix. If $`r\ne1`$ then $`|1-r|^{-1}\le e^{C d^2}`$ with an absolute constant. Indeed $`r^2=(\sigma\alpha)\overline{(\sigma\alpha)}`$ is integral of degree at most $`d^2`$, and every conjugate has modulus at most four. The nonzero integer norm of $`1-r^2`$ proves the bound. The norm of a nonzero $`y`$ now gives
```math
                 gdH\ \le\ C'd^3+d\log(Md).                          \tag{5}
```
The lower bound $`H\gg(\log(2d))^{-3}`$ implies $`g<G`$ for large $`d`$. Thus successive blocks in the last $`\min(s,M)`$ changed blocks have index difference at most $`G`$. If $`s<M`$ and the first block changes, this also applies from block zero to the first changed late block. [Dobrowolski's degree bound](https://doi.org/10.4064/aa-34-4-391-401).

Let $`\mathcal C`$ be the set of algebraic integers in $`\mathbb Q(\alpha)`$ satisfying (4) with $`g=0`$. Divide each real embedding coordinate, and each real and imaginary part at a complex place, into half-open intervals of length $`1/2`$. A cell contains at most one algebraic integer, since the norm of the difference of two would have modulus strictly below one. In particular
```math
                    \log|\mathcal C|\ \le\ C''d^3+d\log(Md).          \tag{6}
```
When a collision has at least $`M`$ changed late blocks, its last $`M`$ alone, normalized at the first of those blocks, must give an element of $`\mathcal C`$. For any particular choices of the changed labels the probability of this event is at most $`|\mathcal C|e^{-MdI}`$ by the arbitrary-mask estimate. This bound is independent of all earlier codebooks, including the first one. The cutoff at $`M`$ keeps the neutral-place cost finite. [Embedding boxes for one block](independent-alphabets-in-consecutive-binary-blocks.md#which-differences-can-an-earlier-block-cancel).

## Choosing one periodic family

Take $`P=4MG`$ and choose $`K`$ independent uniform binary words at each of the $`P`$ late block types. Repeat these same labeled words every $`P`$ blocks. The following events depend on pairwise different block types, since each has index span at most $`MG<P`$.

1. For $`s<M`$ changed late blocks, test a zero return with initial index taken modulo $`P`$ and all successive index differences at most $`G`$. Dividing by the initial power makes this test invariant under shifts by $`P`$ blocks.
2. For $`s<M`$, also test membership of the late difference in the original $`E`$, with block zero fixed and all $`s`$ index differences from it onwards at most $`G`$.
3. For exactly $`M`$ blocks test membership of the normalized difference in $`\mathcal C`$, taking the initial index modulo $`P`$ and successive index differences at most $`G`$.

For size $`s`$ there are at most $`3P G^s K^{2s}`$ tests including ordered label pairs. Short tests cost at most $`e^{-sd\psi}`$ each. Long tests cost at most $`e^{-Md\psi+O(d^3+d\log(Md))}`$. Choose
```math
               K=\left\lfloor\exp\big(d\psi/2-20\log(2d)\big)\right\rfloor .
                                                                         \tag{7}
```
This tends to infinity since $`d\psi\gg d/(\log(2d))^3`$. The short-test sum is bounded by $`3P\sum_{s\ge1}(G(2d)^{-40})^s=o(1)`$. For the long tests the exponent $`-40M\log(2d)`$ absorbs both $`M\log G`$ and (6). Hence one choice avoids every event. A repeated word assigned to two labels at one type would give a one-block zero test, so the surviving assignments are actual sets of size $`K`$. Equations (4)–(6) show that any finite collision would trigger a listed event. Equations (3) and (7) give (1).

At a reduction $`\alpha\mapsto x\in\mathbb F_p`$ this constructs the same product through any finite width $`N`$ for which the binary partition is preserved. For example $`N^d e^{(N-1)H}<p`$ suffices by the norm of a nonzero signed word. For a fixed prime the product cardinality is necessarily at most $`p`$.

## Full house rate from one embedding

Let $`\beta`$ be any expanding conjugate, real or complex, and put $`R=|\beta|`$. For $`1<R\le2`$ every prescribed late block of length $`j`$ admits at least $`R^j/12`$ choices independently of all the others, after an arbitrary unrestricted initial binary basis. The alphabet depends only on $`\beta,j`$ and can be reused at every occurrence of that length. In particular for a Salem number $`1<\alpha\le2`$ the common late-block size satisfies $`\log |B_j|\ge dH-\log12`$ on blocks of length $`d`$. For $`R\ge2`$ every finite binary word is already distinct by largest-term domination.

To see the uniform constant, take the compact set $`K=\{\sum_{i\ge0}\epsilon_i\beta^{-i}:\epsilon_i\in\{0,1\}\}`$ of diameter $`D`$. Its two first-digit pieces are similarities of ratio $`R^{-1}`$. Let $`\Delta`$ be their distance. For every $`\epsilon>0`$ with $`\epsilon\ge\Delta`$, any two points of $`K`$ can be joined in $`K`$ by a finite chain of jumps of length at most $`\epsilon`$. Indeed start with cylinders of diameter at most $`\epsilon`$ and ascend the finite binary tree, joining the two children across a gap at most $`\Delta`$. For a block of length $`j`$ let $`\delta=4R^{-j}D`$ and take the least $`p\ge0`$ with $`R^{-p}\Delta\le\delta`$. Distinct depth-$`p`$ cylinders have distance greater than $`\delta`$ because their first different digits occur at a smaller depth. Each cylinder is $`\delta`$-chain-connected and has diameter $`R^{-p}D`$. A maximal set of points at pairwise distance greater than $`\delta`$ in it has at least $`R^{-p}D/(3\delta)`$ members. Indeed a chain joining its diameter endpoints passes within $`\delta`$ of these centers, making the centers into a connected graph with edge lengths at most $`3\delta`$ and bringing the two endpoints within $`\delta`$ of that graph. The $`2^p`$ cylinders therefore supply at least $`(2/R)^pD/(3\delta)\ge R^j/12`$ separated points.

Truncating their digit words to the first $`j`$ digits moves each point by at most $`R^{-j}D`$ since $`0\in K`$. Distinct truncated words remain more than $`R^{-j}D`$ apart. Read a block starting at its highest exponent and divide by that power of $`\beta`$. The difference of any two earlier binary prefixes belongs to $`\beta^{-j}(K-K)`$, of radius at most $`R^{-j}D`$. Thus the highest changed late block cannot be canceled. If there is no changed late block, independence follows from the unrestricted initial basis. This also applies after any initial family of words whose evaluated values are distinct.
