# Extending prescribed independent bits in a prime cycle

Let a finite list in an abelian group be *dissociated* if its binary subset sums are all distinct. Equivalently, the list has no nonzero signed relation, where a signed coefficient is in $`\{-1,0,1\}`$. Suppose $`A,B`$ are dissociated lists on disjoint index sets of sizes $`a,b`$. There is a sublist $`B'\subseteq B`$ such that all the bits in $`A\cup B'`$ are independent and
```math
                 |B'|\ge \frac b2-C\sqrt{b\,a\log(2a)}
                 \qquad(a,b\ge1) .                                     \tag{1}
```
The constant is absolute. In particular, one can prescribe any $`a`$ independent bits before retaining at least $`(1/2-o(1))b`$ further bits whenever $`a\log(2a)=o(b)`$. The empty prescribed list permits keeping all of $`B`$.

## A counting inequality for signed representations

For a signed pattern $`v`$ on $`B`$, let $`w(v)`$ be its number of nonzero sites and $`v(B)`$ its value. For every group element $`y`$,
```math
                    \sum_{v(B)=y}2^{-w(v)}\le 1.                        \tag{2}
```
Give the sites of $`B`$ independent fair signs. The chance that they agree with a given pattern on its nonzero sites is $`2^{-w(v)}`$. Two distinct patterns at $`y`$ must prescribe opposite signs at some common site. Otherwise their difference would be a nonzero signed relation on $`B`$. Their events are disjoint. This proof also works in characteristic two, with signs counted as integer coefficients.

Let $`\Sigma_{\pm}(A)`$ be the signed sums on $`A`$. Select each site of $`B`$ independently with probability $`0<\theta<1/2`$. Whenever a nonempty signed pattern on the surviving sites has value in $`\Sigma_{\pm}(A)`$, delete its entire support. Fix an ordering to resolve choices. On termination the retained sites together with $`A`$ are dissociated. Indeed, a relation meeting the retained sites would furnish a further deletion, and a relation supported on $`A`$ is impossible.

If there are $`\ell`$ deletions, their values form a dissociated list. Any signed relation among the values would combine the disjoint deleted patterns into a nonzero signed relation on $`B`$. Each value is a signed sum on $`A`$, so the $`2^\ell`$ distinct binary sums of these values have coefficient vectors on $`A`$ in $`[-\ell,\ell]^a`$. In particular,
```math
                     2^\ell\le(2\ell+1)^a,\qquad
                     \ell\le L_a:=\lceil8a\log_2(2a)\rceil .
```
For the second inequality, $`(2s+1)^{1/s}`$ decreases for $`s>0`$, and $`2^{8\log_2(2a)}>16a\log_2(2a)+1`$ for $`a\ge1`$.

Write $`V`$ for the union of the deleted signed patterns, keeping their signs, and $`E=w(V)`$ for the total number of deleted sites. The value $`V(B)`$ lies in the image of the integer box $`[-L_a,L_a]^a`$ on $`A`$. For every deterministic pattern $`v`$, the event $`V=v`$ requires that all its nonzero sites were selected, so has probability at most $`\theta^{w(v)}`$. Summing (2) over the image of the box gives
```math
       \mathbb E(2\theta)^{-E}\le (2L_a+1)^a,\qquad
       \mathbb E E\le \frac{a\log(2L_a+1)}{\log(1/(2\theta))}.          \tag{3}
```
The second estimate follows by Jensen's inequality. Put $`A_0=a\log(2L_a+1)`$ and $`\theta=e^{-t}/2`$. The expected number left is at least $`be^{-t}/2-A_0/t\ge b/2-bt/2-A_0/t`$. Taking $`t=\sqrt{2A_0/b}`$ gives $`b/2-\sqrt{2bA_0}`$. Some choice of the random sites attains this lower bound, proving (1).

## Why the size of the prescribed list matters

For arbitrarily large $`a`$ there are disjoint dissociated lists $`A,B`$ in a prime cycle with $`|A|=a`$, $`|B|\gg a\log(2a)`$, for which adjoining even one element of $`B`$ to $`A`$ creates a collision. Take the standard basis of $`\mathbb Z^a`$ for $`A`$. Lindström's binary detecting matrices have at least $`(1/2-o(1))a\log_2 a`$ columns in $`\{0,1\}^a`$ with distinct integer binary subset sums. Discard any of the at most $`a`$ columns lying in $`A`$ and take the remaining columns for $`B`$. Every column of $`B`$ is already a binary sum on $`A`$. [Lindström, *On a Combinatorial Problem in Number Theory*, Theorem 1 and (1.7)](https://doi.org/10.4153/CMB-1965-034-2)

Choose an integer radix $`R>|B|+1`$ and a prime $`p>R^a`$. Send a vector $`z`$ to $`\sum_{i=0}^{a-1}z_i R^i\bmod p`$. All subset sums on either list have coordinates between zero and $`R-1`$, so radix uniqueness and the choice of $`p`$ preserve dissociation. The identities representing the columns by $`A`$ also persist. This example concerns arbitrary lists in a prime cycle. For geometric progressions, the following lower bound holds.

## Keeping a free progression and adding more sites

Let $`n=\lceil\log_2p\rceil`$, let $`x\in\mathbb F_p^\times`$ have order at least $`n`$, and put $`f(n)=(\log n/\log\log n)^3`$ for sufficiently large $`n`$. The first $`n`$ powers contain a dissociated sublist of size $`k\gg n/f(n)`$. For any prescribed dissociated set of $`a`$ positions in the same window, remove those positions from a size-$`k`$ list, leaving at least $`k-a`$ available. By (1), if $`a\le c n/(f(n)\log n)`$ for a sufficiently small absolute $`c>0`$, the prescribed set extends by $`\gg n/f(n)`$ further positions. All the enlarged list's individual binary choices are independent. [All-prime dissociation bound at logarithmic width](three-fixed-block-constructions-for-every-prime-cycle.md#an-unconditional-product-at-logarithmic-width)

In particular a prime stride gives a free progression of at least $`c n/(f(n)\log n)`$ sites in this very window. Keep its first $`\lfloor c n/(f(n)\log n)\rfloor`$ sites, decreasing $`c`$ to meet both bounds. They remain freely selectable alongside the $`\gg n/f(n)`$ new bits. Grouping the prescribed progression consecutively into rows of sizes $`1,2,\ldots,t`$ with $`t(t+1)/2\le a`$ preserves the full product of its row alphabets. [One prime stride with independent bits](one-stride-for-independent-binary-choices-in-a-prime-cycle.md#degree-preserving-primes)

There is also a row-length estimate when the row locations may be chosen freely. From any $`k`$ dissociated sites in $`[0,n)`$, one can choose ordered, disjoint intervals with $`j`$ independent sites in interval $`j`$ and length at most $`\lceil Cjn/k\rceil`$, for every initial sequence of quotas $`1,\ldots,t`$ with $`t(t+1)/2\le(1-1/C)k`$ and $`C>1`$. At quota $`j`$, partition the remaining positions from the left into cells of that length. Accept the first cell with $`j`$ sites or more, stopping it at the $`j`$th such site. Each skipped complete cell contains fewer than $`k/(Cn)`$ times its length in sites. A final shorter cell can also be accepted if it meets the quota. If a quota fails, fewer than $`j`$ sites remain in that last cell. Since the earlier successes use exactly their quotas and all skipped complete cells together cost at most $`k/C`$ sites, this would contradict the bound on $`t(t+1)/2`$. The intervals may have unused gaps between them. Applying this to the further positions just obtained gives such rows with length $`O(jf(n))`$ alongside every prescribed bit.
