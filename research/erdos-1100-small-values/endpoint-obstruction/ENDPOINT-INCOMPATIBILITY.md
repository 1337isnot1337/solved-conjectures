# An exponential gap between candidate groups and realizable endpoints

For a positive integer primary block $`p`$, write $`H(p)`$ for the number of positive primary sums that have disjoint representations, as in the [modular construction](DISJOINT-TARGETS.md). Write $`D^*(p)`$ for the maximum, over secondary orders that distinguish all tied subsets, of the number of groups whose minimum and maximum subsets are disjoint. Both $`H(p)+1`$ and $`D^*(p)`$ include the empty group.

**Result.** There are primary blocks with $`6r`$ weights, $`H(p)+1=10^r`$, and $`D^*(p)=9^r`$. There are also blocks with $`H(p)+1>\varphi^b`$ for which
```math
\frac{D^*(p)}{H(p)+1}\le (9/10)^{b/24-o(b)},
```
where $`b`$ is the number of weights. Thus a polynomial fraction of successful endpoint groups cannot be guaranteed just from having many candidate groups, even if the candidate count exceeds the golden-ratio threshold.

## Six weights

Take $`p=(1,2,3,4,5,7)`$ with coordinate labels $`1,\ldots,6`$. The sum is 22, so a positive primary sum with two disjoint representations is at most 11. The sums 1 and 2 have unique representations. The sums 3 through 11 all have disjoint representations. For all of those sums except 8, disjoint representations appear as the two endpoints under secondary weights $`(4,2,2,1,10,2)`$, as shown below. Break any remaining secondary ties by mask order, using the integer weights $`2^6 s_i+2^{i-1}`$ with labels $`i=1,\ldots,6`$.

| Primary sum | Minimum subset | Maximum subset |
| --- | --- | --- |
| 3 | {3} | {1,2} |
| 4 | {4} | {1,3} |
| 5 | {2,3} | {5} |
| 6 | {2,4} | {1,5} |
| 7 | {6} | {2,5} |
| 9 | {2,6} | {1,3,5} |
| 10 | {3,6} | {1,4,5} |
| 11 | {4,6} | {1,2,3,5} |

The only disjoint pair in the group at 8 is $`\{3,5\},\{1,6\}`$. The only one at 10 is $`\{1,4,5\},\{3,6\}`$. To check uniqueness, the complete lists (in arbitrary order) are
```math
\begin{aligned}
8&:\quad \{1,3,4\},\{1,2,5\},\{3,5\},\{1,6\},
\\ 10&:\quad \{1,2,3,4\},\{2,3,5\},\{1,4,5\},\{1,2,6\},\{3,6\}.
\end{aligned}
```

Suppose one secondary order realizes both disjoint pairs as endpoints. By reversing the secondary direction if necessary, take $`\{3,5\}`$ as the minimum and $`\{1,6\}`$ as the maximum at 8. Write the secondary weights as $`s_i`$. Comparing with $`\{1,2,5\}`$ gives
```math
s_3\lt s_1+s_2,\qquad s_2+s_5\lt s_6.
```
At 10, if $`\{3,6\}`$ is the maximum, comparing it with $`\{1,2,6\}`$ gives $`s_1+s_2<s_3`$. If $`\{3,6\}`$ is the minimum, comparing it with $`\{2,3,5\}`$ gives $`s_6<s_2+s_5`$. Both orientations are impossible. This reasoning applies equally to negative secondary weights, since adding a multiple of the primary vector preserves the ordering within every group. The displayed witness realizes nine groups including the empty group. Thus $`H(p)+1=10`$ and $`D^*(p)=9`$.

## Products of primary blocks

Choose a radix larger than the total primary weight of every constituent block. Scale the primary weights of block $`j`$ by successive powers of that radix. Each primary fiber of the combined block is a Cartesian product of the constituent primary fibers, by uniqueness of the radix representation.

Two members of a product fiber are disjoint if and only if their components in each block are disjoint. Hence the number $`H+1`$ of candidate fibers multiplies. For any generic additive secondary vector on the combined block, the minimum and maximum secondary values in a product fiber are sums of the separate minimum and maximum values. Thus their subsets are disjoint exactly when every constituent fiber has disjoint endpoints under the induced local order. This does not require lexicographic secondary weights.

If the combined order separates all ties, then every local order does as well, by holding the other coordinates fixed. Conversely, given local orders attaining the optima, rescale them if needed to separate ties among distinct tuples without changing the local orders. For example, use positive integral representatives and successive powers of a secondary radix. It follows that $`D^*`$ also multiplies. Repeating the six-weight block proves the first claim.

For the second claim, take a $`q`$-weight block from the modular construction, with $`H+1\ge3^{q/2-o(q)}`$, and combine it with $`r=\lfloor q/18\rfloor`$ copies of the six-weight block. Then $`b=q+6r`$, and $`r/b\to1/24`$. The lower base for the resulting candidate count is at least
```math
10^{1/24}3^{3/8}>\varphi,
```
since its 24th power is $`10\cdot3^9>18^4>\varphi^{24}`$. For the last inequality use $`\varphi^6=8\varphi+5<18`$. Each repeated six-weight block loses a factor $`9/10`$, and the remaining block has $`D^*\le H+1`$. Multiplication gives the stated ratio.

This refutes a general way of converting abundant disjoint representations into an improved repeated-block lower bound. The extremal problem for coprime adjacent divisors still allows nonrepeated primary constructions and other ways to put disjoint subsets next to one another.

The checker enumerates the six-weight example and verifies three successive products using a nonlexicographic secondary order.

```sh
PYTHONDONTWRITEBYTECODE=1 python3 check_incompatibility.py
```
