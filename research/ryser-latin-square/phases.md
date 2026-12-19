# An inverse theorem for failure of transversal completion

[Target and scope](README.md) · [Walk construction](mixing.md) · [Information inequality](information.md) · [Checks](phase-audit.md)

**Theorem.** Let $L$ be a Latin square of sufficiently large order $n$. Suppose that it has no full transversal. Then there are three functions of modulus one, $u$ on rows, $v$ on columns and $w$ on symbols, such that

```math
|\mathbb E u|+|\mathbb E v|+|\mathbb E w|=O(n^{-1/80}),
\qquad
\mathbb E_{x,i}|u(x)v(i)-w(L(x,i))|^2=O(n^{-1/40}).
```

All averages use uniform measure, with row and column independent. The constants are absolute. Thus failure forces an approximate additive relation among the three parts, with small bias on every part.

In fact the same conclusion holds if a perfect matching becomes impossible after **any one** of the following operations or their combination.

* Remove the same number of vertices in each part, at most $`n^{23/25}`$ per part.
* Forbid triples with at most $`n^{23/25}`$ forbidden at any vertex.

This gives a sufficient condition for completion of every prescribed partial transversal of length at most $`n^{23/25}`$, by removing its vertices. The result is a partial theorem toward [Ryser's odd-order conjecture](https://www.proofatlas.ai/open-problems/#problem-ryser-conjecture-on-transversals-in-odd-order-latin-squares). It applies at either parity. Exact relations can occur even at odd order, for example in abelian tables, so the inverse theorem alone does not prove the conjecture.

## A walk using words of column permutations

As in the [three-column criterion](mixing.md), $`P_i`$ maps a row to its symbol in column $i$. Let $D$ be the random row permutation $`P_i^{-1}P_j`$ for two independent uniform columns. Use its unitary action sending the point mass at $x$ to the point mass at $`Dx`$. We use the same notation for a permutation and this action. Put

```math
m=\lceil n^{1/20}\log n\rceil .
```

Choose $t$ uniformly from $`1,\ldots,m`$. Draw independent lengths $p,q$ conditional on $t$, with respective distributions $`\mathrm{Bin}(t-1,1/2)`$ and $`\mathrm{Bin}(m-t,1/2)`$. Let $C,W$ be products of $p,q$ independent copies of $D$, respectively, and take $U$ one further independent copy. All letters are independent conditional on the lengths. Form

```math
B=(WUC)^{-1}(UWC).
```

The walk $T$ stays still with probability $`1/2`$, and otherwise applies $B$ or $`B^{-1}`$ with equal probabilities. Let $`\langle\ ,\ \rangle`$ denote the complex inner product, conjugate-linear on the left. For every unit vector $f$,

```math
\mathbb E\|(UW-WU)Cf\|^2
=2-2\mathop{\mathrm{Re}}\mathbb E\langle f,Bf\rangle
=4\langle f,(I-T)f\rangle .
```

We prove that failure of the asserted completion forces the spectral gap of $T$ below $`n^{-1/40}`$. The choice of lengths will matter only for the information argument.

## A move gives two matchings

Read the letters of $B$ in order of application. With $C$ and $W$ written as words, the list is

```math
C,\ W,\ U,\ W^{-1},\ U^{-1},\ C^{-1}.
```

The inverse word reverses the list and inverts its letters. At each letter $`P_i^{-1}P_j`$ travel from row $x$ through symbol $`s=P_j x`$ to row $`y=P_i^{-1}s`$. The two choices at this link are the triples $`(x,j,s)`$ and $`(y,i,s)`$. Each abstract letter uses two independently sampled column names, reused in reverse order in its inverse. Thus every sampled column occurs once in the list of first triples and once in the list of second triples. Different names might have equal sampled values, a collision to be charged below.

The word has at most $`2m`$ links. When all column names have distinct values and the visited rows and visited symbols have no repetitions in their respective parts, the two lists give exactly the matchings for a switch between the endpoint rows. The auxiliary vertices are the columns, the visited symbols, and the internal row positions. Their number is at most $`6m`$. An entire move returning to its starting row will be discarded, even when it has repetitions.

Here are the estimates needed for the [switch argument](mixing.md#joining-correlated-endpoints-without-collisions).

1. **Uniform positions.** Conditional on any starting row and the lengths and direction, each auxiliary position is uniform in its part for $`q\ge1`$. For $`q=0`$ the permutation is the identity, and we assign no auxiliary positions.
2. **Stationary collisions.** From a uniform starting row the probability of a move with different endpoints that fails the distinctness requirements is $`O(m^2/n)`$.
3. **Forbidden cells.** From a uniform starting row each listed triple at an existing link is a uniform cell, before testing distinctness or whether the endpoints coincide. This follows by fixing the column values, when each visited row is a permuted uniform row, and then averaging the column used in that triple.

To see the first two estimates, split every letter into its two half steps, one between row and symbol and one back. Each abstract column name occurs twice with opposite actions. An interval of half steps is called closed here if it contains both occurrences of every name it meets.

**Interval observation.** When $`q\ge1`$, every nonempty closed interval consists of the entire central commutator and possibly symmetrically placed half steps from the outer word and its inverse. Indeed the two occurrences of each name in $W$ alternate with the two occurrences of each name in $U$. Thus a closed interval meeting either has to include all of both. A closed interval meeting an outer name encloses the center, and the outer occurrences are paired in reverse order. This proof applies in either direction.

In particular no proper nonempty prefix is closed. A name occurring just once in the prefix gives a uniform final position for fixed start, by fixing the other names and using the Latin property. Column positions themselves are uniform. This proves the first estimate.

For any two different times in the same part, start the segment at the earlier time. Under stationarity the label there is uniform independently of all sampled names, since for fixed names the prefix is a bijection. If the interval is not closed, exposing a singleton name last gives probability $`1/n`$ that the labels agree. If the interval is closed and those labels agree, the remaining outside actions cancel in reverse order and the endpoints of the whole move agree. Such a move needs no switch. Finally, each pair of distinct column names has collision probability $`1/n`$. The second estimate follows by summation. No assumption of uniformity conditional on a move being successful is made.

## The completion argument with longer moves

Suppose the gap is at least $`n^{-1/40}`$. Take

```math
\ell=\lceil 10n^{1/40}\log n\rceil,\quad
d=\lfloor n^{23/25}\rfloor,\quad
M=\lfloor n^{21/25}\rfloor,\quad
t_0=\lfloor n^{2/3}\log^6 n\rfloor .
```

We record the changes needed to the [proof of the three-column theorem](mixing.md). With the longer moves the switch size is $`O(m\ell)`$. The [conditioning comparisons](mixing.md#joining-correlated-endpoints-without-collisions) are unchanged. A draw has a probability-preserving reverse, including its auxiliary labels in reverse order. In particular, for $`q\ge1`$ the auxiliary positions in an unconditioned proposal are uniform from either fixed end.

Use the two correlated uniform endpoints produced from a pair of symbols or columns by the common vertex of the other part. In a walk of length $`4\ell`$ conditioned on these endpoints, the failure probability is bounded by

```math
O\left(\frac{m\ell(d+1)}{n}+
\frac{(m\ell)^2}{n}\right)=o(1).
```

Here are the individual charges. The two original triples and the common vertex cost $`O(d/n)`$. Each of $`O(m\ell)`$ positions or triples costs $`O((d+1)/n)`$ for avoidance of the previously reserved vertices, the two requested vertices, the common vertex and the forbidden cells, as applicable. For the common vertex use the fixed-start estimate after conditioning on that vertex. For hits on fixed sets and forbidden cells use the one-ended comparisons averaged over the common vertex, so the reference start is uniform. Internal collisions in nonreturning moves cost $`O(\ell m^2/n)`$ by the second estimate above. For different moves, auxiliary positions against other auxiliary positions or walk states cost $`O(1/n)`$ per comparison, by exposing the fresh move in the appropriate direction or using the two short independent ends. These costs include the constant density ratios from conditioning. Return moves are ignored and loops among the walk states are erased as before. The same construction of a switch between two rows through a column then applies. We may avoid up to $`10d+3`$ extra vertices, since this only changes the constants.

Use the [single-vertex templates and fractional correction](mixing.md#from-switches-to-a-transversal) with $`M,t_0`$ in place of the pool size and the number of holes per part. The required estimates are

```math
M m\ell=O(n^{183/200}\log^2 n)=o(d),
\qquad t_0=o(M^2/n),\qquad M^2/n\sim n^{17/25},
\qquad t_0=o(M).
```

Indeed $`21/25+1/20+1/40=183/200\lt23/25`$. Thus the reserve is small enough throughout construction. Each surviving vertex has enough disjoint pairs in the random pool, and the almost perfect matching leaves fewer than $`t_0`$ holes per part before trimming. The reserve completes the matching. This proves the claimed spectral implication.

## Extracting phases

If completion fails, take a mean-zero unit eigenvector $f$ for the second eigenvalue of $T$. The energy identity and the [information lemma](information.md) give a mean-zero unit vector $g$ such that

```math
\mathbb E_{i,j}\big(1-|\langle P_i g,P_j g\rangle|\big)
\le 4\sqrt{\log(n)/m}+2n^{-1/40}
=O(n^{-1/40}).
```

The permutations act on the invariant mean-zero space, of dimension at most $n$. We use uniform probability for the inner product on functions, so $`\mathbb E|g|^2=1`$. Choose one reference column attaining at most the average error and write $h$ for the corresponding translate of $g$ on symbols. For each column choose a unit scalar $`v(i)`$ minimizing $`\|v(i)P_i g-h\|`$. Thus

```math
\epsilon=\mathbb E_{x,i}|v(i)g(x)-h(L(x,i))|^2=O(n^{-1/40}).
```

The random pair $`(x,L(x,i))`$ is independent uniform. Taking absolute values inside the squared difference gives $`2-2\mathbb E|g|\mathbb E|h|\le\epsilon`$. Both means of absolute values are at most one. Replacing $g,h$ by their phases $u,w$ respectively, with any unit value at a zero, therefore costs at most $`\epsilon`$ each in mean square. The triangle inequality gives the required squared error at most $`9\epsilon`$ and the means of $u,w$ have modulus at most $`\sqrt\epsilon`$. Finally average the last displayed difference over $i$ at fixed $x$. The $h$ term averages to zero, so Jensen's inequality gives $`|\mathbb E v|^2\le\epsilon`$. This completes the proof.
