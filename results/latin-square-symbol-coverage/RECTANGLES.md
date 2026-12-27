# The smallest square submatrix containing every symbol

OpenAI Codex and Cinna Davis, 27 December 2026.

In a Latin square $L$ of order $n$, let $s(L)$ be the least $s$ for which some $s\times s$ submatrix contains all $n$ symbols. Rows and columns may be chosen arbitrarily. Write $`s(n)=\max_L s(L)`$ and use natural logarithms.

**Theorem.** For all sufficiently large $n$,

```math
\frac12\log n-3\log\log n
<\frac{s(n)^2}{n}
\ \le\ \frac12\log n+\frac12\log\log n+O(1).
```

In particular $s(n)\sim\sqrt{n\log n/2}$. This gives the leading asymptotic for square submatrices in the question of [Best, Marbach, Stones and Wanless following Theorem 14](https://d-nb.info/1165856212/34#page=26). It does not determine the second term.

## Finding a submatrix in any square

Fix $a$ rows and choose $b$ columns uniformly without replacement. Each symbol occupies $a$ different columns on those rows. Thus the expected number of missing symbols is

```math
n\frac{\binom{n-a}{b}}{\binom nb}\le n\exp(-ab/n).
```

For some choice we miss at most this many. Add at most one column for each missing symbol, using a fixed one of the chosen rows. Take $a=b=\lceil\sqrt{n(\log n+\log\log n)/2}\rceil$. The number of extra columns is at most $\sqrt{n/\log n}$. Adding rows to make the submatrix square proves the upper bound.

## A square with many missing labels

We use triples with label classes $`V_1,V_2,V_3`$, each of size $n$. A Latin square is a collection of these triples with every pair of labels from different classes in exactly one triple. A rectangle means sets $X,Y$ in two of the classes. It misses a label $z$ of the third class if no triple contains $z$ and a pair from $X\times Y$. This definition allows any of the three classes as the target.

**Lemma.** Put $m=\lfloor n/\log n\rfloor$. For each sufficiently large $n$ one can choose a random Latin square, with a distribution specified below, such that the following holds for each fixed rectangle in any orientation. Write $`a=|X|`$, $`b=|Y|`$ and assume $a,b\le m$ and $ab\le n\log n$. Put

```math
B=m\exp\left(-\frac{ab+n}{n-11m}\right).
```

The probability that the rectangle misses fewer than $B/4$ labels is at most $3\exp(-B/16)$. The same distribution works for all the rectangles.

### Construction and completion

Mark $m$ labels in each class. Start with the complete tripartite graph. Process the marked labels one class at a time, in fixed order. At a label $v$, take its two sets of remaining neighbors in the other classes. Choose a uniformly random perfect matching of the remaining graph between these sets. Form a triangle with $v$ for each matching edge and delete all edges of these triangles.

Each triangle deletion removes one neighbor in each of the other two classes at each of its vertices. Thus the two sets have the same size. Before its own turn, a label loses at most one neighbor in each direction per previously processed label, since the pair with that label can be used at most once. Processed labels are isolated. Consequently at every turn each side has size $N\ge n-3m$, and each vertex in these sets lacks at most $3m$ neighbors on the other side. The minimum degree exceeds $N/2$ for large $n$, so a perfect matching exists by Hall's theorem.

Remove the isolated marked labels when all turns are complete. The three remaining classes have size $n-m$. Each vertex still has equal degrees into the two other classes and both degrees are at least $n-3m$. By [Barber, Kühn, Lo, Osthus and Taylor, Theorem 1.2(i)](https://arxiv.org/pdf/1603.01043#page=2) the remaining edges decompose into triangles. Indeed the equalities are their triangle divisibility condition, and $(n-3m)/(n-m)$ eventually exceeds $24/25+1/100$. Choose any such decomposition by a fixed rule. The triangles from the whole construction form a Latin square. Later choices cannot add an occurrence of a marked label after its turn.

### The cost of exposing an edge

In a bipartite graph with $N$ vertices on each side and at most $c$ missing neighbors at each vertex, a uniform perfect matching contains a specified edge with probability at most $1/(N-2c)$ when $`N>2c`$. In a matching containing the specified edge one can switch it with at least $N-1-2c$ other edges, replacing the pair by the two crossed edges. Each matching without the edge has at most one inverse switch, since the partners of its endpoints determine the inverse. Double counting gives the bound.

Conditional on revealed pairs the rest of a uniform perfect matching is uniform on the remaining graph. During one turn, reveal at most $m$ pairs first, choosing the vertices to expose in advance given the graph at that turn. On this smaller graph each vertex still lacks at most $3m$ neighbors. Throughout these exposures the probability that a given vertex is paired with a specified partner is at most $1/D$, where

```math
D=n-10m.
```

Indeed the remaining sides have size at least $n-4m$.

### What earlier classes can cover

Fix the rectangle and its target class. Consider the time just before processing the target class. Let $u$ and $v$ be the numbers of labels of $X$ and $Y$ that have not yet been processed. These numbers are deterministic. Exactly $e=ab-uv$ pairs of the rectangle have been assigned, since either endpoint having been processed is necessary and sufficient at this time.

At each earlier turn for a label in $X$ or $Y$, expose the pairs of the rectangle assigned at that turn first. There are at most $m$ such exposures in a turn. With $j$ marked targets still missing, the next such exposure reduces their number by at most one, with conditional probability at most $j/D$. Revealing other pairs between these exposures has no effect on the missing count.

The number of marked targets still missing therefore stochastically dominates the number of unseen distinguished coupons in $e$ independent uniform draws from $D$ coupons, $m$ of them distinguished. Couple the one-step decreases by the same uniform random number when the counts coincide. When the actual count is larger, decreasing it by at most one preserves the order.

Let

```math
\mu=m\exp(-(e+n)/D).
```

For a Poisson number of independent draws with mean $e+n$, the unseen distinguished count is binomial with mean $\mu$, by Poisson splitting. Its probability of falling below $\mu/2$ is at most $\exp(-\mu/8)$ by the binomial lower-tail bound. The Poisson number of draws is at least $e$ with probability at least $1/2$ for large $n$, since its variance is $e+n\le n\log n+n$. Having few unseen coupons is increasing in the number of draws. Thus with exactly $e$ draws the failure probability is at most $2\exp(-\mu/8)$. This bound applies also to the actual count.

### Processing the target class

Condition on the earlier choices. Each still missing marked target has its own turn. No other turn in its class can supply an occurrence of that target. In this turn expose first the available vertices among the $u$ unprocessed labels of $X$. At most $v$ possible partners per vertex would give a hit. Hence the conditional probability that this target remains missing is at least

```math
p=(1-v/D)^u\ge \exp(-uv/(D-v)).
```

This uses $\log(1-x)\ge -x/(1-x)$ for $`0\le x<1`$. The bound holds after any earlier turns, even if some of the pairs are now unavailable.

If $j\ge\mu/2$ marked targets were missing before this class began, the final missing count dominates a binomial variable with $j$ trials and probability $p$, by successive conditional coupling. Since

```math
\mu p\ \ge\ m\exp\left(-\frac{e+n+uv}{n-11m}\right)=B,
```

the chance of fewer than $B/4$ misses is at most $\exp(-B/16)$ in this case. Adding the earlier failure probability proves the lemma.

## Simultaneous lower bounds

For $ab\le n\log n$ the lemma gives $B\ge c(n/\log n)\exp(-ab/n)$ with an absolute $`c>0`$. Indeed, replacing $n$ in the denominator by $n-11m$ increases the exponent in absolute value by a bounded amount in this range.

Fix any constant $`K>0`$. For all sufficiently large $n$ there exists a single Latin square in which every rectangle in all three orientations with

```math
a,b\le K\sqrt{n\log n},
\qquad
ab\le n\left(\frac12\log n-3\log\log n\right)
```

misses at least $c'\sqrt n(\log n)^2$ labels, with $`c'>0`$ absolute. In fact $B$ is at least a constant times this quantity, and there are at most $`\exp(O_K(\sqrt n(\log n)^{3/2}))`$ choices of the rectangle and orientation. The union bound applies.

Take $K=1$ and $a=b$ to obtain the lower bound in the theorem. The simultaneous conclusion will also be used for the size of a largest minimal cover.
