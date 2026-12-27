# Which plexes occur in a large affine extension?

A $j$-plex of a Latin square is a set of cells meeting each row, column and symbol class exactly $j$ times. A signed $j$-weight is an integer array on the cells with those line sums.

[Wanless, Conjecture 5](https://arxiv.org/pdf/0903.5142#page=15) asks for as many pairwise disjoint 2-plexes as possible. The results below establish that conclusion for the indicated extensions and determine their plex sizes for a larger explicit block bound. They concern the same affine blocks used in the [research on near-transversals](https://github.com/1337isnot1337/solved-conjectures/issues/2443). Neither all-orders question is settled here.

## Statements

Let $L$ have order $`n\ge2`$, let $`V=\mathbb F_p^d`$ with $p$ prime and $`q=p^d`$, and replace each cell $v$ of $L$ by the block $`z=A_v x+B_v y+t_v`$ over $V$. Both linear maps are invertible. All data can vary by cell. Write $L'$ for the extended square of order $nq$.

1. If $`q\ge128p n^3`$, then $L'$ has $`\lfloor nq/2\rfloor`$ disjoint 2-plexes. When $nq$ is odd, the leftover cells form a transversal.
2. If $`q\ge32p n^5`$, then $L'$ admits an orthogonal mate if and only if $p=2$ or $L$ has a signed 1-weight. When the condition holds, $L'$ has a partition into transversals and thus a partition into plexes of any prescribed positive sizes summing to $nq$. When it fails, there are no odd plexes in $L'$ and every partition into positive even sizes summing to $nq$ is realized.

There is a simple necessity argument. If $p$ is odd and $L'$ has an odd $j$-plex, projecting the counts to the base gives a $jq$-weight of $L$. Subtract $`(jq-1)/2`$ copies of the signed 2-weight below. This gives a signed 1-weight. Also every odd-order $L$ has a signed 1-weight by this argument with the all-ones array of $L$ in place of the projection.

## The lifting step

We recall the ingredients of [the affine partition argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ryser-brualdi-stein/AFFINE-MATES.md). The case of $n$ odd or $p=2$ in both statements already follows there, by pairing transversals. Suppose from now on that $n$ is even and $p$ is odd.

Take $g=1$ or $2$, put $`l=n/g`$, and take $`k=p^s`$ with $`s\ge1`$. Suppose there are $l$ nonnegative integer arrays on $L$ with line sums $gk$, whose sum is $kJ$ for the all-ones array $J$. If

```math
q\gt 2nk^2/p,
```

then $L'$ partitions into $g$-plexes.

Indeed assign $k$ labels to each line, each standing for $q/k$ actual elements of $V$. The bound implies $`d\ge 2s`$ and suffices to choose the label maps with the three normalized dual row spaces pairwise disjoint in each block. By the local linear construction in the cited argument, each triple of labels at a cell partitions into $`q/k^2`$ matchings covering the three labeled fibers.

For clarity, here is the required change to the combinatorial splitting. Take $k^2$ copies of each array with a distinct color per copy, treating entries as multiplicities. At each line there are $gk$ occurrences of each color. Split lines successively into $k$ labels, keeping the invariant that a cell with $b$ lines split has $`k^{3-b}`$ occurrences for each prescribed tuple of those labels across all colors. When splitting a line, group its occurrences by cell and the labels already chosen there. Divide each group into packets of size $k$, possible since $`b\le2`$. On that line, also split the occurrences of each color arbitrarily into $g$ sets of size $k$. The incidence multigraph of those sets against packets is $k$-regular bipartite. Its edges decompose into perfect matchings by Hall's theorem. Label by the matchings. Each color now uses each label $g$ times and the invariant persists.

At the end every labeled triple occurs once. For each color, number the local matchings in each of its triples and take their unions at each fixed number. Each resulting set meets every line of $L'$ exactly $g$ times. The sets partition $L'$, proving the lifting step.

## A partition into 2-plexes

For any base cell $v$, use [Pula's signed 2-weight](https://arxiv.org/pdf/1008.0176#page=4)

```math
W_v=\sum_{e\ni v}\mathbf 1_e-n E_v,
```

where $E_v$ denotes a unit array. Summing $W_v$ over one whole row of cells $v$ gives $2J$.

Take $`l=n/2`$ and any $`k\ge8n`$. Choose $`l\le t\lt 2l`$ with $`k+t=bl`$ for an integer $b$. Put $`\epsilon=t\bmod 2`$ and $`r=(t+\epsilon)/2\le l`$. We partition $r$ whole rows into $l$ classes. Each class is to have size $t$, except that when $`\epsilon=1`$, a distinguished class has size $t+l$.

Start with two slots per class per row. For $`\epsilon=1`$ transfer one slot from each nondistinguished class to the distinguished one, distributing these $l-1$ transfers cyclically among the $r$ rows. Since $`2r\ge l`$, the distinguished class has at most four slots per row. This gives the required totals.

We can fill the slots so that each class contains at most six cells of any column and six of any symbol. After $i$ rows, assign the next row's cells to its slots by a bipartite matching. A slot forbids cells whose column or symbol has reached six in that class. As the class has size at most $`t+l\lt 3n/2`$, it forbids fewer than $n/2$ cells. A cell is forbidden by at most $`2\lfloor i/6\rfloor`$ classes, hence by at most $`4\lfloor i/6\rfloor+2`$ slots, since only one class can have more than two slots. For $`n\ge12`$ this is at most $n/2$ since $`i\lt n/2`$. For $`n\lt12`$ no class has yet reached six in a column or symbol. Hall's theorem now fills the row.

For each resulting class $D_j$ put $b_j=b$ except for the enlarged class, when present, which has $b_j=b+1$. Set

```math
M_j=b_jJ-\sum_{v\in D_j}W_v .
```

Each entry is nonnegative since $`b\ge17`$ and the three subtracted incidence counts total at most $`4+6+6=16`$. Each line sum equals $`nb_j-2|D_j|=2k`$. The sum of the arrays is

```math
(lb+\epsilon-2r)J=kJ.
```

Take $k$ to be the first power of $p$ at least $8n$. Then $`k\lt8pn`$, so $`q\ge128p n^3`$ gives the required strict bound for the lifting step. This proves statement 1.

## Signed weights and simultaneous rounding

Suppose there is a signed 1-weight $U$. For $`k\ge4n^2`$ start with any $n$ signed $k$-weights $B_j$ adding up to $kJ$. For example take $n-1$ copies of $kU$ and use the remainder for the last array. We will make all arrays nonnegative without disturbing either their line sums or their sum.

Consider the real matrix with rows indexed by $j$, columns by base cells $v$, and entries

```math
c_{jv}=\frac{B_j(v)-k/n}{n}.
```

Its row and column sums are zero. Round it to an integer matrix $z$ with the same zero sums and $`|z_{jv}-c_{jv}|\lt1`$. To see this, the bipartite graph of nonintegral entries has no vertex of degree one, so if nonempty it has an even cycle. Increase and decrease entries alternately on the cycle until a first one reaches its floor or ceiling, keeping all others in their original intervals. Continue until all are integral.

Set $`M_j=B_j+\sum_v z_{jv} W_v`$. The zero row sums of $z$ preserve the line sums and its zero column sums preserve the aggregate. If we had used $c$ instead of $z$, we would obtain exactly $`(k/n)J`$, since each row of $c$ viewed as a base array has every line sum zero. The rounding changes each entry by less than $4n$ in absolute value. Indeed, at each cell the three line indicators contribute less than $3n$ in total absolute value and the unit-array term contributes less than $n$. Hence $`M_j\ge0`$.

Take the first power $k$ of $p$ at least $4n^2$. Then $`k\lt4pn^2`$ and $`q\ge32p n^5`$ suffices for the lifting step with $g=1$. A partition into transversals gives an orthogonal mate by coloring the transversals, and an orthogonal mate conversely gives such a partition by its symbol classes. Grouping transversals or 2-plexes proves the claims about prescribed partitions.
