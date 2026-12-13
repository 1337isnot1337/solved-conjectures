# Two disjoint passages across a chain of pieces

**Research draft, 12 December 2026.** This is a partial obstruction to constructing a counterexample to [Erdős #64](https://www.erdosproblems.com/64). The minimum-degree-three problem remains open. No independent review or formal verification. See [sources and scope](SOURCES.md) and [finite checks](check.py).

See [partial matchings between complete binary trees](WELDS.md) for a separate obstruction with multiple crossings and arbitrary permutations. The [one-level argument](RIMS.md) allows arbitrary terminal edges and bounds the length of a cycle whose terminals have suitable siblings. The [global distance test](ISOMETRY.md) fails even for arbitrarily large terminal gaps. The [third-contact argument](EXITS.md) forces consecutive even lengths from a long path with an extra terminal neighbor at each intervening vertex.

Consider a finite chain of disjoint connected simple graphs. Each piece has four distinct ports in two pairs, called left and right. Join the right pair of each piece to the next left pair by two paths in either matching. The paths have private interiors. Each join may instead identify its two ends, at cost zero. Assume that this gives a simple graph and keeps the edges of the pieces distinct. Extra edges in a host graph can be ignored.

In piece $`i`$, let $`T_i`$ consist of the sums of lengths of two vertex-disjoint simple paths from the left pair onto the right pair. Count edges, and allow either matching. Assume $`T_i`$ is nonempty. Call the piece adjustable if the gcd of the differences in $`T_i`$ is one or two. A singleton set does not qualify. Write $`m\ge 1`$ for the number of adjustable pieces. Write $`M`$ for the sum of all piece orders plus the number of internal vertices on the joining paths. Thus identification counts each shared vertex twice, and $`M`$ is at most twice the order of the chain.

## Bound

If the chain has no simple cycle of length a power of two at least four, then, with natural logarithms,

```math
\log (M/m) \ \ge\ \sqrt{2\log 3\,\log m} - O(\log\log m)
\qquad (m\longrightarrow\infty).
```

This also applies to a chain inside an arbitrary graph. In particular it applies to an arc of a cyclic assembly, provided its pieces still meet only along successive joins. It requires no common piece, repeated order, bipartiteness, ordering of the two paths, or minimum degree. The leading constant is sharp for this class of chains **without** a degree requirement, as shown below. The argument does not justify sharpness for graphs of minimum degree three.

Here is a finite version. Put $`A=M/m`$, $`s=\lceil 2A\rceil`$ and $`t=1+\lfloor\log_3(24A)\rfloor`$. Then

```math
M < 512s(6144t^2)^t 3^{t(t+1)/2}.
```

When every piece is adjustable and every piece, including the interiors of its outgoing joins, has order at most an integer $`b`$, a simpler bound holds. A chain of $`2048b^2+1`$ pieces already gives a cycle of length a power of two at most $`4096b^2`$.

## Path choices and parity

Call a piece small if it is adjustable and has order at most $`s`$. At least $`m/2`$ pieces are small. Make successive groups of $`8s`$ small pieces in their order, ignoring the other pieces for this grouping. Set aside the last incomplete group. For a full group, there exists a choice of baseline lengths from its sets $`T_i`$ whose total can be changed by **every even integer of absolute value at most** $`s-1`$.

Indeed at least $`4s`$ of the difference gcds have a common value $`g\in\{1,2\}`$. Shift each corresponding set by its minimum and divide by $`g`$. These normalized sets lie in $`[0,s]`$ and have difference gcd one. Either $`2s`$ of them are two-point sets, hence equal to $`\{0,1\}`$, or at least $`2s`$ have size at least three. In the latter case [Lev, Corollary 1](https://arxiv.org/pdf/0806.4580#page=4) with $`n=3`$, $`l=s`$ and $`k=2s`$ gives a consecutive block of length at least $`4s`$ in their sum. In either case we have the integers from some $`u`$ to $`u+2s`$. Take the middle value, undo the shifts and division, and keep all other choices fixed. The claimed range follows. Incomplete groups and other pieces get any baseline.

Choose actual disjoint paths of total $`z_i`$ for each baseline. Inside the connected piece, join these paths by a path with endpoints on them and interior disjoint from both. Following the two left portions and this connector gives a simple path between the left ports, of length $`p_i`$. The right portions give one between the right ports, of length $`q_i`$. Thus

```math
p_i+q_i=z_i+2\,(\text{connector length}).
```

For piece $`i`$ put $`x_i=\sum_{r\lt i}(z_r+w_r)`$, where $`w_r`$ is the sum of the two outgoing join lengths. These are strictly increasing integers in $`[0,M)`$, since $`z_r`$ is at least two and at most the piece order minus two. Color the small pieces by $`x_i+p_i`$ modulo two.

For small $`i\lt j`$, turn around at the right ports of $`i`$ and the left ports of $`j`$. This gives a simple cycle of length

```math
x_j-x_i+q_i-z_i+p_j .
```

Indeed both paths cross every intervening join, and both paths in each intermediate piece use all four ports. Changing their matching can only permute the two paths. The two end paths close them into one simple cycle. At an identification the two distinct paths still use distinct sites. No other selected path uses a vertex of either end piece. The length is even when the colors match, and the absolute correction to $`x_j-x_i`$ is at most $`2s`$.

Let $`d`$ be the gap of the indices in the ordered list of small pieces. At least $`d/(8s)-3`$ whole groups lie strictly between them, so for $`d\ge 256s`$ every even adjustment of absolute value at most $`d/16-3s`$ is available. To see the rounding, one group permits the even radius $`2\lfloor s/2\rfloor\ge s-1`$. These even progressions add without gaps. Consequently for ends of the same color and $`d\ge256s`$, a power $`P\ge4`$ with

```math
\lvert x_j-x_i-P\rvert \le d/32
```

would give a cycle of length $`P`$. Here $`d/32+2s\le d/16-3s`$.

In the uniformly bounded case take $`s=b`$ throughout this argument. All pieces are small and successive $`x_i`$ increase by at least two and at most $`b`$. Let $`P`$ be the least power of two at least $`1024b^2`$. The given number of pieces reaches coordinate $`2P`$. Use the first pieces at or above $`0,P,2P`$. Two have the same color. Their difference is within $`b`$ of $`P`$ or $`2P`$, and their index gap is at least $`1024b-1`$. This proves the simpler bound.

## A counting argument for unevenly spaced ends

Keep one color with at least $`m/4`$ coordinates. Write these as $`y_1\lt\cdots\lt y_n`$. The preceding argument, using the fact that passing to a subsequence only reduces index gaps, gives

```math
v-u\ge256s\quad\Longrightarrow\quad
\lvert y_v-y_u-P\rvert\gt (v-u)/32
\quad\text{for every power of two }P\ge4 .
```

We now count such coordinates. Let $`B`$ be the least power of two at least $`6t`$. Put $`L_0`$ equal to the least power of two at least $`256s`$. For $`h=1,\ldots,t`$, let $`K_h`$ be the least power of two at least $`256t\,3^h`$ and put $`L_h=B K_h L_{h-1}`$. Let $`f_h`$ be the maximum number of coordinates in any interval of $`L_h`$ consecutive integers, divided by $`L_h`$. We have $`f_0\le1`$.

Split an interval of length $`L_h`$ into $`B`$ rows of $`K_h`$ consecutive subintervals of length $`L=L_{h-1}`$, in row-major order. Two occupied subintervals in the same column, separated by one or two rows, have all cross differences within $`L`$ of $`K_hL`$ or $`2K_hL`$. Both targets are powers of two. Thus every such pair of points has index gap less than $`32L`$.

Fix a row pair at one of these separations. Mark the points in every same-column pair of occupied subintervals of these rows. If any points are marked, each has a partner across the end of the earlier row with index gap less than $`32L`$. All marked points are therefore among the last $`32L`$ indices up to that boundary or the first $`32L`$ afterwards. Fewer than $`2B`$ row pairs mark at most $`128BL`$ points in total. After these deletions each column has occupied subintervals in at most $`\lceil B/3\rceil`$ rows. Therefore

```math
f_h\le (1/3+1/B)f_{h-1}+128/K_h .
```

Multiplying by $`3^h`$ gives $`3^h f_h +1\le (1+1/(2t))(3^{h-1}f_{h-1}+1)`$, so $`3^t f_t\le2\exp(1/2)-1\lt3`$. If $`M\ge L_t`$, at most $`2M/L_t`$ intervals suffice to cover the coordinates. Thus $`m/4\le n\le6M/3^t`$, contradicting $`3^t\gt24A`$. Hence $`M\lt L_t`$. Each rounded power is smaller than twice its defining threshold, giving the finite version.

Taking logs yields

```math
\log m\le \frac{(\log A)^2}{2\log 3}+O(\log A\log\log A)
```

as $`m`$ grows (the finite bound forces $`A`$ to grow). Taking square roots gives the stated bound. If $`\log A`$ already exceeds the asserted main term there is nothing to show, and otherwise $`\log\log A=O(\log\log m)`$.

## Sharpness when degree two is allowed

The following graph family tests the chain statement. Long bivalent stretches prevent it from solving the original problem.

For height $`t\ge1`$ put $`R_0=256`$. At level $`h=1,\ldots,t`$ take $`r_h`$ the least power of two at least $`12\cdot3^h/h`$, and $`R_h=r_h R_{h-1}`$. Use all the coordinates

```math
x=\sum_{h=1}^t e_h R_{h-1},
\qquad 0\le e_h\le r_h h/(h+1),\qquad 3\mid e_h .
```

Write $`n_h`$ for the number of strings through level $`h`$, with $`n_0=1`$. Since $`r_h\ge 3(h+1)`$, the number of digits available at level $`h`$ is between $`(r_h/3)h/(h+1)`$ and $`r_h/3`$. In particular

```math
\frac{R_h}{256\cdot3^h(h+1)}\le n_h\le
\frac{R_h}{256\cdot3^h}.
```

Order the coordinates as $`x_0\lt\cdots\lt x_m`$, where $`m=n_t-1`$. For $`i\lt j`$ let $`h`$ be their highest differing level. The leading contribution to $`x_j-x_i`$ is a **positive multiple of three** times $`R_{h-1}`$. Its distance to every power of two is at least $`R_{h-1}`$. The lower digits change it by at most $`(1-1/(2h))R_{h-1}`$. For $`h=1`$ this is immediate, and otherwise the top lower digit contributes at most $`(1-1/h)R_{h-1}`$ and all earlier digits less than $`R_{h-2}\le R_{h-1}/(2h)`$. The common higher digits imply $`j-i\lt n_h`$. Hence for every power of two $`P`$,

```math
\lvert x_j-x_i-P\rvert
\ge R_{h-1}/(2h) \gt n_h+2 \gt j-i+2 .
```

The strict bound uses $`n_h\le24R_{h-1}/(256h)`$ and $`R_{h-1}/h\ge256`$.

Build two rails with $`m+1`$ unit rungs. For $`0\le i\lt m`$, put $`d_i=x_{i+1}-x_i`$. Piece $`i`$ starts with rung $`i`$, has a top path of length $`d_i-3`$ and a bottom edge, and ends at their right endpoints. Add one new vertex adjacent to both endpoints of the second top edge. This is possible since $`d_i\ge256`$. Join to the next rung by two unit edges, using a final extra rung at the far end. Each piece has two through totals differing by one.

Every simple cycle except a local triangle uses exactly two rungs. Indeed an excursion through a triangle either stays in it or replaces its base edge. In the resulting ordinary ladder an occupied vertical cut between successive columns must use both rails. These cuts are consecutive by connectivity, so every interior rung would give degree three in the cycle. The cycle between rungs $`i,j`$ therefore has length

```math
x_j-x_i+2+u,\qquad 0\le u\le j-i .
```

It cannot be dyadic. The whole graph has order $`x_m-x_0+m+2`$, so the chain cost $`M`$ is at most $`R_t+m+2`$. We have $`\log m=(\log3)t^2/2+O(t\log t)`$ and $`\log(M/m)\le t\log3+O(\log t)`$, proving the matching leading constant.

## Remaining problem

A counterexample produced by gluing would have to finish every deficient site, keep the input pieces themselves free of dyadic cycles, and pass all the simultaneous linkage tests. This argument rules out long chains with too many adjustable pieces relative to cost. It does not force such a chain in an arbitrary counterexample. In particular rigidity of the through totals, large irreducible pieces, and high connectivity with no long chain all remain to be addressed.
