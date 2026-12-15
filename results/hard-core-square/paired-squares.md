# Negative size and neighborhood sums can pass the local tests

[Integral criterion](README.md) · [Strip construction](strips.md) · [Local tests](patterns.md)

The five-row examples on their own are eventually discarded by the width test. Here we attach square regions with opposite reflected copies. The attachments make it possible to pass both the width and pattern tests. When we sum over **all** passing shapes for the chosen size and neighborhood, the attachments preserve a strictly negative sign.

**Proposition.** Fix $s\in[a,b]$ and use the [field path](README.md). The constants in the [pattern theorem](patterns.md) can be chosen so that, for every sufficiently large even side $n$, there is a closed neighborhood $S$ and a size $k$ tending to infinity with the following property.

Take all connected $C$ of size $k$ with $N[C]$ a translate of $S$ that are not thin and pass the pattern tests. The class is nonempty. The expected sum over components in this class of the score

```math
 k\delta\,\mathbf 1_{k|\delta|>L}+h' k^2
```

is strictly negative. In particular the extra positive derivative from increasing the field does not give groupwise positivity. These examples are rare. The construction does not show that the integral can diverge.

## Construction

As in [the strip proof](strips.md), set $A=e^{s+h}$, $B=e^{s-h}$. Choose $p$ so that the log bracket there has strictly positive field derivative at zero. One can use a common $p$ on the whole compact interval by the derivative formula. Take $r=\lceil1/h\rceil$, the central rectangle $Q$ of width $W=(6p+2)r+6$, and its middle-row intervals $U$. The horizontal reflection $\rho(x,y)=(W-1-x,y)$ exchanges parities.

First construct one witness component, starting with the rectangle perimeter and one site per gap in row 1 as in the strip proof. Attach squares to its left, all with bottom row at height zero. Leave eight or nine columns between consecutive shapes, including between the rectangle and the first square. Join all shapes by filling the intervening segments of row zero. Put mirror copies of the attachments on the right. In each square include its whole frame, and use only sites connected to the frame in its interior. The right squares use the reflected left interiors.

For every $d$ from 3 through $\lfloor\log r\rfloor$ use $\lfloor r2^{-d}\rfloor$ squares of side $d$ **on the left**, splitting their lower left corner parities as evenly as possible by choosing the gaps. Add one more left square of side $\lceil(\log r)^2\rceil$ and its reflected partner. This pair ensures sufficient vertical extent. All coordinates are read modulo $n$ with ample unused space, since the total horizontal span is $O_p(r)$ and $r\le1+\sqrt n$. The sum of the areas of all squares is $O(r)$ by summability of $d^2 2^{-d}$. Thus every such witness has size between $2W$ and $K_p r$ for a constant $K_p$.

## Passing every pattern test at once

We prove existence of an appropriate choice of square interiors. Draw the left interiors independently from the pinned experiments at zero field in [the pattern theorem](patterns.md), keeping the component attached to each frame. Reflect these choices exactly on the right.

No full square frame of side at least three can cross an intervening gap, since its top edge would meet a column containing just the bottom connector. Nor can one lie in the central strip. The gap sites are leaves, and the bare rectangular perimeter has only its own nonsquare cycle. Thus all test counts come from within the attached squares.

For each test side $d$, parity $j$ and pattern $P$, consider the difference

```math
 X=F_{d,j}(P)-\pi_{s,d}(P)F_{d,j}.
```

It has mean zero. In each square, conditional on a specified subframe being in the component, its interior has the pinned law. To check the conditioning, expose the exterior and the subframe. Any connection to the outer frame via the subframe interior can be rerouted around the subframe. Moreover the subframe interior contains no outer-frame site. These observations also cover coinciding frames. Reflected squares obey the same law since reflection at zero field at most exchanges the sample orientations. The two members of a reflected pair need not be independent.

The variance of $X$ is $O(r)$ uniformly in the test. Indeed different pairs are independent and a pair of side $t$ contributes at most $2t^2$ in absolute value. Sum the squared bounds using $\sum t^4 2^{-t}\lt\infty$ and $(\log r)^8=o(r)$.

Enlarge $D$ and reduce $c$ if needed in the pattern theorem. Its proof allows this provided $Dc^2\le1/16$ and $D_1 c^2\le1/16$, with $D_1$ as there. Uniformly over the possible witness sizes, take the tests through $d\le c\sqrt{\log(K_p r)}$. The prescribed outer frames alone give $F_{d,j}\ge r2^{-d}/4$ for large $r$. Choose $D$ so that this is at least $K_p r e^{-D d^2}$ for every $d\ge3$. The lower bound for $\pi_{s,d}$ in the pattern theorem then gives

```math
 F_{d,j}\pi_{s,d}(P)\ge (K_p r)^{7/8}.
```

Take $c$ small enough that the number of tests, bounded by twice the sum of $2^{d^2}$ over these sides, is $o(r^{1/3})$. By Chebyshev's inequality and a union bound there is a realization with $|X|\le r^{2/3}$ in every test. The resulting relative errors are $O(r^{-5/24})$, smaller than $k^{-\alpha}$ for large $r$. The horizontal span and the extra tall square also rule out containment in a cyclic band of width $w(k)=O(\log k)$.

Fix such a witness, its size $k$, and its closed neighborhood $S$. The part of the complement of $S$ other than $U$ is reflection invariant. Indeed the perimeter and attachments are symmetric, and the gap choices add precisely the gap sites in the middle row to the perimeter's closed neighborhood. The vertices of $U$ have no neighbor in the rest of the complement. Therefore the ratio of the two exterior partition functions is exactly the one in the strip proof. Its logarithm stays bounded away from zero as $r\sim1/h$ by our choice of $p$.

## Summing over the entire group

The following step is necessary because a single witness with the desired tests gives no control over the other shapes in the same group.

Consider any connected set with closed neighborhood $S$. In the central rectangle all sites in rows 0 and 4 are forced by their outward neighbors. The attachments are too far away to affect this argument. To see why, the exterior sites just above and below the rectangle must have neighbors in the component, but cannot belong to it because the next row out is outside $S$. This also rules out either horizontal neighbor of each such exterior site as a member of the component. In row 2 columns 1 through $W-2$ are forbidden since each is in or next to $U$. In rows 1 and 3 columns 2 through $W-3$ are forbidden except in the gap columns. Each gap needs one or two of its choices. These are leaves because the gaps are separated by at least one forbidden column and lie at least three columns from the ends of the rectangle.

Delete these leaves. The remaining connected set has neighborhood $S_0$ obtained by removing exactly the row-2 gap sites from $S$. Every other site touched by a leaf is covered by one of the two forced rows. Conversely any connected set with neighborhood $S_0$ can be extended by **every** list of nonempty gap choices. Indeed the entire middle segment from column 2 through $W-3$ is outside $S_0$, enforcing exactly the central exclusions just used, and the forced rows are unchanged.

Call the remaining set the core. Its neighborhood $S_0$ is reflection invariant. At fixed size of the core and fixed final size $k$, the width and pattern tests depend only on the core. A leaf cannot be on a square frame since it has degree one. If it were strictly inside a frame, the adjacent forbidden site in row 2 would also have to be inside. So would the entire connected forbidden row-2 segment from column 1 to column $W-2$, since it cannot cross the frame. This would require a side of at least $W$. Yet the top and bottom edges at the leaf column can only lie in rows 0 through 4, since the neighborhood excludes rows below $-1$ or above 5 in this column. There is no wrapping alternative since the test sides are $o(n)$ and the entire neighborhood lies in a box of side $o(n)$. Hence the pattern counts are unchanged. The leaves add no projection coordinates either. The core contains the forced rows and is connected inside this box, so its row projection already includes rows 1 and 3.

Consequently reflection preserves the admissible cores. It exchanges the two signs of their imbalance. It may permute test parities or reflect patterns, which have the same zero-field probabilities. Conditional on the core size, a uniform choice among passing shapes at the specified $k$ is a uniform core and an independent uniform list of gap choices of the required total size. The imbalance of the core has a symmetric law. The gap signs sum to $-r$ when counted once per gap. The [coupling in the strip proof](strips.md#the-sign-survives-the-positive-field-derivative-on-these-groups) therefore still couples the full imbalance $u$ to its negated law $v$ with $v\ge u+2r$. Use the same random core imbalance on both sides, using its symmetry in law. Mixing over core sizes preserves this coupling.

The paired probability-weighted mean imbalance is thus at most $-r\tanh(\log R)$, where $R$ is the exterior ratio. This is at most $-c_0 r$ with $c_0>0$ for large $r$. Since $k\le K_p r$, $h'k=o(r)$. Also $L=O(\log r)$, so $k\delta$ is either zero or is retained by the magnitude cutoff. This proves strict negativity after pairing and hence over all translates.

Every shape with this neighborhood requires the long forced bottom row of disagreements. Even given all other sites the probability of a disagreement at a site is at most $1-\eta$, by the two-sample vacancy bound. Thus a prescribed translate has probability at most $(1-\eta)^W$ of contributing. This explains why its sign does not settle the integral question.
