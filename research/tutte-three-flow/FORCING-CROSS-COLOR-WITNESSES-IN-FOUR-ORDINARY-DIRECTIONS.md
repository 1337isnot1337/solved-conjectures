# Forcing cross-color witnesses in four ordinary directions

Let $`G`$ be a connected simple quintic four-edge-connected graph with no three-flow, flowable after contraction of any one edge. A *private witness* at an edge is a ternary flow with its only zero there. Such a witness exists at every edge by unfolding a flow of the contraction. Fix **in advance** one reference witness $`h_t`$ at each edge $`t`$. Write $`n=|V(G)|`$ and $`m=5n/2`$.

If $`n\ge8192`$, take **any six distinct physical edges**. Two of them, $`e,g`$, have private witnesses $`f,j`$ such that for at least $`n/50`$ other edges $`t`$ all of the following hold together.

* The three marked edges form a physical forest. The preselected $`h_t`$ is not the sum of a conserved current on the support of $`f+j`$ and a conserved current on the support of $`f-j`$, even allowing arbitrary values on the two shared edges.
* The triple $`(f,j,h_t)`$ realizes all four projective sign directions on ordinary edges. Any successful common odd rule would therefore produce a flow outside the ternary linear span of the inputs.
* At a physical endpoint of $`t`$ the coordinatewise product has nonzero divergence. If its forest correction exists, its value on $`t`$ must be nonzero. In a nonflowable graph the corrected product then supplies either a flow whose zeros are exactly the old pair $`e,g`$, or a new private witness at one of them.

The first two properties overcome separate obstacles of the [one-color circuit construction](A-COMPATIBLE-THIRD-PUNCTURE-ON-A-PHYSICAL-PATH.md#what-separate-changes-in-the-two-colors-can-accomplish). They do not guarantee that the forest correction exists or that a marked nonzero test succeeds. The argument below gives the bound without a size threshold whenever the indicated coding window fits.

## A third hole at a mixed vertex

Fix any two private witnesses $`f,j`$ at distinct $`e,g`$. An edge ordinary for this pair is red when $`f=j`$ there and blue when $`f=-j`$. These are respectively the exclusive sum and difference supports. Both supports contain the two old marks. At a vertex $`w`$ outside the ends of those marks each witness has four equal outward signs and one opposite, its minority incidence. If the two minorities differ, their two edges comprise one color class at $`w`$ and the other three comprise the opposite class. Call the site mixed, and its two-edge class thin.

Choose either thin edge $`t`$. The marks form a forest since $`t`$ has an endpoint outside the other four ends and the graph is simple. In **every** private witness at $`t`$, the other thin incidence carries a nonzero current. The sum on the thin class at $`w`$ is therefore nonzero. In a decomposition into red and blue conserved currents it would have to be zero. On the thick class the relative sign of the third witness to $`f`$ takes both values: all three contributions of $`f`$ there are equal, and three equal new signs could not balance the remaining nonzero incidence.

Moreover, $`fj`$ equals one on red and minus one on blue. The divergences of the two color restrictions of $`h_t`$ at $`w`$ are nonzero opposites. Thus the product $`fjh_t`$ has nonzero divergence at $`w`$. The only forest incidence there is $`t`$, proving the assertion about its correction.

## Choosing two witnesses from six specified holes

For each candidate hole $`i`$ use the [simultaneously free edge set and star packing at a puncture](INDEPENDENT-VERTEX-SIGNS-IN-EVERY-REALIZED-QUINTIC-TRACE.md#every-edge-of-a-critical-quintic-graph). The proof there gives a single independently prescribable edge set $`C_i\subseteq E(G)-i`$ of size at least $`n/2+3`$ and at least $`q=\lceil(n-6)/33\rceil`$ edge-disjoint incident pairs within that same set. Their centers are distinct and avoid the ends of $`i`$. Independently prescribable means every assignment of signs to the entire set extends to an actual private witness.

Summing over the six sets gives at least $`6(n/2+3)-m`$ incidences beyond the first incidence at a physical edge. An edge in $`k`$ sets contributes $`\binom{k}{2}\ge k-1`$ pair intersections. Hence some two holes $`e,g`$ among the six have

```math
            |C_e\cap C_g|\ge (n/2+18)/15.                          \tag{FCW1}
```

Choose $`L=1+\lceil\log_{4/3}(8m)\rceil`$ common edges, assuming that many exist, and denote their set by $`W`$. On $`W`$ assign each of the first two witness signs independently and uniformly. For a fixed reference witness $`h_t`$, at each edge of $`W-t`$ its current is nonzero. The two random signs divided by that current are independent uniform signs, jointly giving one of four projective triple directions. Across these edges the outcomes are independent. The probability of missing a direction for at least one of the $`m`$ reference witnesses is at most

```math
                   4m(3/4)^{L-1}\le1/2.                             \tag{FCW2}
```

Fix successful assignments. Extend the prescribed $`f`$ signs first. From the incident pairs of $`C_g`$ discard any meeting $`W`$, at most $`L`$ because the pairs are edge-disjoint. Discard centers at ends of $`e`$, at most two. At each remaining pair prescribe its two $`j`$ signs so their ratio differs from the corresponding ratio for $`f`$. These prescriptions use disjoint free edges and preserve the signs on $`W`$. Extend them all in one $`j`$. If the minority at such a center agreed for the two witnesses, the local sign vectors would be proportional, contrary to the prescribed ratio.

Each of the at least $`q-L-2`$ mixed centers supplies two candidate thin edges, and each physical edge is counted at most twice. Thus there are at least $`q-L-2`$ distinct third labels, with all four directions already realized on $`W-t`$ against the chosen reference witness for each. For $`n\ge8192`$ one has $`L\le n/100`$: the upper bound $`2+\log_{4/3}(20n)`$ satisfies this at 8192 and has derivative less than $`1/100`$ thereafter. In particular (FCW1) supplies the window, and $`(n-6)/33-n/100-2\ge n/50`$ throughout this range.

## Outcomes when the forest correction exists

On the four tetrahedral directions a linear form nonzero everywhere takes two plus and two minus values. These six assignments are just the coordinate projections and their negatives. The ordinary product rule has all plus values on the four tetrahedral representatives, so any conserved extension of this rule lies outside the span of the inputs.

Write $`y`$ for the forest correction of the product when it exists. The three marked label pairs form a star or a triangle. Use the [three-mark nonzero tests](NONLINEAR-SUPERPOSITION-OF-THREE-PUNCTURE-FLOWS.md#three-individual-punctures-and-changes-within-the-layers). If all three corrections are nonzero the product already repairs. A star with at most one zero correction repairs, as does a triangle with exactly two zero corrections. Since $`y_t\ne0`$, a nonflowable graph leaves only these possibilities.

* For a star, $`y_e=y_g=0`$. The corrected product has exactly these two zeros.
* For a triangle, exactly one of $`y_e,y_g`$ is zero. The corrected product is a private witness at that old edge and lies outside the input span.

Failure of the forest equation remains an additional possibility. At that point at least one component of the three-edge spanning forest, possibly an isolated ordinary site, has nonzero total product divergence.

## Locating an exception for a pair of fixed witnesses

Suppose now that $`G`$ is globally vertex-minimum. For any open two-edge path $`a,v,b`$ (so $`ab`$ is absent), take arbitrary witnesses at $`va,vb`$. Apart from at most 80 unordered such paths in the entire graph, every choice has a mixed site outside $`T=\{a,v,b\}`$, and hence gives genuine cross-color third witnesses by the first section. Here the witnesses at the first two edges are arbitrary. This assertion only forces the two thick-color directions locally.

Indeed, if there is no mixed site, all outside vertices are monochromatic, so every component of $`G-T`$ is monochromatic. Each of the two [marked blocks](SWITCHING-TWO-PUNCTURE-FLOWS-ON-THEIR-COMMON-EDGES.md#two-private-zeros-force-two-rigid-physical-blocks) contains a simple circuit through both marks. Its remaining $`a`$–$`b`$ path avoids $`v`$ and has an internal vertex, since $`ab`$ is absent. Both colors therefore occur outside. The total boundary of the components is eleven by quintic degree counting at the three marked vertices. Four-edge connectivity gives exactly two components. Each has at least three vertices because each outside vertex has at most three neighbors in $`T`$. One component has boundary at most five. This is a nontrivial bond: its complement contains the connected path on $`T`$ and the other component, which attaches to it.

The owners of this bond outside the chosen component form a set $`D\subseteq T`$ containing $`a,b`$ by the circuit of that color. If $`|D|=3`$, the three vertices of the path are determined and there are at most three choices for its center. If $`|D|=2`$, the ends $`a,b`$ are determined, and there are at most four outside common neighbors: at least one incidence of $`a`$ already goes into the chosen component. There are [at most two nontrivial four-cuts and eight nontrivial five-cuts](TWO-COPIES-OF-A-MISSING-FOUR-PORT-TYPE.md) in the globally minimum graph. Counting both shores of each gives at most $`2(2+8)4=80`$ exceptional paths.

The [finite verifier](verify_cross_color_witnesses.py) checks the thin-edge transfer and forest-correction outcomes on actual quintic puncture witnesses, and the four-direction sampling estimate against a direct count on small sign windows. On the complete graph of order six it verifies 9,720 thin-edge transfers and finds 7,428 four-direction triples. Of these, 983 have a forest correction and 955 admit a full common-rule repair. The other 28 give both compatible outcomes above: seven stars and 21 triangles.
