# Near-antipodal diameters detect the extreme chain patterns

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This strengthens the two-color dichotomy in [the chain arithmetic checkpoint](ternary-chain-adic-constraints.md) using the geometry of a large exact optimizer.

**Proposition.** Suppose an exact optimizer has finite multiplicity, large diameter $`D`$, and its hull has only unit sides in a single surviving ternary orientation chain. Use $`a,b`$ for the extreme chain indices and $`\nu_+`$ for the valuation used in the chain note. Then $`\nu_+(D^2)=a-b`$ if and only if *both* extreme indices have one of these three cyclic patterns of directed hull edges: one opposite pair, one alternating triple, or all six directions. An imbalanced extreme index therefore forces $`\nu_+(D^2)\ge a-b+1`$. If both extreme indices are of a type with only two successful sectors in the table below, the stronger bound $`\nu_+(D^2)\ge a-b+2`$ holds.

The same argument shows why the residue bound alone does not control multiplicity: patterns violating the first equality can force *linearly many* diameter chords that fail a color test. A single chord is not the principal obstruction.

## Six patterns at either end of the chain

For one extreme index, take the six possible oriented side directions in cyclic order and label them $`0,\ldots,5`$. Strict convexity allows each at most once. Its residue coloring changes on a side of label $`j`$ by a fixed nonzero factor times $`(-1)^j`$, because $`\zeta\equiv-1\bmod s`$. Closure says the signed sum of these increments vanishes in $`\mathbb F_3`$.

For each of the six open angular sectors between successive normals to the six possible side directions (whether present or not), an exactly antipodal parameter interval crosses a block of three consecutive labels. The color difference equals, up to sign and a nonzero factor, the sum of the increments for the occupied labels in that block. The table is cyclic, so an overall shift of the six labels does not affect the result.

| Occupied set, up to cyclic rotation | Edge residual | Number of sectors of length 60 degrees in which the antipodal color differs |
| --- | --- | ---: |
| $`\{0,1\}`$ | norm $`\sqrt3`$ | 2 |
| $`\{0,3\}`$ | zero | 6 |
| $`\{0,2,4\}`$ | zero | 6 |
| $`\{0,1,2,3\}`$ | norm $`\sqrt3`$ | 4 |
| $`\{0,1,3,4\}`$ | zero | 2 |
| all six | zero | 6 |

For exhaustiveness, two occupied labels must have opposite parity (and are then adjacent or opposite). Three must all have the same parity. Four are the complement of a valid two-label set. One and five have nonzero total residue. The last column is obtained by summing $`(-1)^j`$ over the six consecutive blocks of length three. In particular not every *balanced* pattern differs in all sectors.

## Actual diameters follow the same test away from finitely many endpoints

Take the center from the [near circularity bound](quarter-power-induced-diameter-matching.md). The hull is sandwiched between disks there of radii $`D/2\pm O(\sqrt D)`$. Any hull point on an edge with outward normal $`n`$ has radial direction within $`O(D^{-1/4})`$ of $`n`$: its projection on $`n`$ is at least $`D/2-O(\sqrt D)`$, and its norm is at most $`D/2+O(\sqrt D)`$. For any diameter chord, the radial arguments of its endpoints differ from an antipodal pair by $`O(D^{-1/4})`$. In fact the endpoint radii $`r_1,r_2`$ obey
```math
2r_1r_2(1+\cos(\theta_1-\theta_2))=(r_1+r_2)^2-D^2=O(D^{3/2}).
```
These bounds are uniform over the vertices. Also consecutive hull vertices have radial gap $`O(1/D)`$, since their separation is one and both radii are $`\gg D`$. Hence every radial interval of fixed positive length contains $`\Omega(D)`$ hull vertices.

Now discard fixed-width neighborhoods (say angular radius $`\pi/100`$) of the twelve possible extreme-label normals, at most six at each end. For a vertex with radial argument outside these neighborhoods, each of its diameter partners has the same test outcome as the antipodal parameter, at both extreme indices. Indeed, no occupied extreme edge can be crossed or uncrossed by replacing its two endpoint-adjacent radial arguments with its outward normal or by replacing the actual partner argument with the antipodal argument, given these uniform angular error bounds. Edges whose labels are not extreme never change the corresponding color.

If both classes have six successful sectors, there is a fixed-length open interval outside all discarded neighborhoods, and every vertex there differs in both colors from all its diameter partners. There is at least one such chord because every hull vertex is diametral at finite multiplicity. The valuation bound is attained on this chord, and every diameter has that same squared length. If one of the two patterns has only two or four successful sectors, the failed sectors have total length at least $`2\pi/3`$. There is then a fixed-length failed interval away from the discarded neighborhoods, containing $`\Omega(D)`$ vertices. For every diameter involving these vertices the valuation sum has at least one extra unit above $`a-b`$, and the equality is impossible for the common value $`D^2`$. There are $`\Omega(D)`$ distinct such chords, by counting at most two of the chosen vertices per chord.

Finally, if both patterns have only two successful sectors, their failed sets each have length $`4\pi/3`$, so the intersection has length at least $`2\pi/3`$ whatever the relative phase of the two classes. The same discarded-neighborhood argument gives a chord whose endpoints agree in both colors. Both local valuations now gain at least one, proving the $`+2`$ bound. The proof also works for coinciding extreme indices ($`a=b`$), but that case gives no additional constraints when both patterns have six successful sectors.

## Remaining gap

The conclusion is a sharper necessary condition on the exact common squared diameter, not an upper bound on the chain length or the number of chords. In particular the proof does not show that the numerical value of $`\nu_+(D^2)`$ must be $`a-b`$, or that every finite optimizer has an all-unit, single-chain hull. Higher residue filtrations would have to control several near-extreme classes simultaneously, whose failed sectors need not overlap.
