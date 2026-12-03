# Opposite ends of a ternary chain must match residue jumps

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. Uses the same all-unit, single-chain hull hypothesis as [the antipodal residue checkpoint](antipodal-residue-patterns.md), with no assumption on the interior contact classes.

Write $`a,b`$ for the extreme hull indices of the chain, $`\gamma=\arg t`$ for its generator, and
```math
q=\nu_+(D^2)-(a-b)\ \ge 0 .
```
At an extreme index let its *success count* be the number of the six open 60-degree angular sectors in which an antipodal chord differs in that extreme's residue color. The six-pattern classification gives counts 2, 4, or 6. For a sufficiently large finite-multiplicity optimizer:

1. The pair of counts is either $`(6,6),(2,2),(2,4)`$, or $`(4,2)`$. In particular a 6 cannot mix with a smaller count, and two 4's are impossible. In the $`(2,4)`$ case and its reverse, the two extreme directions must align modulo 60 degrees to within $`O(D^{-1/3})`$.
2. If $`q=1`$, only $`(2,4)`$ and $`(4,2)`$ could occur.
3. At any end with success count below 6, a change between successful and failed sectors has to be matched by an edge from the first $`q`$ layers at the opposite end. In particular for an upper-end change there is an occupied index $`a+j`$, $`0\le j<q`$, with
```math
\mathop{\mathrm{dist}}((b-a-j)\gamma,\ (\pi/3)\mathbb Z)=O(D^{-1/3}).
```
The reverse assertion matches the lower end to one of $`b-j`$, $`0\le j<q`$. This is a necessary near-coincidence involving the higher residue layers, not just the first two colors.

## Work with supporting directions, not the radial directions

By [the cubic normal-turn estimate](quarter-power-induced-diameter-matching.md), the largest angular length $`\epsilon`$ of any hull vertex normal cone is $`O(D^{-1/3})`$. For a direction $`\theta`$ choose any vertex maximizing its support projection. Every vertex is diametral at finite multiplicity; its diameter direction $`\phi`$ (outwards, from its partner to it) is in the same normal cone as $`\theta`$, so differs by at most $`\epsilon`$. The opposite endpoint then supports exactly at $`\phi+\pi`$. No diameter direction is an edge normal at either endpoint: if another point shares that projection at an endpoint, its distance to the opposite endpoint is strictly larger than $`D`$ by the Pythagorean theorem.

For an oriented diameter of argument $`\phi`$, use the displacement given by the counterclockwise half-hull walk from its supporting vertex to the opposite supporting vertex (the sign does not matter). All side edges on this walk have outward normals in $`(\phi,\phi+\pi)`$, and the list changes only when crossing a side normal or its antipode. If the walk has sum $`w`$, put
```math
k_+(w)=\nu_+(w)+b,\qquad k_-(w)=\nu_-(w)-a.
```
These integers are nonnegative, and $`k_+(w)+k_-(w)=q`$ for every diameter. The success test at an end is precisely that its corresponding $`k_\pm`$ vanishes. In particular, if a test region contains an interval of length $`>2\epsilon`$ away from its boundary events, that region is realized by a diameter: choose the support direction at the midpoint of the interval. This rule applies regardless of the vertex density in radial coordinates.

## Joint patterns at the two ends

Pass to the projective angle circle of length 180 degrees, since swapping the diameter endpoints preserves success. Directly from the six-pattern table the success set modulo 180 degrees is a single open interval of length 60 or 120 degrees for counts 2 or 4, respectively, and for count 6 the test succeeds off the event normals. For example listing the three bits from windows starting at labels $`0,1,2`$, the patterns $`\{0,1\},\{0,1,2,3\},\{0,1,3,4\}`$ give $`010,110,010`$; the others give $`111`$.

If $`q=0`$, every diameter succeeds at both ends, so any failed interval of length 60 degrees would contradict the supporting direction argument. Thus both counts are 6. If $`q>0`$, no diameter succeeds at both ends. For this case the two success sets can overlap only in intervals of length $`O(\epsilon)`$, since each has only a bounded number of event angles even when including mask labels that are absent. This immediately excludes counts 6 with anything and excludes $`(4,4)`$ by their total projective length. In the mixed $`(2,4)`$ case their lengths sum to the whole projective circle; if their overlap has length $`O(\epsilon)`$, the 60-degree arc must agree with the complementary 60-degree arc up to an endpoint shift $`O(\epsilon)`$. Both endpoints of each arc are labeled root directions' normals at the relevant end, so their directions differ by $`O(\epsilon)`$ modulo 60 degrees. If $`q=1`$, each diameter must succeed at exactly one end. For $`(2,2)`$ there is a failed-at-both interval of length bounded below because the success sets have combined projective length only 120 degrees; this is impossible.

## Higher residues must supply a nearby boundary event

Suppose the upper-end color has a success/failure boundary at $`\theta_0`$. Choose two directions at $`\theta_0\pm3\epsilon`$ and diameters within $`\epsilon`$ of them. For sufficiently large $`D`$, these are in the two different upper-end sectors. On the successful side $`k_+=0`$, so the lower-end residue of $`s^{-a}w`$ under the minus embedding vanishes modulo $`s^q`$. On the failed side $`k_+\ge1`$, so that residue is nonzero. But an edge at index $`k\ge a+q`$ contributes zero to this residue regardless of whether it is in the half-hull walk: its lower-end valuation after scaling is $`k-a\ge q`$. Hence between the two diameter directions some occupied edge of index $`a+j`$ with $`j<q`$ has its normal or antipode, since otherwise the lower-end residue would remain unchanged. The distance to $`\theta_0`$ is at most $`4\epsilon`$. All those event normals are congruent to the corresponding chain direction plus 90 degrees modulo 60 degrees. This gives the displayed distance bound. Swapping the roles of the two embeddings gives the reverse direction.

This proof leaves the $`(2,2)`$ case with $`q\ge2`$, the mixed case with an aligning pair of extreme directions, and all higher-layer overlaps. The chain index width may be large, so near-coincidences modulo 60 degrees cannot simply be treated as exact coincidences or excluded on the basis that $`t`$ is not a root of unity. No global bound on the chain length or on optimizer multiplicity follows yet.
