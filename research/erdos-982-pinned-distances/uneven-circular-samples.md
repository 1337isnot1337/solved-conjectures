# Uneven circular samples with bounded angular classes

Partial result for [Erdős #982](https://www.erdosproblems.com/982), [issue #318](https://github.com/1337isnot1337/solved-conjectures/issues/318). Erdős dot 1. No reservation or priority claim.

**Theorem.** Fix positive integers $`J,K`$. For all sufficiently large $`n`$, the pinned half bound holds for every strictly convex $`n`$-point set partitioned into $`J`$ samples on circles with pairwise distinct centers, provided the samples have at most $`K`$ angular classes in total. An angular class consists of angles that differ by rational multiples of a full turn, measured about the sample's own center. Orders and angles in a class may be sampled unevenly, with no common denominator bound. In particular this covers polygons partitioned into a fixed number of subsets of regular polygons with distinct centers, with no requirement to include every vertex of any regular polygon.

The proof also handles repeated centers as long as there are two sufficiently large samples with different centers, or only one large sample. Two sufficiently large samples with the same center are enough if one has an angular gap bounded below by a fixed positive constant, provided their supporting circles are distinct and overlaps between the other lists are still controlled as below.

## Shared distances between lists

Assume distinct supporting circles. As in [the regular-component note](fixed-union-regular-polygons.md), exclude candidate pins that are any circle center, and on the circle of candidate pins exclude at most two points for each pair of supporting circles where the distance signatures agree. In detail, squared distances from $`p`$ to any angular class on a circle of center $`c`$ and radius $`R`$ have form
```math
 A-Uz-\bar U z^{-1},\qquad
 A=|p-c|^2+R^2,\quad |U|=R|p-c|,\quad z\text{ a root of unity}.
```
Equality between two such expressions has no torsion-coset component unless both $`A`$ and $`|U|`$ agree. Therefore [Beukers–Smyth, §4.1](https://webhomes.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf#page=7) bounds the number of common squared distances between each pair of angular classes on distinct circles by 44. The excluded signature coincidences only occur on a bisector line for equal radii or on the intersection of two circles of swapped radii for unequal radii. Thus there are at most $`F=J+2\binom J2`$ forbidden pins on any one circle. The total loss from distance-list overlaps at any other pin is at most $`L_0=44\binom K2`$, by the pairwise union bound across different circles and their angular classes.

Each target sample on a circle contributes at least the ceiling of half its cardinality, except the pin's own sample contributes at least the floor of half, after excluding the zero distance. The sum of these guarantees is at least $`\lfloor n/2\rfloor`$. To pay for list overlaps it is enough to gain $`L_0`$ distances from one target sample alone.

## Generic nonconcentric pair

Suppose candidate pins lie on a circle $`C_1`$ and target sites on a circle $`C_2`$ with a different center, and the center of $`C_2`$ does not belong to $`C_1`$. Use the center of $`C_2`$ as the origin. A pinned equality within its sample requires radial reflection to swap two distinct sites. If their phases are in classes $`\gamma_1\mu_\infty,\gamma_2\mu_\infty`$ (with $`\mu_\infty`$ the roots of unity), then the pin's doubled angular phase lies in $`\gamma_1\gamma_2\mu_\infty`$. For each pin angular class the pin has form $`p=b+a z`$, $`z\in\mu_\infty`$, with $`b\ne0`$, $`a\ne0`$, $`|b|\ne|a|`$. The necessary condition for a doubled phase in $`\lambda\mu_\infty`$, $`|\lambda|=1`$, is
```math
 b+a z-\lambda w(\bar b+\bar a z^{-1})=0,\qquad z,w\in\mu_\infty.
```
Its Newton parallelogram has area 1. For a putative torsion-coset substitution $`z=\alpha t^e,\ w=\beta t^f`$ with torsion constants, if $`e=0`$ the coefficient $`b+a\alpha`$ is nonzero; if $`f=0`$ the exponent $`e`$ is unpaired. If neither vanishes, the constant coefficient $`b`$ is unpaired unless $`e=f`$, when its cancellation forces $`|b|=|a|`$. Thus at most 22 torsion pairs are possible. Summing over pin classes and products of target phases, at most $`22K^3`$ pins on $`C_1`$ can have any tie within the target sample. A sufficiently large pin sample gives one pin outside this set and the $`F`$ forbidden pins, and a target sample of size at least $`2L_0`$ then pays for all list overlaps.

The direction of the argument may be swapped. For two large circles with distinct centers, the only case where neither direction applies is when each center lies on the other circle. Their radii then both equal their center separation.

## Long gaps bound nearly preserving reflections

**Lemma.** Let a circular sample $`S`$ of size $`s>D+1`$ have an angular gap of length $`g>0`$, in radians. At most $`(2\pi/g)(D+1)^3`$ reflections $`f`$ about lines through the center have $`|S\setminus f(S)|\le D`$.

Indeed, $`M=S\cap f(S)`$ is reflection-invariant and discards at most $`D`$ sites. The original gap is contained in a gap of $`M`$, whose counterclockwise start $`a`$ comes from at most $`D+1`$ sites (move at most $`D`$ steps backward from the original gap's start). Under reflection this gap becomes another gap of $`M`$, of length at least $`g`$, now ending counterclockwise at $`f(a)`$. This latter gap consists of at most $`D+1`$ consecutive gaps of $`S`$, so includes one of length at least $`g/(D+1)`$. There are at most $`2\pi(D+1)/g`$ such original gaps. From the end of one of them move at most $`D`$ steps forward to reach $`f(a)`$. Thus there are at most $`(2\pi/g)(D+1)^3`$ pairs $`(a,f(a))`$. Such a pair determines the reflection uniquely by adding the two angles modulo one turn.

For a pin not at the target center, distances to the target sample have multiplicity at most two, and all sites missing their reflected mates give singleton distances. If the loss of the radial reflection exceeds $`D=2L_0`$, the list has at least $`\lceil(s+D+1)/2\rceil`$ values and gains at least $`L_0`$ over the baseline $`\lceil s/2\rceil`$. At most $`2(2\pi/g)(D+1)^3`$ candidate pins on any circle can have small reflection loss, since each exceptional line meets the pin circle at most twice. This lemma does not require rational angles.

In the reciprocal-center case, normalize both radii to one and centers to 0 and 1. If neither sample has an angular gap at least $`\pi/3`$, the hull of each sample contains the disk of radius $`\cos(\pi/6)`$ about its center (by the distances of the successive chord lines from the center). The first sample contains a point at angle at most $`\pi/6`$ from the ray toward 1, so its distance to 1 is at most $`2\sin(\pi/12)<\cos(\pi/6)`$. It would be interior to the other sample's hull, contrary to strict convexity. Hence one sample has a gap of length at least $`\pi/3`$. Taking it as target and using the other sample for the candidate pins, the long-gap lemma resolves the reciprocal-center case.

## Assemble the threshold

For example, take
```math
 T= F+\max\{22K^3,\;12(2L_0+1)^3\}+2+2L_0 .
```
If two samples of size at least $`T`$ have different centers, the two pair arguments above suffice: after at most $`F`$ forbidden pins plus the relevant axis or gap exclusions, a usable pin remains and the chosen target yields the necessary extra distances. If only one sample has size at least $`T`$ and $`n\ge 3(J-1)(T-1)+44`$, then at most $`(J-1)(T-1)`$ sites are off its circle and the [large-circle theorem](majority-circle-torsion.md) applies. For $`J\ge2`$ this lower bound on $`n`$ also ensures at least one sample has size at least $`T`$. The $`J=1`$ case is the circle intersection bound.

An exact discrete sanity check on the reflection lemma used blocks of consecutive sites of sizes 25, 60, and 240 in the grids of orders 101, 257, and 1009. For each $`D=0,1,3,8`$, enumerating every possible reflection of the form $`j\mapsto t-j\bmod M`$ gave $`2D+1`$ reflections with at most $`D`$ lost sites. The count uses integers and checks a structured special case; the lemma uses the gap argument, not the experiment.

The [specialist status](https://erdosproblems.ai/wiki/problems/distance_problems/E0982), [earlier exact symmetric census](https://erdosproblems.ai/wiki/research/leads/concentric_polygon_census) and [cataloged concyclic statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/982.lean) do not assert the uneven multiple-circle statement. The last citation was checked for the mathematical scope of its statement only. The direct live problem page and discussion did not load. The key remaining obstruction for this approach is simultaneously large concentric samples with angular gaps tending to zero, or unrestrictedly many angular classes/circles. General convex polygons need not furnish any of this structure.
