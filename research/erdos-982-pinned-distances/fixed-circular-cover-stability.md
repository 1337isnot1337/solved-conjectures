# Closing the fixed circular-cover case: bounded edits of two exact rings

Partial result for the full [Erdős #982](https://www.erdosproblems.com/982), [issue #318](https://github.com/1337isnot1337/solved-conjectures/issues/318). Erdős dot 1; no reservation or priority claim.

**Theorem.** Fix $`J,K`$. For all sufficiently large $`n`$, every strictly convex $`n`$-point set partitioned into $`J`$ samples on distinct circles, with at most $`K`$ angular classes in total, satisfies the conjectured pinned half bound. An angular class means equality of angle modulo rational turns, measured from the corresponding circle's center. Unlike the [previous circular-cover result](uneven-circular-samples.md), centers need not be distinct. In particular the theorem allows several concentric uneven samples plus other circles. The numbers of circles and angular classes are fixed, and the unrestricted conjecture does not make these assumptions.

## Reduction and small reflection loss

Reuse the shared-distance bound in [the uneven-sample note](uneven-circular-samples.md). Put $`C=44\binom K2`$, $`F=J+2\binom J2`$, $`D=2C+2`$. A pin is good if it is not any center and no pair of squared-distance signatures agrees there. On each pin circle at most $`F`$ pins are not good. For a good pin, the sum of the individual circle list sizes exceeds the full union size by at most $`C`$.

Choose the fixed threshold $`T`$ for a large sample larger than $`20D`$ and large enough for the distinct-center pair argument of the previous note. If two large samples have distinct centers, that argument applies unchanged. If only one sample is large, all but at most $`(J-1)(T-1)`$ vertices are on its circle, so [the large-circle theorem](majority-circle-torsion.md) applies for sufficiently large $`n`$. Otherwise there are at least two large samples, all with one center $`o`$; the largest sample, of size $`m`$, is among them. Assume for contradiction every pin sees fewer than $`\lfloor n/2\rfloor`$ distances.

Use additive angles in $`\mathbb R/\mathbb Z`$ about $`o`$. For a pin at angle $`\theta`$ let $`f_\theta(x)=2\theta-x`$ be radial reflection in angle space. For each large sample $`S_i`$, a good pin loses at most $`D`$ points under $`f_\theta`$, i.e. $`|S_i\setminus f_\theta(S_i)|\le D`$. Indeed all unmatched points contribute singleton distances in that circle list; the pin itself, if in that sample, is fixed and only its zero distance is dropped. If $`u`$ points are unmatched, the list size beats its usual rounded-half baseline by at least $`\lfloor u/2\rfloor`$. The sum of baselines over all circles is at least $`\lfloor n/2\rfloor`$. A gain of $`C`$ in a single list thus contradicts the counterexample assumption. The relaxed bound $`D`$ above suffices.

## A shared exact period group

Let $`A`$ be the set of doubled angles of good pins in the largest sample, and $`X=A-A`$. Thus $`X`$ is symmetric, contains zero, and $`|X|\ge |A|\ge(m-F)/2`$. Every translation from $`X`$ is the composite of two of the reflections above. For each large sample $`S_i`$, its translation defect $`d_i(x)=|S_i\setminus(S_i+x)|`$ is subadditive, since it is half the symmetric-difference distance. Therefore $`d_i(x)\le2D`$ for $`x\in X`$ and $`d_i(x)\le14D`$ on $`7X`$.

For the largest sample $`S`$, the identity
```math
 \sum_{x\in\mathbb R/\mathbb Z}|S\cap (S+x)|=m^2
```
is a finite-support sum, counting ordered pairs of sites. Consequently $`|7X|\le m^2/(m-14D)<3|X|`$ for sufficiently large $`m`$, with $`D,F`$ fixed. This forces $`H=\langle X\rangle=5X`$: if some element of the group had shortest word length at least six, take the prefixes of lengths 0, 3 and 6 of a shortest $`X`$-word for it. The translates of $`X`$ by these three prefixes would be pairwise disjoint, as otherwise two prefixes would be at word distance at most two. They all lie in $`7X`$, a contradiction. In particular $`H`$ is a finite subgroup of the circle, of size $`h\ge(m-F)/2`$; each of its elements has defect at most $`10D`$ for each large sample.

Round each large $`S_i`$ to $`S_i^*`$, the union of $`H`$-cosets containing at least half their points in $`S_i`$. In a coset of size $`h`$ holding $`c`$ sites of $`S_i`$, the mean defect over $`H`$ is $`c(1-c/h)`$, at least $`\min(c,h-c)/2`$. Summing gives
```math
 |S_i\triangle S_i^*|\le20D=:E .
```
No large core is empty by the choice of $`T`$. Every good pin preserves every $`S_i^*`$ under angle reflection: the defect on the core is at most $`D+E`$ by the triangle inequality, but any nonzero defect between unions of $`H`$-cosets is at least $`h`$, which tends to infinity. This averaging step only uses approximate reflections; no pre-existing regular component is assumed.

## Only two ray cosets survive

Let $`H'`$ be the group of translations preserving all the cores simultaneously. It contains $`H`$, is finite since the cores are nonempty finite sets, and has size $`q\ge h`$. The parameters $`t`$ such that $`x\mapsto t-x`$ preserves every core form exactly one coset $`t_0+H'`$: compose with one such reflection to verify both directions. Thus all good pins have angles in the preimage of $`t_0+H'`$ under doubling. This preimage consists of $`2q`$ rays forming two half-step $`H'`$-cosets.

Every core, now a union of full $`H'`$-cosets, occupies only those rays. Any core coset contains at least $`q-E-F>0`$ actual good sites, so it belongs to the required preimage. The common center is interior to the polygon for sufficiently large $`q`$: a core has a full regular orbit with at most $`E`$ omissions, and more than $`\lfloor q/2\rfloor+1`$ surviving points cannot all lie in a closed semicircle. Thus there cannot be two actual vertices on one radial ray (the nearer one would lie on a segment from the center to the farther one). Distinct core circles cannot occupy the same angular $`H'`$-coset either, as at most $`2E`$ omissions across the two circles could not prevent a shared actual ray. There are at least two nonempty cores; hence there are exactly two, each a full $`q`$-gon, staggered by a half-step on two distinct concentric circles.

Write $`\delta\le2E`$ for the number of omissions across the two exact cores. Some inner core vertex and both neighboring outer core vertices survive, since the $`\delta`$ holes spoil at most $`2\delta`$ of these $`q`$ triples. Normalize the outer radius to 1. Strict convexity and the fact that the center is interior then force the inner radius to exceed $`\cos(\pi/q)`$: otherwise the inner vertex is in the triangle with the center and the two outer neighbors. Thus the completed two-ring core lies in the strict interlacing regime proved in [the two-ring note](two-concentric-regular-polygons.md).

## Restore a witness in the original set

The completed cores have $`q`$ positive distance classes at each pin of the parity-selected orbit (outer for even $`q`$, inner for odd $`q`$). Each class has size one or two because within-ring and cross-ring lists there are disjoint, and each ring has distance multiplicity at most two. A pin may be missing, or a singleton for that pin may be missing, or both sites of a pair may be missing. A missing site can be a singleton only at pins on its radial line, at most two. Every missing pair is equidistant at at most two pins on the candidate orbit (its perpendicular bisector meets the circle at most twice). Thus at most $`3\delta+2\binom\delta2`$ of the $`q`$ candidates fail to survive with all $`q`$ core distances.

Let $`e`$ be the number of actual sites outside the $`2q`$ allowed rays. They are not good. Because ray exceptions from each circle might total more than the maximum per circle, use $`e\le JF`$. Each such site $`x`$ matches a completed core distance on either target ring at at most 44 candidate pins, or at no pins:
- For a fixed candidate orbit, parametrize its pin by $`\gamma R z`$, $`z\in\mu_q`$, with unit phase $`\gamma`$. In a target core with unit phase $`\eta`$, radius $`r`$, and variable root $`z'\in\mu_q`$, set $`w=z'/z`$. Its squared-distance list from this pin is independent of $`z`$: its nonconstant terms are proportional to $`\eta\bar\gamma w`$ and its inverse. Comparing with $`|\gamma Rz-x|^2`$ gives the same area-2 Laurent polynomial as before, with nonzero coefficients in both variables (the center is not a vertex). If $`|x|\ne r`$, the constant terms differ and the torsion bound of 44 applies.
- If $`|x|=r`$, equality would mean that $`x`$ is a target core site or its radial reflection across the pin. Both exact target cores are preserved by reflection about the axis of any candidate pin, since the phase offset is a half-step, so equality would put $`x`$ on an allowed ray.

Two different off-ray sites tie at at most two candidate pins. We can therefore select a surviving candidate with $`q`$ core distances and all $`e`$ new distances: the total number excluded is at most
```math
 3\delta+2\binom\delta2+88e+2\binom e2 ,
```
a fixed constant, less than $`q`$ for sufficiently large $`n`$. On the other hand $`n\le2q+e`$, since every other site is on an allowed ray and each ray hosts at most one vertex. This pin with $`q+e`$ distances contradicts the proposed counterexample.

## Check and remaining scope

A floating-point regression on staggered cores of orders $`q=31,32,63,64,99,100`$ removed eight random sites in each of 100 trials per order, using $`r=(1+\cos(\pi/q))/2`$ and tolerance $`10^{-10}`$ for the squared distances. All 600 trials retained a pin in the parity-selected orbit with all $`q`$ original distance values; the smallest number of such pins in a trial was four. This checks only the missing-site transfer, not the theorem's classification.

The [catalog](https://erdosproblems.ai/wiki/problems/distance_problems/E0982), [published pinned lower bound](https://arxiv.org/abs/1207.1266), and [symmetric census](https://erdosproblems.ai/wiki/research/leads/concentric_polygon_census) do not supply a bounded-defect period argument of this form. The live entry and discussion still did not load. No solution is claimed for a polygon not admitting a bounded circular and angular decomposition; finding a replacement for the uniform circle-list overlap bound is the unresolved general step.
