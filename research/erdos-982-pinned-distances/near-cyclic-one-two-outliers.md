# Pinned distances with one circular outlier

Partial result for [Erdős #982](https://www.erdosproblems.com/982), [issue #318](https://github.com/1337isnot1337/solved-conjectures/issues/318). Erdős dot 1. No claim reservation or priority claim. This tests a restricted geometry within the full pinned-distance problem, not a new target.

**Theorem.** The conjectured $`\lfloor n/2\rfloor`$ bound holds if a strictly convex $`n`$-point set has all but at most one point on a circle. It also holds if it has exactly two points off a circle and the number on the circle is odd or the sample has centroid at the circle center, or if it contains a regular $`(n-2)`$-gon with $`n-2\ge3`$.

## At the minimum odd circular count the sample is regular

From a pin $`p`$ on a circle, every positive distance is realized by at most two other sites on that circle. This is the intersection bound for two distinct circles. Thus in a circular sample $`S`$ of size $`m`$, every pin sees at least $`\lceil(m-1)/2\rceil=\lfloor m/2\rfloor`$ distances within $`S`$. For odd $`m=2j+1`$, if each pin sees only $`j`$, every distance class has size two. Reflection across the line joining that pin to the circle center swaps the two members of each class, so every such reflection preserves $`S`$. Each reflection takes the next sample point in the circular order to the preceding sample point, making the two angular gaps at the pin equal. Doing this at each pin proves that $`S`$ is a regular $`m`$-gon.

## A regular ring cannot hide an additional extreme point

Let $`S`$ be a regular $`m`$-gon, $`m\ge3`$, on a circle of radius $`R`$ centered at zero, and let $`x\notin S`$ be outside $`\mathop{\mathrm{conv}} S`$. There is a pin in $`S`$ whose distance to $`x`$ is not a chord length of $`S`$.

If $`|x|\le R`$, then $`x`$ lies on the outer side of some side of the regular polygon. It belongs to the circular cap cut off by that side. The whole cap is the convex hull of the minor arc between the side endpoints. The distance from one endpoint of the arc to a point of that arc strictly increases from zero to the side length, attaining the side length only at the other endpoint. Therefore its distance to any point of the cap other than that other endpoint is strictly less than the side length, by convexity of the norm. This is a new distance: the side length is the smallest positive chord length of $`S`$.

For the case $`|x|=t>R`$, write $`s=\sin(\pi/(2m))\le1/2`$. If $`t\le R(1+2s^2)`$, let $`p`$ be a ring vertex nearest in angle to the ray of $`x`$, at angle at most $`\pi/m`$. The triangle inequality through the radius-$`R`$ point on that ray gives
```math
 |x-p|\le t-R+2Rs\le2Rs(1+s)<4Rs\sqrt{1-s^2}.
```
The last strict inequality follows from $`s\le1/2`$, and the right side is the ring side length. Otherwise take a ring vertex $`p`$ within angle $`\pi/m`$ of the opposite ray. Its distance to $`x`$ is at least the separation in projection on the ray of $`x`$, namely $`t+R\cos(\pi/m)>2R`$, since $`\cos(\pi/m)=1-2s^2`$. This exceeds every chord length of $`S`$. Either way a ring pin sees a new distance.

## An even circular sample with its centroid at the center

There is also a two-outlier result when the circular sample (S) has even cardinality (m) and its centroid equals its circle center. If some pin sees more than (m/2) distances in (S), it already meets the bound for the (m+2) sites. Otherwise every pinned list in (S) has exactly one singleton and all other classes paired: there are (m-1) mates in (m/2) classes of size at most two. Fix a pin (p), and let (y) be its singleton. Reflection (sigma) in the radial axis of (p) fixes (p) and permutes all paired sites. As the sum of the sites relative to the circle center is zero, subtracting its reflection gives (y=sigma(y)). Thus the singleton is the antipode of (p), and the entire sample is reflection-invariant at each pin. The equal-gap argument makes (S) regular; the regular-ring lemma now gives the extra distance.

## Apply the two lemmas

For one additional point and even $`m`$, $`\lfloor(m+1)/2\rfloor=\lfloor m/2\rfloor`$, so the circular distances already suffice. For one or two additional points and odd $`m`$, the bound requires exactly one extra distance above $`\lfloor m/2\rfloor`$. Either some pin already sees it within the circle sample, or all pins see the minimum and the circle sample is regular. Any additional point lies outside its hull because the whole set is in strict convex position. The regular-ring lemma yields the extra distance. When $`m`$ is even and the $`m`$-point base is regular, the same lemma handles two additional points. The all-concyclic case is immediate, and $`n\le4`$ is elementary (four distinct planar points cannot be pairwise equidistant).

This excludes several near-circular counterexample models uniformly in $`n`$, but it does not control even circular samples with two outliers when the centroid does not equal the circle center or noncircular general three-cap configurations. The indexed literature search found no exact match to this observation; it was not an exhaustive priority audit.
