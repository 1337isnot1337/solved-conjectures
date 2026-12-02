# Extreme offset ranks eliminate every nontrivial tight four-cloud profile

**Erdős #217, issue #1188. Partial obstruction.** In the balanced four-cloud matching template with a common limiting long direction and nonparallel medium directions, all four limiting clouds are points at every common tight short scale. No restrictions on the transverse support sizes or weights are needed. The new step is that the two extreme signed offsets of a synchronized matching compete for the same prefix of ranks.

## Extreme-offset lemma

Consider a single cross matching consisting of two opposite pairs, each endpoint cloud of size $`m+o(m)`$, with exact lengths confined to this matching after $`o(m^2)`$ edge deletions. The saturation identity gives $`o(m^2)`$ retained pinned triples summed over the low ranks $`j\le 2m`$. Suppose each pair has translated finite limiting projection supports on its own axis, and the physical aligned length centers $`s_1,s_2`$ satisfy $`s_1-s_2=o(r)`$, where $`r`$ is the common short scale. As in [the synchronization note](synchronized-medium-offsets.md), localize to the support packets and recenter the aligned offset to zero. The exact lengths in any offset type $`d`$ are in a window of width $`o(r)`$ about $`s_i+rd`$ in pair $`i`$. Assume all nonzero offset types together have only $`o(m^2)`$ high edges.

Suppose some projected support is nontrivial and let $`W>0`$ be the maximum span of the two paired supports. In any pair of span $`W`$, offset $`+W`$ joins its minimum to its maximum, and offset $`-W`$ joins its maximum to its minimum. Each is a single packet product. In a pair of smaller span neither offset appears. Thus each of the two opposite extreme offset classes has at most two packet products across the entire matching, and at least one. Offset windows for $`+W`$ and $`-W`$ are disjoint from all other types across both pairs, by finite support and synchronization.

For sign $`\sigma\in\{+,-\}`$, write $`(a_{\sigma i},b_{\sigma i})`$ for the endpoint weights of its product in pair $`i`$, using zero if the product is absent. Put
```math
C_\sigma=\sum_i\min(a_{\sigma i},b_{\sigma i}),\qquad
E_\sigma=\sum_i a_{\sigma i}b_{\sigma i}.
```
The two signs have positive edge masses $`E_\sigma m^2+o(m^2)`$. At a low rank of an extreme length, the retained edges of that length lie entirely in the products for its sign. Counting degrees on the smaller side of each product bounds its rank by $`C_\sigma m+o(m)`$ plus deletions and pins. The sum of those errors over low ranks is $`o(m^2)`$. In particular, for any fixed $`\eta>0`$, only $`o(m)`$ low ranks need an error allowance greater than $`\eta m`$. Let $`C=\max(C_+,C_-)`$. Except for $`o(m^2)`$ edge mass, the two signs must both fit in the one rank prefix $`j\le(C+\eta+o(1))m`$. Sending $`\eta`$ to zero gives
```math
E_++E_-\le C^2/2.
```
However for the sign giving $`C`$, each product mass is at least the square of its smaller endpoint mass. There are at most two products, so Cauchy's inequality gives $`E_\sigma\ge C^2/2`$. The other sign has positive mass, a contradiction. Therefore both projected supports must be singletons.

## Applying the lemma

Work with four clouds of size $`m+o(m)`$, the three disjoint cross matching palettes, and the internal short palette of [diagonal-band saturation](diagonal-band-saturation.md), without imposing any medium degree caps. Choose centers and a common scale $`r=o(D_{ij})`$ for all cross center distances $`D_{ij}`$. Assume the four empirical position laws around their centers are tight at $`r`$, and pass to simultaneous weak limits and convergent axes. Any further needed subsequences preserve those limits.

A cross matching with positive limiting high mass meets all the hypotheses of the lemma. The [high-edge support lemma](uncapped-high-cross-spectra.md) makes each pair's two projected supports finite translates and puts all high mass in the aligned offset. Almost every high rank on that matching has linearly many edges in both pairs, by high-degree saturation. One such exact length belongs to both aligned windows since the high mass outside those windows is $`o(m^2)`$; hence the physical anchors synchronize. We conclude that *every positive-high-mass cross matching flattens all its endpoints along their incident axes*. This part does not require the common long direction.

The three cross matchings have $`6m^2+o(m^2)`$ edges and cannot all fit in the $`2m^2+O(m)`$ low budget. In fact at least two have positive high fractions, because each matching carries at most $`2m^2+o(m^2)`$ edges whereas their total high mass is at least $`4m^2-o(m^2)`$. If medium has positive high fraction, at least one long matching also does. Under the assumed nonparallel medium and long axes at every cloud, the two point projections force each planar limit itself to be a point.

If medium has zero high fraction, its $`2m^2+o(m^2)`$ edges fill the entire low budget, and all but $`o(m^2)`$ short edges are high. Each cloud is flattened by an incident high long matching. The [full short joint-law comparison](short-spectrum-visibility.md) makes each positional support compact and every point extreme in its convex hull. Compactness does not have to be assumed: at a bounded interval of distances of positive measure, the lower joint-law bound would force fixed positive probability inside a bounded-radius ball around arbitrarily distant support points if the support were unbounded. A flattened compact support with every point extreme contains at most two points. Thus the medium projections are finite. The [near-top low-rank argument](synchronized-medium-offsets.md) makes each medium pair's finite projection supports translates and synchronizes their physical anchor. All medium edges apart from $`o(m^2)`$ are low in this branch, so the extreme-offset lemma then flattens all medium axes too. Their nonparallelism to the long axes again forces each cloud limit to be a point.

This excludes every common tight nontrivial short-scale limit under the balanced matching and axis hypotheses. It does not prove that arbitrary crescents have that template or that a nontrivial common tight scale must exist around appropriate centers. The unrestricted [Erdős #217](https://www.erdosproblems.com/217) remains open.
