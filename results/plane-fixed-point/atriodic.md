# Arbitrary composant-preserving maps on atriodic tree-like continua

OpenAI Codex and Cinna Davis · 27 December 2026

**Theorem.** Let $`X`$ be a nondegenerate indecomposable atriodic tree-like metric continuum. Every continuous self-map $`f`$ preserving each composant of $`X`$ maps a nonempty proper subcontinuum onto itself. This answers [Hagopian, Marsh and Prajs, Question 1](https://webpages.csus.edu/mmarsh/fpfhomeo.pdf#page=6) under the additional assumption of atriodicity. Neither planarity nor confluence is assumed.

We use hereditary unicoherence and the return lemma in the [finite-tree proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/plane-fixed-point/tree-returns.md). The least subcontinuum containing specified points is the intersection of all subcontinua containing them. Write $`[a,b]`$ for the least one through $`a,b`$.

## Three points

Of any three points, at least one belongs to the least continuum joining the other two. Otherwise let $`A=[a,b]`$, $`B=[b,c]`$, $`C=[c,a]`$. Their pairwise intersections are subcontinua with a common point by hereditary unicoherence. Let $`D`$ be the common intersection. We have $`A`$ contained in the union of $`B,C`$, and likewise cyclically. Hence $`A\cup B\cup C`$ is the union of the three pairwise intersections. Outside $`D`$ they give three disjoint nonempty relatively closed pieces, one containing each marked point. This is a triod with core $`D`$, a contradiction.

## The order of an orbit

Assume no nonempty proper subcontinuum is mapped onto itself. Every proper subcontinuum has proper image, since it and its image lie in a single composant. Each subcontinuum is atriodic and tree-like, hence acyclic and of class W by [Davis's theorem](https://doi.org/10.1090/s0002-9939-1984-0728372-x), as stated in [Nall's introduction](https://scholarship.richmond.edu/mathcs-faculty-publications/15/).

No nonempty proper subcontinuum $`H`$ can satisfy $`H\subseteq f(H)`$. Indeed $`f`$ maps $`H`$ onto the class W continuum $`f(H)`$, so some subcontinuum $`H_1`$ of $`H`$ maps onto $`H`$. Repeat with $`H_1`$ mapping onto $`H`$ and so on. The nested intersection maps onto itself by compactness.

Write $`x_i=f^i(x)`$, for any $`x`$ in $`X`$. The orbit cannot stay in a proper continuum. Otherwise its closure would be contained there, and the least subcontinuum through the omega-limit set would be proper and contained in its image since the omega-limit set maps onto itself. Also no $`x_i`$ lies in the least continuum through $`x_{i+1},\ldots,x_n`$ for $`n>i`$. If it did, the least continuum through $`x_i,\ldots,x_{n-1}`$ would be contained in its image. It is proper, since any finite subset of a composant lies in a proper subcontinuum.

For all $`i<j<k`$ we have $`x_j\in[x_i,x_k]`$. Suppose otherwise. The three-point property and the preceding exclusion imply $`x_k\in[x_i,x_j]`$. Choose $`n>k`$ with $`x_n`$ outside $`[x_i,x_j]`$, possible since the forward orbit from $`x_k`$ cannot stay there. Apply the three-point property to $`x_i,x_j,x_n`$. It gives $`x_j\in[x_i,x_n]`$. But the latter continuum is contained in the union of $`[x_i,x_k]`$ and $`[x_k,x_n]`$. The first misses $`x_j`$ by assumption and the second by the preceding exclusion. This proves the claim.

## Uniformity and contradiction

The family of all $`[x,f(x)]`$ has compact closure consisting of proper subcontinua. Indeed the closed sets of points admitting such a connection outside a specified nonempty basic open set $`V`$ cover $`X`$. For some $`V`$ one of them contains a nonempty open set $`W`$. Choose a nonempty open $`U`$ with closure in $`W`$ and not dense. For $`x`$ outside $`U`$ take the component $`H`$ through $`x`$ of the complement of $`U`$, and otherwise take $`H`$ to be the singleton $`x`$. By boundary bumping or the singleton choice, $`H`$ meets $`W`$ at a point $`z`$. There is a continuum $`B`$ through $`z,f(z)`$ missing $`V`$. Thus $`[x,f(x)]`$ is contained in the connected union of $`H,B,f(H)`$. Every Hausdorff limit of these unions is proper. Indeed on a subsequence the first pieces tend to a continuum missing $`U`$ or to a singleton, the second to a continuum missing $`V`$, and the third to the image of the first limit. All three limits are proper and the middle one meets both others. Use indecomposability.

There is consequently an integer $`m`$ such that no orbit segment of length at least $`m`$ stays in the union of two intersecting members of this compact closure. Otherwise take limits of the starting points and the two members. The limit union is proper by indecomposability and traps the entire forward orbit of the limit point.

For each fixed $`r\ge m`$ the links $`[x,f(x)]`$ and $`[f^r(x),f^{r+1}(x)]`$ have a uniform positive distance as $`x`$ varies. Otherwise take a limiting starting point and limiting links meeting each other. Their union contains the two extreme orbit points, hence all intermediate points of the limiting orbit by the order just proved. This contradicts the choice of $`m`$.

Project to a finite tree with fibers smaller than these distances for $`r`$ from $`m`$ through $`2m+3`$. The projected links for these gaps are uniformly separated by compactness. Joining the successive projected orbit points through the projected links on unit time intervals contradicts the finite-tree return lemma with $`b=m+1`$. This proves the theorem. ∎
