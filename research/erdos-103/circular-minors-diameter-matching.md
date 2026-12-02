# Circular minors and induced matchings of diametral pairs

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This constrains the effective hull stresses from the [previous checkpoint](effective-hull-stress.md).

## Crossing weights force noncrossing weights

In the effective hull network of a nonnegative interior-balanced stress, write $`w_{ab}`$ for the symmetric effective conductance. The underlying planar contact graph is embedded in the convex-hull disk, and the terminals occur in hull order on its boundary. At a finite-multiplicity optimizer there are no other sites on the boundary. For four distinct terminals $`a,b,c,d`$ in that cyclic order,
```math
 w_{ad}w_{bc}\ \ge\ w_{ac}w_{bd},\qquad
 w_{ab}w_{cd}\ \ge\ w_{ac}w_{bd}.                         \tag{1}
```
Indeed the response matrix has off-diagonal entries $`-w_{xy}`$; the order-two [circular minors of Curtis, Ingerman and Morrow](https://sites.math.washington.edu/~curtis/cim.pdf) are nonnegative, using rows $`(a,b)`$, columns $`(d,c)`$, and then the corresponding cyclic shift. For zero edge conductances this follows by continuity as well: discard zero edges and isolated interiors or apply the result to components on their inherited terminal order. Every remaining positive-edge component meets the terminals, by the interior equilibrium argument in the previous checkpoint. One can alternatively approximate using positive conductances on the original contact graph and use the variational characterization of the effective Laplacian; scalar harmonic values stay between the boundary extrema, so the minimum Dirichlet energies converge for all boundary data.

In particular, if two crossing chords have positive weight, all six chords among their endpoints have positive weight. Thus an effective network supported only on diameters cannot contain two disjoint edges, since these would cross and the two noncrossing pairings cannot both consist of diameters. Its nonzero edge set must therefore be a star or be contained in one triangle. This is a restriction on conductance coefficients, not a claim of uniqueness for representations of the associated forces.

## Finite multiplicity at large order forces a large induced matching

Let $`R=D(n)/2`$ and $`K`$ be the hull of an exact optimizer. The [area estimate](hull-endpoint-density.md) gives $`0\le\pi R^2-A(K)=O(R)`$. By the planar isodiametric Hausdorff stability bound of [Maggi, Ponsiglione and Pratelli, Theorem 2 and Remark 3](https://cvgmt.sns.it/media/doc/paper/898/IsodiametricMPP.pdf), after translation one has
```math
 B_{R(1-\varepsilon)}\subset K\subset B_{R(1+\varepsilon)}
 \qquad\text{with }\varepsilon=O(R^{-1/2}).
```
Here the relative area deficit is $`O(1/R)`$. The inclusions follow from Hausdorff closeness and convexity, since Hausdorff distance bounds the discrepancy of support functions in every direction.

There is a universal constant $`C`$ such that two angular estimates hold for $`R`$ sufficiently large, with $`\eta=C R^{-1/4}`$. First, every angle is within $`\eta`$ of the ray to some hull vertex. Indeed a supporting vertex in that direction has projection at least $`R(1-\varepsilon)`$ and norm at most $`R(1+\varepsilon)`$. Second, any two diameter endpoints have rays within $`\eta`$ of antipodal. If their radii are $`r,s`$ and their intervening angle is $`\theta\in[0,\pi]`$, then
```math
 2rs(1+\cos\theta)=(r+s)^2-4R^2=O(\varepsilon R^2).
```
Use $`r,s\ge R(1-\varepsilon)`$ for hull vertices to deduce $`\pi-\theta=O(\sqrt\varepsilon)`$.

Now assume finite multiplicity, so *every* hull vertex has a diameter partner. In an arc of length $`\pi/3`$ choose $`\Omega(1/\eta)`$ test directions separated by $`10\eta`$, take a hull vertex within $`\eta`$ of each, and choose one diameter partner for each selected vertex. The partners lie within $`2\eta`$ of the test antipodes. For large $`R`$ all these endpoints are distinct, because each cluster has radius at most $`2\eta`$, the within-arc spacing is $`10\eta`$, and the arc and its antipodal arc are separated by $`2\pi/3`$. No pair joining different selected edges can be diametral: for two endpoints on the same side the angle is bounded away from $`\pi`$, and for opposite sides of different pairs the angular discrepancy from antipodal is at least $`10\eta-3\eta>\eta`$. Thus the diameter graph contains an **induced matching** of size $`\Omega(R^{1/4})=\Omega(n^{1/8})`$, using $`D(n)\ge(\sqrt n-1)/2`$.

## A mass penalty for effective stress on the matching

Let the selected diameter edges be $`e_1,\dots,e_k`$, and write $`s_i`$ for the effective weight on $`e_i`$. Any two selected edges cross. Their two remaining pairings consist of four different nondiameter chords because the matching is induced. By (1) and arithmetic-geometric mean, the total weight on those four chords is at least $`4\sqrt{s_i s_j}`$. Each chord counted this way corresponds to exactly one unordered pair of selected edges. Therefore the total effective weight on nondiameter chords satisfies
```math
 \sum_{\{b,b'\}\notin F} w_{bb'} \ \ge
   \ 4\sum_{i\lt j}\sqrt{s_i s_j}.                              \tag{2}
```
In particular, any conductance assignment putting comparable positive weight on many of the selected diameter chords must also carry substantial nondiameter weight.

The missing step is to link the effective weights on this induced matching to the actual diameter multipliers in an equilibrium stress, or to construct a boundary velocity satisfying the resulting weighted inequalities. Equality of net vertex forces does not mean equality of chord coefficients. Without that link (2) gives neither a nonrigid motion nor a multiplicity lower bound.
