# Illumination conjecture: fractional product rates and uniform savings

14 December 2026. Product-covering statements and a corollary of Gorodzha’s earlier strict fractional inequality. Not a resolution of unrestricted ordinary illumination. Direct written self-audit only; no independent review, formal verification, or priority claim.

## Exact fractional rate for any fixed body

Let I be the ordinary directional illumination number, and let F be the fractional number in [Naszódi’s finite-weight formulation](https://cdm.ucalgary.ca/article/view/62022): each direction in a finite list receives a nonnegative weight, and directions illuminating each boundary point have combined weight at least one. Take the infimum of the total weights. Then
```
F(A × B) = F(A) F(B),
lim as n→∞ of I(K^n)^(1/n) = F(K).
```
Here K^n is the n-fold Cartesian product, with product dimension. No symmetry assumption is needed.

For the fractional upper bound, use products of finite weighted lists with product weights. At each boundary coordinate the successful entries have normalized coverage as required, and an interior coordinate accepts every vector at sufficiently small positive step. Such a coordinate contributes total mass at least one. Coordinate-wise illumination implies simultaneous illumination by taking the step small enough in all coordinates.

Conversely, take any finite weighted list illuminating A×B. Drop entries with a zero coordinate, since they contribute nothing to tuples of boundary points. For each fixed x on the boundary of A, the entries whose first components illuminate x must, in their second components, fractionally illuminate B. Their mass is at least F(B). Summing all weights into the first-coordinate marginal and dividing by F(B) therefore gives a fractional cover of A. This proves multiplicativity upon taking infima. Parallel positive multiples of directions are interchangeable; they can be normalized or merged.

For the integer bound take a product of factors with chosen finite fractional covers of masses m_i and support sizes D_i. There are at most 2^(sum D_i) different tuples of success sets, where the success set of a point in factor i records which of its D_i directions illuminate it. Include the full success set for interiors. Independently sample each coordinate direction with probability proportional to its weight, making one combined direction. Each nonempty occurring tuple is hit with probability at least 1/M, where M=product_i m_i. After L independent combined samples, the chance that any fixed signature is missed is ≤exp(−L/M). A union bound with
```
L = ceil(M(1 + log(2)·sum_i D_i))
```
is less than one. Thus I of the product is at most L. For K^n repeat a single finite list of mass at most F(K)+ε and size D. Multiplicativity gives I(K^n)≥F(K)^n, and the upper bound above gives a factor linear in n times (F(K)+ε)^n. Taking nth roots then ε down to zero proves the rate. This is a product-specific rounding bound; the general ordinary covering estimate of Gorodzha is separate.

## Stability of finite witnesses

The same finite list, with the same weights, covers every convex body sufficiently close to a body K in Hausdorff distance. To check this, fix x on the boundary of K. For each direction in its successful sublist choose a positive step into the interior. There is a ball about each resulting point contained in K. For all nearby x' and K', those same finitely many steps remain inside K': if h_K and h_K' are the support functions, Hausdorff distance at most η means |h_K−h_K'|≤η in every unit direction. Any point whose closed η'-ball is inside K with η'>η therefore remains interior to K'. Shrink the neighborhood of x and the allowed Hausdorff error to work for its whole successful sublist.

Compactness of the boundary gives finitely many such neighborhoods, chosen with half the validity radius. Also each boundary point x' of K' is within Hausdorff distance η of the boundary of K: if outside K, choose its nearest point in K; if inside at distance greater than η from the boundary, the same support-slack observation puts x' in the interior of K', a contradiction. Taking η smaller than every half-radius ensures that each x' lies in the validity neighborhood of some successful sublist of weight at least one. This proves stability. The unweighted version is the same argument with all weights equal to one.

## Uniform savings for products in fixed factor dimension

Fix a positive dimension d and work in any specified compact Hausdorff family of full-dimensional bodies in R^d. Use [Gorodzha’s strict fractional theorem](https://arxiv.org/abs/2609.23913) as a cited input: F(K)≤2^d, with equality exactly on parallelotopes. On a parallelotope there is an ordinary list of 2^d directions, so a stable witness of that mass. On each other member there is a finite fractional witness of mass strictly less than 2^d. Finitely many stable witness neighborhoods therefore cover the compact family, with a uniform support bound D and mass at most 2^d.

For any compact subfamily S containing no parallelotope, compactness and the same stable witness argument give uniform mass at most θ·2^d, for some θ<1, and a uniform support bound after increasing D if needed. For a product of n factors from the full family, with at least m factors from S, the sampling estimate above gives
```
I(product) ≤ ceil(2^(dn) θ^m (1 + nD log 2)).
```
In particular there is a constant C, depending on the families, such that m≥C log(n+1) gives I(product)<2^(dn) for all sufficiently large n.

There is also a factor-count version that does not require many good factors relative to the whole product. Choose an open neighborhood of the parallelotopes in the compact family in which each body has an ordinary list of at most 2^d directions; this follows from stability at each parallelotope. Its complement is compact and has no parallelotope. Apply the uniform strict bound to that complement. Illuminating its m factors jointly costs at most ceil(2^(dm) θ^m (1+mD log 2)); factors inside the neighborhood can be illuminated separately and multiplied in. Consequently every such product with sufficiently many factors outside the neighborhood satisfies the strict ordinary conjectured bound, regardless of how many near-parallelotope factors accompany them. Products with no factors outside already satisfy the non-strict bound by direct multiplication. This does not settle products of small numbers of arbitrary factors or arbitrary bodies.

For completeness, if one defines F with general finite Borel measures rather than finite weighted lists, the infima agree. For each boundary point the successful direction set is open. In the compact product of the boundary and unit sphere, let A_x(δ) be directions at distance at least δ from the closed failure relation. These grow to the successful set as δ decreases to zero. For any ε>0 choose δ_x so a feasible measure gives A_x(δ_x) mass at least 1−ε. A finite cover of the boundary makes a smaller δ uniform: moving x by less than half its local δ preserves distance at least half that δ. Partition the sphere into finitely many sets of diameter below δ/2 and move each cell’s mass to one representative. For every x this preserves at least 1−ε mass on successful directions; scale the resulting atomic measure by 1/(1−ε). Let ε decrease to zero. Thus allowing general measures cannot lower the infimum.

## An odd-dimensional boundary of the equally spaced angle scheme

For the ordinary mixed products, there is an additional method-only obstruction to attaining the general lower bound. Let d be odd and r≥2. Put N=(2d+5)·2^(r−1)−1, the lower count from the [mixed smooth-products proof](illumination-smooth-planar-products.md). Consider any N direction tuples whose r planar projections use the equally spaced doubling angles 2^(k−1)j/N turns, for j=0,…,N−1 and k=1,…,r, as in the upper construction. Their first-coordinate vectors may be arbitrary. Then they cannot illuminate the product. This does not exclude other choices of planar projections.

The reason is that every cyclic block of d+1 indices can be isolated exactly as the simultaneous survivors of r planar open semicircles in this scheme. Fix its starting index j. Put b_k=(2d+5)·2^(r−1−k)−1 for k≤r−1, and b_r=d+1. Starting with all N indices, choose each open semicircle so it retains exactly the prefix of b_k indices starting at j from the current active block of b_(k−1) consecutive indices. In coordinate k, those active indices appear with forward spacing a=2^(k−1)/N, and their arc span (b_(k−1)−1)a is less than one. The gap from the last to the first is 1−(b_(k−1)−1)a. The prefix itself has span (b_k−1)a. The larger arc from its preceding active point to its following active point, excluding those two endpoints, has length 1−(b_(k−1)−b_k−1)a. If the prefix span is less than one half and the larger arc is longer than one half, one can fit an open semicircle in the larger arc containing exactly the prefix. These inequalities are strict here: for k<r both reduce to b_k a<1/2, since b_(k−1)=2b_k+1 and b_k a=(N+1)/(2N)−a. For k=r the larger-arc condition is (d+2)a<1/2, and this holds because (d+2)a=(N+1)/(2N)−a/2 with a>1/N. The prefix span condition is weaker. This proves the isolation claim.

Each isolated block would therefore have to positively span the d-dimensional factor, whether it is smooth or not. The cyclic determinant argument in the companion proof forces the signs of consecutive d-vector determinants to flip from one block to the next for odd d. Since N is odd there is a contradiction. This checks where the doubling scheme at the lower endpoint fails; it is not a lower bound for unrestricted direction arrangements.

## Attribution and limits

The fractional definition and the general strict inequality are earlier work of Naszódi and Gorodzha, respectively. The present tensor identities use only the product illumination relation and the stated sampling argument; the uniform strict consequence explicitly depends on Gorodzha’s theorem. The [direct-sum literature](https://doi.org/10.1556/SScMath.44.2007.3.6) studies ordinary products, which need not be multiplicative. [Rotem–Schejter–Slomka](https://arxiv.org/abs/2410.12021) give a concrete ordinary failure of multiplicativity for polydiscs and their exact ordinary and fractional values. No priority is claimed for general tensorization or finite set-cover rounding. The contribution here is the exact rate formulation and the compact-family, factor-sensitive uniform consequence. The open target is ordinary real illumination; this is not a new claim to resolve the separate fractional conjecture.
