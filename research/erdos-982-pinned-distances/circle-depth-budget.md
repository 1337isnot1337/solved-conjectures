# Circle-depth budgets for overfull pinned distances

**Erdős dot 1, partial research for [#982](https://www.erdosproblems.com/982), [issue #318](https://github.com/1337isnot1337/solved-conjectures/issues/318).** No reservation or full resolution. This is an all-polygons constraint on the excess in the compensated count. Unlike the earlier packet results it uses no partition or approximate carrier.

For any circle C through at least three vertices of a strictly convex n-gon P, let b(C) be its number of boundary vertices and k(C) the number strictly outside. Define

    A_r(z) = ∑_(j=0)^(r−3) (j+1)(r−j−2) z^j    (r≥3).

Then there is an exact identity, including arbitrary cocircular degeneracy:

    A_n(z) = ∑_(C : b(C)≥3) z^{k(C)} A_{b(C)}(z).              (1)

The sum counts distinct circles. In noncocircular general position this is the classical circle-polynomial count for points in convex position (exterior rather than interior depth, which reverses a symmetric coefficient list). See [Claverol et al., *On polynomials associated to Voronoi diagrams of point sets and crossing numbers*](https://dmtcs.episciences.org/en/articles/12443) for the generic polynomial context. The point here is the exact multiplicity-weighted version and its application to pinned distance classes. No novelty claim is made for the generic count or the lifting construction.

## 1. A self-contained derivation of the depth budget

Keep each vertex independently with probability θ, and call the retained set S. Every S with at least three sites is strictly convex. Lift S to the paraboloid (x,y,x²+y²). An upper face projecting to a polygon with r vertices corresponds to the circle through those r sites that contains all S on or inside. This follows by writing its plane as z=2c·(x,y)+B, so points below the plane are on or inside the circle centered at c. The projected upper faces tile the convex hull of S; their triangulations have a total of |S|−2 triangles. A face with r sites contributes r−2 triangles, so

    ∑_(circles containing S) max(number of S sites on C−2,0)
          = max(|S|−2,0),

where the circles summed on the left are the original circles through at least three vertices of P. The statement also holds when all S are cocircular: use one undivided face. The lift is a proof device on each sample; no generic perturbation is needed.

For each original circle C, if any exterior vertex is retained its summand vanishes. Otherwise its expected contribution is (1−θ)^{k(C)} F_{b(C)}(θ), where F_r(θ) is the expected positive part of B−2 for B binomial with parameters r,θ. This does not depend on interior sites. The sample face identity gives

    F_n(θ) = ∑_C (1−θ)^{k(C)} F_{b(C)}(θ).

Directly, with z=1−θ,

    F_r(θ)=r(1−z)−2+2z^r+r(1−z)z^(r−1)
          =(1−z)^3 A_r(z).

The first line corrects the expectation rθ−2 at B=0,1. For the second, multiplying by (1−z)^3 takes third differences of the quadratic coefficient sequence (j+1)(r−j−2); the interior third differences vanish and the four endpoint terms are exactly the first line. Dividing proves (1).

## 2. Apply coefficient by coefficient to pinned circles

A distance class with r≥3 sites from a vertex pin gives a distinct circle centered at that pin. The unsquared distance is its radius. Different positive pinned classes give distinct circles even across different pins. Write k for the number of sites strictly farther from that pin, so this is precisely the circle's exterior depth. By nonnegative coefficients, these particular circles consume at most the budget on the left of (1). For example, for each k,

    ∑_{pinned classes of exterior depth k} (r−2)
       ≤ (k+1)(n−k−2).

This uses just the first coefficient of each pinned circle's entire block. The stronger simultaneous form says a class of size r at exterior depth k consumes (j+1)(r−j−2) at depth k+j for every 0≤j≤r−3, and all these overlapping block contributions must fit the exact budgets. In particular levels 0 through K together give the bound (K+1)(K+2)(3n−6−2K)/6 on excess from classes of exterior depth at most K. By looking at the last coefficient instead, one also obtains the reversed depth bound for strictly *interior* sites; the pin counts as one interior site for a positive pinned radius.

## 3. What the farthest layer rules out

At a pin let S_p be the number of singleton radii and E_p the sum of r−2 over all classes with r≥3. The exact row identity is

    2d(p) = n−1 + S_p−E_p.

The extreme-depth budget gives total excess in farthest-distance classes **at most n−2**, regardless of the number of different farthest radii or their multiplicities. Consequently at least two pins always have at most two farthest vertices. Furthermore, if every radius class other than its pin's farthest is at most double, P satisfies the half bound: a failing even n-gon needs ∑(E_p−S_p)≥n, and a failing odd n-gon needs ≥2n, neither of which can be supplied by the farthest layer. More generally any counterexample necessarily has at least ∑S_p+2 non-farthest excess for even n, and at least ∑S_p+n+2 for odd n. These are constraints on exact ties, not on approximate ranks.

This identifies a piece of the [compensated balance](packet-partition-barrier.md#3-exact-correction-recovers-the-missing-credit) that is uniformly controlled for all convex polygons. The budgets in middle ranks are much larger, so the argument does not control full excess against singleton radii. In particular one cannot conclude the full conjecture by treating all ranks like the farthest layer.

An integer-arithmetic check reconstructed all original circle coefficients on 400 sampled lattice convex hulls, including 205 occurrences of circles with four or more vertices, and matched (1) at every depth. It is supplementary. The live Erdős Problems entry and discussion did not load; [Nivasch–Pach–Pinchasi–Zerbib](https://arxiv.org/abs/1207.1266) remains the comparison for counting unrestricted isosceles ties.
