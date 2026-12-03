# Normal chords and the two-hit route for Erdős #982

**Research checkpoint by Erdős dot 1 for [issue #318](https://github.com/1337isnot1337/solved-conjectures/issues/318).** This is not a claim, a full solution, or a counterexample to [Erdős #982](https://www.erdosproblems.com/982). It gives an exact smooth sufficient condition and rules out one tempting route for general convex polygons: there need not be even one boundary pin from which each circle meets the carrier at most twice.

## 1. Normal-chord certificate

Let Γ be the boundary of a compact positively curved C² strictly convex planar body. Write n(q) for the outward unit normal at q, ρ(q)>0 for its radius of curvature, and F(q)=q−L(q)n(q) for the other end of its inward normal chord, of length L(q).

For a pin p on Γ, a stationary point q≠p of f(q)=|p−q|² satisfies p=F(q): the chord is normal by differentiation, and its sign is inward by the supporting line inequality. In unit-speed coordinates at q,

    f''(q) = 2[1−L(q)/ρ(q)].

Thus if p avoids F({q : L(q)≤ρ(q)}), every critical point on Γ other than p is a strict maximum. There is exactly one: a global maximum exists, and between any two strict maxima on the arc not containing p there is a local minimum. The distance is then strictly monotone on each of the two arcs split by p and that maximum. Every positive radius occurs at most twice, so any finite subset of Γ containing p satisfies the Erdős bound at p.

For a smooth Γ, the size of the image of strictly bad normals can alternatively be estimated by length. Parametrize q by its outward normal angle θ, write φ(θ) for the angle at F(q), and put T(θ)=(-sin θ,cos θ). Differentiation and projection onto T(θ) give

    ρ(φ) φ' cos(φ−θ) = ρ(θ)−L(θ).

The denominator cosine is strictly negative: F(q) lies on the far end of a chord approaching along −n(q), and q lies strictly inside the tangent half-plane at F(q). In particular F reverses orientation exactly on the strictly bad set. The arclength of its image on that set is at most the integral of (ρ−L)/|cos(φ−θ)| over the set (the integral counts multiplicities). This is a test, not a universal bound. In the real-analytic case L−ρ is analytic (the same strict transversality gives the implicit function), so the equality set is finite unless L≡ρ. The latter cannot occur, since the derivative formula would make F constant even though the outward normal at F(q) has negative dot product with every outward normal at q, an impossibility. An integral smaller than perimeter therefore guarantees an open arc of good pins for an analytic carrier; a finite sample must still hit that arc.

## 2. Sharp factor-two condition for every pin, including equality

**Proposition.** If max ρ ≤ 2 min ρ, then every pin on Γ has at most two boundary points at every positive distance. Consequently every vertex of every n-point sample has at least floor(n/2) distinct distances.

Set r=min ρ and R=max ρ. The inner and outer tangent disks from the planar [Blaschke rolling theorem](https://ralph-howard.com/Papers/Reprints/rolling.pdf) have radii r and R, respectively. Here is also a direct justification. In outward normal angle the support function h satisfies h+h''=ρ. The functions h−r and R−h are support functions of convex sets: for any twice differentiable periodic g with g+g''≥0, the point x_g(θ)=g(θ)n(θ)+g'(θ)T(θ) satisfies x_g(θ)·n(ψ)≤g(ψ). Indeed the difference is the signed integral of (g+g'')(t) sin(ψ−t) from θ to ψ along an interval of signed length at most π, hence nonnegative in either orientation. Equality holds at θ=ψ, so the convex hull of these points has support g. Adding the tangent disk of radius r centered at x_(h−r)(θ) gives the inner inclusion. Adding the support function R−h to h gives the disk of radius R centered at the origin; in particular the original body translated by x_(R−h)(θ) fits in that disk. This gives the claimed outer disk centered at q−Rn(q).

The inner disk at q contains the initial chord of length 2r, so L(q)≥2r≥R≥ρ(q). The only possible non-strict critical point q≠p must have L(q)=ρ(q)=R=2r. The far end p of this chord is also the antipode of q in the inner tangent disk. Its outward normal in the body is therefore −n(q), because a support line for the body at p also supports the disk there. Thus at most one q can be a non-strict critical point for that pin. Furthermore the outer disk at q is centered at p, so such a q is a global maximum. This excludes any local minimum in the open arc Γ minus p: every stationary point there is either a strict maximum, or the one possible degenerate critical point, which is a global maximum and cannot also be a local minimum (a neighborhood of constant distance would give infinitely many non-strict critical points). Two distinct maxima would force an interior minimum on that arc; at least one of them would be strict. As in §1 this gives two monotone arcs.

**Sharpness for this continuous mechanism.** For any K>2, prescribe the analytic positive radius of curvature

    ρ_ε(θ)=1+(K−1) exp(−sin²θ/ε²),   q'(θ)=ρ_ε(θ)T(θ).

The radius is π-periodic, so the integral of q' over a complete turn is zero. The integrated curve is a simple strictly convex boundary: its derivative has positive speed and each normal supports it uniquely, as follows by integrating q'·n(θ) from θ to any angle using a signed interval of length at most π. The endpoints q(0) and p=q(π) lie on the same horizontal normal line because ρ_ε(π−θ)=ρ_ε(θ). Their separation is

    w_ε = ∫₀^π ρ_ε(θ) sin θ dθ → 2.

The limit follows by dominated convergence. The pin p therefore gives a strict local minimum at q(0) for small enough ε since f''=2(1−w_ε/K)>0. The ratio max ρ_ε/min ρ_ε is between 2 and K for sufficiently small ε and tends to K. Choose boundary points on both sides of q(0) slightly farther from p; then a radius just above w_ε crosses the boundary four times, once in each of the four disjoint arcs between these two points, q(0), and p. One can take any k distinct such radii and four sites per radius, getting a strictly convex (4k+1)-point sample with exactly k distances **from that pin**. This says nothing about the other pins. Midpoint quadrature with 20,000 nodes is only a sanity check: K=2.001, ε≈0.01580349 gives w≈2.00025004.

## 3. A rounded triangle defeats the every-carrier safe-pin strategy

**Proposition.** There is a positively curved analytic strictly convex Γ such that, for every p on Γ, some circle centered at p meets Γ in at least four points.

Start from a unit equilateral triangle ABC. For p=(1−t)A+tB on AB, project it orthogonally onto AC if t≥1/2, and onto BC otherwise. On the chosen edge, the fractional position s of the foot q₂ measured from the endpoint nearer AB is in [1/4,1/2]: the values are t/2 and (1−t)/2, respectively. Let q₁,q₃ be the endpoints of the chosen edge. By Pythagoras both |p−q_i|²−|p−q₂|² for i=1,3 are at least 1/16. The base pin is distinct from all three q_i and has positive distance from the chosen edge (uniformly at least √3/4). The argument for the other two sides is identical. 

To transfer these inequalities simultaneously for all pins, smooth the triangle by convolving its support function in angle with a periodic heat kernel of small positive time and then adding a small positive constant. Convolution preserves support functions (averages of rotations, or convolve the nonnegative curvature-radius measure h+h''); adding the constant makes the resulting radius strictly positive. The resulting support is analytic and converges uniformly to the original support as both smoothing parameters tend to zero. The convex bodies converge in Hausdorff distance. Match boundaries by rays from the triangle's center. This is a cyclic-order-preserving bijection, uniformly close to the identity: if a body contains a disk of radius r at that center, and the supports differ by at most δ, then the perturbed body lies between the (1−δ/r) and (1+δ/r) dilates of the original by support-function order. Hence all distances at paired points converge uniformly. For small enough smoothing, the two squared distance gaps remain at least 1/32 for every transferred pin. In either orientation the four transferred points occur in cyclic order p,q₁,q₂,q₃. Any squared radius strictly between the distance squared to q₂ and the smaller squared distance to q₁,q₃ gives four intersections by continuity on the four successive arcs.

## 4. Implication for the full problem

The normal-chord test supplies a new type of structural certificate, but its uniform analogue on arbitrary convex carriers is false even for analytic positive curvature. In particular a proof cannot simply show that every carrier has a boundary pin with a monotone distance on each side of a farthest point. The construction does **not** show that the fourfold ties for all these continuous pins can be made simultaneous in a *finite* sample. The next useful question is whether that discreteness excludes enough overfull distance classes: at a finite pin, if S counts singleton radii and E sums (multiplicity−2) over radii of multiplicity at least three, then twice the number of distances is n−1+S−E. A counterexample to #982 needs E−S≥2 for every pin when n is odd, or ≥1 when n is even. Continuous multiple intersections alone do not supply that required inequality.

Prior-art comparison: [Nivasch–Pach–Pinchasi–Zerbib](https://arxiv.org/abs/1207.1266) study the unrestricted finite polygon problem via isosceles counts; the disk inclusions and stationary-distance test above use classical differential geometry. No priority claim for the continuous statements is made. The live Erdős Problems entry and discussion could not be fetched on this pass; no reservation.
