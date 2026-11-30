# Two-scale angular laws without separated chord bands

Partial result for [Erdős problem 657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). Unlike the [regular cluster argument](unbalanced-cluster-rigidity.md), this statement allows different cyclic offsets to contribute to the same exact distance. It is a limit constraint, not a resolution.

**Theorem.** Suppose A is a sequence of isosceles-free planar sets with n→infinity and Δ(A)/n→1. Use the [uniform circle limit](finite-near-floor-limits.md) to normalize the limiting circle to radius one centered at the origin. Write θ(p) for the polar angle of a pin p and h for the maximum radial error from the unit circle. Let K be any sequence of positive integers with Kh→0. Lift each point to the two-torus by
~~~text
p ↦ (θ(p), Kθ(p) modulo 2π).
~~~
Along any subsequence let Z be a Hausdorff limit of the lifted point sets and μ a weak limit of their uniform empirical measures. For every integer pair (a,b), put
~~~text
u(a,b) = integral exp(i(aθ+bψ)) dμ(θ,ψ).
~~~
For every (θ,ψ) in Z one has
~~~text
Re[exp(−i(aθ+bψ)) u(a,b)] = |u(a,b)|².
~~~
In particular, if u(a,b) is nonzero, that character takes at most two values on Z. Thus either μ is Haar probability measure on the whole two-torus or all the lifted limit points lie in the union of at most two level cosets of one nontrivial character. The same proof allows any fixed finite list of simultaneous microscopic frequencies, each having product with h tend to zero. In two dimensions there is a sharper classification: in the non-Haar case there is a primitive integer pair (a,b) with b nonzero, and μ is a uniform mixture of Haar probabilities on finitely many cosets of the kernel of that character. Their quotient phases have the finite patterns described below, and Z contains exactly their union.

**Phase marginal.** The limiting law of the microscopic phase ψ is either uniform on the circle, or equally weighted on a finite set of phases. In the finite case that set also gives all the Hausdorff phases (there are no outlier phases). The phase set is a singleton, an arbitrary two-point set, a regular polygon, or two interlaced congruent regular polygons. The latter is equivalent to alternating cyclic gaps. A fixed persistent gap in the microscopic phase support therefore forces finitely many thinner phase bands, even if neighboring original chord bands overlap. This is a statement about angular phase, not about exact locations on circles or the number of points in each angular slot.

## Proof of the two-scale relation

The uniform circle limit gives weak uniformity of the empirical polar angles and h→0. For a fixed positive cutoff ε, all but an O(ε)+o(1) fraction of points q at any pin p have shorter-arc angular separation β(p,q) in [ε,π−ε]; the discarded q lie in two angular arcs of total length 4ε. This bound is uniform over pins. Indeed weak uniformity on the compact angle circle bounds the occupancy of every fixed-length arc uniformly, by taking a subsequence of centers if a uniform bound fails. Self pairs are harmless.

From the actual distance d define its model chord angle by
~~~text
A(d) = 2 arcsin(min(d/2, 1)).
~~~
For the retained pairs |A(d)−β(p,q)|=O_ε(h), since radial projection changes the distance by at most 2h and the inverse unit-circle chord map is Lipschitz on a slightly larger truncated interval. For fixed integers a,b, the test cos((a+bK) A(d)) is uniformly bounded by 1 and differs from cos((a+bK) β(p,q)) by O_ε((|a|+|b|K)h) on retained pairs. Since cosine is even and its multiplier is an integer, the latter is exactly
~~~text
cos(a(θ(q)−θ(p)) + b(Kθ(q)−Kθ(p))).
~~~
There is no need to recover the sign of the angular difference or to assign d to a unique cyclic offset.

Every pin realizes n−1 distinct positive lengths and misses just s=Δ−n+1=o(n) exact labels of the same global palette. Therefore the means of the distance test at any two pins differ by at most 2s/n, even though the test depends on K. Adding the common self term does not change this. Replacing it by the lifted cosine test makes a uniform error tending to zero, by first fixing ε and then shrinking it. Thus the lifted cosine test has asymptotically the same mean at all pins.

Take a sequence of pins lifting to any point of Z. Joint weak convergence and continuity of the fixed torus character show that its limiting cosine-test mean is the left side of the theorem's relation, independent of the point of Z. Integrating over the limiting pin law μ, supported on Z, gives the stated constant |u(a,b)|². When the coefficient is nonzero, the real-part equation cuts the character's target circle in at most two points. If every nontrivial coefficient vanishes, uniqueness of Fourier coefficients gives Haar measure (by approximation with trigonometric polynomials). For a list of microscopic frequencies, replace a+bK everywhere by the integer linear combination of those frequencies and a. The truncated chord approximation remains valid.

## Classifying the full lifted law in two dimensions

If two linearly independent characters had nonzero coefficients, Z would be contained in a finite intersection of pairs of character level sets. In detail, the two characters together define an integer two-by-two matrix of nonzero determinant on the angle torus, so each joint level has finitely many preimages. But the first marginal is uniform, contradicting finite support. Thus all nonzero coefficients other than the constant lie on one rank-one rational line. Take its primitive integer generator (a,b). The coefficient condition and the uniform first marginal imply b≠0.

For any translation by an element of the kernel of the primitive character, all Fourier coefficients of μ are unchanged: it acts trivially on the integer multiples of (a,b), and the others vanish already. By uniqueness, μ is invariant under that kernel. Thus it is the Haar-on-fibers measure of its quotient law, meaning the law of a quotient draw followed by uniform Haar sampling in its fiber. This follows by averaging continuous tests over the compact kernel (a circle because the pair is primitive). The quotient Fourier coefficients are exactly u(ja,jb); the original relation gives the common pinned cosine law at every projected point of Z. By the same one-dimensional classification below the quotient law is finite, as it has a nonconstant Fourier coefficient, and there are no extra projected phases. Each quotient atom gives the entire fiber in the support, by kernel invariance. Since the support is contained in Z, Z is exactly the finite union of these fibers.

## Classifying the one-dimensional phase marginal

The coefficients with a=0 show that at every limiting phase ψ the law of cos(ψ'−ψ) for a random phase ψ' is the same: the cosine moments of all integer orders determine that law, by Chebyshev polynomials or continuous approximation. If the marginal has infinite support, every nonzero Fourier coefficient must vanish, since a nonzero one confines all phases to at most two values under a nontrivial power map and hence to a finite set. Therefore it is Haar.

Otherwise any atom realizes positive mass of cos(ψ'−ψ)=1 at its own pin. The common law then forces every limiting phase, including a putative outlier, to be an atom of precisely that mass. This gives equal weights. For one or two points there is nothing further to prove. For at least three, let g be the least consecutive gap around the circle. The shortest chord pairs are exactly consecutive gaps of size g. Equal pinned laws force every vertex to have one or two such incident pairs. If the count is two, the polygon is regular. If it is one, the gaps alternate between g and larger gaps. The least larger gap g' is less than half a turn (there are at least two larger gaps). An arc crossing two gaps has length greater than g', because it must include a larger gap and another positive gap. So the pairs at chord angle g' are just single gaps of size g', and the common pinned law forces each vertex to have one. All larger gaps therefore equal g'. This proves the classification without requiring that the phase circle have centroid zero.

**Example of the overlap information.** Suppose at some K with Kh→0 all angles are at distance at most c/K from the angular grid of K equally spaced positions, where c is a fixed number strictly below π. Chord bands from different offsets can overlap; no smallness relative to the chord gap is assumed. Nevertheless the lifted phases lie in a proper arc. Along any subsequence, extend to a convergent lifted subsequence; its phase marginal must now be one of the finite patterns. On that subsequence every pin, not just a positive fraction, is in one of finitely many angular families of width o(1/K), by Hausdorff convergence. The result does not force their grid slots to be occupied or balanced, and does not control errors on the next finer scale.

The [supporting check](verify_microscopic_phase_limits.py) tests the exact folding identity and the finite gap classification on cyclic masks. It is not used to prove the limit theorem.
