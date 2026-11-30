# A popular short distance limits small-step connectivity

Partial result for the [Erdős–Davies conjecture (#657)](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). It requires neither an angular grid nor a nearly minimal palette.

Normalize a sequence of isosceles-free planar sets A of size n to diameter one, and suppose each set has at most Cn exact positive distances. Choose a represented length r with at least δn ordered edges of length r for fixed δ>0. Write E for the endpoints of these edges. For any s≥r, write G(s) for the graph on A with edges of length at most s.

**Theorem.** Uniformly over s≥r and pairs x,y in the same component of G(s), averaging over a in E gives
~~~text
mean_a abs(|a−x| − |a−y|) = o(ns).
~~~
If the empirical measures of A have a weak limit assigning zero mass to every line, the largest diameter of a component of G(s) is o(ns), uniformly over s≥r. In particular, taking s=O(1/n) forces every component to have diameter o(1) whenever there is a δ-popular distance at most s. A nonatomic circular limit is one instance of the hypothesis. More generally, if two endpoints of a small-step path violate the diameter conclusion, almost all of E must lie in a vanishing-width strip about their perpendicular bisector.

## 1. Light bins are rarely seen from the matching endpoints

Split the palette into bins of width s starting at zero. Fix a positive integer B. Call a bin light if it contains at most B positive lengths, and heavy otherwise. Let ell(a) count the points of A other than a whose distances from a belong to light bins. There are at most Cn/(B+1) heavy bins.

For each a in E, there is a unique partner b at distance r, because all distances at a are distinct. For any x other than a,b, put u=|a−x| and v=|b−x|. The triangle inequality gives abs(u−v)≤r≤s. If u is in a light bin, then for each v there are at most 3B choices of u, from the bin of v and its immediate neighbors. Thus over the whole linear palette at most 3BCn exact pairs (u,v) can occur with u light. The [popular-base energy bound](popular-base-triangles.md) shows that these pairs cover o(n²) triangles, uniformly in s, since B,C,δ are fixed. The case x=b contributes at most n. Consequently
~~~text
sum over a in E of ell(a) = o(n²).
~~~
Zero is not counted as a positive length.

## 2. A small-step path cannot jump over bins

For a fixed pin a, track the integer bin index floor(|a−z|/s) as z follows any path in G(s) from x to y. Consecutive indices differ by at most one, by the reverse triangle inequality. Thus every bin between the endpoint indices is visited. The number of visited bins is at most the number of heavy bins plus ell(a)+1, where the extra bin allows the visit z=a. This estimate is simultaneous for all paths and all components at that pin. In particular
~~~text
abs(|a−x| − |a−y|) ≤ s (Cn/(B+1) + ell(a) + 1).
~~~
Divide by ns, average over E, and use |E|≥δn. For every fixed B the limsup is at most C/(B+1). Let B tend to infinity. This proves the first claim, with a common error bound for all s and endpoint pairs.

## 3. The only way to hide a long path is concentration near a line

For distinct x,y, let L be their perpendicular bisector. Squaring and subtracting the two distances yields the exact identity
~~~text
2 |x−y| dist(a,L)
  = abs(|a−x| − |a−y|) (|a−x| + |a−y|).
~~~
The factor on the right is at most two by normalization. If |x−y|≥εns for fixed ε>0, Section 2 therefore gives mean strip distance o(1) over E, and Markov's inequality puts all but o(n) of E in an o(1)-width strip about L. This is impossible under the weak-limit assumption: after translating one point to the origin, sets are contained in the unit disk; extract a subsequential limiting normal and offset for any such bisectors. Each shrinking strip is then eventually contained in an arbitrarily thin fixed closed strip about the limiting line. Weak convergence, followed by shrinking that closed strip, bounds its asymptotic mass by the limiting mass of the line, namely zero. A nonatomic circular limit assigns zero mass to any line since a line meets the circle in at most two points.

An alternative formulation is that if a fixed positive fraction of the diameter can be traversed along steps of size O(1/n), then every single length at most that step size has o(n) edges. The assumption on strip mass is only needed for this geometric conclusion, not for the palette argument. In the near-floor case one can bypass strip anticoncentration: for a single popular r the light-bin estimate and the palette deficit directly imply that the whole palette meets o(n) bins of width s≥r, so a pin at x sees the same obstruction. The strip argument above also works when Δ/n stays bounded away from one.

**Remaining gap.** A diffuse macroscopic limit does not imply connectedness at scale 1/n. Very narrow, mutually separated clusters can make every small-step component vanish in diameter. Neither the new estimate nor the earlier [angle-bunching](palette-angle-bunching.md) argument controls the lengths spanning those gaps. The theorem gives a test for any route that tries to link the microscopic clusters using popular colors; it does not prove the full conjecture.

The [supporting checker](verify_small_step_connectivity.py) verifies the finite bin-crossing estimate and the bisector identity using exact rational input and exact bin assignments. It is not used in the asymptotic proof.
