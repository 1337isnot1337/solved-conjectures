# Quadratic-scale crowding in a thin strip

Partial result for the [Erdős–Davies conjecture (#657)](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). The thin-shell argument has a sharper analogue for points flattening toward a line.

**Theorem.** Let A be diameter-one isosceles-free n-point sets with at most Cn distinct distances. An active subset of size at least cn lies within distance h>0 of a line, where h→0. Suppose its projections onto the line are uniformly diffuse: the limsup of the maximum active count in a projected interval of length ε, divided by n, tends to zero as ε→0. Then all but o(n) active points have projections in o(n) intervals of length O(h²). In particular a fixed positive fraction cannot have projections mutually separated by a fixed positive multiple of h².

This is a bound on the longitudinal coordinate, not on Euclidean packing. The transverse uncertainty is still h.

## 1. Projected triangle closure has quadratic error

Use coordinates along and perpendicular to the strip. For an active edge of length d, write x for the absolute difference of its projections and y for the absolute difference of its heights. Then
~~~text
0 ≤ d−x = y²/(d+x) ≤ 2h²/x   if x>0,
~~~
since y≤2h and d+x≥2x. Thus any edge with longitudinal difference at least a fixed τ>0 has distance within 2h²/τ of its longitudinal difference.

Partition the exact positive distance palette into bins of width h². For a fixed positive integer B call a bin with at most B exact labels light. In an ordered triangle (a,b,z) put r=|a−b|, u=|a−z|, and v=|b−z|. If all three longitudinal differences are at least τ, the last is the absolute value of a signed sum of the first two. Hence v is within 6h²/τ of either r+u or abs(r−u). For fixed r,u, this allows only O_τ(1) bins, or O_τ(B) exact choices if v is light.

For fixed δ>0, the [popular-base dispersion](popular-base-triangles.md) implies that every r with at least δn directed occurrences supports o(n²) eligible triangles with light v: only O_(τ,B,C)(n) exact pairs (u,v) are available. Sum over such r. The other bases contribute at most Cδn³ triangles, and triangles containing a longitudinal gap below τ contribute in limsup a vanishing fraction as τ→0 by diffuseness. Send δ and τ to zero after n tends to infinity. Each directed active edge extends to |active|−2 ordered active triangles, so the active edges with light length total o(n²).

## 2. Two pins recover the projected locations

Increase B to infinity sufficiently slowly that the light-edge count stays o(n²). There are then only o(n) heavy bins. For all but o(n) active pins, at most o(n) active targets have light length at that pin, with a common error threshold by averaging. Select two such pins whose projections differ by at least a fixed positive constant; diffuseness ensures their existence.

Every projected target is bounded away from at least one of these projections by half their separation. Discard the o(n) targets with a light edge at either selected pin, and the pins themselves. For any remaining target use whichever selected pin has the larger projected gap. The target projection lies within O(h²) of the pin's projection plus or minus the corresponding heavy distance bin, by the quadratic error formula. Thus the o(n) projected intervals cover all the claimed targets. An interval of size O(h²) contains at most O(1) points of any family separated by a fixed positive multiple of h² in projection.

## 3. Consequence for a macroscopic chain

Under the theorem, suppose all but o(n) of A are active. If G(s), the graph joining points at distance at most s≤K/n, has a component of diameter bounded below by λ>0, then
~~~text
n h² → ∞.
~~~
Indeed a macroscopic component contains Ω(n) vertices, since a path between diameter endpoints changes position by at most s per edge. It meets the strip. Along simple paths to the strip, each vertex of the component is at transverse distance at most h+(|A\active|+1)s=o(1) from the line: truncate a path at its first active point. Therefore some path connects endpoints whose projected separation is at least λ/2, for all sufficiently large n. Take first crossings of evenly spaced longitudinal thresholds of separation a/n with fixed a>K. Each crossing overshoots by at most K/n and gives Ω(n) selected points separated along the line by (a−K)/n. Discard the o(n) inactive or exceptional points. If nh² were bounded on a subsequence, each crowding interval would contain only O(1) of the remaining selected points, which is impossible. The chain result does not require a popular short distance as a hypothesis.

**Gap.** The strip may have thickness much larger than n^(−1/2), and sets without macroscopic short-step chains can still cluster at the projected quadratic scale. No corresponding strip hypothesis is known for arbitrary bounded-palette sets.

The [checker](verify_strip_crowding.py) verifies the quadratic bound and triangle closure on integer-coordinate triples using rational square-root intervals.
