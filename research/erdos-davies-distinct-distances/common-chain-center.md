# Popular short lengths and a common center for macroscopic chains

Partial result for the [Erdős–Davies conjecture (#657)](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This strengthens the [small-step connectivity checkpoint](small-step-connectivity.md) without assuming any regularity of a weak limit.

Let A be an isosceles-free planar set of n points, normalized to diameter one, with at most Cn distances. Let G(s) join pairs at distance at most s. Fix C, K, δ, λ positive. Suppose s≤K/n and some component has diameter at least λ. If a distance r≤s occurs on at least δn ordered edges, there is a point c in A with the following properties along any such sequence:

- For every δ-popular length at most s, all but o(n) of its matching endpoints lie within o(1) of c. The error is uniform across the lengths, and the same c works for all of them.
- Every component of G(s) is contained in an annulus about c of width o(1), with the error uniform across components. The component containing c has diameter o(1).
- Each macroscopic component contains only o(n) endpoints of each popular short length, even if the empirical measure has atoms.

In particular, if G(s) is connected, there cannot be a δ-popular length at most s. Also, a diameter-one family with a macroscopic small-step component and popular short lengths must have a macroscopic atom in any limiting empirical measure. The previous strip conclusion alone did not preclude concentration along a line with no atoms.

## 1. A single good pin controls every component

Use bins of width s and a fixed light-bin cutoff B, as in the earlier checkpoint. For a pin a, let W(a) be the largest oscillation of distance from a when the target ranges over a single component of G(s). The bin-crossing argument is simultaneous over all components, so
~~~text
W(a) ≤ s (Cn/(B+1) + ell(a) + 1),
~~~
where ell(a) counts positive distances from a to vertices in light bins. The popular-base estimate gives sum of ell(a) over endpoints of any one δ-popular r≤s equal to o(n²), uniformly in r and s for fixed B. First let n grow, then let B grow. Since ns≤K, the mean of W(a) over such a matching is o(1), with one error bound for all δ-popular short lengths. Markov's inequality supplies a common threshold e=o(1) such that all but o(n) endpoints of each matching have W(a)≤e. Call any pin satisfying this inequality good. A good pin lies in a component of diameter at most 2e, since the minimum of its distance profile on its own component is zero.

## 2. Quantitative two-pin obstruction

Suppose a,b are two distinct pins with t=|a−b|. In a component H of G(s), suppose each pin's **squared** distance profile has oscillation at most β. Then
~~~text
diam(H) ≤ 2s + 5 sqrt(β/t).
~~~
To prove this, use orthonormal coordinates (u,v) with a=(0,0) and b=(t,0). Subtracting the squared distances gives 2tu−t², with oscillation at most 2β. Thus u has oscillation at most β/t, and also at most one. In particular its oscillation is bounded by sqrt(β/t). Since |u|≤1, the oscillation of u² is at most 2β/t. Subtracting u² from the squared distance to a shows that v² has oscillation at most β+2β/t≤3β/t. The oscillation of |v| is therefore at most sqrt(3β/t). If every point of H has the same weak sign of v, this also bounds the oscillation of v. Otherwise a path between points on opposite sides has a vertex with |v|≤s. All vertices then have |v|≤s+sqrt(3β/t), and the oscillation of v is at most 2s+2sqrt(3β/t). The distance between any two vertices is bounded by the sum of the coordinate oscillations. This proves the displayed inequality (the sum of the coefficients is less than five).

This step uses connectedness, rather than just a packing bound in an intersection of annuli. Two thin annuli can intersect near two far-apart points; a path of sufficiently small steps cannot cross the gap without leaving an annulus.

## 3. Uniform localization

For good pins the squared oscillation is at most 2e, since distances are at most one. Apply the two-pin estimate to a component with diameter at least λ. For sufficiently large n, 2s<λ, and any two distinct good pins satisfy
~~~text
|a−b| ≤ 50e/(λ−2s)².
~~~
A popular matching supplies a good pin c, so all good pins lie within this radius of c. Its own distance profile has oscillation at most e on every component. No good pin belongs to a component of diameter greater than 2e, which yields the last bullet. A subsequential limit of c is an atom of mass at least δ because a popular matching has at least δn distinct endpoints and all but o(n) of them approach c.

**Gap.** This does not exclude configurations consisting of small clusters with no macroscopic chain. Even with such a chain, a single atom at its circle center is compatible with this argument. A resolution would still need to rule out those configurations or find a different obstruction to a general linear palette.

The [checker](verify_common_chain_center.py) exercises the exact squared-distance identity and the two-pin inequality on deterministic integer-coordinate examples, including annular paths, opposite-sign paths, and separated circle intersections.
