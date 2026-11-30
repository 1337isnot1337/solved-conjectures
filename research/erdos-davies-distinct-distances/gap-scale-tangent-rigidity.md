# Angular gaps above the palette slack force periodic local clusters

Partial result for [Erdős–Davies #657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This establishes a local inverse statement and an explicit remaining global obstruction.

Use the diameter-one, centroid-zero normalization. Write μ for empirical angular probability, g for the largest support gap in radians, and δ=(Δ−n+2)/n. Consider a near-floor sequence in which g/δ→∞. After passing to a subsequence, let angles be divided by g, and multiply μ by 1/g. Then the tangent at a longest gap is a constant-weight periodic atomic measure. Its gaps are either all 1, or alternate between d and 1 for a fixed 0<d<1. Every translated tangent of the same subsequence is of this type, with the same gaps and weight, up to translation and reflection.

In finite-set terms, the angles split into cyclically ordered clusters of diameter o(g), whose masses are all (m+o(1))g uniformly. Their neighboring angular gaps are uniformly g(1+o(1)) in the single-phase case; in the second case they alternate between g(d+o(1)) and g(1+o(1)). The weights are m=1/(2π) and m=(1+d)/(4π), respectively. This is a statement about consecutive spacings, not a uniform fit to a global polygon.

## 1. Compactness and a common pinned profile

By the [gap bound](angular-gap-transfer.md), g→0. In the [short-window theorem](short-window-spectral-bound.md), take K=floor(c/g) for a sufficiently small fixed c>0. The convolution with J_K has maximum and minimum both of order g: its integral is asymptotic to 2/(3K), and δ=o(g). Since J_K is bounded below by a fixed positive constant on |t|≤1/K, every arc of radius g has mass O(g). Also every arc of radius Lg has mass at least c₁g, for some fixed large L and fixed c₁>0. Indeed, by the same local mass upper bound and the decay of J_K, the part of the convolution from outside that arc is O(g sum_(j≥L) (1+cj)^(-4)). This is less than half the uniform lower bound on the convolution for L large enough. The contribution inside the arc is at most its mass. These estimates are uniform in the origin.

Lift the angle circle periodically to the real line after rescaling by 1/g. Its period tends to infinity. For any choice of origins the rescaled measures are locally bounded and admit vaguely convergent subsequences. All limits are translation bounded and nonzero by the uniform upper and lower bounds just proved. The rescaled occupied angles also admit subsequential local limits as closed sets, for example using their 1-Lipschitz distance functions. Any point of the measure support is a limit of actual pins, and each interval of length strictly greater than 1 contains such a pin limit. This last assertion refers to limits of the occupied sets; at this stage individual pin limits could have zero measure.

For an even smooth compactly supported f on the real line, the row test at actual pin p is
~~~
f(2 arcsin(min(|p−q|/(2R),1))/g).
~~~
By equality of the palettes up to at most δn omissions, the difference of any two row averages is at most O_f(δ). Replacing its argument by the folded angular separation divided by g changes any tested row mean by O_f(δ). To see this, the radial error O(δ) changes the short inverse chord coordinate by O(δ). Only q in an arc of radius O_f(g) can contribute, by compact support and δ=o(g); this arc has mass O_f(g). Use the Lipschitz bound of f and multiply. After dividing all the row averages by g the error tends to zero. This proves that for any pin limit x, the measure symmetrized about x and then centered at zero,
~~~
Σ_x ν = T_x ν + T_(-x) ν̃,
~~~
is the same across all pin limits. Here T_x translates the origin to x and ν̃ is reflection about zero. In fact any two tangent limits extracted along the same subsequence have the same Σ profile at their respective pin limits. One just compares their approximating pins in the same finite sets. Even smooth tests determine the symmetrized measure, which is even.

## 2. An empty interval forces a two-coset spectrum constraint

Place zero at the left endpoint of a largest gap, so 0 and 1 are pin limits and ν((0,1))=0. Translation boundedness makes ν tempered. Equality of Σ at every pin limit a and at zero gives
~~~
(T_a−I)ν + (T_(-a)−I)ν̃ = 0.
~~~
Write z_a=e^(i a ξ), with Fourier convention exp(−i x ξ). Eliminate ν̃ between equations for a and b to obtain
~~~
(z_a−1)(z_b−1)(z_a−z_b) ν̂ = 0.
~~~
This follows by multiplying the equations by z_b^(-1)−1 and z_a^(-1)−1, subtracting, and clearing the never-zero denominator. Products are multiplication of distributions by smooth functions. At any ξ in the support of ν̂ the multiplier must vanish, because near a nonzero value it has a smooth inverse. Since ν is nonzero and has an open gap, its Fourier support is not contained in {0}: otherwise the [one-point distribution theorem](https://math.mit.edu/~rbm/iml/Chapter1.pdf) says ν has polynomial density, contradicting the gap. Take a fixed nonzero ξ in that support. For every pair of pin limits a,b, either one of z_a,z_b is 1 or they are equal. Thus the entire set of pin limits, hence the support, lies in at most two cosets of (2π/|ξ|)Z. This gives a discrete set of possible bounded distances between distinct pins.

In particular ν is atomic, and is nonzero. The atom of Σ_xν at zero is twice the mass of {x}. Its independence of x shows that every pin limit is an atom with the same positive mass m. Therefore the occupied-set limit and the measure support coincide. There are pins unbounded in both directions and every consecutive gap is at most 1.

## 3. An elementary classification by the two smallest gaps

Let d be the smallest distance between distinct support sites. It exists because the allowed distance set is discrete on bounded intervals. The multiplicity of distance d at each site is constant, either two or one, by equality of the symmetrized profiles and equality of atom masses.

If it is two, every site has both neighbors at distance d. Following these neighbors fills a translate of dZ and leaves no room for any additional site, by minimality of d. Since the designated gap has length 1 and every other gap is at most 1, d=1.

If the multiplicity is one, every site has exactly one adjacent gap equal to d, and the gaps alternate between d and values strictly greater than d. Let D be the smallest of the greater gaps, again attained by discreteness of the distance set. Any distance spanning at least two gaps is at least d+D, so a neighbor at distance D must be adjacent. The common pinned profile forces every site to have one; hence all the greater gaps equal D. As before D=1.

## 4. The same local pattern holds everywhere

Extract once a tangent at a largest gap. At any competing choice of origins pass to a further subsequence so that the second tangent and its occupied-set limit exist. The two tangents have identical symmetrized profiles at their pin limits by Section 1. In particular every pin limit in the second tangent has mass m. The common profile takes values on an atomic distance set which is discrete on bounded intervals, so the exact nearest and next-nearest argument above applies with the same d and D. There are again pin limits in every interval of length greater than 1. This proves the claim at arbitrary origins after subsequential extraction, with the same constants.

For the finite statement, fix a small threshold τ<d/10, taking d=1 in the single-phase case. Join successive occupied angles when their intervening gap is at most τg. Every component has width o(g) uniformly. Otherwise start at one of its pins and follow the chain until it first crosses some fixed εg, where 0<ε<d/3 is small enough along a contrary subsequence. The resulting pins stay at scaled separation in [ε,ε+τ], which cannot occur in any tangent. Next, at a pin in an arbitrary component, use vague convergence in a small interval around the limiting atom. It has mass m in scale-normalized units and endpoints with zero limit mass. The interval can be chosen small enough that it contains exactly the component for large n. Thus the component masses are uniformly (m+o(1))g. This use of local convergence also gives the claimed pattern for every bounded string of successive cluster gaps: each gap is at least τg and at most g, so successive clusters survive as distinct sites, with none hidden between. In the two-gap case choosing an error less than (1−d)/4 makes alternation exact after assigning each gap to its closer type. Finally sum the gaps to obtain 2π and sum the masses to obtain 1, which gives the formulas for m.

**Remaining gap.** The successive-gap errors can accumulate over order 1/g steps, so this does not imply a global one- or two-polygon fit with error o(g). It does not yet let us invoke [global polygon exclusion](angular-discrepancy-bound.md). Furthermore it assumes g≫δ and proves nothing at g=O(δ), and the full conjecture includes fixed palette ratios above one.

The [supporting checker](verify_gap_scale_tangent_rigidity.py) tests the elimination identity exactly and exhausts small integer-periodic support patterns. It does not replace the compactness or classification proof.
