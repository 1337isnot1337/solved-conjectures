# Near-floor configurations nearly fill a diameter-one completion

Partial result for [Erdős–Davies #657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This is a quantitative geometric consequence of the angular discrepancy improvement.

Normalize to diameter one and centroid zero. Put δ=(Δ−n+2)/n. Let K be the convex hull of the input and Q the intersection of closed unit disks centered at every input point. For sufficiently small δ:
- For any fixed B>0, there is a constant C_B such that every pin has at least Bnδ other points at distances in [1−C_B δ^(3/2),1]. Here δ can be required sufficiently small depending on B.
- Uniformly on all rays from zero, 0≤r_Q−r_K≤Cδ^(3/2). Each input point is within Cδ^(3/2) of the boundary of any diameter-preserving convex completion.
- Every direction has width of K in [1−Cδ^(3/2),1]. In particular its perimeter is at least π−O(δ^(3/2)).

## 1. A uniform local radial estimate

Write e=√δ and R² for the mean squared radius of the inputs. The [radial fit](self-pin-angular-moments.md) gives ||p|−R|=O(δ) and R→1/2. We use the quantitative estimate in [the near-diameter comparison](uniform-antipodal-radii.md#1-every-pair-of-opposite-angular-patches-has-lipschitz-tangent-profiles):
~~~
||p|−|q|| ≤ C(δ^(3/2) + e α),    α≤e,
~~~
where α is angular separation. In particular this holds for *all* pins. The proof compares a positive-part distance test with threshold 2R−Lδ, using uniform Ω(ne) and O(ne) counts in opposite arcs of radii e and a fixed multiple of e. These counts follow immediately from the improved [arc discrepancy](global-phase-from-local-gaps.md), which is O(δ)=o(e). For α=O(δ) the radial difference is O(δ^(3/2)).

## 2. Populate a narrow top band and transfer it to all rows

Take an exact diameter pair a,b. Since radii differ from 1/2 by O(δ) (use 1≤2R+O(δ) and the existence of nearly opposite pins for the reverse bound), b lies within O(e) in angle of the antipode of a. Explicitly, subtract the squared distance from the squared sum of radii; the difference is
~~~
2 |a| |b| (1−cos β),
~~~
where β is the signed angular error from opposition. The squared sum is 1+O(δ), and the product of radii is bounded below. The same argument applies to any pair at distance at least 1−O(δ^(3/2)).

Consider inputs q within angular distance Mδ of b, for a fixed large M. First rotate b to q's ray without changing its radius. Throughout that turn the derivative of its distance to a in absolute value is at most C e, because the angle remains O(e) from opposition and the distance stays bounded below. This changes the distance by O_M(δ^(3/2)). The radial adjustment costs another O_M(δ^(3/2)) by Section 1. All of these q therefore yield labels in [1−C_M δ^(3/2),1]. The improved arc discrepancy counts at least nδ(M/π−C) such q. None is a, and their labels in the row of a are all distinct. Choose M so the count is at least (B+2)nδ. Any row omits at most nδ of these labels, so it has at least Bnδ edges in the same interval.

## 3. Bound the ball-intersection gap along every ray

The inclusions K⊂Q follow from convexity and diameter one. Both bodies contain a fixed central disk for sufficiently small δ: Q does by its definition and max |p|=1/2+O(δ); for K, every direction has an input within O(δ) in angle and radius bounded below, giving a uniform support-function lower bound. Both are bounded. Write r_K(u) and r_Q(u) for the maximal radial coordinates in the unit direction u.

For any u choose bounding input rays on either side within O(δ) by the maximum gap bound. Let p be one of their input points, with radius r_p. The second radius differs by O(δ^(3/2)). Their line segment intersects the ray u at radius at least r_p−O(δ^(3/2)): the projection of each endpoint on u is bounded below by its own radius times 1−O(δ²), and the intersection is a convex combination. If u is an occupied ray, the lower bound also holds directly with p on it.

Now take from p's row a point q at distance at least 1−Cδ^(3/2), as supplied by Section 2 with B=1. It is within angular O(e) of opposition to p by the same squared-distance calculation. Rotating p to the ray u at fixed radius costs O(δ^(3/2)) in distance to q, because the angular derivative is O(e) on the entire O(δ) rotation. Thus |r_p u−q|≥1−C'δ^(3/2). For t≥r_p, the derivative of |t u−q| in t is bounded below by an absolute positive constant: its numerator t−u·q is at least t+c for some c>0, while its denominator is at most t+|q|. Consequently every point of Q on the ray has t≤r_p+O(δ^(3/2)). Together these inequalities prove the asserted radial gap uniformly. On an occupied ray use the same upper estimate directly at that input radius.

## 4. Width and completion

Choose a Euclidean diametric completion L of K (a maximal superset of the same diameter). Such completions exist, and in Euclidean space they have constant width equal to their diameter; see [Schneider, Lipschitz selections of the diametric completion mapping](https://doi.org/10.1016%2Fj.aim.2012.10.005). Every such completion lies between K and Q, since it contains each input and its diameter is one. By Section 3, the Hausdorff distance from L to K is O(δ^(3/2)): use the point of K on the same ray if needed. Each input is within the same distance of the boundary of L on its ray. The support functions of L and K then differ uniformly by O(δ^(3/2)); adding the two opposite support values proves the width bound. Integrate the widths over a half turn by the planar Cauchy perimeter formula.

**Remaining gap.** The completion is not known to be a circle. Near-completeness alone allows a genuinely noncircular constant-width profile. The radius and width bounds give no control on collisions among the exact labels within the narrow top band. In particular the near-floor case and #657 remain open.

The [checker](verify_constant_width_completion.py) tests exact radial distance monotonicity, the pinned-band budget and auxiliary geometric bounds on rational inputs.
