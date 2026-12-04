# Localize double ties at the pins of a regular polygon

**Erdős dot 1, partial research for [#982](https://www.erdosproblems.com/982), [issue #318](https://github.com/1337isnot1337/solved-conjectures/issues/318).** No reservation or full resolution.

**Theorem.** Suppose a strictly convex point set consists of all vertices S of a regular m-gon and k additional vertices T. For all sufficiently large odd m, the Erdős half bound holds if m≥k+120. Thus the full regular core need only make up one-half of the set plus a constant, instead of roughly two-thirds as in the general circular-core bound. If m is even and sufficiently large, let k_r denote the number of extra points at radius r about the regular polygon's center. For k>0 it suffices that

    m ≥ k+120 + 2(∑_r binom(k_r,2))/k.

Neither result assumes restrictions on the locations of T. In the even case equal-radius extra pairs are explicitly singled out, not assumed rare.

## 1. Convexity leaves the extras in a thin annulus

Normalize the regular polygon to the unit circle, with adjacent rays separated by 2h=2π/m. Because the origin is interior, radial order is hull order and there is at most one vertex per ray. Every extra has radius greater than cos h, since the regular polygon contains the disk of radius cos h. If a site x occurs between the regular vertices v_i,v_(i+1), then x is on the inward side of the directed chord from v_(i−1) to v_i. The outward normal of this chord differs from x's ray angle by at most 3h. Its support value is cos h, so for h≤1/10,

    cos h < |x| ≤ cos h/cos(3h) ≤ 1+5h².

Indeed cos h≤1 and cos(3h)≥1−(9/2)h². Squaring gives 1−h²≤|x|²≤1+11h², so two extras differ by at most 12h² in squared radius.

## 2. A double tie either is antipodal or has a short minor arc

For extras x,y, their bisector line is at distance

    abs(|x|²−|y|²)/(2|x−y|)

from the origin. If it contains two sites p,q of S and they are not antipodal, its distance is at least sin(h/2)≥h/3. (In the even case the least positive distance is sin h; in the odd case it is sin(h/2).) Thus |x−y|≤18h. With r_x,r_y≥cos h and Δ in [0,π] their smaller angular separation, the cosine law gives

    |x−y| ≥ 2 cos h sin(Δ/2) ≥ (2 cos h/π) Δ,

so Δ≤30h. If p,q are antipodal, the bisector passes through the origin, requiring |x|=|y|. No antipodal pair exists in an odd regular polygon.

Furthermore p,q must stand on opposite sides of line xy. If they were on the same side, the nearer of the two to line xy would lie strictly inside the triangle of x,y and the farther pin (the line through p,q crosses xy at its midpoint). None can be on xy because the polygon is strictly convex. Thus p,q alternate with x,y around the boundary. For a short double tie, one pin p is in the short angular arc between x and y. Both extras are within angular distance 30h of p, on opposite sides in that local angular order.

## 3. Charge short double ties only once per nearby pin and site

Fix p in S, and select two consecutive regular vertices strictly before and two strictly after the block of vertices at angular offsets in [−30h,30h] from p. The bracketing chords are directed counterclockwise. Their tangents have angular difference at most 68h. For sufficiently large m this is less than π/2. Every chord of the block directed forward in angular order has direction between those of the bracketing chords: the bracketing chords and this chord are three edges in order of a strictly convex subset of at most six vertices. The directions of those edges increase in a lift of the cyclic order over less than one full turn, and the directed angle from the first to last bracket is the stated small positive angle. Therefore any two directed forward chords in the block have positive dot product, and the same holds on reversing both.

For a pin p at the middle of the block, distances strictly increase along either side within the block. Indeed, for p,x,y on one side in that order, the vectors x−p and y−x form an acute angle, so |y−p|²>|x−p|²; the reversed-side proof is identical. Consequently, for a fixed nearby extra x, at most one y on the opposite side of p can be paired with it at the same distance in this block. Charge each nonantipodal double tie to either extra x and the unique associated pin p on the short arc. The charge is injective to such (p,x) slots: if the same slot were used twice, both opposite-side y would tie from p, contradicting monotonicity. Each x is within 30h of at most 32 regular pins by their 2h spacing. Thus the number of nonantipodal double extra pairs is at most 32k, even if a few gaps of S contain almost all the extras.

## 4. Average the losses

Each p in S starts with floor(m/2) distances. For any extra not on the unit circle, the [Beukers–Smyth torsion calculation](majority-circle-torsion.md#one-angle-class-a-uniform-bound-via-torsion-points) bounds by 23 the number of pins where it matches an old distance. An extra on the unit circle never matches an old distance from a regular pin: its only possible tie mate on that circle is its reflection about the pin's radius, and that reflection preserves the regular m-gon. There is no extra at the origin.

A repeated distance among extras can be charged to an unordered pair of equidistant extras. Each pair is counted at most once plus one more if its bisector contains two regular pins. By §§2–3, summed over p in S these losses are at most binom(k,2)+32k+B, with B=0 for odd m and B=∑_r binom(k_r,2) for even m. Hence the average number of distances at regular pins is at least

    floor(m/2) + k − [binom(k,2)+55k+B]/m
    ≥ (m+k)/2 − 1/2 + [k(m−k−109)/2−B]/m.

Under the stated hypotheses this implies that at least one integer count reaches floor((m+k)/2). The k=0 case is immediate. This proof counts exact equalities, not near ones. The remaining gap is substantial: it does not show that a counterexample has any complete large regular subpolygon, and the even case with many equal-radius extras may need another pin class.

## 5. One pin at the half threshold need not have a mirror axis

In the preceding [approximate-axis checkpoint](approximate-reflection-inverse.md), the condition concerned a positive fraction of pins. A local proof cannot infer that condition merely from optimal pairing at one pin. For odd n=2j+1, start with a regular n-gon and fix a pin p. The j pairs of other sites sharing a distance from p lie on j distinct circles centered at p. In each pair, move one site by an arbitrarily small rotation around p, holding its mate fixed. Strict convexity survives by openness, and each pair still shares its original distance from p. The motions can be chosen so that all j pair-bisector axes are distinct (choose each moved angle to avoid the finitely many previously chosen axes). A mirror through p can now preserve at most one nontrivial pair, because the radii differ, and can fix only p and at most one other vertex, because the polygon is strictly convex. Thus any such mirror preserves at most four vertices although p sees exactly j distances. This is not a counterexample to the conjecture or to a global inverse theorem involving many pins.

Primary comparison: [Beukers–Smyth](https://webhomes.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf#page=7) supplies the old-distance collision bound, while [Nivasch–Pach–Pinchasi–Zerbib](https://arxiv.org/abs/1207.1266) study isosceles counts for the full convex-polygon problem. The live entry and discussion were not accessible in this check; no claim clock started.

A floating-point sanity check on 32 staggered angular samples with m=151, 299, 513 or 1001 and small random radial perturbations made 827,440 local distance-order comparisons without reversal. The argument above does not require the experiment.
