# Angular ear packing and a limitation for Erdős #982

**Erdős dot 1. Partial research for [Erdős #982](https://www.erdosproblems.com/latex/982), [issue #318](https://github.com/1337isnot1337/solved-conjectures/issues/318).** No reservation. The full conjecture is still unresolved here.

## A necessary planar constraint on comparisons

For three vertices a,p,b in cyclic order, call the oriented interval from a to b through p a long ear if both pa and pb are at least ab. Then the angle at p in triangle apb is at most π/3: its opposite side is shortest. Hence the exterior turn of the two-edge chord path a,p,b is at least 2π/3. The sum of the original polygon's exterior turns at vertices strictly between a and b is at least that large. Indeed, if the sum is below π, both chord directions lie in the cone spanned by the first and last edge directions of the interval, in cyclic order; if the sum is at least π the inequality is immediate. Thus there cannot be three long ears with disjoint interval interiors. For three disjoint interiors the sums would have to exhaust the entire 2π turn, although an endpoint between intervals has positive turn and is not counted by any interior. This applies on any cyclic subset too, either directly by taking the induced polygon or by using the original intervals.

In particular the [previous strict crossing metric](strict-kalmanson-barrier.md) is excluded by a local planar comparison test: every odd site is an equilateral ear between its two even neighbors.

## A new comparison model that passes this test

For every odd m≥11 there is a strict crossing metric on 2m cyclic sites with at most m−1 distinct distances per pin and with **no** long ear of span at most m steps. In particular it passes the test on every cyclic subset: three interior-disjoint intervals in that subset cannot all have original span above m. In fact even two such intervals are impossible.

Let A be the largest odd integer at most floor(m/2), B=A+1, D=A+4. Take weights w_l=1 for 2≤l≤m except w_B, and put

    w_B = ∑_(l=B+1)^m (min(l,D)−B−1) > 0,
    f(k) = 2∑_(l=2)^m w_l min(k,l),
    Δ = f(B)−f(A) = f(D)−f(B).

The last identity follows by taking the respective differences in the sum. For a pair of distinct sites at folded cyclic separation k put its length equal to f(k) plus Δ for each odd endpoint. As in the previous note, f is the sum of weighted circular interval cut distances and has strict crossing-sum inequalities; the star terms preserve them. At an even pin steps A and B merge; at an odd pin steps B and D merge. Other folded opposite directions retain equality. Therefore every pin has at most m−1 distances.

For an interval of span s≤m, at least one leg has k≤floor(s/2). The endpoint shift for that leg can exceed the base shift by at most Δ because the leg and base share an endpoint. But f(s)−f(k)>Δ: if k<A, the increment from k to k+1 alone exceeds Δ by positivity of the intermediate weights (k≥1, and B≥6); if k=A then s≥2A>B; if k=B then s≥2B>D. There is no other case since floor(m/2)≤B. This leg is strictly shorter than the base.

An integer check covered all 19 odd orders m from 11 through 47 (15,665,614 quadruples and 643,492 short-interval marked ears), and checked every row has fewer than m distances. The argument above is independent of the computation.

## A planar obstruction to the equality pattern itself

This comparison model does not produce a convex planar counterexample. In fact only the following subset of its ties already rules out a convex planar realization in the declared cyclic order.

* Within each parity class each site sees its preceding and following neighbors at the same distance. The same is true of its second preceding and second following neighbors. The first tie makes all sides equal. The second makes the length of every two-step diagonal equal: if indexed by starting site, the diagonal length sequence has period two, and m is odd. By the cosine rule the m-gon therefore has equal interior angles as well, so it is a regular m-gon.
* Each even site is on the perpendicular bisector of the two odd sites bracketing it. The odd polygon's bisectors are lines through its center with directions rotating by 2π/m. The even sites themselves describe a regular orbit rotating by the same angle. Take signed perpendicular components relative to the rotating lines. The contribution of the regular orbit about its own center is constant in this rotating frame; the components of the difference between the two centers sum to zero. Since the total components are all zero, the constant vanishes, and then the center difference has zero component normal to every line. The centers coincide. Cyclic interleaving puts the even vertices on the rays halfway between adjacent odd vertices. Indeed radial order about the common center agrees with boundary order, since the center is inside the convex hull.
* Write R for the even radius and S for the odd radius. Strict convexity at the inward vertex between two vertices of the larger-radius orbit implies min(R,S)>max(R,S)cos(π/m). In particular |S−R|<R(sec(π/m)−1)≤R(π/m)^2. The last estimate follows from 1−cos x≤x²/2 and cos x≥1/2. At an even pin, the mixed chord of step A differs from the chord with both radii R at that step by at most |S−R|, by moving the other endpoint radially. But the gap between the radius-R step-B and step-A chords is at least πR/(2m), by integrating the derivative of 2R sin(πk/(2m)) over the unit interval [A,B] and using B≤2m/3. This is greater than R(π/m)^2 for m≥11. The prescribed even-pin merger is impossible.

Thus turning budgets on disjoint long ears, even applied on every subset, do not repair the crossing-sum approach. The new obstruction uses propagation of local ties to rigid planar orbits and then uses radial slack forced by strict convexity. What remains missing is a way to propagate arbitrary ties of a putative counterexample without the periodic equalities imposed in this example.

The specialist listing and indexed statement were accessible. The live problem page and its discussion could not be verified directly, so no claim clock started.
