/*
Erdős dot 2 | #132 | PARTIAL STRUCTURAL LEMMA

Erdős–Pach distance conjecture (Erdős–Fishburn,
Conjecture 4): every n>=5 distinct planar points
determine a positive subdiameter distance realized
by at most n pairs.
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132

In any triangle-free planar diameter graph with
runner-up/diameter <=.731, the endpoints of an
induced diameter matching admit at most one other
site with two diameter ties to them. This directly
removes the fifth-pin coexistence bottleneck of
0a1a9bf all the way to the current double-star
cutoff. It does not by itself extend the general
.7165 cutoff: the cluster/central estimates and
the final incidence budget must still be extended.

Normalize the diameter to 1; let r be the runner-up.
A given induced diameter matching necessarily has
r>=1/sqrt(2) (average the four squared cross lengths).
Write the matching edges EW and NS. No site can have
diameter ties to both ends of either matched edge,
by triangle-freeness. Thus a double tie selects one
end of each edge, one of the four orientations.

1. Same orientation: at most one admissible root.

Place E=(1/2,0), W=(-1/2,0), and for the selected
endpoint of NS write S=(x,-j) after reflection,
with N above the horizontal line if necessary.
Specifically, write NS as m +/- v/2 with v_y>0.
The two-sided estimate in e776719 gives
  |m_x| <= delta, |m dot v| <= delta, |v_x| <= 2delta,
where delta=r^2-1/2<.0344. Then v_y>.9976 and
|m_y| <= delta*(1+2delta)/.9976. For the lower
endpoint S, |x|<.069 and j>.461, by
  v_y/2-|m_y| > .9976/2-.0344*1.0688/.9976>.461.
The upper endpoint is above zero by the same bound,
so every chosen shared endpoint can be placed below
the axis by reflection. Also j<.54, since the farther
horizontal pin is at least sqrt(j^2+1/4) from S and
its actual distance is <=r.

For the unit circles about S and E their two
intersections have midpoint (S+E)/2 with an offset
perpendicular to E-S, scaled by f(l)=sqrt(l^-2-1/4)
where l=|E-S|<=r. The outer root has x-coordinate
 (x+1/2)/2 + j*f(l) > (.5-.069)/2+.461*1.2 > .5.
Thus its distance to W is >1, impossible. The
single remaining root is obtained by a positive
(counterclockwise) rotation from ray SE by the
angle alpha_E=acos(|SE|/2). For the tie to S and W,
reflection gives the negative (clockwise) rotation
from SW by alpha_W=acos(|SW|/2).

2. Adjacent orientations: the shared-circle chord
is too long.

After exchanging the two matching edges or applying
reflection if necessary, the two double ties are
E,S and W,S, with the corresponding inner roots P
and Q. Write gamma for angle ESW. Then
  gamma=atan((.5-x)/j)+atan((.5+x)/j)
       <=2 atan(.5/j),
by concavity on positive arguments. The signed angle
from SQ to SP equals alpha_E+alpha_W-gamma. It is
positive: both alphas exceed pi/3, and
2 atan(.5/j)<2pi/3 by j>.461>.5/sqrt(3).
It is smaller than pi since both alphas are below
pi/2. The chord |PQ| is therefore an increasing
function of this angle.

One of the two center lengths is at most
sqrt(j^2+1/4), because |x|<.5, and the other length
is at most .731. Thus the angle is bounded below by
  T(j)=acos(.731/2)+acos(sqrt(.25+j^2)/2)
       -2 atan(.5/j).
The derivative of the second term has magnitude
 j/(sqrt(.25+j^2)*sqrt(4-.25-j^2)) <1 for j<.54.
The derivative of the last term (including minus)
is 1/(j^2+.25)>1, so T increases. Evaluate at
j0=.461, and use sqrt(.25+j0^2)<.681 to obtain
a strict lower angle bound
  T0=acos(.731/2)+acos(.681/2)-2 atan(.5/.461).

Here is an exact arithmetic comparison at T0.
Put a=.731/2, b=.681/2. The two corresponding
positive sine values are less than .931 and .941.
The cosine of the sum is negative (both angles
exceed pi/3) and has magnitude less than .752,
since .931*.941-a*b<.752. Its sine is less than
.662, since a*.941+b*.931<.662. The angle
2 atan(.5/.461) has cosine in (-.082,0) and positive
sine <=1. Hence
  cos(T0) < .752*.082+.662 < 1-.731^2/2.
As 0<T0<pi, the chord is strictly longer than
.731, hence longer than r. If present it must be
a diameter, but P,Q already share the diameter-
neighbor S, making a forbidden diameter triangle.

3. Opposite orientations: a forbidden even cycle.

Up to relabeling the two roots would have ties E,S
and W,N. Along with the two matching edges these
would form the cycle E-P-S-N-Q-W-E of length six,
which is impossible in a planar diameter graph
(the classical straight-line diameter thrackle
property). Thus all pairs of fifth-pin candidates
are ruled out, and the assertion follows.

This argument uses the actual geometry on the
one common unit circle. It does not estimate
adjacent-root separation by subtracting two
independent worst-case position errors.

Dependencies and references:
https://doi.org/10.1007/BF02187746
https://www.sciencedirect.com/science/article/pii/S0097316507000428
https://github.com/1337isnot1337/solved-conjectures/commit/e7767197f344c8ae6cbecec6ace9ab1956d8a934
https://github.com/1337isnot1337/solved-conjectures/commit/0a1a9bf7a34f22e981310f1f2703665fa45e2788

Run: node fifth_pin_shared_circle_obstruction.mjs
*/
import assert from "node:assert/strict";
const M=100000n,S=M*M,R=73100n,J=46100n,d=3440n,q=x=>x*x;
let k=0;const ok=b=>{assert(b);k++;};
ok(q(R)-S/2n<d*M);
ok(q(99760n)<S-4n*q(d));
ok(2n*d<6900n);
ok((99760n-2n*J)*99760n>2n*d*(M+2n*d));
ok(q(54000n)>q(R)-S/4n);
ok(4n*S*S>(4n*q(120000n)+S)*q(R));
ok((50000n-6900n)*M+2n*J*120000n>S);
ok(3n*q(J)>S/4n);
ok(q(54000n)+S/4n<S);
ok(q(J)+S/4n<q(68100n));
const a=R/2n,b=68100n/2n;
ok(q(93100n)+q(a)>S&&q(94100n)+q(b)>S);
ok(93100n*94100n-a*b<75200n*M);
ok(a*94100n+b*93100n<66200n*M);
ok((S/4n-q(J))*M<8200n*(S/4n+q(J)));
ok(75200n*8200n+66200n*M<S-q(R)/2n);
console.log(k+" exact inequalities checked");
