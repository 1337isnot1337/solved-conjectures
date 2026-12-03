import assert from "node:assert/strict";

/*
Erdos #132 / Erdos–Pach / Erdos–Fishburn Conjecture 4, partial.
Sources: https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132
https://erdosproblems.ai/wiki/research/erdos_132/independent/large_distance_graph_and_convex_extension
Previous wide-gap work: df72949987fdab7c7e7d47035d9ff949086e6bf2;
00de21ff3b92e2e608f11b2186eba0bb4c8add1a.

Theorem (three anchors, wide gap). Suppose D > L > r are the three
largest distances of X, L > sqrt(3) r, and the largest subset with
mutual separations > r has size exactly three. Then m(r) <= 285.
If D > 2r, the bound improves to 185. In particular the Erdos–Pach
conclusion holds in this regime for n >= 285 (n >= 185 if D > 2r).
These are sufficient cutoffs, not classifications of the smaller
configurations or claims of sharpness.

Proof. Fix a triple of anchors a,b,c mutually farther than r.
Every point is within r of at least one of the three, since a point
farther than r from all of them would give four anchors. No point
is within r of all three: among three planar vectors of length at
most r, a pair makes angle <= 120 degrees (a zero vector can be
handled directly), so their difference has length <= sqrt(3) r.
This last assertion follows from the cosine rule, with squared
distance at most s^2+t^2+st for radii s,t <= r.

Call a point exceptional if it is close (distance <= r) to just one
anchor. It is on a circle of radius either L or D about each of the
other two. For a fixed pair of centers, there are at most seven
exceptional points: each of the LL, LD, DL assignments gives at most
two intersections; the two DD intersections, if both exist, are at
least sqrt(3)D apart because the centers' distance is at most D.
They cannot both be present in X. Hence there are at most 21
exceptional points, including the anchors.

Every other point belongs to one of three pair lenses and is on
the circle of radius L or D about the remaining anchor. For anchors
at distance h > sqrt(3) r, the lens has diameter <=
2 sqrt(r^2-h^2/4) < r (average the squared distances about their
midpoint); for h>2r it is empty. On a circle of radius R in {L,D},
the points in a pair lens lie on a single arc of angular span less
than pi: intersection with the radius-r disk of either anchor
already confines the points to such an arc, since R>r. The minimal
closed subarc containing all the points on that side has chord
length less than r. Any two points on this whole subarc, not just
members of X, are therefore less than r apart.

Consider one point y of this arc incident to any r-edge xy. The
center o is not x since R>r. As a function of angular position on
the subarc, distance from x can have no maximum in its interior:
the antipodal point to the direction x-o has distance
R+|x-o| >= 2R-r > 2r by the reverse triangle inequality, whereas
every point on the subarc is strictly less than 2r from x
(triangle inequality through y). The sole possible interior
stationary point is a strict minimum. Thus from y in at least
one direction to the end of the subarc, distances from x are
strictly increasing (if y is an endpoint use the empty tail).
Every point in that tail is at a longer distance, and each length
can occur at most once there. Hence every r-incidence on this arc
is supported on its first three or last three X-points. When
D >= 2r the tail cannot contain D, so the first/last two suffice.

There are at most six arcs, so every endpoint of every r-edge
lies in a set of at most 21+6*6=57 vertices. For D>2r there
are at most four arcs: if at least one anchor side has length D,
its pair lens is empty. Otherwise the three sides are all L.
If L>2r all lenses are empty. If L<=2r an equilateral triangle's
opposite vertex is at distance sqrt(3)L/2 from a side midpoint.
Every lens point has distance to that opposite anchor at most
sqrt(3)L/2 + sqrt(r^2-L^2/4) <= 2r by Cauchy–Schwarz.
Thus the D-circle slices are empty in the all-L triangle and
there are at most three arcs there. In all cases with D>2r
the r-edge support has at most 21+4*4=37 vertices.

Apply the rank bound from Section 2.2 of the linked independent
investigation to the support. The distance r still has at most
two larger labels, so a support of size s gives m(r)<=5s.
Thus m(r)<=285, or 185 if D>2r, as claimed. The diameter by the
same cited bound occurs at most n times. The small remaining
three-anchor configurations and arbitrary smaller gaps are not
settled. This is a size-independent bound proved for the restricted
wide-gap class, not a bound inferred by numerical search.
*/

const sq=(a,b)=> (a[0]-b[0])**2+(a[1]-b[1])**2;
// Exact integer regression for the local arc-tail rule.
// On one short arc of the radius-1105 circle, test its consecutive
// subarcs and exterior pins; order by y is angle order here.
const R=1105, pts=[];
for(let x=1;x<=R;x++) for(let y=-552;y<=552;y++)
  if(x*x+y*y===R*R) pts.push([x,y]);
pts.sort((a,b)=>a[1]-b[1]);
let tests=0, sharpTwo=0, oneLabel=0;
for(let a=0;a<pts.length;a++) for(let b=a+4;b<pts.length;b++){
  const arc=pts.slice(a,b+1), span=sq(arc[0],arc.at(-1));
  for(let x=289;x<=1666;x+=7) for(let y=-884;y<=884;y+=5){
    const ell=arc.map(p=>sq(p,[x,y]));
    for(let j=0;j<arc.length;j++){
      const r=ell[j]; // squared r
      if(span>=r||3*r>=R*R)continue;
      const longer=[...new Set(ell.filter(t=>t>r))];
      if(longer.length>2)continue;
      const depth=Math.min(j,arc.length-1-j);
      assert(depth<=longer.length);
      tests++;
      if(longer.length===1)oneLabel++;
      if(depth===2 && longer.length===2)sharpTwo++;
    }
  }
}
assert(tests>0 && oneLabel>0);
console.log({tests, oneLabel, depthTwo:sharpTwo});
