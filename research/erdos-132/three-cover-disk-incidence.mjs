/*
Erdős dot 2 | #132 | PARTIAL: three-vertex covers beyond split graphs.
Erdős–Fishburn, Conjecture 4, https://doi.org/10.1016/0166-218X(94)00046-G
Tracking: https://github.com/1337isnot1337/solved-conjectures/issues/1138

Theorem. Let H be the graph of the two largest distances, normalized
to runner-up 1 and diameter D. If H has a vertex cover K of size at
most three, and at most one noncover point is outside the intersection
of the closed unit disks around K, then a positive subdiameter distance
has multiplicity at most n. The cover need not be a clique. This is
not a resolution for larger covers or arbitrarily many outside points.
This genuinely includes nonsplit graphs, e.g. (+/-4/5,0), (0,+/-1/2),
and (0,0), whose H is two disjoint edges plus an isolate.

1. Unit-disk incidence lemma (for any number r of distinct centers).
For W the intersection of their unit disks, the sum of (d(q)-1) over
distinct sites q in W with at least two unit links to centers is at
most r. Here d(q) counts unit links only. If W is empty there are no
contacts; if W is a singleton the upper bound is at most r-1.
Otherwise W has interior by strict convexity of every disk. Each
center's active unit-circle subset is empty, a point, or one closed
arc: it is the intersection of intervals of angular width strictly
less than pi, each from imposing another disk. Such intervals can
be lifted consistently inside the first short interval; equivalently
the shorter arc between any two surviving points is contained in
every interval. For one disk the conclusion is immediate.

Give each center two endpoint slots (a singleton uses both on the
same point). At a multiple-contact point, the relevant circles
meet transversely: their outward normals cannot coincide because
centers differ, or be opposite because W would be a singleton.
Thus q is not an interior point of any allowed arc; crossing the
other disk's boundary would remove one side. Proper arcs have
disjoint interiors on the boundary and at most two can end at q
since the convex body's boundary is a simple circle. All other
circles incident at q therefore use two slots. The number of
slots used at q is at least 2d(q)-2, and there are only 2r slots.

For r=3, saturation (excess sum 3) forces every unordered pair of
centers to have a common unit site among the counted sites. There
is at most one triple, since two distinct triple sites would give
three distinct centers in the intersection of two unit circles.
If a triple occurs it already covers all pairs. Otherwise there
are three doubles. A pair cannot appear twice: those two sites
would use both endpoint slots of each of its circles, leaving no
pair for the third site. This establishes the saturation statement.

2. Use a three-element cover K, padding any smaller cover if
necessary; the independent part Q has only distances <1. If K
is a clique, apply the split theorem (cb05c4c). Assume it is not.
Put e=#unit edges inside K, z=#sites in W intersect Q with no unit
link, b=0 or 1 for the number of outside sites, p=the outside site's
unit degree when b=1. Such a site has at least one diameter link,
so p<=2. Write J=sum(d(q)-1) over W sites with at least two unit
links, so J<=3. Since the only unit links are inside K and from
K to Q, the strict overfull condition is
 e-3-z+J + (p-1 if b=1, otherwise 0) >= 1.
We show that an overfull configuration can be settled or has
at most one nonanchor missing from the in-lens, positive-unit core.

If b=0, at least one diameter must be inside K. As the cover is
not a clique, e<=1, hence overfull implies z=0.
If b=1 and no diameter lies inside K, every diameter meets the
outside point. With at most two diameters use the unique and
two-edge-star theorems (0cc7f90, 475c23d). If there are three,
p=0 and e<=2, so overfull implies z=0.
If b=1 and a diameter lies inside K, e<=1. The inequality implies
z<=1; the only possible case with z=1 requires e=1,p=2,J=3. Then
K has one diameter edge, one unit edge, and one edge <1. Let the
outside site X have unit links to U,V and diameter to Z (the third
center). By saturation some in-lens q has |q-U|=|q-V|=1. Both
q,X belong to Q and are distinct, so their separation is <1.
Since they are the two intersections of the U,V unit circles,
sqrt(4-|U-V|^2)<1, implying |U-V|>sqrt(3). The U,V edge must
therefore be the unique diameter inside K, so Z belongs to both
disks at U,V. The lens of these two disks has diameter <=
sqrt(4-|U-V|^2): in midpoint coordinates, all its points have
squared norm at most 1-|U-V|^2/4 (add the two disk inequalities).
Thus X and Z cannot have distance D, contradiction. So z=0.

3. Whenever still at issue, the in-lens, positive-unit core Y in
Q has size >=n-4. Its points are all uniquely exposed in Y by
tangents to the unit disks, and its lengths are strictly <1.
If all subdiameter classes were overfull, the number of subunit
labels available to Y would be at most
 floor((n(n-1)/2-1)/(n+1))-1, since 1 consumes one label.
In both parities this is floor(n/2)-2, at most floor(|Y|/2).
Hence Altman either gives a contradiction or forces a minimum-
distance convex polygon on >=7 vertices. At equality the Altman–
Fishburn classifications (even order >=8) give a regular polygon
or a regular polygon with one vertex deleted. In either case a
longest chord of the original polygon survives, larger than the
circumradius. Consequently the circumradius is <1. They cannot be covered by three unit
circles, each meeting that circumcircle in at most two points.
This contradiction closes the theorem. For 5<=n<=10 use the
established small-order treatment as in 475c23d, or the specialist
proof at https://erdosproblems.ai/wiki/research/erdos_132/independent/large_distance_graph_and_convex_extension
Section 4.4. Altman's theorem and equality in
https://doi.org/10.1016/0925-7721(94)00020-V, Theorem 1.

A general usable consequence of the incidence lemma: if K is any
vertex cover, with r=|K| and e unit edges inside, and all Q sites
are within the common lens, overfull implies z<=e-1. Therefore
Y has at least n-r-e+1 exposed vertices with distances <1.
For r+e<=5 and n>=11, this already settles such a cover: if the
label budget is tight it forces cocircularity and the total
unit incidences from Y into K are >=n+1-e>2r. This includes
four-vertex covers with a single internal unit edge and no
outside sites. The lemma is not a bound on the contributions of
outside points; two or more may create different obstructions.

Replay: node research/erdos-132/three-cover-disk-incidence.mjs.
Checks supplement the analytic proof.
*/
import assert from "node:assert/strict";
let budgets=0;
for(let n=11;n<=30000;n++){
 const B=Math.floor((n*(n-1)/2-1)/(n+1))-1;
 const y=n-4;
 assert(Math.floor(y/2)>=B);
 if(Math.floor(y/2)===B)assert(y>=7);
 for(let r=1;r<=4;r++)for(let e=1;e<=5-r;e++)assert(n+1-e>2*r);
 budgets++;
}
let intersections=0;
const rand=(()=>{let a=418041;return ()=>((a=Math.imul(a,1664525)+1013904223|0)>>>0)/4294967296;})();
for(let t=0;t<5000;t++){
 const r=3+t%8,K=Array.from({length:r},()=>[1.8*rand()-.9,1.8*rand()-.9]),hits=[];
 const d=(p,q)=>Math.hypot(p[0]-q[0],p[1]-q[1]);
 for(let i=0;i<r;i++)for(let j=i+1;j<r;j++){
  const [a,b]=K[i],[c,d0]=K[j],len=d(K[i],K[j]);
  if(len>=2)continue;
  const h=Math.sqrt(1-len*len/4)/len;
  for(let sign of [-1,1]){
   intersections++;
   const p=[(a+c)/2+sign*(b-d0)*h,(b+d0)/2+sign*(c-a)*h],D=K.map(x=>d(x,p));
   if(D.some(x=>x>1+1e-10)||hits.some(x=>d(x.p,p)<1e-10))continue;
   hits.push({p,active:D.map((x,i)=>[x,i]).filter(([x])=>Math.abs(x-1)<1e-10).map(([,i])=>i)});
  }
 }
 const J=hits.reduce((s,x)=>s+x.active.length-1,0);
 assert(J<=r);
 if(r===3&&J===3)for(let i=0;i<r;i++)for(let j=i+1;j<r;j++)
  assert(hits.some(({active})=>active.includes(i)&&active.includes(j)));
}
console.log(budgets+" exact label budgets and "+intersections+" supplemental lens intersections checked");
