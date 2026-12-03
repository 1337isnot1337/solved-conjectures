import assert from "node:assert/strict";
/*
Erdos #132 / Erdos–Pach / Erdos–Fishburn Conjecture 4, partial.
Primary: https://doi.org/10.1016/0166-218X(94)00046-G
Catalogue: https://www.erdosproblems.com/132
Previous partial: ff6bf956d115ab2017067df270d0961754c2c78c.
Annular forest lemma: 6541563094fa1e5fd16072e0d773b8adfbd0fdaa.
Small orders: Section 4.4 of
https://erdosproblems.ai/wiki/research/erdos_132/independent/large_distance_graph_and_convex_extension.

Theorem. Suppose D>L>r, L>sqrt(2)r, and the short graph (edges
for distances <=r) is disconnected, has independence number
at most three, and has no induced P4. Then the Erdős–Pach
conclusion holds, with no additional conditions on component
diameters or on the shared short forest. If the short graph
is separately known to have no induced C4, the same result
holds under the weaker L>(1+sqrt(3))r/2. This is not a full
resolution of #132.

Proof. Scale r=1. As in ff6bf95, induced C4 is impossible
for L>sqrt(2), and P4,C4-freeness plus the independence bound
makes either every component complete, or exactly one
component C noncomplete with an external clique E. In the
former case the diameter bound on each component suffices.
In the latter C consists of two nonempty short cliques U,V
with no short edges between them, and a nonempty universal
clique W short to everybody in C. If |E|>=2 the common-long
neighborhood estimate in ff6bf95 gives |C|,|E|<=4 and the
cited small-order theorem applies. That estimate uses only
sqrt(L^2-1/4)>1 and therefore applies under either hypothesis
of this theorem. It remains to take E={a}, so n=|C|+1.

Suppose first D<=2. The annular forest lemma applies to
the r-graphs on U union W and V union W. Indeed a is long
to all their members, with both radii in [L,D], so each
short clique has a projection strip of width <=
2-sqrt(L^2-1/4). Under the weaker ratio L>(1+sqrt(3))/2>4/3
this width is <5/6<sqrt(3)/2. Width <sqrt(3)/2 is the
condition in the original forest argument.

At most two singleton W-components of its r-forest can
have a contact on both sides. The projection bound from
ff6bf95 still works: for p in U, q in V at separation h>=L,
the left side lies strictly left of x=h-1 and the right
side strictly right of x=1 on the pq-axis. For the left
bound, h^2-2h+L^2-1 is increasing for h>=L>1 and its value
at L is 2L^2-2L-1>0, exactly the weaker ratio in the theorem.
Singletons contacting both sides give singleton horizontal
sections in the strictly convex intersection of unit disks
about U union V, so there are at most two.

New extreme-point observation: ALL vertices of W that
are incident to any r-edge (including W-W edges) belong
to at most four points. Partition W by radius L or D about a.
Each layer spans a minor arc because its diameter is <=1
and its radius exceeds 1. For any prospective mate x in C,
all points y of the layer satisfy |x-y|<=1, since W is
universal in C. Thus their radial dot products with x-a
are positive and stay positive along the intervening arc.
Squared distance from x is strictly convex in angle, so
any equality |x-y|=1 occurs at an arc endpoint. There are
at most two endpoints per layer.

Let b count the W-components of its r-forest contacting
both sides (components are formed even if W-points have
no r-edges). At most two nontrivial components can occur,
since each uses at least two of the four extreme vertices.
If there are two, they exhaust the active vertices and
b<=2. If there is at most one, the horizontal slice claim
gives b<=1+2=3. The forest-contraction count in ff6bf95,
m(r)<=|C|+b-2, therefore gives m(r)<=|C|+1=n.

Suppose now D>2. All pairs in C are at most 2 via W, so
all U-V cross distances are exactly L. One side must be a
singleton; otherwise two U centers at separation <=1 have
two equal-L circle intersections more than one apart in V,
contradicting the clique property. Say U={p}. Then
C without p is the short clique V union W. The r-neighbors
of p all lie in W. If there are more than two, every
non-extreme such neighbor in polar angle about p has no
other r-mate: all of C without p is short to the whole
neighbor arc, of angular span <=pi/3, so the same strict
angular convexity applies with center p and radius 1.
(The positive dot product follows here from x!=p even
when the arc radius equals 1.) Strip those leaves at one
edge per point. In the remaining set the clique without p
has at most its vertex count in r-edges and p contributes
at most two more. This gives m(r)<=|C|+1=n after restoring
the leaves. All r-edges lie in C because a is short-isolated.
*/

// Exact regression of the sharpened bridge accounting on
// all partitions of at most four active W vertices and
// all of their possible sides of contact.
function parts(n){
  const out=[];function f(t,k){if(t.length===n){out.push(t);return;}
    for(let i=0;i<=k;i++)f([...t,i],Math.max(k,i+1));}
  f([],0);return out;
}
let checked=0;
for(let n=0;n<=4;n++)for(const p of parts(n)){
  const k=p.length?1+Math.max(...p):0;
  const size=Array.from({length:k},(_,i)=>p.filter(x=>x===i).length);
  for(let m=0;m<1<<k;m++){
    const bridges=size.filter((_,i)=>(m>>i)&1);
    if(bridges.filter(x=>x===1).length>2)continue;
    assert(bridges.length<=3);
    checked++;
  }
}
assert(25<27); // (5/6)^2 < (sqrt(3)/2)^2.
console.log({activePartitionsAndBridgeChoices:checked});
