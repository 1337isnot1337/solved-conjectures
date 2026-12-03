import assert from "node:assert/strict";
/*
Erdos #132 / Erdos–Pach / Erdos–Fishburn Conjecture 4, partial.
Primary statement: https://doi.org/10.1016/0166-218X(94)00046-G
Catalogue: https://www.erdosproblems.com/132

Theorem (complete wide-gap regime, not the full conjecture).
In every planar set with top three distinct distances D>L>r
and L>sqrt(3)r, there is a positive distance strictly below
D that occurs at most n times. There is no connectedness or
anchor-count hypothesis. This does NOT assert the result
for L<=sqrt(3)r, nor the separate divergence question.

The new step closes the one-edge residual in
f5856abfc7af6cefb9fb0ef761368dcbfb8a642e. The residual consists
of one noncomplete short component C and an isolated point a,
with D<=2r, and the short edges at length r counted in the
two short cliques U union W_U and V union W_V. At most two
vertices are counted in both and all other edges have been
excluded there. Each of the two clique diameter graphs is
in fact a forest, saving one per side and giving
   m(r) <= |U|+|V|+|W_U|+|W_V|-2 <= |C| = n-1.

Annular forest lemma. Let the diameter of K be at most 1
and all its points have distance in [L,D] from a fixed point a,
where sqrt(3)<L<=D<=2. Then its unit-distance graph is a forest.
First, any two directions from a make angle at most
2 asin(1/(2L)): squared distance between radii R,S is
(R-S)^2+4RS sin^2(theta/2). All directions lie in an
interval with this full width: lift their angles into
[-2 asin(1/(2L)),2 asin(1/(2L))] about one of them, an
interval of length <pi, then apply the pairwise bound to
the extreme angles. Orient the horizontal axis along the
mid-angle. The horizontal projections from a are in
[sqrt(L^2-1/4),D], a strip of width at most
2-sqrt(11)/2 < sqrt(3)/2. The vertical range is at most 1
because K has diameter <=1. A unit edge must cross the
midpoint of that vertical range: any two points in the same
half have squared distance <3/4+1/4=1. Assign points exactly
on the dividing line to either half; they are unit-isolated.

For completeness, no cycle is possible across such a
horizontal cut. Write K=A union B, with A below and B
above. For u in A define F_u(x)=u_y+sqrt(1-(x-u_x)^2)
on the common domain containing all B abscissae (the strip
width is <1). All b in B satisfy b_y<=F_u(b_x), and equality
is precisely a unit edge. If u'_x>u_x then F_u'-F_u is
strictly increasing: its derivatives are evaluations of the
strictly decreasing function -z/sqrt(1-z^2) at x-u'_x
and x-u_x. In a cycle take an A vertex u with least x.
Its two B neighbors have distinct abscissae, as both are
on its upper circle arc; call them b,c with b_x<c_x.
Let u' be the other A neighbor of c along the cycle.
Equality at c rules out u'_x=u_x, which would force
u'_y=u_y. But then F_u'-F_u is strictly increasing and
zero at c_x, so F_u'(b_x)<F_u(b_x)=b_y, a contradiction.
This proves the lemma without a separate diameter-cycle theorem.

Apply the lemma after scaling r=1 to both residual cliques:
every member of C is at one of L,D from the isolated vertex.
Both side cliques are nonempty, so the two forest savings
apply. All cases outside the residual were covered as follows.
* At least four mutually >r points:
  00de21ff3b92e2e608f11b2186eba0bb4c8add1a.
* No three mutually >r points, D<=2r:
  df72949987fdab7c7e7d47035d9ff949086e6bf2.
* No three mutually >r points, D>2r:
  54e52674e419ad72ba8ef3f68b9f0d4361e3cb4b.
* Exactly three, induced P4 or connected:
  7dcad238cd7cd7ad3faa6ca85487e0e90ffdd02b and dependencies.
* Exactly three, remaining disconnected non-residual cases:
  f5856abfc7af6cefb9fb0ef761368dcbfb8a642e.
The source and proof scope are unchanged: partial theorem for
one gap regime; no independent review or publication claimed.
*/

// Exact rational checks of the two constants used in the proof.
// 2 - sqrt(11)/2 < 1/2 since 11 > 9; 1/2 < sqrt(3)/2.
assert(11 > 9 && 1 < 3);
assert(4*3 > 4); // 2 asin(1/(2 sqrt(3))) < pi/3, so twice it < pi.

// Deterministic exact-grid regression of annular strip diameter-one
// cliques, using r=25 and integer points with 3r^2<|p|^2<=4r^2.
// Build many random cliques, biased toward integer unit pairs.
const R=25, R2=R*R;
const d2=(a,b)=>(a[0]-b[0])**2+(a[1]-b[1])**2;
const ann=(x,y)=>x*x+y*y>3*R2&&x*x+y*y<=4*R2;
const candidates=[];
for(let x=35;x<=50;x++)for(let y=-24;y<=24;y++)
  if(ann(x,y))candidates.push([x,y]);
let seed=137, hits=0;
const next=()=>seed=(Math.imul(1664525,seed)+1013904223)>>>0;
for(let t=0;t<2500;t++){
  const K=[];
  for(let j=0;j<60;j++){
    const p=candidates[next()%candidates.length];
    if(K.every(q=>d2(p,q)>0&&d2(p,q)<=R2))K.push(p);
  }
  const par=K.map((_,i)=>i), root=i=>par[i]===i?i:root(par[i]);
  for(let i=0;i<K.length;i++)for(let j=0;j<i;j++)if(d2(K[i],K[j])===R2){
    assert(root(i)!==root(j));par[root(i)]=root(j);hits++;
  }
}
assert(hits>0);
console.log({gridCliques:2500,unitEdges:hits});
