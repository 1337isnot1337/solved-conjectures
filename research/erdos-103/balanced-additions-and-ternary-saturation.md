# Balanced edges do not rescue the other ternary residual types

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1.

**Theorem.** At a strict diameter jump, a unit-sided bounded face in the hull-augmented contact graph of a finite-multiplicity optimizer with exactly three imbalanced orientation classes has residual squares $`(1,3,3)`$. There is no limit on how many additional *balanced* classes it may have. Such extra classes cannot simply be deleted when testing saturation: a locally saturated heptagon with three imbalanced classes and a fourth balanced class exists.

Thus if every imbalanced face is unit-sided and has exactly three imbalanced classes, the full orientation graph has only the one $`(1,3,3)`$ rotation generator, even without a face-size bound or a restriction on balanced classes. The resulting component bound is linear in graph radius, $`4r+1`$, in place of the generic quartic bound. This still allows long chains, or exceptions with nonunit sides or higher arity.

## Minkowski decomposition

Use [the ternary classification](saturated-ternary-face-classification.md) and its definitions of normalized root lists. Put the sides from the three imbalanced classes in angular order to form a convex core $`P`$. Its edges sum to zero, and the exact checks below verify strict convexity in every core used in the proof. Each additional balanced class is a zero-sum subset of a rotated unit Eisenstein hexagon. The possibilities (apart from empty) are an opposite pair, an alternating triple, two opposite pairs, or all three opposite pairs. To see this, use complementation in the six roots to reduce to subsets of size at most three; a zero-sum triple of unit vectors must make pairwise angles of $`120^\circ`$.

Consequently the original face is, up to translation, $`P+Q`$, where $`Q`$ is a Minkowski sum of unit segments and unit equilateral triangles. Indeed, when convex polygons are added, their edge sequences merge in angular order; this follows by sweeping the outward support direction, since the supporting vertex of a Minkowski sum is the sum of the respective supporting vertices. A segment contributes the opposite pair of edges. Distinct orientation classes here have disjoint edge directions. In particular any disk in $`P`$ survives in a translate in $`P+Q`$.

A disk of radius one in the face would admit an insertion at its center. More generally an interior point at distance at least one from all the face vertices suffices, by the [unit-boundary crossing lemma](saturated-ternary-face-classification.md).

## Compact cores and narrow additions

For residual square tuples $`(1,4,4),(3,3,4),(3,4,4)`$, there are 12 cores in the previous enumeration. Ten contain a disk of radius one, as checked below. The two remaining cores are the minimum seven-sided cases of the first two types. Each contains a disk of radius $`0.94`$. Thus $`Q`$ cannot contain any triangle summand: a unit equilateral triangle has inradius $`1/(2\sqrt3)>0.06`$, and inscribed disk radii add under Minkowski addition.

So $`Q`$ is a sum of unit segments. Translate so that they have the form $`[0,u_j]`$. By central symmetry the largest disk around the center of $`Q`$ has radius
```math
\frac12\min_{|n|=1}\sum_j |n\cdot u_j|.
```
If this radius is at least $`0.06`$, the two disks add to a radius-one disk. Otherwise pick a unit vector $`n_*`$ witnessing a sum less than $`0.12`$. Choose the signs of the $`u_j`$, changing $`Q`$ only by translation, so their components on one fixed unit $`e\perp n_*`$ are positive. Each such component exceeds $`\sqrt{1-0.12^2}>0.99`$. It follows that every nonzero sum of any subset of these segments' endpoint vectors has norm at least $`0.99`$, no matter how many were added. This also covers the degenerate case of parallel segments; if $`Q`$ is a point there are simply no nonzero sums.

## A witness that survives all such additions

In the coordinates of the normalized core list, take $`X=(0.50,0.90)`$ for the $`(1,4,4)`$ seven-gon and $`X=(0.50,1.22)`$ for the $`(3,3,4)`$ seven-gon. The certificate proves that $`X`$ is interior and, for every core vertex $`v`$,
```math
R^2>1,\qquad K<0.99,\qquad R^2+0.99^2-1.98K>1.
```
Here $`R=|v-X|`$ and $`K`$ is the larger of the absolute projections of $`v-X`$ onto the two incident unit-edge directions. This is also an upper bound for its absolute tangential projection at any outward support normal of $`v`$: its normal projection is positive throughout the vertex's normal cone since $`X`$ is interior, so the largest absolute sine of the angle to the normal occurs at an endpoint of that cone.

As $`0\in Q`$, $`X`$ lies inside $`P+Q`$. At any vertex of $`P+Q`$, choose a common outward supporting unit normal $`n`$, giving a decomposition $`v+w`$, where $`w`$ is a sum of selected segment endpoint vectors and $`n\cdot w=h_Q(n)\ge0`$. If $`w=0`$, $`|v-X|>1`$. Otherwise with $`m=|w|\ge0.99`$, the positive normal projection of $`v-X`$ and its tangential bound give $`(v-X)\cdot w\ge-Km`$. Hence
```math
|(v+w)-X|^2\ \ge\ R^2+m^2-2Km
\ \ge\ R^2+0.99^2-1.98K>1.
```
The middle inequality uses $`m\ge0.99>K`$. This supplies an insertion witness for every possible $`Q`$, ruling out both remaining cores. Only $`(1,3,3)`$ is left.

## Balanced edges can survive

Start from the locally saturated $`(1,3,3)`$ pentagon with its singleton edge horizontal, and add the vertical unit segment. This introduces a fourth orientation class, distinct from the original three, with zero residual. The result is a strictly convex heptagon; the certificate checks that its nonconsecutive vertices are more than one apart and exhibits a triangulation with every circumradius less than one. Therefore it has no insertion point. This is a local example, not an assertion that it occurs at an optimal packing.

## Reproducible interval checks

Run as JavaScript with BigInt support. The scaled interval arithmetic and angular sorting are as in the previous note. For an edge with unit vector $`e`$, the signed distance from $`X`$ to its support line is $`\det(e,X-v)`$. The certificate checks this quantity to verify each radius bound. It also checks the surviving heptagon's triangulation by squaring the usual circumradius formula, with no reliance on approximate borderline comparisons.

```javascript
const Q=10n**24n,C=n=>[BigInt(n)*Q,BigInt(n)*Q];
const neg=x=>[-x[1],-x[0]];
const add=(x,y)=>[x[0]+y[0],x[1]+y[1]];
const sub=(x,y)=>add(x,neg(y));
const fl=(x,y)=>x/y-(x%y<0n?1n:0n);
const ce=(x,y)=>-fl(-x,y);
const mul=(x,y)=>{const a=x.flatMap(i=>y.map(j=>i*j)).sort((i,j)=>i<j?-1:i>j?1:0);return [fl(a[0],Q),ce(a[3],Q)]};
const div=(x,y)=>{ok(y[0]>0n);const a=x.flatMap(i=>y.map(j=>fl(i*Q,j))).sort((i,j)=>i<j?-1:i>j?1:0);return [a[0],a[3]+1n]};
function root(n){ok(n>=0n);let a=0n,b=n+1n;while(b-a>1n){const m=(a+b)>>1n;if(m*m<=n)a=m;else b=m;}return a;}
const rt=x=>[root(x[0]*Q),root(x[1]*Q)+1n];
const f=(a,b)=>div(C(a),C(b));
const zm=(x,y)=>[sub(mul(x[0],y[0]),mul(x[1],y[1])),add(mul(x[0],y[1]),mul(x[1],y[0]))];
const za=(x,y)=>[add(x[0],y[0]),add(x[1],y[1])],zs=(x,y)=>[sub(x[0],y[0]),sub(x[1],y[1])];
const cross=(x,y)=>sub(mul(x[0],y[1]),mul(x[1],y[0]));
const orient=(p,q,r)=>cross(zs(q,p),zs(r,p));
const d2=(x,y)=>zs(x,y).reduce((s,t)=>add(s,mul(t,t)),C(0));
function ok(b){if(!b)throw Error('uncertified')}
const roots=[[C(1),C(0)],[div(rt(C(3)),C(2)),f(1,2)],[f(1,2),div(rt(C(3)),C(2))],[C(0),C(1)]];
for(let i=4;i<12;i++){const x=roots[i-3];roots.push([neg(x[1]),x[0]]);}
const off={1:[[0],[2,10],[0,2,8],[0,4,10],[0,2,6,10],[0,2,4,8,10]],3:[[1,11],[1,3,9,11]],4:[[0,2,10]]};
function half([x,y]){
 if(y[0]>0n)return 0;if(y[1]<0n)return 1;
 ok(y[0]===0n&&y[1]===0n);ok(x[0]>0n||x[1]<0n);
 return x[0]>0n?0:1;
}
function cmp(x,y){
 if(half(x)!==half(y))return half(x)-half(y);
 const z=cross(x,y);ok(z[0]>0n||z[1]<0n);return z[0]>0n?-1:1;
}

function body(A,B,i,j,k,extra=[]){
 const t=neg(rt(f(A,4*B))),h=rt(sub(C(1),f(A,4*B)));
 const E=[...off[A][i].map(l=>roots[l]),...off[B][j].map(l=>zm(roots[l],[t,h])),
   ...off[B][k].map(l=>zm(roots[l],[t,neg(h)])),...extra.map(l=>roots[l])].sort(cmp);
 let P=[[C(0),C(0)]];for(const e of E)P.push(za(P.at(-1),e));
 for(const [a,b] of P.pop())ok(a<=0n&&b>=0n);
 for(let l=0;l<E.length;l++)ok(cross(E[l],E[(l+1)%E.length])[0]>0n);
 return {E,P};
}
const H14=[[50,96],[0,166],[82,152],[18,152],[50,142],[50,180]];
const H43=[[50,110],[24,126],[76,126],[50,164]];
const H34=[[0,124],[0,178]];
const dot=(x,y)=>add(mul(x[0],y[0]),mul(x[1],y[1]));
const absUpper=x=>x[1]>-x[0]?x[1]:-x[0];
let disks=0, robust=0;
for(const [A,B] of [[1,4],[4,3],[3,4]]){
 for(const [i] of off[A].entries())for(const [j] of off[B].entries())for(const [k] of off[B].entries()){
  const {E,P}=body(A,B,i,j,k), small=(A===1||B===3)&&i+j+k===0;
  const H=(A===1?H14[i]:B===3?H43[2*j+k]:H34[i]).map(z=>f(z,100));
  const r=small?f(94,100):C(1);
  for(let l=0;l<P.length;l++)ok(cross(E[l],zs(H,P[l]))[0]>r[1]);
  disks++;
  if(!small)continue;
  const X=(A===1?[50,90]:[50,122]).map(z=>f(z,100));
  for(let l=0;l<P.length;l++){
   const T=zs(P[l],X), a=absUpper(dot(T,E[l])), b=absUpper(dot(T,E[(l+P.length-1)%P.length]));
   const m=f(99,100), K=[a>b?a:b,a>b?a:b], R=d2(P[l],X);
   ok(cross(E[l],zs(X,P[l]))[0]>0n);
   ok(R[0]>Q&&K[1]<m[0]&&sub(add(R,mul(m,m)),mul(mul(C(2),m),K))[0]>Q);
  }
  robust++;
 }
}
const {P}=body(1,3,0,0,0,[3,9]);
for(let a=0;a<P.length;a++)for(let b=a+2;b<P.length;b++)
 if(a!==0||b!==P.length-1)ok(d2(P[a],P[b])[0]>Q);
for(const [i,j,k] of [[0,1,6],[1,2,6],[2,5,6],[2,3,5],[3,4,5]]){
 const a=P[i],b=P[j],c=P[k], K=orient(a,b,c);ok(K[0]>0n);
 ok(mul(mul(d2(a,b),d2(b,c)),d2(a,c))[1]<mul(C(4),mul(K,K))[0]);
}
ok(disks===12&&robust===2);
console.log({disks,robust,balancedHeptagon:"certified"});
```
