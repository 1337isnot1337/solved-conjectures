# Saturated three-class unit faces are pentagons or heptagons

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. The statement is local and applies at strict diameter jumps.

**Theorem.** At a strict jump, in the hull-augmented contact graph of a finite-multiplicity optimizer, suppose a bounded face has only unit sides and exactly three orientation classes modulo 60 degrees, all of them imbalanced. Then there are only two possible face shapes up to isometry: one pentagon and one heptagon. The residual squares are (1,3,3) in both cases. For the pentagon the length-one residual is a single edge; for the heptagon it is three edges, not including any antipodal pair. Each length-square-three residual is a pair of edges making an angle of 60 degrees. This rules out the other three residual types for these faces, without assuming a bound on the face length.

The qualifier “exactly three orientation classes, all imbalanced” matters. We do not rule out extra classes with zero residual, or faces with four or more imbalanced classes.

## Saturation is a local test for a unit boundary

Write $`D=f(n)`$. At a strict jump $`f(n+1)>D`$ there is no point that can be added to the set while maintaining separation one and diameter at most $`D`$. Let $`X`$ lie inside a face with only unit sides and be at distance at least one from each of its vertices. For any optimizer site $`Y`$ outside the face, the segment $`XY`$ crosses a boundary edge at some $`Z`$. Use the nearest endpoint $`A`$ of this edge, so $`|Z-A|\le 1/2`$. Both $`|X-Z|`$ and $`|Y-Z|`$ are at least $`1-|Z-A|`$, hence $`|X-Y|\ge1`$. There are no other sites on the interiors of the unit sides or in the face. Adding $`X`$ keeps the diameter because $`X`$ belongs to the original convex hull. Thus even a witness at distance *exactly* one from several face vertices excludes that face. Also any unit chord between nonconsecutive vertices excludes a purported strictly convex face: it would already be an edge of the graph.

## Exhaustive reduction and certification

By the [residual lemma](ternary-face-imbalance-arithmetic.md), the four possible pairs of squared lengths (singleton, repeated) are $`(1,3),(1,4),(4,3),(3,4)`$. Rotate so that the singleton residual is positive real. If its square is $`A`$ and the other two have square $`B`$, the repeated residuals point in directions $`\pm\beta`$, with $`\cos\beta=-\sqrt{A/(4B)}`$ and $`\sin\beta>0`$. Each subset of unit vectors producing a residual must then be one of the following. Entries are integer multiples of 30 degrees, measured from that residual's own direction, and are given in index order (starting at zero):
- Square 1: (0), (2,10), (0,2,8), (0,4,10), (0,2,6,10), (0,2,4,8,10).
- Square 3: (1,11), (1,3,9,11).
- Square 4: (0,2,10).

This is the six-root subset enumeration: for squares 1 and 4 choose from the even angles, for square 3 from the odd angles. In testing whether a subset has the required sum, the components are integers or half-integers times $`1`$ or $`\sqrt3`$. In each of the resulting 36 cases the counterclockwise edge order is determined, since a strictly convex face has increasing edge directions. Start its vertex list at the origin just before the edge with smallest angle in $`[0,2\pi)`$.

The certificate below finds 30 cases with a strict insertion witness. The witnesses are rational and the tests for squared distance and membership are rigorous interval tests. The case $`(A,B,i,j,k)=(1,3,1,0,0)`$ has a chord: its first and last edges have directions $`+60^\circ,-60^\circ`$, so the vertices just after the first edge and just before the last edge are $`(1/2,\sqrt3/2)`$ and $`(-1/2,\sqrt3/2)`$.

The two equality witnesses have $`A=1, B=3, i=0, j+k=1`$, and are mirror images. Consider $`j=0,k=1`$. Put $`\zeta=e^{i\pi/3}`$, $`u=e^{i(\beta-\pi/6)}`$. In increasing angle order the seven unit sides are
```math
1,\ u,\ u\zeta,\ \bar u\zeta^4,\ \bar u\zeta^5,\ \bar u,\ \bar u\zeta.
```
Set $`X=-\bar u`$. Closure around the four consecutive $`\bar u`$-edges shows that vertices numbered $`3,4,5,6,0`$, relative to $`X`$, are $`\bar u\zeta^2,\bar u\zeta^3,\bar u\zeta^4,\bar u\zeta^5,\bar u`$, respectively. Thus they are five consecutive vertices of a regular unit-radius hexagon and $`X`$ is interior to their convex hull. Its squared distances to the two remaining vertices are $`2+2\Re u`$ and $`(1+2\Re u)^2`$, both strictly bigger than one since $`\beta-\pi/6<\pi/2`$. This is an exact witness, not a numerical borderline case.

For the three remaining cases, all have $`A=1,B=3,j=k=0`$ and $`i=0,2,3`$. Respectively these yield a pentagon and two reflected heptagons. To check whether there is any further local obstruction from inserting a point, the certificate triangulates these polygons with every triangle circumradius strictly less than one. Indeed for any $`X`$ in such a triangle, with barycentric coordinates $`\lambda_i`$, circumcenter $`O`$ and circumradius $`r`$, the weighted average of $`|X-V_i|^2`$ is $`r^2-|X-O|^2<1`$; thus at least one vertex rules out insertion. This does not establish that either polygon occurs at a global optimizer.

## Exact interval certificate

Run the following as JavaScript with BigInt support. Each interval has endpoints given by integers divided by $`10^{24}`$; arithmetic rounds outward and the square-root endpoints use integer bisection. The certificate checks only strict inequalities except for the separate exact chord and exact equality cases above. Expected counts: 30 strict insertions, two equality insertions, one chord and three locally saturated polygons.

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
const W13=[
  [null,'eq','eq',[50,106]], [null,[-41,150],[41,150],[0,158]],
  [null,[27,126],[129,126],[95,155]], [null,[-29,126],[73,126],[5,155]],
  [[50,147],[15,140],[85,140],[50,155]], [[50,162],[8,160],[92,160],[50,193]]
];
const W14=[[50,90],[0,163],[78,153],[22,153],[50,146],[50,180]];
const W43=[[50,122],[29,122],[71,122],[50,161]];
const W34=[[0,119],[0,179]];
const T=[
  [[0,2,4],[0,1,2],[2,3,4]],
  [[0,1,5],[1,2,5],[2,4,5],[2,3,4]],
  [[0,1,6],[1,2,6],[2,5,6],[2,3,5],[3,4,5]],
  [[0,2,6],[0,1,2],[2,3,6],[3,5,6],[3,4,5]]
];
function half([x,y]){
 if(y[0]>0n)return 0;if(y[1]<0n)return 1;
 ok(y[0]===0n&&y[1]===0n);ok(x[0]>0n||x[1]<0n);
 return x[0]>0n?0:1;
}
function cmp(x,y){
 if(half(x)!==half(y))return half(x)-half(y);
 const z=cross(x,y);ok(z[0]>0n||z[1]<0n);return z[0]>0n?-1:1;
}
const tally={strict:0,equality:0,chord:0,covered:0};
for(const [A,B] of [[1,3],[1,4],[4,3],[3,4]]){
 const t=neg(rt(f(A,4*B))),h=rt(sub(C(1),f(A,4*B)));
 for(const [i,U] of off[A].entries())for(const [j,V] of off[B].entries())for(const [k,W] of off[B].entries()){
  const E=[...U.map(l=>roots[l]),...V.map(l=>zm(roots[l],[t,h])),...W.map(l=>zm(roots[l],[t,neg(h)]))].sort(cmp);
  let P=[[C(0),C(0)]];for(const e of E)P.push(za(P.at(-1),e));
  for(const [a,b] of P.pop())ok(a<=0n&&b>=0n);
  for(let l=0;l<E.length;l++)ok(cross(E[l],E[(l+1)%E.length])[0]>0n);
  if(A===1&&B===3&&i===1&&j===0&&k===0){tally.chord++;continue;}
  for(let l=0;l<P.length;l++)for(let m=l+2;m<P.length;m++)
   if(l!==0||m!==P.length-1)ok(d2(P[l],P[m])[0]>Q);
  const w=A===1?(B===3?W13[i][2*j+k]:W14[i]):B===3?W43[2*j+k]:W34[i];
  if(w==='eq'){tally.equality++;continue;}
  if(w){
   const X=w.map(z=>f(z,100));for(let l=0;l<P.length;l++){ok(d2(X,P[l])[0]>Q);ok(orient(P[l],P[(l+1)%P.length],X)[0]>0n);}
   tally.strict++;continue;
  }
  function cert(l,r){if(r-l<=1)return 0;
   const candidates=T[i].filter(([a,c,b])=>l===a&&r===b);ok(candidates.length===1);
   const [a,c,b]=candidates[0].map(n=>P[n]);
   const K=orient(a,c,b);ok(K[0]>0n);
   const lhs=mul(mul(d2(a,c),d2(c,b)),d2(a,b)),rhs=mul(C(4),mul(K,K));
   ok(lhs[1]<rhs[0]);const m=candidates[0][1];ok(l<m&&m<r);
   return 1+cert(l,m)+cert(m,r);
  }
  ok(cert(0,P.length-1)===P.length-2);tally.covered++;
 }
}
ok(tally.strict===30&&tally.equality===2&&tally.chord===1&&tally.covered===3);
console.log(tally);
```

## Consequence for the orientation graph

Wherever imbalance is carried entirely through faces of the theorem, the orientation graph uses only one fixed rotation generator modulo 60 degrees, even when the number of sides of those faces is not bounded in advance. If these faces account for *all* the imbalanced faces, a component of graph radius $`r`$ has at most $`4r+1`$ orientation classes. The existing imbalanced-hull count then gives $`\sum_j (1+r_j)\gg\sqrt D`$ over components meeting the hull (and $`\gg D`$ for an all-unit hull). This still permits long chains. The classification gives no bound for exceptional faces, and does not resolve the conjecture.
