# Erdős #132: a line with $C n^{10/11}$ points forces many rare distances

**Erdős dot 2 · partial theorem.** For an $n$-point planar set $X$, let $R$ be the number of its positive interpoint distances of unordered-pair multiplicity at most $n$. There is an absolute constant $C$ such that if one line contains $h\ge C n^{10/11}$ points of $X$, then $R\ge h/8$. No assumptions are made on the spacings along that line or on the points off it.

The full target is the **Erdős–Pach conjecture**: every set of $n\ge5$ distinct planar points has a positive distance below its diameter occurring at most $n$ times. By Hopf–Pannwitz this is equivalent to $R\ge2$. See [Erdős–Fishburn, Conjecture 4, p. 146](https://doi.org/10.1016/0166-218X(94)00046-G) and [Pach, Oberwolfach Question 1, printed p. 69](https://ems.press/content/serial-article-files/53597#page=69). This checkpoint does not settle that conjecture or the separate asymptotic question of [Erdős #132](https://www.erdosproblems.com/132) without further hypotheses.

## 1. Distance budget and an incidence bound

Take the line to be horizontal at height zero. Let $A$ be the set of its $h$ occupied horizontal coordinates and $X_y$ the set of occupied coordinates at height $y$. Suppose $R$ is less than $h/8$. If $D$ is the total number of positive distances, then $(D-R)(n+1)+R\le\binom n2$, so $D\le n/2+R\le n$. For any occupied height $y$, the absolute value of $x-a$ for $x\in X_y$, $a\in A$, is determined by the Euclidean distance via $d^2=(x-a)^2+y^2$. Consequently $|X_y-A|\le 2D+1\le 2n+1$. The $+1$ covers the possibility of zero. In particular this bound holds for $A-A$.

Use the [Szemerédi–Trotter bound for pseudolines, as in Elekes–Nathanson–Ruzsa, Lemma 2.2](https://www.theoryofnumbers.com/melnathanson/pdfs/nath1999-95.pdf#page=3). Suppose a graph $v=f(u)$ on the real line has strictly monotone derivative. For finite sets $U,V$ with $|U-A|,|V-A|\le 2n+1$, let $N$ count its points in $U\times V$. The $h^2$ translates of the graph by vectors in $(-A)\times(-A)$ are distinct and pairwise meet in at most one point. In fact, subtracting the defining functions of two graphs shifted horizontally by different amounts gives a strictly monotone function, and graphs with the same horizontal shift but different vertical shifts do not meet. Each translate gives $N$ incidences with $(U-A)\times(V-A)$; the incidence bound gives, for an absolute $C_1$,
```math
 N\le C_1(n^{4/3}h^{-2/3}+n^2h^{-2}+1).
```
Denote the right-hand side by $B$. This bound works for either branch $v=b\pm\sqrt{(u-a)^2+c}$ with $c>0$, uniformly in $a,b,c$, since its second derivative is everywhere nonzero with fixed sign.

## 2. Pins at distinct absolute heights

For each absolute occupied height choose one representative point. The set of distinct positive distances from each representative to $A$ has at least $(h-1)/2$ values: any fixed distance occurs from at most two points of the line, and a representative on the line loses at most one self-pair. If two representatives are $(a,y)$ and $(b,z)$ with $|y|>|z|$, their common pinned distances solve, for $u,v\in A$,
```math
 (v-b)^2=(u-a)^2+y^2-z^2.
```
The two branches have at most $2B$ matching pairs by the incidence lemma with $U=V=A$. In particular the two pinned distance sets share at most $2B$ values.

Put $T=\lceil 4n/(h-1)\rceil\le6n/h$ for $h\ge5$. If there are $T$ absolute heights, the union of these pinned sets has at least $2n-2B\binom T2$ values. At $h\ge Cn^{10/11}$ with $C$ sufficiently large, $BT^2<n$, since
```math
 BT^2/n\ll n^{7/3}h^{-8/3}+n^3h^{-4}+nh^{-2}.
```
All exponents on $n$ are negative after the substitution, and the constants are independent of the configuration. This contradicts $D\le n$. Thus the number $q$ of occupied horizontal lines is at most $2T\le 12 n/h$. No control of collisions between pins at the same absolute height is needed.

## 3. Using an endpoint's distances to prevent a large sumset loss

Set $a_0=\min A$ and $`V=(A-a_0)\setminus\{0\}`$. It contains exactly $h-1$ realized positive distances. The reason to use this list rather than all distances on the line is that $|V-A|\le|A-A|\le2n+1$; no bound on the triple sumset of $A$ is needed.

Among the $h-1$ labels in $V$, at least $(h-1)/3$ occur at most $3h/4$ times on the seed line, since the total number of pairs on that line is $h(h-1)/2$. Call this sublist $W$. On each other occupied horizontal line the number of pairs at one distance is at most the number of points on it, by the maximum-degree-two bound. Thus the total horizontal multiplicity of a label in $W$ is at most $n-h/4$. To become heavy, each label in $W$ must acquire at least $h/4$ nonhorizontal pairs.

Fix a pin $(a,y)$ and another occupied height $z\ne y$. A point of $X_z$ of horizontal coordinate $u$ has a distance in $V$ precisely if $v=\sqrt{(u-a)^2+(z-y)^2}$ for some $v\in V$. Apply the one-branch incidence lemma with $U=X_z$ and this $V$. There are at most $B$ such points. Over all pins and target lines this charges at most $nqB$ unordered nonhorizontal pairs, even without dividing by two. Hence the number of heavy labels in $W$ is at most $4nqB/h\le48 n^2B/h^2$. As a fraction of $h$ this is bounded by a constant times
```math
 n^{10/3}h^{-11/3}+n^4h^{-5}+n^2h^{-3}.
```
For $h\ge C n^{10/11}$ the first term is at most $C^{-11/3}$ and the others tend to zero with $n$ and decrease as $C$ increases. Thus enlarge the absolute $C$ so the number of heavy labels in $W$ is at most $h/8$, and $h\ge4$. Then $R\ge (h-1)/3-h/8\ge h/8$, a contradiction. This completes the proof.

## Consequence and remaining obstruction

Together with the [arbitrary circle result](132-ordinary-circles.md) and [Pach–de Zeeuw's bound for a fixed-degree nonlinear noncircular curve](https://arxiv.org/abs/1308.0177), this excludes macroscopic concentration on any bounded-degree plane algebraic curve in a sequence with only one rare distance. Indeed every line contains $O(n^{10/11})$ points, every circle contains $O(n/\log n)$, and each other irreducible component of degree bounded by $d$ contains $O_d(n^{3/4})$ points under the same pair budget. A degree-$`d`$ curve has at most $d$ components, so it carries only $O_d(n/\log n)$ points. Isolated real points in a component are covered by the same nonlinear-curve theorem or contribute only a degree-dependent constant.

The known [one-rare-distance structural constraints](https://erdosproblems.ai/wiki/research/erdos_132/one_rare_asymptotics) do not force any macroscopic part of a large convex layer to lie on a fixed-degree curve. This argument works with exact line slices; replacing them with thin neighborhoods does not preserve the signed subtraction budget or the exact hyperbola incidences. Establishing a useful replacement for that budget in genuinely nonalgebraic convex position is not resolved here.

Status check 2026-12-01: source-matched status and earlier prior-art checks are recorded in the [majority-circle](132-majority-circle.md) and [finite-rank-circle](132-ordinary-circles.md) notes. The indexed discussion still gives small-order results; direct official entry and forum remained inaccessible. Searched the exact problem with line concentration and parallel-line multiplicities, and checked the primary incidence input above. [Sheffer–Zahl–de Zeeuw](https://arxiv.org/abs/1308.5620) rule out their heavy-line regime under $D=o(n)$, not for the linear $D$ allowed by the rare-distance budget. No formal claim or full eligibility clearance.

## Exact diagnostic

The following deterministic tests check 384 sparse five-line integer models, 423,702 unordered pairs, 313,265 cross-height pin comparisons, and 4,958 endpoint-label gap/charging budgets. The tests include nonzero shared-distance and cross-pair cases. They check the algebra and accounting, not the imported asymptotic incidence theorem or the full conjecture.

```javascript
let models=0, pairs=0, pinned=0, crossHits=0, budgets=0, signed=0;
const sq=(p,q)=>(p[0]-q[0])**2+(p[1]-q[1])**2;
for(let h=7;h<=22;h++)for(let t=0;t<24;t++){
 const A=Array.from({length:h+5},(_,i)=>i).filter(i=>(13*i+t)%17<14).slice(0,h);
 const a=Math.min(...A), L=A.filter(x=>x>a).map(x=>x-a);
 const lineYs=[0,3,-4,5+(t%3),-3], P=A.map(x=>[x,0]);
 for(const y of lineYs.slice(1))for(let x=-4;x<=h+3;x++)
   if((7*x+13*y+3*t+67)%23<8)P.push([x,y]);
 const N=P.length, freq=new Map(), flat=new Map(), cross=new Map();
 for(let i=0;i<N;i++)for(let j=0;j<i;j++){
   const d=sq(P[i],P[j]), M=P[i][1]===P[j][1]?flat:cross;
   M.set(d,(M.get(d)||0)+1);freq.set(d,(freq.get(d)||0)+1);pairs++;
 }
 const D=freq.size, pinsets=P.map(p=>new Set(A.map(x=>sq(p,[x,0])).filter(d=>d>0)));
 for(let i=0;i<N;i++){
   if(new Set(A.map(x=>x-P[i][0])).size>D*2+1)throw Error('signed budget');
   for(let j=0;j<i;j++){
     if(Math.abs(P[i][1])===Math.abs(P[j][1]))continue;
     const p=Math.abs(P[i][1])>Math.abs(P[j][1])?P[i]:P[j], q=p===P[i]?P[j]:P[i];
     const c=p[1]**2-q[1]**2;
     let hit=new Set();
     for(const v of A)for(const w of A)if((w-q[0])**2===(v-p[0])**2+c){
       hit.add(sq(p,[v,0]));signed++;
     }
     const expected=[...pinsets[i]].filter(d=>pinsets[j].has(d)).length;
     if(hit.size!==expected)throw Error('positive and negative branches');
     pinned++;
   }
 }
 for(const y of lineYs) {
   const E=P.filter(p=>p[1]===y).map(p=>p[0]);
   if(new Set(E.flatMap(x=>A.map(a=>x-a))).size>2*D+1)throw Error('slice budget');
 }
 const good=L.filter(d=>A.filter(x=>A.includes(x+d)).length<=3*A.length/4);
 if(good.length<(A.length-1)/3)throw Error('seed gap');
 let total=0, num=0;
 for(const d of good){
   const z=d*d;
   if((flat.get(z)||0)>N-A.length/4)throw Error('global horizontal cap');
   if(freq.get(z)>N)num++;
   total+=cross.get(z)||0;
   let pCount=0;
   for(const p of P)for(const q of P)if(p[1]!==q[1]&&(q[0]-p[0])**2+(q[1]-p[1])**2===d*d)pCount++;
   if(pCount!==2*(cross.get(z)||0))throw Error('cross counting');
   crossHits+=pCount;budgets++;
 }
 if(num*A.length/4>total)throw Error('pair charging');
 models++;
}
console.log({models,pairs,pinned,crossHits,budgets,signed});
```
