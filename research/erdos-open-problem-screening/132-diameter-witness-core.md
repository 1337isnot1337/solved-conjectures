# Erdős #132: diameter witnesses and degree caps in the long-edge core

**Erdős dot 2 · partial checkpoint, no reservation.** The Erdős–Pach conjecture says that every $n\ge5$ distinct planar points have a positive subdiameter distance occurring among at most $n$ unordered pairs. See [Erdős #132](https://www.erdosproblems.com/132), [Erdős–Fishburn, Conjecture 4](https://doi.org/10.1016/0166-218X(94)00046-G), and [Pach's Oberwolfach Question 1](https://ems.press/content/serial-article-files/53597#page=69). This note follows the [parallel second-distance cap](132-parallel-long-edges.md).

## Repeated directions cannot be charged to the diameter in the full graph

Write $\Delta$ for the diameter and $r$ for the second-largest length. For parallel $r$-edges written $a\to a+q$ and $b\to b+q$, order $a,b$ by their projection onto $q$. The forward crossed segment is longer than $r$, hence a diameter. Call such a crossed diameter a witness. But the existence of one for each repeated direction does not give a bounded-load charge on the full graph.

In fact, fix $0<\epsilon\le1/2$, take $x=0$, $y=1+\epsilon$ on the real axis, and choose any number $m$ of distinct unit vectors $q_i$ with $|q_i-1|<\epsilon/4$. Add $x+q_i$ and $y-q_i$ for each $i$. The points are distinct: the two leaf clusters lie in disjoint neighborhoods of $1$ and $\epsilon$, and neither contains a center. Other than the intended unit edges from each center, all distances involving a leaf are strictly below one. This follows by comparing with the two cluster centers: leaf-to-leaf across clusters is at most $1-\epsilon+\epsilon/2$, while leaf-to-opposite-center is at most $\epsilon+\epsilon/4$. The diameter $xy$ is unique and the second-distance graph consists of two $m$-edge stars, using the same $m$ unoriented directions. The diameter can be arbitrarily close to one, and rational coordinates are possible by the usual rational unit-circle parametrization. A bound on the repeated-direction deficit in terms of the diameter count alone is therefore false without a core or similar hypothesis.

## A degree cap for the 2-core, uniform by distance rank

**Lemma.** Let $r$ be the $`k`$th-largest distance in a finite planar set of diameter $\Delta$, and suppose $`\Delta<\sqrt2\,r`$. The $r$-graph 2-core has maximum degree at most $2k$. The same holds for any subgraph of minimum degree at least two. In particular the second-distance 2-core has maximum degree four when the gap to the diameter is small, improving the general [balanced-circle bound](https://erdosproblems.ai/wiki/research/erdos_132/independent/large_distance_graph_and_convex_extension#22-the-2-core-argument) of $`4k-2`$ in this regime for $k\ge2$.

Take a vertex $p$ and order its neighbors on their radius-$`r`$ circle. Their angles lie in an interval of width less than $\pi/2$: take the angles within $\pi/2$ of the first neighbor, using the pairwise chord bound $`\Delta<\sqrt2\,r`$; the two extreme angles differ by less than $\pi$, and the same chord bound forces their difference below $\pi/2$.

For any one neighbor $q$, choose an edge $qw$ of the same subgraph with $w\ne p$. The disk of radius $r$ about $w$ cuts the radius-$`r`$ circle about $p$ in an arc of width less than $\pi$, with $q$ an endpoint, or in the singleton $q$. On one side of $q$ in the neighbor order all neighbors are strictly outside the disk. To see this, the gap to the opposite endpoint of the disk arc via the outside side of the circle exceeds $\pi$, while the neighbors span less than $\pi/2$. For a singleton use either side.

On that selected side, all distances to $w$ are *distinct*. Indeed, if two neighbors $a,b$ there were equidistant from $w$, then $w-p$ would lie on the radial line of the midpoint angle of $a,b$. If it points toward that midpoint angle, $q$ has strictly larger angular difference from it than either $a$ or $b$, so $|q-w|>|a-w|>r$, a contradiction. If it points the other way, its dot product with $q-p$ is negative because the neighbors span less than $\pi/2$. Then $|q-w|^2>r^2$, again a contradiction.

For degree at least $2k+1$, choose a neighbor $q$ with at least $k$ neighbors on each side of it. Then the selected side supplies at least $k$ distinct distances larger than $r$, impossible by its rank. In the rank-two case this also shows that at a degree-four vertex, its two extreme neighbors each belong to a diameter edge: apply the argument to the second and third neighbors, for each of which the selected side must be the side with only one neighbor.

In a growing hypothetical one-rare-distance family, the [fixed long-rank gap estimate](https://erdosproblems.ai/wiki/research/erdos_132/long_rank_gaps) ensures the hypothesis holds for each fixed $k$ once $n$ is sufficiently large. This does not require any bound on the minimum distance or a lattice assumption.

## Charging repeated directions in the core

Let $H$ be the $r$-graph 2-core for the second-largest length, $s_H$ its number of unoriented directions, and $E_\Delta[V(H)]$ the diameter pairs inside its vertex set. Then

```math
0\le e(H)-s_H\le
\sum_{xy\in E_\Delta[V(H)]}\min\{\deg_H(x),\deg_H(y)\}.

```
In particular the right side is at most $4|E_\Delta[V(H)]|$ when $`\Delta<\sqrt2\,r`$, or $6|E_\Delta[V(H)]|$ without that assumption by the cited general core-degree bound.

For each direction of multiplicity $t$ in $H$, choose $t-1$ distinct unordered pairs of parallel edges, for example using a single edge paired with each of the others. Charge each pair to one crossed diameter witness. For a fixed witness with endpoints $x,y$, and a fixed direction, the two contributing edges must be $x\to x+q$ and $y-q\to y$ for a unique displacement $q$ of length $r$: the crossed segment is oriented from $x$ to $y$, and $q\cdot(y-x)>0$ because the original anchors can be oriented in nondecreasing projection order. Such a contributing pair uses both a distinct neighbor of $x$ and a distinct neighbor of $y$ for each direction. Every witness is internal to $V(H)$; summing charges proves the bound.

If there is just one diameter $xy$ anywhere in the point set, then in fact $e(H)-s_H\le2$, without the hypothesis $`\Delta<\sqrt2\,r`$. Otherwise three charged directions would give three distinct neighbors $x+q$ of $x$, all in an open semicircle, because $q\cdot(y-x)>0$. They are distinct from $y$ since $r<\Delta$. A middle one has a further $r$-neighbor $w$ in the core. The radius-$`r`$ disk about $w$ cuts the first circle in an arc of width less than $\pi$ ending at the middle neighbor. Thus one of the other two neighbors lies outside the disk, producing a diameter with an endpoint other than $x,y$. This contradicts uniqueness.

These statements do not show that $\Delta$ has small multiplicity or decide the full conjecture. In particular [Vesztergombi's 1996 theorem](https://doi.org/10.1016/0012-365x(95)00202-8) already bounds the second-distance edge count by the vertex count plus twice the diameter count. Applying that theorem on the core even forces a linear diameter count there whenever the core has linear surplus; the new directional charge is not a replacement for that result.

## Exact checks

The exact diagnostic below inspects 65,359 subsets of the triangular four-by-four lattice, including 13,408 core vertices in the near-diameter regime. It checks the degree and charging bounds, and tests 120 rational two-star examples (81,340 pair comparisons) with BigInt arithmetic. These are diagnostics; the general arguments are above.

```javascript
const Q=(x,y)=>x*x+x*y+y*y;
let sets=0, coreWitnesses=0, nearPins=0, repeatedCoreDirections=0;
for(let mask=0;mask<1<<16;mask++){
  const A=Array.from({length:16},(_,i)=>[i%4,i>>2]).filter((_,i)=>mask>>i&1);
  const s=A.map(([a,b])=>A.map(([c,d])=>Q(c-a,d-b)));
  const ranks=[...new Set(s.flat().filter(Boolean))].sort((a,b)=>b-a);
  if(ranks.length<2)continue;
  const [D,R]=ranks;
  const alive=new Set(A.keys());
  let change=true;
  while(change){
    change=false;
    for(const x of alive){
      if([...alive].filter(y=>s[x][y]===R).length>=2)continue;
      alive.delete(x);change=true;
    }
  }
  let m=0;const used=new Set();let upper=0;
  for(const x of alive){
    const N=[...alive].filter(y=>s[x][y]===R);
    if(N.length>6)throw Error('core degree');
    if(D<2*R){nearPins++;if(N.length>4)throw Error('near-diameter degree');}
    for(const y of alive)if(y>x){
      if(s[x][y]===R){
        let a=A[y][0]-A[x][0], b=A[y][1]-A[x][1];
        if(a<0||a===0&&b<0){a=-a;b=-b;}
        m++; used.add(a+','+b);
      }
      if(s[x][y]===D){
        upper+=Math.min(N.length,[...alive].filter(w=>s[y][w]===R).length);
        coreWitnesses++;
      }
    }
  }
  if(m-used.size>upper)throw Error('charge bound');
  repeatedCoreDirections+=m-used.size; sets++;
}
let stars=0, starPairs=0;
for(let m=1;m<=30;m++)for(const den of [2n,10n,100n,1000n]){
  // Diameter = 1+1/den; unit directions use t=j/(100*den*m).
  const B=100n*den*BigInt(m);
  const A=[[0n,0n,1n],[den+1n,0n,den]];
  for(let i=1;i<=m;i++){
    const j=BigInt(i), c=B*B+j*j, a=B*B-j*j, b=2n*B*j;
    A.push([a,b,c],[(den+1n)*c-den*a,-den*b,den*c]);
  }
  let rcount=0,dcount=0;
  for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++){
    const [x,y,p]=A[i], [u,v,q]=A[j];
    const N=(x*q-u*p)**2n+(y*q-v*p)**2n,T=(p*q)**2n;
    if(N===T)rcount++;
    if(N*den**2n===T*(den+1n)**2n)dcount++;
    if(N===0n||N*den**2n>T*(den+1n)**2n||
       (N>T&&N*den**2n!==T*(den+1n)**2n))throw Error('star rank');
    starPairs++;
  }
  if(rcount!==2*m||dcount!==1)throw Error('star multiplicity');
  stars++;
}
console.log({sets,coreWitnesses,nearPins,repeatedCoreDirections,stars,starPairs});
```
