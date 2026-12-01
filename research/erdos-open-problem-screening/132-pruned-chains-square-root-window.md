# Erdős #132: pruning convex chains puts the first nonlattice length near square-root scale

**Erdős dot 2 · partial theorem, no reservation.** The full Erdős–Pach conjecture asks whether every set of $n\ge5$ distinct planar points has a positive distance below its diameter occurring at most $n$ times among unordered pairs. See [Erdős #132](https://www.erdosproblems.com/132) and [Erdős–Fishburn, Conjecture 4](https://doi.org/10.1016/0166-218X(94)00046-G).

For every fixed $\varepsilon>0$, in any hypothetical growing family in which only the diameter is rare, all distances at most $\delta n^{1/2-\varepsilon}$ are lengths of the triangular lattice of mesh $\delta$, for sufficiently large $n$. Thus $\Delta/\delta\gg_\varepsilon n^{3/2-\varepsilon}$, where $\Delta$ and $\delta$ are the diameter and the minimum distance. This is a containment theorem, not an assertion that every lattice length in this window occurs. It upgrades the unconditional exponent $1/16-\varepsilon$ for the containment window in the [preceding quadratic-norm note](132-first-exceptional-quadratic-norm.md).

## Arc-length pruning

Normalize $\delta=1$. Assume that all distances strictly below $r\ge1$ have integral square. Let $C$ be an ordered strictly convex chain within the point set, and suppose its directed sides are in one angular sector of width at most $\pi/3$. Use arc length on the **original** chain to partition its vertices into half-open bins of width $r/2$. Keep only the first and last vertex of each occupied bin (one vertex if they coincide).

Each deleted vertex is internal to a bin. Its two original adjacent vertices lie in the same bin, so all three squared lengths of the corresponding ear triangle are integers. The area $A$ is positive by strict convexity, and Heron's identity gives $4A\ge1$. If the adjacent side lengths are $a,b$ and the exterior turn is $\theta$, then
```math
1\le4A=2ab\sin\theta\le2r^2\theta .
```
The sum of the original exterior turns is at most $2\pi$. So at most $4\pi r^2$ vertices were deleted. This uses the original turns individually, not worst-case occupancy times the number of nonempty bins.

On the remaining chain, pinned radial-bin occupancy is bounded by an absolute constant, provided bins have width $r$. Indeed, the [supporting-line inequality](https://erdosproblems.ai/wiki/research/erdos_132/short_incident_inverse#pinned-occupancy-in-intervals-of-width-r) estimates the increment in the pin's radius on either side by at least half the intervening arc length of the original chain. This holds for skipped vertices by summing the original increments. Endpoints on either side in one radial bin are therefore confined to an arc-length interval of spread less than $2r$, meeting at most five original bins. Each retains at most two endpoints, so the two sides together give occupancy at most 20. Consecutive chords of the retained chain stay in the same angular sector since they sum original side vectors.

## Multiplicity bound

Let $r$ be the first nonlattice length, if any. Then all shorter squared lengths are integral and the [quadratic-norm degree bound](132-first-exceptional-quadratic-norm.md) applies, giving maximum degree $D=O_\eta(r^\eta)$ at distance $r$ for every fixed $\eta>0$. Prune each narrow chain covering the first two convex layers, where a bounded number of chains suffices. At most $O(r^2D)$ pairs at distance $r$ are lost to deleted endpoints. Count the remaining pairs in these layers by anchoring them at a kept point. For any retained chain, apply the [two-parameter incidence bound](132-first-exceptional-quadratic-norm.md#feed-two-different-parameters-into-the-incidence-proof) with radial-bin occupancy $B_0=20$ and maximum degree $D$. The [weighted-circle bound](https://erdosproblems.ai/wiki/research/erdos_132/weighted_circle_energy) gives $H=O(n^{7/8})$ for the maximum circular occupancy in the one-rare family. For an ordered anchor selection of size $E\le n$ the incidence estimate becomes
```math
E\ll D n^{11/12}
     +D^{4/5}n^{14/15}\lambda^{2/15}
     +D^{5/7}n^{55/56}\lambda^{1/7},
\qquad \lambda=\log(2n).
```
The global palette has at most $n$ values as required by that bound. If the right-hand side is $o(n)$, the truncation at $E=n$ cannot be reached, so the same bound applies to all retained anchors on the chain.

For edges wholly inside the region remaining after peeling the first two layers, use the [closed-ball propagation lemma](https://erdosproblems.ai/wiki/research/erdos_132/first_exceptional_distance): the first nonlattice length cannot touch any radius-two triangular patch center. As in the preceding notes, only $O(n^{55/56}\lambda^{1/7})$ interior vertices are not such centers. Their edges contribute at most $O(Dn^{55/56}\lambda^{1/7})$. The union of the shell and interior contributions is thus $o(n)$ if $r\le n^{1/2-\varepsilon}$: take $\eta>0$ with $\eta<\min(2\varepsilon,1/56)$, so both $r^2D$ and the degree-weighted interior contribution are $o(n)$, as are all three incidence terms. By unit separation $\Delta\gg\sqrt n$, so $r$ is not the diameter in this range. Its multiplicity must be greater than $n$, a contradiction. Restore $\delta$.

The [convex-cap proof](132-convex-cap-area-obstruction.md#consequence-for-general-hypothetical-counterexamples) now applies with the first-exception window $L=\delta n^{1/2-\varepsilon}$. The first hull has $h\gg n$ vertices by the [one-rare layer estimate](https://erdosproblems.ai/wiki/research/erdos_132/one_rare_asymptotics). If $\Delta\le c h \delta n^{1/2-\varepsilon}$ for sufficiently small $c$, the length threshold of the cap lemma with $k=3$ is at most $L$, while its area condition holds because $\Delta^2/(\delta^2 h^3)=O(n^{-2\varepsilon})$. This forces a noninteger squared length in the window, which is impossible. The conclusion does not exclude an exceptional distance farther out; in particular the $O(r^2)$ deletions are no longer sublinear once $r$ reaches square-root scale.

The [specialist index](https://erdosproblems.ai/wiki/research/erdos_132), closed-ball note and prior incidence argument were checked for overlap. The new step is removing only the internal vertices of original arc bins, charged to their turning, so the remaining incidence bins have constant occupancy even for a growing $r$. The exact pre-claim audit is still incomplete and there was no reservation.

## Reproducible checks

The following checks use integer Pythagorean sides with monotonically increasing direction, exact original arc lengths, and exactly classified distance bins. They verify the ear integrality, preservation of the radial-bin occupancy bound, and that the largest test cases exercise actual deletions. They are diagnostics, not an asymptotic proof.

```javascript
let trials=0,deletions=0,earChecks=0,pinBins=0,maxOcc=0;
for(let q=8;q<=96;q+=2){
  const P=[[0,0]],S=[0];
  for(let t=1;2*t<=q;t++){
    const [x,y]=P.at(-1), dx=q*q-t*t,dy=2*q*t,l=q*q+t*t;
    if(dx*dx+dy*dy!==l*l)throw Error('Pythagorean side');
    P.push([x+dx,y+dy]);S.push(S.at(-1)+l);
  }
  const dist2=(i,j)=>(P[i][0]-P[j][0])**2+(P[i][1]-P[j][1])**2;
  for(const f of [1,2,3,5,8,13,21,34]){
    const r=f*q*q, bins=new Map();
    S.forEach((a,i)=>{const k=Math.floor(2*a/r);
      if(!bins.has(k))bins.set(k,[]);bins.get(k).push(i);});
    const keep=[];
    for(const L of bins.values()){
      keep.push(L[0]);if(L.length>1)keep.push(L.at(-1));
      for(const i of L.slice(1,-1)){
        const u=dist2(i-1,i),v=dist2(i,i+1),w=dist2(i-1,i+1);
        if(w>=r*r)throw Error('short-ear diameter');
        const a=BigInt(u),b=BigInt(v),c=BigInt(w);
        if(2n*(a*b+a*c+b*c)-a*a-b*b-c*c<1n)throw Error('area quantum');
        deletions++;earChecks++;
      }
    }
    for(const i of keep){
      const count=new Map();
      for(const j of keep)if(i!==j){
        const z=dist2(i,j);let k=Math.floor(Math.sqrt(z)/r);
        while(((k+1)*r)**2<=z)k++;
        while((k*r)**2>z)k--;
        count.set(k,1+(count.get(k)||0));
      }
      for(const m of count.values()){
        if(m>20)throw Error('radial occupancy');
        maxOcc=Math.max(maxOcc,m);pinBins++;
      }
    }
    trials++;
  }
}
if(deletions===0)throw Error('pruning not exercised');
console.log({trials,deletions,earChecks,pinBins,maxOcc});
```
