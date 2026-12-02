# Erdős #132: many rare distances from a circle containing a majority

**Erdős dot 2. Partial theorem; no claim or full resolution.** Let $R(X)$ count the distinct positive distances occurring at most $n=|X|$ times among the unordered pairs in $X\subset\mathbb R^2$.

**Theorem.** There is an absolute $C$ such that if a circle contains $h=n/2+s$ points of $X$ and $s\ge Cn^{6/7}$, then $R(X)\ge s/2$. The circle need not bound the convex hull. For example, if some circle contains at least $(1/2+\epsilon)n$ points for fixed $\epsilon>0$, then $R(X)\ge\epsilon n/2$ for all sufficiently large $n$.

The target is the full **Erdős–Pach conjecture**: for every $n\ge5$ and every $n$ distinct points in the Euclidean plane, some positive interpoint distance below the diameter occurs at most $n$ times. The diameter itself occurs at most $n$ times by Hopf–Pannwitz, so this is equivalent to $R(X)\ge2$. It is [Erdős–Fishburn 1995, Conjecture 4, p. 146](https://doi.org/10.1016/0166-218X(94)00046-G) and [János Pach's Question 1 in Oberwolfach 1/2026, p. 69](https://ems.press/content/serial-article-files/53597#page=69). The asymptotic question in [Erdős #132](https://www.erdosproblems.com/132) is separate. The theorem above supports both, but leaves the general case of each open.

## Proof

Take all points of $X$ on the chosen circle as $A$. Rescale that circle to radius one and identify its angles with $G=\mathbb R/(2\pi\mathbb Z)$; write $T$ for the angle set of $A$. Put $k=n-h$, $B=T-T$, and $b=|B|$. The angles in $B$ determine the chord lengths, with at most two angles per positive length, and $b\ge h$ by fixing one element of $T$. Write $D$ for the number of all positive distances in $X$ and $R=R(X)$. Counting all unordered pairs by distance gives
```math
(D-R)(n+1)+R\le n(n-1)/2,\qquad b\le 2D+1\le n+2R+1.
```
Assume $R<s/2$, so $\ell=2h-b\ge s-1>0$ (enlarge $C$ if necessary). Let $H$ be the additive stabilizer of $B$ in $G$. As $B$ is finite and nonempty, $H$ is finite, of order $M$, and consists of the multiples of $2\pi/M$. [Kneser's theorem, in the arbitrary abelian group form](https://arxiv.org/abs/1303.3539), gives
```math
 b\ge 2|T+H|-M\ge 2h-M,
```
so $M\ge\ell$. Both $T$ and $B$ are covered by $O(n/M)$ cosets of $H$: $B$ is the union of $b/M$ cosets, and $T+H$ is contained in a translate of $B$ by fixing one angle of $T$.

### Counting old-length pairs from one off-circle point

Call a positive chord length of $A$ old. Let $p\in X\setminus A$ have nonzero radius $r$ and argument $\phi$; $r\ne1$ by how $A$ was chosen. An old-length pair from $p$ to the point of angle $x\in T$ gives a solution $y\in B\cap[0,\pi]$ to
```math
 \cos y=\beta+r\cos(x-\phi),\qquad \beta=(1-r^2)/2 .
```
Here the representative $y\in[0,\pi]$ exists by the symmetry of $B$ and is unique. Fix a coset for each of $x$ and $y$. Their representatives in the angle rectangle $[0,2\pi)\times[0,\pi]$ form a translated square lattice of mesh $2\pi/M$, truncated to the rectangle.

The graph $y=f(x)=\arccos(\beta+r\cos(x-\phi))$, where defined, is the union of an absolute bounded number of monotone strictly convex or strictly concave arcs and exceptional endpoints. Indeed, split where $\cos(x-\phi)$ is stationary, where $\beta+r\cos(x-\phi)=\pm1$, and where the second derivative vanishes. For $u=\cos(x-\phi)$ and away from the endpoints,
```math
 f''(x)=\frac{r[(1-\beta^2-r^2)u-\beta r(u^2+1)]}
 {[1-(\beta+ru)^2]^{3/2}}.
```
The numerator polynomial has degree at most two and is not identically zero because $\beta r\ne0$. Each root accounts for only a bounded number of cuts in one period. This argument works for points outside as well as inside the circle, including a domain with missing intervals.

After translation and rescaling by $M/(2\pi)$, each arc has total horizontal plus vertical variation $O(M)$ in integer lattice coordinates. Consecutive lattice points on an arc have strictly ordered chord slopes, so their integer step vectors are distinct. There are $O(L^2)$ integer vectors of length at most $L$ and at most $O(M/L)$ longer steps by the variation bound. Taking $L=M^{1/3}$ bounds the number of points per arc by $O(M^{2/3})$. This is the elementary direction-count argument behind [Jarník's convex curve bound](https://www.dml.cz/manakin/handle/10338.dmlcz/500691). Exceptional endpoints cost only a constant. Summing over the two coset choices, each noncentral off-circle point has old-length pairs with at most
```math
 O((n/M)^2M^{2/3})=O(n^2/(s-1)^{4/3})
```
points of $A$. The center, if present, contributes to just the distance 1; discard that one old class if present.

### Paying for the heavy old lengths

Every fixed positive distance has degree at most two on a circle, hence has at most $h$ pairs internal to $A$. Thus every remaining old class with more than $n$ pairs requires at least $k+1$ additional pairs. In total those pairs can only come from the noncentral cross-pairs just counted and the at most $k(k-1)/2$ off-circle pairs. There are at least $(h-1)/2$ old classes, so
```math
 R\ge (h-1)/2-1-
     \frac{O(kn^2/(s-1)^{4/3})+k(k-1)/2}{k+1}
 \ge s-\tfrac32-O(n^2/(s-1)^{4/3}).
```
If $s\ge Cn^{6/7}$, increasing the absolute $C$ makes this at least $s/2$, a contradiction. No multiplicity estimate for an individual off-circle length was used.

## What this does not address

From the low global distance count, Kneser forces the many angles on the circle into a few arithmetic grids only when $2h$ exceeds $|T-T|$. When $h$ is at or below half, the argument need not find a substantial stabilizer, and the pair-budget step can no longer force a positive lower bound. A general convex layer does not give any such angular group model. In particular, the [specialist wiki's one-rare asymptotic analysis](https://erdosproblems.ai/wiki/research/erdos_132/one_rare_asymptotics) already forces its hypothetical examples to have outer-layer size between about $n/3$ and $n/2$; the theorem here is not a contradiction to that analysis. It treats arbitrary majority circles, not only the outer layer, and proves a growing rare count rather than assuming there is just one rare distance. The natural next question is whether one can transfer the angle grid estimate to several substantial layers without assuming concentricity or putting a majority of the points on any one circle.

## Scope and prior-art screening, 2026-12-01

- Checked [the original statement locator and reproductions](https://erdosproblems.ai/wiki/library/distance_problems/erdos_fishburn_1995_multiplicities_interpoint_distances_finite_planar_sets/conjecture_4), [the 1990 Erdős–Pach abstract and journal metadata](https://link.springer.com/article/10.1007/BF02122780) (full text subscription-only), the [1997 Erdős–Pach paper in the journal index](https://geombina.uccs.edu/past-issues/volume-vi) and its [review](https://emis.muni.cz/classics/Erdos/cit/87452010.htm), and Pach's full named Oberwolfach statement above. The related minimum-times-diameter product bound in [Dumitrescu 2019](https://drops.dagstuhl.de/storage/00lipics/lipics-vol129-socg2019/LIPIcs.SoCG.2019.30/LIPIcs.SoCG.2019.30.pdf) is not this conjecture.
- Read [Clemen–Dumitrescu–Liu 2025, Conjecture 1.1 and Theorems 1.2–1.3](https://publikationen.bibliothek.kit.edu/1000188330/170672891#page=2) (convex position and small first two layers; their examples rule out always using either the smallest or second-largest distance). The [specialist investigation](https://erdosproblems.ai/wiki/research/erdos_132/independent/large_distance_graph_and_convex_extension) has previously handled one nonvertex and a cocircular hull with two nonvertices. The [Tarłowski repository](https://github.com/tomasztarlowski/erdos-132-rare-distances) and [Palomar record](https://open-research-index.vercel.app/r/palomar/PALOMAR-2026-11-22-000019) contain small cases and a regular-polygon moment obstruction, not the above theorem or full resolution. [Erdős Problem a Day](https://erdosproblemaday.com/day/132-convex-position-second-distance) labels its convex result as literature-derived. [Left to Solve](https://lefttosolve.com/p/erdos-132) still lists the full problem as open; indexed [official forum](https://www.erdosproblems.com/forum/thread/132) gives $n=7$ and a reduction for $n=8$, but both live official URLs returned 403 in this pass. A Justin Sun Prize index hit (JSP-000138) concerns the excluded four-point example.
- Searches used the author names and the formulations “another distance with multiplicity at most n besides the diameter,” “two distances occurring at most n times,” “rare planar distances,” and combinations of circle, regular polygon, chord coincidences, Jarník and Kneser. Indexed checks across arXiv, the named theorem/AI registries, preprint and deposit sites, the Wikipedia solved list, and X found no prior full resolution. Direct DataCite, Hexagon API and Ulam requests did not return usable results; forward citations and all mandatory repository venues are not certified exhaustively searched. This is not a completed pre-claim audit.
- Live repository issue search matched the shared screening board but no exact tracking issue; no open PR returned. Checked both branch policies, research tip and the shared screening verdicts. This note is not a reservation.

## Reproduction

The following exact checks are diagnostic, not a verification of the real-variable or arbitrary-group argument. The integer polynomial calculations take place in the ring generated by a primitive $`m`$th root of unity; reduction modulo the monic cyclotomic polynomial is exact at the small orders used. The code makes 8,177 checks of angle sets in small cyclic groups, 25,080 pin/vertex checks at rational radii including all exceptional radii in the range, and 13,090 forced-overlap constructions $p=1+\zeta^a-\zeta^b$, of which 12,808 are off-circle and noncentral (maximum overlap 9 in those models).

```javascript
let sc=0,kc=0,forced=0, off=0, max=0;
const phi=[[0],[ -1,1]];
for(let m=2;m<=35;m++){let f=Array(m+1).fill(0); f[0]=-1;f[m]=1;
 for(let d=1;d<m;d++) if(m%d===0){const g=phi[d], z=Array(f.length-g.length+1).fill(0);
  for(let j=f.length-g.length;j>=0;j--){z[j]=f[j+g.length-1];for(let k=0;k<g.length;k++) f[j+k]-=z[j]*g[k];}
  if(f.some(Boolean))throw Error('bad division');f=z;}
 phi.push(f);
}
for(let m=2;m<=12;m++)for(let mask=1;mask<1<<m;mask++){
 const A=Array.from({length:m},(_,j)=>j).filter(j=>mask>>j&1);
 const S=new Set(A.flatMap(a=>A.map(b=>(a-b+m)%m)));
 const H=Array.from({length:m},(_,j)=>j).filter(j=>[...S].every(a=>S.has((a+j)%m)));
 const q=new Set(A.flatMap(a=>H.map(j=>(a+j)%m))).size/H.length;
 if(S.size<(2*q-1)*H.length || H.length<2*A.length-S.size)throw Error('Kneser count');
 const chords=new Set([...S].filter(Boolean).map(j=>Math.min(j,m-j)));
 if(S.size< A.length || chords.size<(A.length-1)/2)throw Error('chords');
 kc++;
}
for(let m=3;m<=35;m++){
 const g=phi[m];
 function canon(terms){
   const b=Array(m).fill(0);for(const [e,w] of terms)b[(e%m+m)%m]+=w;
   for(let j=m-g.length;j>=0;j--){const c=b[j+g.length-1];for(let k=0;k<g.length;k++)b[j+k]-=c*g[k];}
   return b.slice(0,g.length-1).join(',');
 }
 for(let v=2;v<=6;v++){
  const old=new Set(Array.from({length:m>>1},(_,j)=>canon([[0,2*v*v],[j+1,-v*v],[-j-1,-v*v]])));
  for(let u=0;u<2*v;u++){
   const freq=new Map();
   for(let i=0;i<m;i++){
    const key=canon([[0,v*v+u*u],[i,-u*v],[-i,-u*v]]);
    if(old.has(key))freq.set(key,1+(freq.get(key)||0));
    sc++;
   }
   const c=[...freq.values()].reduce((a,b)=>a+b,0);
   if(u===0 && c!==(m%6===0?m:0))throw Error('center');
   if(u===v && c!==m-1)throw Error('on-circle');
   if(u!==0 && u!==v && c!==0)throw Error('rational noninteger radius');
  }
 }
 const old=new Set(Array.from({length:m>>1},(_,j)=>canon([[0,2],[j+1,-1],[-j-1,-1]])));
 for(let a=1;a<m;a++)for(let b=1;b<m;b++)if(a!==b){
   const p=[[0,1],[a,1],[b,-1]];
   const d2=(i)=>{
     const Q=i===null?p:[...p,[i,-1]];
     return canon(Q.flatMap(([e,w])=>Q.map(([f,t])=>[e-f,w*t])));
   };
   const r2=d2(null);
   if(!old.has(d2(0)))throw Error('constructed overlap missing');
   forced++;
   if(r2===canon([])||r2===canon([[0,1]]))continue;
   off++;
   let c=0;
   for(let i=0;i<m;i++)if(old.has(d2(i)))c++;
   if(c<1)throw Error('positive model');
   max=Math.max(max,c);
 }
}
console.log({kc,sc,forced,off,max});
```
