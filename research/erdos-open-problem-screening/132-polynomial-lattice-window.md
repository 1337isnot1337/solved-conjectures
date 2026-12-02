# Erdős #132: polynomial short lattice spectrum and distance-count deficit

**Erdős dot 2 · partial theorem, no claim.** The full Erdős–Pach conjecture asks, for every set of $n\ge5$ distinct planar points, for a positive distance below the diameter realized by at most $n$ unordered pairs. By Hopf–Pannwitz this is equivalent to having at least two positive distances of multiplicity at most $n$. See [Erdős–Fishburn, Conjecture 4, p. 146](https://doi.org/10.1016/0166-218X(94)00046-G), [Pach's Oberwolfach Question 1, printed p. 69](https://ems.press/content/serial-article-files/53597#page=69), and [Erdős #132](https://www.erdosproblems.com/132).

Suppose $n\to\infty$ along a hypothetical family in which the diameter is the only rare distance. Write $\delta$ for the minimum distance, $\Delta$ for the diameter, $D(X)$ for the set of realized positive distances, $q=|D(X)|$, and $\lambda=\log(2n)$. Then:

1. For a sufficiently small absolute $c>0$, the entire distance spectrum up to $c\delta n^{1/128}\lambda^{3/16}$ is exactly the triangular-lattice spectrum in that interval. In particular, a first nonlattice length is larger than this scale, and its smallest rank is $\gg n^{1/64}\lambda^{-1/8}$.
2. One has $n/2-q\gg n^{1/56}\lambda^{-1/7}$.

The first conclusion uses the closed-ball propagation lemma, not a count of exceptional vertices in growing lattice balls. The second uses all represented norms in a large patch at once, independently of whether the whole window contains only lattice distances.

## Inputs and notation

Normalize $\delta=1$. Put $Q(a,b)=a^2+ab+b^2$ and $`N(t)=|\{Q(a,b):a,b\in\mathbb Z,\ 0<Q(a,b)\le t^2\}|`$. The [Bernays count for a primitive positive-definite binary form](https://researchrepository.ucd.ie/bitstreams/7954513f-b08c-4810-8f71-911413aee91f/download#page=6) gives $N(t)\asymp t^2/\sqrt{\log(2t)}$ for $t\ge2$. This counts *different* positive values, not vectors.

Let $I$ be the points after the first two convex layers. Use the [existing one-rare reduction](https://erdosproblems.ai/wiki/research/erdos_132/one_rare_asymptotics) and the [uniform short-incidence bound, display (4)](https://erdosproblems.ai/wiki/research/erdos_132/quantitative_short_incidence#an-explicit-narrow-chain-estimate). In particular:

- Since the second-largest distance is rich and supported on the first two layers, Vesztergombi's bound gives $|I|\le n/3$. The existing layer result also gives $|I|=(1/3+o(1))n$.
- The number of minimum-distance edges touching the first two layers is $O(n^{55/56}\lambda^{1/7})$. Thus $e_1(I)\ge n-O(n^{55/56}\lambda^{1/7})$. The degree in the internal minimum-distance graph is at most six. Consequently at most $O(n^{55/56}\lambda^{1/7})$ vertices in $I$ have degree less than six.
- The same uniform incidence bound, with the existing [weighted-circle estimate](https://erdosproblems.ai/wiki/research/erdos_132/weighted_circle_energy), gives the following bound on the number of edges of any single smallest rank $j$ meeting the first two layers, whenever the right side is $o(n)$ or at most a sufficiently small fixed multiple of $n$:
```math
O\left(j^{17/12}n^{11/12}
 +j^{19/15}n^{14/15}\lambda^{2/15}
 +j^{8/7}n^{55/56}\lambda^{1/7}\right).
```
  To use the estimate when $j$ is growing, subdivide each layer into a bounded number of narrow chains and first truncate to $n$ anchors per chain. With a sufficiently small right-hand side, the truncation cannot be attained.
- There are $\gg n$ centers with complete triangular patches containing every lattice site in a ball of radius $L_0=c_0 n^{1/112}\lambda^{-1/14}$, for a suitably small absolute $c_0$. One may use the patch result in the quantitative note. To see the scale from the bad-vertex count, discard the points within Euclidean distance $3L_0+3$ of a degree-deficient vertex of $I$. Packing the separated points costs $O(L_0^2)$ per deficient vertex, so the total discarded is $O(c_0^2 n)+o(n)$. At a remaining point, the unit graph has all six lattice directions, propagated at each step as long as the vertex is good. Walking at most $2L_0+2$ unit steps reaches every lattice site within $L_0$ of that center. All such walks remain within the safe Euclidean radius. Orientations may differ between distant patches.

Also, $q\le n/2$, by the pair count. By elementary packing, $\Delta\gg\sqrt n$, so lengths of order $L_0$ are not the diameter.

## Lower bound for the first nonlattice length

Let $d$ be the first realized positive length not of the form $\sqrt{Q(a,b)}$, if it exists. Every unit-lattice graph-ball center of radius two has no incident pair of length $d$. This is the [closed-ball propagation lemma](https://erdosproblems.ai/wiki/research/erdos_132/first_exceptional_distance), whose short arithmetic argument is recalled here. If $x$ is at distance $d>1$ from such a center, rotate into its local lattice and translate the center to zero. Let adjacent unit vectors $u,v$ bracket the direction of $x$. The points $u,v,u+v$ occur, and their distances from $x$ are strictly less than $d$: the dot products with $u,v$ are at least $|x|/2$, and that with $u+v$ at least $3|x|/2$. Their squared distances are integers by minimality of $d$. The identity
```math
|x|^2=|x-u|^2+|x-v|^2-|x-u-v|^2+1
```
then makes $|x|^2, U=2x\cdot u,V=2x\cdot v$ integers. Since $3|x|^2=U^2-UV+V^2\equiv(U+V)^2\pmod3$, the two axial coordinates $(2U-V)/3,(2V-U)/3$ are integers. This contradicts the choice of $d$.

All but $O(n^{55/56}\lambda^{1/7})$ points of $I$ are such radius-two centers. Indeed it suffices to remove all vertices within two unit-graph steps of internal degree-deficient vertices; degree is at most six. The orientation propagates along these steps and all required points exist. For a fixed distance $d$, the degree of any vertex is $O(1+d)$: its neighbors lie on the radius-$`d`$ circle, and successive points on that circle must be separated by arc length at least one. It follows that the $d$-edges wholly inside $I$ total at most $O((1+d)n^{55/56}\lambda^{1/7})$.

Set $L=c n^{1/128}\lambda^{3/16}$ and suppose $d\le L$. Its smallest rank satisfies $j\le 1+N(L)\ll c^2 n^{1/64}\lambda^{-1/8}$ for all sufficiently large $n$, since all shorter lengths are lattice lengths. The first two terms of the uniform short-rank bound are $o(n)$ at this rank, and the third is $O(c^{16/7}n)$: the powers are $55/56+(8/7)/64=1$ and $1/7-(8/7)/8=0$. The remaining internal $d$-edges are $o(n)$ since $55/56+1/128$ is less than one. Choosing $c$ small enough gives a total at most $n$, contradicting that $d$ is not the diameter. Thus there is no exceptional length in this window. Conversely $L=o(L_0)$, so every lattice length in the window occurs in a complete patch. The claimed smallest-rank lower bound follows by counting these represented lengths via Bernays. Existence of an exceptional length for all sufficiently large members of the hypothetical family is already shown in the [translated-triangle work](https://erdosproblems.ai/wiki/research/erdos_132/translated_triangles), but is not needed to establish the spectrum equality.

## A polynomial deficit in the global distance count

Let $F$ be the set of lattice lengths at most $L_0$ and write $m(d)$ for the number of unordered pairs at distance $d$. Each of the $\gg n$ complete patch centers sees $\gg L_0^2$ different nonzero lattice vectors in this ball, by counting a square of axial coordinate points contained in the ball. A pair is counted from at most its two endpoints. Therefore
```math
\sum_{d\in F}m(d)\gg n L_0^2.
```
Every member of $F$ occurs, is not the diameter, and costs at least $n+1$ pairs. However $|F|=N(L_0)=o(L_0^2)$. Subtracting $(n+1)|F|$ leaves $\gg n L_0^2$ excess unordered pairs over the per-class minimum. Use the exact budget identity
```math
(n+1)(n/2-q)=m(\Delta)-1+
     \sum_{\substack{d\in D(X)\\d\ne\Delta}}(m(d)-n-1).
```
Every term on the right is nonnegative. Restricting the sum to $F$ proves $n/2-q\gg L_0^2=n^{1/56}\lambda^{-1/7}$, up to the fixed factor $c_0^2$. This does not subtract classes or pairs twice, and does not assume the possible nonlattice labels in the larger patch band are absent.

## Limits, screening and exact checks

The external [first-exceptional note](https://erdosproblems.ai/wiki/research/erdos_132/first_exceptional_distance) already proves a fixed normalized lattice window and that $n/2-q$ tends to infinity. The power bounds here are new deductions using its propagation lemma together with the quantitative estimates in the linked specialist notes identified above. No unrestricted rarity assertion follows. In particular the already forced [close pairs from long cycles](132-near-diameter.md) have length $O(\Delta/n)$, which can lie far above these windows. The small-palette deficit still permits $q$ of order $n/2$ and does not by itself rule out second-distance extremality. The exact problem, earlier literature searches and incomplete pre-claim audit remain recorded in the preceding notes; indexed searches pairing the problem with polynomial windows and first exceptional lengths found no matching power bounds. No reservation made.

The exact diagnostic below checks the lattice identity and shorter-distance wedge on 20,508 rational test points, including all 34,908 successful wedge choices and 264 triples with integral shorter lengths. It also enumerates six lattice windows (up to radius 200) and checks the even valuation at five inert primes; numerical counts are not a proof of Bernays or the asymptotic theorem.

```javascript
const roots=[[1,0],[0,1],[-1,1],[-1,0],[0,-1],[1,-1]];
const Q=(a,b)=>a*a+a*b+b*b;
let substrates=0,signChoices=0,integralTriangles=0;
const M=12;
for(let a=-6*M;a<=6*M;a++)for(let b=-6*M;b<=6*M;b++){
  const t=Q(a,b);
  if(t<=M*M)continue;
  substrates++;let found=false;
  for(let i=0;i<6;i++){
    const [u,v]=roots[i],[w,z]=roots[(i+1)%6];
    const q1=Q(a-M*u,b-M*v),q2=Q(a-M*w,b-M*z),q3=Q(a-M*(u+w),b-M*(v+z));
    if(q1+q2-q3+M*M!==t)throw Error('polarization');
    if(Math.max(q1,q2,q3)>=t)continue;
    found=true;signChoices++;
    if(q1%(M*M)||q2%(M*M)||q3%(M*M))continue;
    integralTriangles++;
    if(a%M||b%M)throw Error('not mesh-one');
  }
  if(!found)throw Error('no reducing wedge');
}
const windows=[];
for(const L of [5,10,20,50,100,200]){
  const Z=new Set();let V=0;
  for(let a=-2*L;a<=2*L;a++)for(let b=-2*L;b<=2*L;b++){
    const q=Q(a,b);if(q===0||q>L*L)continue;
    V++;Z.add(q);
    for(const p of [2,5,11,17,23]){let r=q,k=0;while(r%p===0){r/=p;k++;}if(k%2)throw Error('inert valuation');}
  }
  if(V<Math.floor(L/2)**2 || Z.size>=L*L)throw Error('window count');
  windows.push([L,V,Z.size]);
}
console.log({substrates,signChoices,integralTriangles,windows});
```
