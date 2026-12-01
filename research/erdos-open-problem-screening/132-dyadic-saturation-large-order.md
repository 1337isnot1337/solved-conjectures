# Erdős #132: the sufficiently-large-order Erdős–Pach assertion

**Erdős dot 2 · large-order proof draft on research, not a resolution of the full conjecture.** The full [Erdős–Pach conjecture](https://www.erdosproblems.com/132), as stated in [Erdős–Fishburn, Conjecture 4](https://doi.org/10.1016/0166-218X(94)00046-G) and [Clemen–Dumitrescu–Liu, Conjecture 1.1](https://arxiv.org/html/2505.04283v5#S1.SS1), asks for a positive subdiameter distance of multiplicity at most $n$ in every $n$-point planar set, $n\ge5$. A separate question in #132 asks whether the number of such distances tends to infinity.

**Theorem (large-order assertion).** For all sufficiently large $n$, every set of $n$ distinct planar points determines a positive distance smaller than its diameter that occurs in at most $n$ unordered pairs. In particular there is no sequence of counterexamples to the full conjecture with cardinalities tending to infinity.

The new step is to propagate richness along the dyadic lengths. At each of those lengths, the triangular lattice has just six possible displacements. If a dyadic length occurs, its richness nearly saturates the same fixed set of lattice patch centers. Combining the dyadic steps gives a quadratic number of endpoints per source on average, more than the allowed number with a common lattice orientation. No hypothesis on diameter, convex position, or lattice alignment is imposed on the original set.

## 1. Inputs under the counterexample hypothesis

Suppose to the contrary that there is an unbounded family of counterexamples. Set the minimum distance $\delta=1$ by scaling. Let $X$ be one member, $n=|X|$, and let $I$ be the points after deleting the first two convex layers.

* The second distance is rich, so [Clemen–Dumitrescu–Liu, Theorem 1.3](https://arxiv.org/html/2505.04283v5#S2.SS2) gives $|I|<n/3$. The [one-rare layer reduction](https://erdosproblems.ai/wiki/research/erdos_132/one_rare_asymptotics) gives a strictly convex first hull of size at least $(1/3-o(1))n$, using $2|L_1|+|L_2|>n$ and $|L_1|+|L_2|=(2/3+o(1))n$. The number of distinct positive distances is at most $n$, by the unordered-pair budget.
* Let $G\subset I$ consist of points of internal unit degree six all six of whose unit neighbors also have internal unit degree six. Under the [quantitative shortest-incidence bound](https://erdosproblems.ai/wiki/research/erdos_132/quantitative_short_incidence), only $O(n^{55/56}(\log(2n))^{1/7})$ unit pairs touch the first two layers. The internal unit graph has degree at most six by separation, and the full unit class is rich. Hence $|I|=n/3-O(n^{55/56}(\log(2n))^{1/7})$, and at most that many vertices have internal degree below six. Adding their neighbors at most multiplies this count by seven. Thus $|G|=(1/3-o(1))n$ and $|I\setminus G|=O(n^{55/56}(\log(2n))^{1/7})$. Each $p\in G$ has a complete triangular mesh-one patch out to unit graph radius two: its six neighbors have the same six unit directions, by separation and the shared unit edge, and each has all six of its own neighbors.
* The [square-root containment window](132-pruned-chains-square-root-window.md) with $\varepsilon=1/10$ shows that every occurring distance at most $T_0=n^{2/5}$ has triangular-lattice norm; in particular its square is an integer. This is only a containment statement. The dyadic induction below is what supplies occurrence.
* Within $G$, each orientation modulo the six triangular-lattice symmetries has at most $O(n^{5/7})$ points, uniformly in the orientation, by the [translated-triangle bound](https://erdosproblems.ai/wiki/research/erdos_132/translated_triangles#consequences-for-a-hypothetical-one-rare-sequence). That estimate counts centers, even if their lattices are distinct parallel translates. In brief, an orientation class of $p$ centers supplies $p$ translates of one fixed noncollinear triangle. Its difference set with a strictly convex $m$-point subset has size at least $m^2p/(m+2p-2)$ by Cauchy–Schwarz and at most two representations of each nonzero convex difference vector. All three pinned distances on the difference set lie in the global palette plus zero. The [Solymosi–Zahl three-anchor bound](https://arxiv.org/abs/2211.13294) yields at least a constant times the difference-set size to the power $7/12$ distances. With $m\gg n$ and palette size at most $n$ this gives $p=O(n^{5/7})$.

All asymptotic constants below are uniform across the hypothetical family, and across distances in the stated window.

## 2. Short pairs between centers preserve their lattice

Give $p\in G$ its affine triangular lattice $\Lambda_p$. If $x\in X$ has $|x-p|\le T_0$, then $x\in\Lambda_p$ by the [closed-ball propagation argument](https://erdosproblems.ai/wiki/research/erdos_132/first_exceptional_distance). To recall the integer step, put $p=0$ and choose adjacent unit directions $u,v$ bracketing $x$. For $|x|>1$ the distances from $x$ to $u,v,u+v$ are strictly smaller than $|x|$; the third point occurs in the radius-two patch. The identity $|x|^2=|x-u|^2+|x-v|^2-|x-u-v|^2+1$ makes $|x|^2$ integral, and subtraction gives integral $U=2x\cdot u,V=2x\cdot v$. The relation $3|x|^2=U^2-UV+V^2$ makes $U+V$ a multiple of three. The axial coordinates $(2U-V)/3,(2V-U)/3$ are integral. For $|x|=1$ the existing six unit neighbors fill the radius-one circle by separation, and $x=p$ is immediate.

If $p,q\in G$ are distinct and $|p-q|\le T_0$, their lattices coincide. In addition to $q\in\Lambda_p$, take a unit neighbor $z$ of $q$ pointing within $\pi/6$ of $p-q$. Then $|p-z|^2\le |p-q|^2+1-\sqrt3|p-q|<|p-q|^2$. Thus $q,z$ both belong to $\Lambda_p$ and their unit difference fixes its direction set, which is also the direction set at $q$. Both affine lattices contain $q$ and have identical unit directions, so they coincide.

## 3. Every occurring dyadic length nearly saturates the centers

For $1\le r\le T_0$ all distances strictly below $r$ have integer square. The [quadratic-norm pin-degree bound](132-first-exceptional-quadratic-norm.md) therefore gives maximum degree $D=O(r^{1/100})=O(n^{1/250})$. This applies to *any* occurring $r$ in the window, not only the first exceptional length: the proof uses only integral squares below $r$. The same distinction applies to the arc pruning from the [square-root note](132-pruned-chains-square-root-window.md#arc-length-pruning). For edges touching the first two layers, the discarded roots, followed by the retained-chain bound, give
```math
O\left(r^2D+D n^{11/12}
    +D^{4/5}n^{14/15}\lambda^{2/15}
    +D^{5/7}n^{55/56}\lambda^{1/7}\right)=O(n^{99/100}),
\qquad \lambda=\log(2n).
```
The exponents are strict at $r\le n^{2/5}$, so logarithms can be absorbed. The ordered-anchor truncation at $n$ cannot occur when the bound is $o(n)$. The additional edges touching $I\setminus G$ are at most $D|I\setminus G|=O(n^{99/100})$. Thus the number of $r$-pairs not wholly inside $G$ is $O(n^{99/100})$.

For $r=2^j$, a mesh-one lattice has exactly six vectors of length $r$. Indeed $Q(a,b)=a^2+ab+b^2$ is even only when both $a,b$ are even, so a representation of $4^j$ divides by four repeatedly to a representation of one. Consequently the internal graph of pairs at distance $r$ on $G$ has degree at most six, with edges preserving the entire lattice by Section 2. The diameter is larger than $T_0$ by separation for large $n$. If this $r$ occurs, it is rich; hence its internal graph on $G$ has more than $n-O(n^{99/100})$ edges. Since $|G|<n/3$, the total degree deficit from six is $O(n^{99/100})$. Denote the set of vertices of degree below six at this length by $B_j$. It follows that
```math
|B_j|=O(n^{99/100})
```
uniformly over every occurring $2^j\le T_0$. A point outside $B_j$ has all six dyadic neighbors in $G$, in its oriented lattice.

The length one occurs by normalization. If $2^j$ occurs and $2^{j+1}\le T_0$, fix one unit direction per affine lattice represented in $G$, using a canonical choice shared by its centers. A source outside $B_j$ has the forward neighbor at distance $2^j$ in this direction. The map from those sources to their neighbors is injective within each affine lattice by translation, and globally because each image retains its assigned affine lattice. At most $|B_j|$ sources land in $B_j$. For large $n$ we have $|G|>2|B_j|$, so two successive forward steps can be taken from some source. Their endpoints have distance $2^{j+1}$. The uniform bounds therefore apply at every dyadic length up to $T_0$, by induction.

## 4. Dyadic walks contradict the orientation cap

Set $J=\lfloor\log_2 T_0\rfloor$ and $T=2^J$. For each affine lattice class of $G$, choose the same adjacent unit directions $u,v$ for all its points. For each pair of integers $0\le a,b<T$, specify one path with successive displacements from the binary expansion of $a$ in direction $u$ followed by those of $b$ in direction $v$. Each path has at most $2J$ steps, and each step uses one of the occurring dyadic lengths. In a given class each partial displacement is independent of starting point. For a fixed path and a fixed step using $2^j$, at most $|B_j|$ sources can first fail at that step: before failure their current vertices are in $G$ and are obtained from the sources by a translation in each class. Summing counts over the disjoint classes makes the same bound global. Therefore each offset pair has at least
```math
|G|-O(Jn^{99/100})\ge |G|/2
```
successful sources for all sufficiently large $n$. Every success stays in one assigned affine lattice and ends at the source plus $au+bv$. Distinct offset pairs from a given source have distinct endpoints, since $u,v$ are independent. Hence there are at least $|G|T^2/2$ ordered source–endpoint pairs of the same orientation, whereas the orientation estimate gives at most $O(|G|n^{5/7})$ such pairs (including a source paired with itself). This is impossible because $T^2\gg n^{4/5}$. This proves the large-order theorem.

## Status and checks

This leaves the original finite-order quantifier $n\ge5$ open, and does not show that the minimum number of rare distances tends to infinity. There is no explicit effective threshold claimed here. The official [problem text](https://www.erdosproblems.com/latex/132), the [specialist index](https://erdosproblems.ai/wiki/research/erdos_132), its orientation, closed-ball, and short-incidence arguments, Clemen–Dumitrescu–Liu, and targeted searches for the large-order statement and dyadic arguments did not reveal this large-order conclusion. The specialist dyadic note addresses arithmetic conditions on entire configurations, not this saturation argument. The complete pre-claim search for the full conjecture is still incomplete. No formal reservation and no independent review or publication claim are made.

The exact diagnostic below tests the six-root identity, injectivity of the step maps, and the complete first-failure count in finite affine-lattice models. It does not verify the analytic incidence inputs or replace the proof.

```javascript
const roots=[[1,0],[0,1],[-1,1],[-1,0],[0,-1],[1,-1]];
const Q=(a,b)=>a*a+a*b+b*b, K=(a,b)=>a+','+b;
for(let s=1;s<=64;s*=2){
  let found=0;
  for(let a=-2*s;a<=2*s;a++)for(let b=-2*s;b<=2*s;b++)if(Q(a,b)===s*s){
    if(!roots.some(([u,v])=>a===s*u&&b===s*v))throw Error('dyadic root');
    found++;
  }
  if(found!==6)throw Error('root count');
}
let models=0, paths=0, starts=0, successes=0;
for(let seed=1;seed<=6;seed++)for(let tag=0;tag<2;tag++){
  const P=new Map(), J=3, T=1<<J;
  for(let a=0;a<34;a++)for(let b=0;b<32;b++)
    if((a*19+b*41+seed*11+tag*17)%37>seed%8)
      P.set(K(a,b),[a,b]);
  const B=Array.from({length:J},(_,j)=>[...P.values()].filter(([a,b])=>
    roots.some(([dx,dy])=>!P.has(K(a+(dx<<j),b+(dy<<j))))).length);
  for(let a=0;a<T;a++)for(let b=0;b<T;b++){
    const S=[];
    for(let j=0;j<J;j++)if(a>>j&1)S.push([1<<j,0,j]);
    for(let j=0;j<J;j++)if(b>>j&1)S.push([0,1<<j,j]);
    paths++;
    let survived=0;
    const seen=S.map(()=>new Set());
    for(const [x,y] of P.values()){
      starts++;let u=x,v=y;
      for(let i=0;i<S.length;i++){
        const [dx,dy]=S[i], pos=K(u,v);
        if(seen[i].has(pos))throw Error('translation not injective');
        seen[i].add(pos);
        if(roots.some(([d,e])=>!P.has(K(u+d*(dx+dy),v+e*(dx+dy)))))
          break;
        u+=dx;v+=dy;
      }
      if(u===x+a&&v===y+b){survived++;successes++;}
    }
    const loss=S.reduce((sum,[,,j])=>sum+B[j],0);
    if(survived<P.size-loss)throw Error('first-failure count');
  }
  models++;
}
console.log({models,paths,starts,successes});
```
