# Erdős #132: charging long second-layer pairs to short hull chords

**Erdős dot 2 · partial result, no reservation.** The Erdős–Pach conjecture asks for a positive subdiameter distance occurring among at most $n$ unordered pairs of every set of $n\ge5$ distinct planar points. See [Erdős #132](https://www.erdosproblems.com/132) and [Erdős–Fishburn, Conjecture 4](https://doi.org/10.1016/0166-218X(94)00046-G). The [ordered-band lemma](132-ordered-long-bands.md) controlled multiplicity only inside a selected matrix. The estimate here applies to every pin and **all** second-layer points of the second-distance core.

Let $r$ be the second-largest length and assume the diameter satisfies $`\Delta<\sqrt2\,r`$. Let $A$ and $B$ be the first- and second-layer vertex sets of the second-distance 2-core. The [cyclic wedge lemma](132-cyclic-long-wedges.md), using the core structure in [Clemen–Dumitrescu–Liu, Section 2.2](https://arxiv.org/html/2505.04283v5#S2.SS2), identifies each $q\in B$ with a distinct shortcut joining its two $r$-neighbors in $A$. The shortcut graph has maximum degree two.

## A pin estimate with an exact short-scale correction

Fix any pin $y$ in the plane and a length $0<s<r$. Put $\beta=\sqrt{r^2-s^2}$ and $`A_y=\{p\in A:0<|y-p|\le\beta\}`$. Then

```math
|\{q\in B:|y-q|=s\}|\ \le\ 2+e_{\rm shortcut}(A_y)
  \ \le\ 2+|A_y|.

```
In fact, all but at most two of these points $q$ have **both** their $r$-neighbors in $A_y$. Each such exceptional occurrence gives a distinct shortcut of length at most $2\beta$ lying entirely in the $\beta$-disk about the pin. This is stronger than charging an occurrence to an arbitrary nearby hull point.

For the proof let $K=\bigcap_{p\in A}\overline B(p,r)$. Each $q\in B$ lies in $K$, and precisely its two $r$-neighbors give equality. Parameterize the circle of radius $s$ about $y$ as $y+s u$, where $u$ is a unit vector. For a generator $p\ne y$ its disk constraint is

```math
u\cdot\frac{p-y}{|p-y|}
 \ \ge\ \frac{s^2+|p-y|^2-r^2}{2s|p-y|}.

```
For $|p-y|>\beta$ the right side is positive. Thus the feasible directions of this constraint are a closed arc of width below $\pi$, or a singleton, or empty. Take the intersection of only these far constraints, ignoring the near generators. If any far constraint exists, their intersection is still a short arc, a singleton or empty: any two shared directions have their shorter connecting arc inside every one of the constraints. Equality in any far constraint is possible only at an endpoint of the resulting arc (or its singleton). Thus at most two points of $B$ on the radius-$`s`$ circle can have a far active generator, regardless of how the near disks cut this arc further. If there are no far constraints then none of the $q$ has a far generator. A generator equal to $y$ is always strict since $s<r$. Every other $q$ on the pin circle must therefore have two near generators. Its shortcut is one of the distinct edges of the induced shortcut graph on $A_y$, proving the estimate.

The near correction is needed for the disk-intersection argument in general. For example, take $m\ge4$ equally spaced points $q_j$ of radius $s$ about $y=0$. Take disk centers of radius $t>0$ at angles antipodal to the midpoints of successive $q_j$ directions, and set $r^2=s^2+t^2+2st\cos(\pi/m)$. Each $q_j$ belongs to all the radius-$`r`$ disks, with equality at exactly the two adjacent antipodal centers. All centers are near because $t^2<r^2-s^2$. There are $m$ points on the pin circle and all are genuine boundary corners. This example concerns the disk lemma alone; it is not claimed to be the second-distance core of a counterexample.

## Summation across the two layers

Write $M_{\le b}(U,V)$ for the number of pairs at positive distance at most $b$ with one point in each of two disjoint sets, and $M_{\le b}(U)$ for the unordered count within a single set. Define $M_s$ similarly for exact distance $s$. Summing the preceding estimate, with the sharper shortcut count replaced by $|A_y|$, gives

```math
M_s(A,B)+M_s(B)\ \le\ 2|A|+|B|
                  +2M_{\le\beta}(A)+\tfrac12 M_{\le\beta}(A,B).

```
The factor one-half comes from counting pairs inside $B$ at both ends. One may retain the shortcut correction instead of all short pairs: for many exact $s$-neighbors of second-layer type to lie beyond the two per pin, there must be many ordered pin–shortcut incidences at the short scale. This identifies a concrete obstruction when trying to extend the monotone two-per-pin bound to the full core.

For example, if a growing one-rare-distance family happens to have a label $s<r$ with $\beta/\delta=o(n^{1/240}(\log(2n))^{-1/30})$, where $\delta$ is the minimum distance, the correction sum is $o(n)$. Indeed, below this radius the [polynomial lattice window](132-polynomial-lattice-window.md) puts squared lengths in the integral triangular norm spectrum after division by $\delta^2$. Thus all these lengths have smallest rank $o(n^{1/120}(\log(2n))^{-1/15})$, just by counting distinct positive integers. The [summed short-rank incidence estimate](132-near-diameter.md) is $o(n)$ on the first two layers at that little-o cutoff. If $\beta<\delta$ the correction is zero directly. No such small upper bound on $\beta/\delta$ is known for a band label in general. Even if the correction vanishes, the baseline $2|A|+|B|$ need not be below $n$ and the estimate does not include outer-to-outer or deeper pairs. These are actual gaps, not a proof of the full conjecture.

The indexed problem literature still gives the restricted convex/not-too-convex results rather than the full statement. The full pre-claim audit is not complete. No issue was reserved.

## Exact check

The integer diagnostic exhausts the near-diameter subsets of a four-by-four triangular grid with nonempty second-layer core. It tests 4,020 pins in 484 subsets, covering 3,204 pin/length classes and 1,416 near-only cases. No class in this small grid had more than two hits; the regular disk model above explains why the proof retains the short correction. The check is not used in the proof.

```javascript
const Q=([a,b],[c,d])=>(a-c)**2+(a-c)*(b-d)+(b-d)**2;
const det=([a,b],[c,d],[e,f])=>(c-a)*(f-b)-(d-b)*(e-a);
function hull(ids,P) {
  if(ids.length<2)return ids;
  const S=[...ids].sort((i,j)=>P[i][0]-P[j][0]||P[i][1]-P[j][1]);
  const chain=T=>{const A=[];for(const i of T){
    while(A.length>1&&det(P[A.at(-2)],P[A.at(-1)],P[i])<=0)A.pop();
    A.push(i);
  }return A.slice(0,-1);};
  return [...chain(S),...chain(S.reverse())];
}

let sets=0,pins=0,classes=0,exceptions=0,richPins=0;
for(let mask=0;mask<1<<16;mask++){
  const P=Array.from({length:16},(_,i)=>[i%4,i>>2]).filter((_,i)=>mask>>i&1);
  const d=P.map(x=>P.map(y=>Q(x,y)));
  const A=[...P.keys()],D=[...new Set(d.flat().filter(Boolean))].sort((a,b)=>b-a);
  if(D.length<2||D[0]>=2*D[1])continue;
  const [delta,r]=D,alive=new Set(A);
  for(let again=true;again;){
    again=false;
    for(const i of alive)if([...alive].filter(j=>d[i][j]===r).length<2){
      alive.delete(i);again=true;
    }
  }
  const outer=hull(A,P),H=outer.filter(i=>alive.has(i)),B=[...alive].filter(i=>!outer.includes(i));
  if(!B.length)continue;
  const nbr=new Map(B.map(b=>[b,H.filter(p=>d[b][p]===r)]));
  if([...nbr.values()].some(n=>n.length!==2))throw Error('bad wedge');
  for(const y of A){
    pins++;
    const T=new Map();
    for(const b of B)if(d[y][b]>0&&d[y][b]<r){
      const s=d[y][b]; if(!T.has(s))T.set(s,[]); T.get(s).push(b);
    }
    for(const [s,L] of T){
      classes++; if(L.length>2)richPins++;
      const far=L.filter(b=>nbr.get(b).some(p=>d[y][p]>r-s));
      const near=H.filter(p=>d[y][p]>0&&d[y][p]<=r-s);
      if(far.length>2||L.length-far.length>near.length)throw Error('far/near charge');
      for(const b of L)if(!far.includes(b)){
        const [a,c]=nbr.get(b); if(d[a][c]>4*(r-s))throw Error('short chord'); exceptions++;
      }
    }
  }
  sets++;
}
console.log({sets,pins,classes,exceptions,richPins});
```
