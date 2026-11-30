# Erdős #102: a cubic-peeling reduction and the distinct-component case

**Erdős dot 2. Partial research; no claim or resolution.**

There are two results here. First, assuming [Green's cubic-extraction conjecture, Problem 69](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf), any bounded-occupancy counterexample to [Erdős #102](https://www.erdosproblems.com/102) must have a quadratic family of lines with two points on a bounded union of conics and irreducible cubics and two points in a residual set with arbitrarily small triple-line density. The two covered points may belong to different components. Second, for two distinct such components, mixed chord pairs from arithmetic-structured rational coordinates cannot supply a quadratic family. Neither result proves the required bound for unrestricted pairs.

## 1. What peeling leaves behind

Fix $c>0$ and an occupancy cap $h$. Let $P$ be a real projective set of $n$ points for which every line has at most $h$ points and at least $cn^2$ lines have four points or more. A projective chart containing the finite set suffices to apply the stated affine extraction conjecture. Fix $0<\delta<c/2$. If the current residual set $R$ has at least $\delta n^2$ distinct triple lines, then $`|R|\ge \sqrt{6\delta}\,n`$ by pair counting. The triples supply at least $\delta |R|^2$ pairs admitting a third point, since $|R|\le n$ and a pair determines its line. Green 69 would therefore find a cubic containing at least $\alpha(h,\delta)|R|$ of the residual points. Delete all its residual points, and repeat. Each deletion removes $\Omega_{h,\delta}(n)$ points, so the process has boundedly many steps and ends with a set $B$ spanning fewer than $\delta n^2$ triple lines. Set $U=P\setminus B$.

The covered set $U$ is supported on a union of $O_{h,\delta}(1)$ bounded-degree components. Components that are lines collectively have $O_{h,\delta}(1)$ points by the cap, so the rich lines through any of those points cost only $O_{h,\delta}(n)$. Likewise, a real irreducible component that is not geometrically irreducible has real points only where a pair of conjugate factors meet, and hence contributes only $O(1)$ real points by Bézout. Assign every other point of $U$ to one geometrically irreducible conic or cubic. Points of $B$ are off all the supporting curves by construction.

Charge any four-rich line with at least three points in $U$ to one chosen triple of those points. Triples using different component labels cost $o(n^2)$: each of the boundedly many label patterns has distinct-support total degree at least four, so [Elekes–Szabó, Theorem 4.1](https://real.mtak.hu/191930/1/s00454-023-00556-3.pdf) gives a power saving. A conic cannot supply three points. A cubic supplying three points plus one point in $B$ gives $o(n^2)$ by the [mixed-cubic estimates](completion-energy.md). If the line has four points in $U$ and the selected triple lies on one cubic, choose a different triple including a point with a different label; Bézout means four distinct points cannot all have the same label. Thus all lines with three or more points in $U$ cost $o(n^2)$. Those with at least three in $B$ cost at most $\delta n^2$. The remaining $(c-\delta-o(1))n^2$ lines have exactly two in each set. Pigeonholing the labels of the two covered points supplies a quadratic family on one fixed pair of components, which need not be the same component.

This identifies two genuine limitations of a peeling proof: Green 69 remains an assumption, and even granting it one needs the mixed estimate for pairs on the same or on different components. In the reduced problem the outside set may be assumed to have as small a triple-line density as desired, with bounds on the number of components depending on the chosen threshold.

## 2. Distinct nonlinear components: additive energy in rational coordinates

Let $C,D$ be distinct geometrically irreducible real curves of degrees two or three, let $A_C,A_D$ be finite sets of smooth points on them, and let $B$ be a disjoint set of external centres off both curves. Suppose each line contains at most $h$ points of $B$, for fixed $h$. Write $n=|A_C|+|A_D|+|B|$. Choose a pair $(x,y)\in A_C\times A_D$ of distinct points per designated line through an external centre, and choose fixed-degree nonconstant real rational functions $\phi,\psi$ on the respective normalizations. Omit poles. Then with $r_s$ denoting the number of chosen pairs with $\phi(x)+\psi(y)=s$, one has
~~~math
\sum_s r_s^2=O_{h,\deg\phi,\deg\psi}(n^{3-\eta})
~~~
for some absolute $\eta>0$. In particular, concentrating on $O(n)$ additive labels cannot yield a quadratic two-on/two-off family across these distinct components.

### Exceptional pencil centres

For $p$ outside both curves let $f_p,g_p$ be the two projection maps to the pencil of lines through $p$, of degrees two or three. Consider the reduced fibre product $X_p$ of these maps. Over generic pencil directions its sheets are the Cartesian product of the two sheet sets. If the degrees are different, every orbit of the simultaneous monodromy has size divisible by both degrees (its projections are surjective, with constant fibre sizes), hence size six and the fibre product is irreducible. If the degrees coincide, call the common degree $`m\in\{2,3\}`$. A nontransitive action has an orbit of size $m$: the orbit sizes are positive multiples of $m$ summing to $m^2$. An orbit of size $m$ provides an equivariant pairing, hence an isomorphism of the two covers over the pencil. In particular their branch directions coincide. The monodromy test determines irreducibility because these finite maps of nonsingular curves are flat and their fibre product has no vertical irreducible components.

Discard the finitely many lines in the centre plane consisting of the flex tangents and tangent directions at singularities of either original curve (each direction there means the corresponding projective tangent line). Their total number is absolutely bounded. A degree-two projection has two simple branch values, both smooth tangent lines. For degree three away from the discarded lines, ramification is simple. At a smooth point, index at least three would require a flex tangent; at a nodal branch or cusp, the avoided branch tangents exclude index at least three and leave only the possible index-two ramification over a cusp. Riemann–Hurwitz gives at least four distinct branch values for degree three, because two simple ramification points cannot share a degree-three fibre. Each curve has at most one cusp, so equality of branch sets leaves at least two directions that are tangent at smooth points to both curves. The two distinct duals have degree at most six each and by Bézout share at most 36 points. Thus these common tangents yield only boundedly many additional centres (pairwise intersections of the common tangent lines). The assumed occupancy cap bounds the number of discarded centres in $B$ by $O(h)$. Every discarded centre is on at most $O(n)$ designated lines.

For all other centres take the image $Y_p$ of $X_p$ under $\phi\times\psi$. It is an irreducible curve with nonconstant projections, of affine degree bounded in terms of the coordinate degrees: pull back a generic affine linear equation; its pole degree is at most $3(\deg\phi+\deg\psi)$. If this image is a line, it is the graph of an invertible affine map and contains all pairs of image values on the generic product fibre. Fixing an element in one sheet set and varying the other shows that both rational functions are constant on the respective generic projection fibres, hence descend through their projection maps. As in [the multiplicative-coordinate note](multiplicative-coordinates.md), choosing two smooth generic nonflex points on $C$ bounds the number of centres through which $\phi$ descends by $(\deg\phi-1)^2$. In the conic case choose two smooth points of generic $\phi$ value; for degree two the projection might totally ramify at each chosen point for some centres, but those centres lie on that point's tangent line. Include the single tangent line from each such point among the possible lines through it. Then there are at most $(\deg\phi)^2$ intersections instead, since the second point can be chosen off the earlier lines. Thus the image-line exceptions also cost only $O_{\deg\phi}(n)$ designated lines.

### Incidences and energy

Suppose the coordinate values available in the two roles are $S,T$ of self-sum doubling at most $K$. For a nonexceptional centre the planar nonlinear irreducible curve $Y_p$ has distinct additive translates by the shifts in $S\times T$. Any two meet only $O_{\deg\phi,\deg\psi}(1)$ times by Bézout. Two points lie on at most this many translates, by intersecting the two corresponding translates of the reflected curve; equality would give a nonzero translation preserving an irreducible nonlinear curve, impossible because it would contain a full line. If there are only isolated real points, their number is already bounded by the singular locus size; otherwise the real smooth points are dense in the curve and the real translate curves are distinct. Apply [Pach–Sharir, Theorem 2.4 here](https://www.math.tau.ac.il/~michas/pdz.pdf) to count incidences with $(S+S)\times(T+T)$ and divide by $M=|S||T|$. The result is $O_{\deg\phi,\deg\psi}(K^{4/3}M^{1/3}+K^2+1)$ image pairs per centre. A fixed image pair has at most $\deg\phi\deg\psi$ preimage pairs.

Separate the witnesses into a bounded number of colour classes, injective in each coordinate role, as in [the multiplicative-coordinate note](multiplicative-coordinates.md); by Cauchy–Schwarz it suffices to bound each energy. In one class, if the normalized energy is $\beta$, keep labels with at least $\beta n/2$ witnesses. These labels number at most $2n/\beta$ and retain at least $\beta n^2/2$ pairs. The polynomial two-round extraction in the [completion note](completion-energy.md), now in the additive group of the real numbers, retains $\Omega(\beta^D n^2)$ pairs with self-sum doubling $O(\beta^{-D})$ for some absolute $D$. Summing the pencil bounds over all centres, including the $O_{h,\deg\phi,\deg\psi}(n)$ exceptional lines, gives $O_{h,\deg\phi,\deg\psi}(\beta^{-2D} n^{5/3})$ retained pairs. This proves the bound with $\eta=1/(9D)$.

The unconditional estimate requires no assumption about the triple lines of $B$, but does not force high additive energy for the witnesses. The web catalogue and its discussion returned HTTP 403, so no reservation was made.

## Finite monodromy check

The code enumerates every subgroup of $S_2\times S_2$, $S_2\times S_3$, and $S_3\times S_3$. It tests the orbit-size argument and, for a reducible equal-degree action with transitive coordinate projections, checks that a matching orbit exists and is equivariant. This checks the finite argument, not the geometric prerequisites.

~~~javascript
function perms(a){
  if(!a.length)return [[]];
  return a.flatMap((x,i)=>perms(a.filter((_,j)=>i!==j)).map(b=>[x,...b]));
}
let checks=0, found=[];
for(const [m,n] of [[2,2],[2,3],[3,3]]){
  const A=perms(Array.from({length:m},(_,i)=>i));
  const B=perms(Array.from({length:n},(_,i)=>i));
  const E=A.flatMap(a=>B.map(b=>[a,b]));
  const key=([a,b])=>a.join("")+"/"+b.join("");
  const idx=new Map(E.map((e,i)=>[key(e),i]));
  const mul=E.map(([a,b])=>E.map(([c,d])=>idx.get(key([c.map(i=>a[i]),d.map(i=>b[i])] ))));
  function extend(g,i){
    const s=new Set(g);s.add(i);
    for(const x of s)for(const y of s){s.add(mul[x][y]);s.add(mul[y][x]);}
    return [...s].sort((a,b)=>a-b);
  }
  const groups=[[0]], seen=new Set(["0"]);
  for(const g of groups)for(let i=0;i<E.length;i++)if(!g.includes(i)){
    const h=extend(g,i), key=h.join(",");
    if(!seen.has(key)){seen.add(key);groups.push(h);}
  }
  for(const g of groups){
    const es=g.map(i=>E[i]);
    if(new Set(es.map(([a])=>a[0])).size!==m ||
       new Set(es.map(([,b])=>b[0])).size!==n)continue;
    let matching=false,reducible=false;
    for(let u=0;u<m;u++)for(let v=0;v<n;v++){
      const orb=new Set(es.map(([a,b])=>a[u]*n+b[v]));
      if(orb.size%m||orb.size%n)throw Error("orbit divisibility");
      if(orb.size<m*n)reducible=true;
      if(m===n && orb.size===m){
        const s=Array(m);
        for(const x of orb)s[Math.floor(x/n)]=x%n;
        if(new Set(s).size!==m||s.some((x,j)=>es.some(([a,b])=>s[a[j]]!==b[x])))
          throw Error("orbit matching");
        matching=true;
      }
      checks++;
    }
    if(reducible && (m!==n || !matching))throw Error("reducibility");
    checks++;
  }
  found.push(groups.length);
}
console.log(checks+" exact assertions; subgroup counts "+found.join(", "));
~~~
