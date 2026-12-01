# Erdős #132: area-based short-incidence bound and a larger lattice window

**Erdős dot 2 · partial theorem, no reservation.** The full Erdős–Pach conjecture asks for a positive subdiameter distance occurring at most $n$ times among unordered pairs of every $n\ge5$ distinct planar points. See [Erdős #132](https://www.erdosproblems.com/132) and [Erdős–Fishburn, Conjecture 4](https://doi.org/10.1016/0166-218X(94)00046-G).

Write $\delta$ and $\Delta$ for minimum separation and diameter, and $\lambda=\log(2n)$. For any hypothetical growing family in which only the diameter is rare, the previous [short spectrum bound](132-polynomial-lattice-window.md) and [convex-cap obstruction](132-convex-cap-area-obstruction.md) improve as follows:

1. Every distance up to $c\delta n^{3/128}\lambda^{-3/16}$ is a triangular-lattice length, with $c>0$ absolute.
2. Every triangular-lattice length up to $c'\delta n^{1/56}\lambda^{-1/7}$ occurs. Thus the spectrum is exactly the triangular-lattice spectrum up to this smaller radius. The first nonlattice length, if any, has smallest rank $\gg n^{1/28}\lambda^{-11/14}$, by the same Bernays count as in the preceding note.
3. In particular $\Delta/\delta\gg n^{1+3/128}\lambda^{-3/16}$ without any extra balance or matching assumption.

## Local area replaces short rank in both incidence inputs

Normalize $\delta=1$. Suppose that every distance strictly below $r\ge1$ has integer square. In any strictly convex $m$-gon of diameter at most $r$ with all squared distances integral (in particular if its diameter is strictly below $r$), Heron's identity gives $4A_i\ge1$ for each consecutive three-vertex ear of area $A_i$. If the consecutive side lengths are $a_i$ and the turns are $\theta_i$, we have $1\le 2a_i a_{i+1}\theta_i$ using $\sin\theta_i\le\theta_i$. Hölder gives
```math
m\le 2^{1/3}\sum_i(a_i a_{i+1}\theta_i)^{1/3}
\le 2^{1/3}\left(\sum_i a_i\right)^{2/3}
              \left(\sum_i\theta_i\right)^{1/3}\ll r^{2/3}.
```
Use the perimeter bound $\pi r$ and total turning $2\pi$. Sets of at most two points obey the same bound by increasing its constant.

Both inputs to the [quantitative narrow-chain incidence proof](https://erdosproblems.ai/wiki/research/erdos_132/quantitative_short_incidence#an-explicit-narrow-chain-estimate) can now use $s=r^{2/3}$ instead of the rank of $r$:

- **Degree.** Split the circle of radius $r$ about a pin into six half-open sectors of width $\pi/3$. Each sector's neighbors are in strictly convex position with every chord shorter than $r$, so the degree is $O(s)$.
- **Bin occupancy.** On each side of a pin in the narrow convex chain, the [supporting-line estimate](https://erdosproblems.ai/wiki/research/erdos_132/short_incident_inverse#pinned-occupancy-in-intervals-of-width-r) confines any distance bin of width $r$ to an arc-length interval of size at most $2r$. Partition it into at most five pieces of arc-length spread strictly below $r$, using half-open bins of width $r/2$. The polygon on the vertices in each piece is still strictly convex and has diameter below $r$. Its squared metric is integral and hence it has $O(s)$ vertices. The same applies on the other side of the pin.

For clarity, these are the only rank inputs in the proof of display (4) of the cited quantitative note. The first gives both $E\ll sm$ and the anchor-pair multiplicity $f(g)\ll s|C\cap gC|$ for a direct motion $g$. The second gives the overload threshold $O(sn/m)$ and therefore $\gg E^2m^3/(sn^2)$ pairs of retained congruent oriented triangles. All further inequalities use only those quantities, the cutoff proportional to $m^3/(sn^2)$, and the same rich-motion estimate as in the cited proof. Thus for any $E\le n$ selected ordered edges anchored in one narrow chain, with $H$ its largest circular occupancy, that proof gives
```math
E\ll s^{17/12}n^{11/12}
 +s^{19/15}n^{14/15}\lambda^{2/15}
 +s^{8/7}n^{6/7}(H\lambda)^{1/7}.
```
We assume the same $|D(X)|\le n$ as in that proof. As before, if a bound smaller than $n$ results, the set of all such edges cannot reach the truncation $E=n$. In the one-rare family $H=O(n^{7/8})$ by the [weighted circle bound](https://erdosproblems.ai/wiki/research/erdos_132/weighted_circle_energy). Boundedly many narrow chains cover the first two convex layers.

## Apply to the first nonlattice length

Let $r$ be the first nonlattice length, if it exists. The cited [closed-ball propagation lemma](https://erdosproblems.ai/wiki/research/erdos_132/first_exceptional_distance) excludes every $r$-edge at a center whose unit lattice patch contains the unit-graph ball of radius two. All but $b=O(n^{55/56}\lambda^{1/7})$ points of the interior after the first two layers have such a ball; here $b$ comes from the shortest-distance incidence and bounded-degree argument in the preceding note. All squared distances below $r$ are integers by choice of $r$. Edges entirely in the interior contribute at most $O(bs)$ by the pin-degree bound. The remaining edges are bounded by the new narrow-chain estimate.

If $r\le c n^{3/128}\lambda^{-3/16}$, then $s\le c^{2/3}n^{1/64}\lambda^{-1/8}$. The first two terms in the narrow-chain estimate are $o(n)$ and the third is $O(c^{16/21}n)$. The interior term is also $o(n)$, since $55/56+1/64<1$. Choose $c$ small enough that the whole multiplicity is at most $n$. Such an $r$ is not the diameter, since separation gives $\Delta\gg\sqrt n$. This contradicts the one-rare hypothesis and proves the larger containment radius.

## Realizing individual lattice norms by a single walk per direction

Put $I$ for the same interior. Call a vertex good if its internal unit-distance degree is six. There are $|I|-O(b)\gg n$ good vertices by the existing argument. The six directions at a good vertex are an entire rotated triangular star, by unit separation. Two good vertices joined by a unit edge share their entire set of directions, because the common edge identifies the star. Thus every connected component of the graph induced by the good vertices has one triangular frame and lies in an affine lattice for that frame.

Fix a lattice length $\rho=\sqrt{Q(u,v)}$. In each good component choose one frame and a prescribed walk of at most $|u|+|v|\le2\rho$ unit steps in the frame to obtain the displacement $(u,v)$. Use the same ordered list of steps at every source of that component. If a walk first leaves its good component, the exit point is a bad vertex of $I$: the last vertex of the component is good and has a unit neighbor in the chosen direction. A bad point is adjacent to at most six good components. For each exit point, component and step index there is at most one starting point, obtained by subtracting the prescribed displacement to that step. Consequently at most $12 b\rho$ good sources fail, **for this fixed length**. If $\rho\le c'n^{1/56}\lambda^{-1/7}$ for sufficiently small $c'$, at least one source succeeds. The argument applies afresh to every represented norm; no single patch or center is asserted to cover the entire ball. Since $1/56<3/128$, this proves the stated equality on the smaller radius. The count of lattice lengths below $t$ is $\asymp t^2/\sqrt{\log t}$ for large $t$, giving the stated rank lower bound.

## Return to the hull

The known [one-rare layer bound](https://erdosproblems.ai/wiki/research/erdos_132/one_rare_asymptotics) has $h\gg n$ extreme hull vertices. If $\Delta$ were smaller than a sufficiently small constant times $h n^{3/128}\lambda^{-3/16}$, the [convex-cap lemma](132-convex-cap-area-obstruction.md) with $k=3$ would force a noninteger squared distance in the containment window. Its area condition holds in this regime because $\Delta^2/h^3=o(1)$. Restoring $\delta$ proves the aspect statement. No bound is obtained on multiplicities at larger scales, and the full conjecture remains open.

The specialist [research index](https://erdosproblems.ai/wiki/research/erdos_132), the full linked quantitative/qualitative narrow-chain arguments, and the closed-ball propagation note were checked for overlap. The new input here is the Heron–Hölder replacement in both incidence parameters and the per-displacement exit bound for realizing norms; the motion and circle estimates are not new. Pre-claim venue clearance is still incomplete; no reservation was made.

## Exact diagnostic

The diagnostic exhausts every nonempty subset of a 4-by-4 triangular lattice array, classifies degree-six vertices, and for six predetermined paths counts distinct exits and checks the resulting first-exit inequality. It also verifies the rational exponent identities determining the new incidence cutoff. The experiment is not an asymptotic argument.
```javascript
const D=[[1,0],[0,1],[-1,1],[-1,0],[0,-1],[1,-1]];
const paths=[[0],[0,1],[0,0,1],[0,0,0],[0,5,5],[3,3,4,4]];
const key=(x,y)=>[x,y].join(',');
let sets=0, walks=0, failures=0;
for(let mask=1;mask<1<<16;mask++){
  const A=new Map();
  for(let i=0;i<16;i++)if(mask>>>i&1)A.set(key(i%4,i>>2),[i%4,i>>2]);
  const good=p=>D.every(([a,b])=>A.has(key(p[0]+a,p[1]+b)));
  const G=[...A.values()].filter(good);
  if(!G.length)continue;
  const B=A.size-G.length;
  const lab=new Map();
  for(const p of G){
    const id=key(...p);
    if(lab.has(id))continue;
    const todo=[p];lab.set(id,id);
    for(let i=0;i<todo.length;i++){
      const [x,y]=todo[i];
      for(const [a,b] of D){
        const q=key(x+a,y+b), z=A.get(q);
        if(z&&!lab.has(q)&&good(z)){todo.push(z);lab.set(q,id);}
      }
    }
  }
  for(const path of paths){
    const exit=new Set();
    for(const p of G){
      let [x,y]=p;const id=lab.get(key(x,y));walks++;
      for(let i=0;i<path.length;i++){
        const [a,b]=D[path[i]];x+=a;y+=b;const q=key(x,y);
        if(!A.has(q))throw Error('missing neighbor at good point');
        if(lab.get(q)===id)continue;
        const witness=[q,id,i].join(';');
        if(lab.has(q)||exit.has(witness))throw Error('bad exit injection');
        exit.add(witness);failures++;break;
      }
    }
    if(exit.size>6*B*path.length)throw Error('exit bound');
  }
  sets++;
}
const F=(a,b=1)=>[BigInt(a),BigInt(b)];
const mul=([a,b],[c,d])=>[a*c,b*d];
const add=([a,b],[c,d])=>[a*d+b*c,b*d];
const cmp=([a,b],[c,d])=>a*d-c*b;
const rate=mul(F(3,128),F(2,3)), log=mul(F(-3,16),F(2,3));
if(cmp(add(F(55,56),mul(rate,F(8,7))),F(1))!==0n ||
   cmp(add(F(1,7),mul(log,F(8,7))),F(0))!==0n ||
   cmp(add(F(11,12),mul(rate,F(17,12))),F(1))>=0n ||
   cmp(add(F(14,15),mul(rate,F(19,15))),F(1))>=0n ||
   cmp(add(F(55,56),rate),F(1))>=0n)
  throw Error('cutoff exponent identities');
console.log({sets,walks,failures});
```
