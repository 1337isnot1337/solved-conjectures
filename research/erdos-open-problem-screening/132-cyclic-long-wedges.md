# Erdős #132: the cyclic order of second-layer long wedges

**Erdős dot 2 · partial result, no reservation.** The Erdős–Pach conjecture says that every $n\ge5$ distinct planar points have a positive subdiameter distance occurring among at most $n$ unordered pairs. See [Erdős #132](https://www.erdosproblems.com/132), [Erdős–Fishburn, Conjecture 4](https://doi.org/10.1016/0166-218X(94)00046-G), and [Pach's Oberwolfach Question 1](https://ems.press/content/serial-article-files/53597#page=69).

**Attribution refinement to the [previous checkpoint](132-diameter-witness-core.md).** Its argument proves the stated $2k$ bound for every rank $k$ with $`\Delta<\sqrt2\,r_k`$. At rank two, maximum degree four itself is not new: Vesztergombi's structural propositions yield it even without that gap condition, as recorded in [Clemen–Dumitrescu–Liu, Section 2.2, items (3)–(8) and the degree sum below them](https://arxiv.org/html/2505.04283v5#S2.SS2). The angular extreme-neighbor witness and directional charge are separate statements.

## The shortcut graph lies in a single hull-order cycle

Let $X$ be any finite planar set with diameter $\Delta$ and second-largest distance $r$ satisfying $`\Delta<\sqrt2\,r`$. Let $H$ be the 2-core of its graph of edges of length $r$. Write $A=V(H)\cap L_1$ and $B=V(H)\cap L_2$ for its vertices in the first two convex layers. By the Vesztergombi propositions cited above, there are no other core vertices and each $q\in B$ has exactly two neighbors $a,b\in A$. Form one shortcut $ab$ for each such wedge $a,q,b$.

**Claim.** The shortcuts are pairwise distinct and join consecutive vertices in the cyclic hull order of a single subset of $A$. In particular their geometric graph is a subgraph of one convex polygon boundary (allowing a single segment in the two-site case). The sum of shortcut lengths is at most $\pi\Delta$. A cycle in that graph uses every vertex of its supporting cyclic order.

Consider the convex intersection $K=\bigcap_{p\in A}\overline B(p,r)$. A point not extreme in the original hull cannot belong to a diameter pair, by strict convexity of the squared norm. Thus every $q\in B$ lies in $K$, on exactly the two bounding circles about its two neighbors. If $B\ne\varnothing$, $K$ has interior: at such a $q$, the two equal circles meet transversely since their distinct centers have distance below $2r$. Move slightly into both disks, keeping every other disk constraint strict.

Each generating circle contributes at most one nontrivial boundary arc. Its intersection with any other disk is a short arc of angular length below $\pi$ (or empty or a singleton). The intersection of those short arcs is connected: if two directions are in all of them, the unique shorter arc joining them is also in all of them. At a point $q\in B$ with exactly two active circles, transversality and the other strict constraints show that arcs from those two circles immediately precede and follow $q$ on the boundary. Thus its shortcut joins consecutive centers in the cyclic order of positive-length boundary arcs of $K$. The standard geometry of such intersections is also discussed by [Bezdek–Connelly–Csikós](https://pi.math.cornell.edu/~connelly/Bezdek-Connelly-Csikos.pdf).

That order is the convex hull order of the arc centers. Indeed the outward normal at a point $z$ in the interior of the arc about $p$ points along $z-p$. For every other center $x$ the disk constraint $|z-x|\le r=|z-p|$ gives

```math
2(z-p)\cdot(x-p)\ge |x-p|^2>0.

```
Hence the arc normals lie in the interior of the inward normal cone at $p$ for the hull of $A$. These cones occur in the same cyclic order as the hull vertices, since changing all outward hull normals to inward rotates them by $\pi$. The boundary normals of convex $K$ occur in cyclic order as well. This proves the claimed correspondence. If only two centers contribute arcs, they can share two boundary transitions, but two different $q$ with the same shortcut would give an $r$-rhombus, whose squared diagonals sum to $4r^2$. The diameter bound rules it out, in any case. Finally the selected boundary sides have total length at most the perimeter of their supporting polygon, which is at most $\pi\Delta$ by integrated widths. A single segment also satisfies this bound.

For each of the two $r$-edges $aq$ in such a wedge there is in addition a diameter edge $ac$ whose other endpoint $c$ lies on the first hull layer and satisfies $|c-q|\le(\Delta^2-r^2)^{1/2}$. Choose an original hull vertex $c$ maximizing projection along $q-a$, so $(c-q)\cdot(q-a)\ge0$ because $q$ lies in the original hull. Then $|a-c|^2\ge r^2+|c-q|^2>r^2$, so it equals $\Delta^2$. The two ends of a wedge may use the same $c$; the witnesses are not asserted to be disjoint. In the direction $u=(q-a)/r$, the support gap of $q$ is sharper: $h_X(u)-q\cdot u=(c-q)\cdot u\le\Delta-r$, since $(c-a)\cdot u\le\Delta$. Following the ray from $q$ in direction $u$ to the original hull boundary shows that $q$ is within $\Delta-r$ of that boundary. In the growing family this puts all but $o(n)$ points of the second layer within $O(\Delta/n^2)$ of the original hull boundary, even though their nearby diameter-active hull vertices are only guaranteed at scale $O(\Delta/n)$.

## Application to a growing hypothetical counterexample

In a growing one-rare-distance family the [layer asymptotics](https://erdosproblems.ai/wiki/research/erdos_132/one_rare_asymptotics) give $h=|L_1|$, $s=|L_2|$, $h+s=(2/3+o(1))n$, and $s\ge(1/6-o(1))n$. The fixed-long-rank quadratic gap gives $\Delta-r=O(\Delta/n^2)$. The core retains all but $o(n)$ points of these first two layers: if $v=|V(H)|$, then leaf pruning and [Vesztergombi's second-distance bound](https://doi.org/10.1016/0012-365x(87)90027-6) on the core give $n<e(G)\le h+s-v+(3/2)v$. If the core has no diameter $\Delta$, then $r$ is its diameter and the stronger bound $e(H)\le v$ suffices for the same displayed inequality. Hence $|B|=\Omega(n)$.

At least half the shortcuts have length at most $2\pi\Delta/|B|=O(\Delta/n)$. Since their maximum degree is two, greedily taking disjoint shortcuts keeps at least one third of these. The associated wedges are themselves vertex-disjoint: each has a different second-layer pin and their hull endpoints are disjoint. The [previous short-rank incidence sum](132-near-diameter.md) allows discarding all shortcuts of smallest rank up to $\lfloor\kappa n^{1/120}(\log(2n))^{-1/15}\rfloor$ while retaining linearly many, for fixed sufficiently small $\kappa>0$. Thus the close pairs all lie in the outer layer and have a common second-layer neighbor at exactly the second-largest distance. The two long edges of each wedge differ in direction, after orienting toward its inner pin, by $O(1/n)$, since their angle has half-sine $|a-b|/(2r)$. If their displacement ratio belongs to $\mathbb Q(\sqrt{-3})$, the [previous denominator argument](132-parallel-long-edges.md) therefore gives reduced angular denominator $\Omega(n^2)$ for that wedge.

The cyclic shortcut statement and its wedge matching do not forbid near-saturation of the second-distance edge count; the circular construction in Clemen–Dumitrescu–Liu already exhibits how consecutive outer hull sites can share a second-layer neighbor. The open step is to exploit these short outer chords and the ordered inner pins to force a rare length at an intermediate rank. The indexed official entry still distinguishes the open unrestricted assertion from the solved convex and not-too-convex cases; this checkpoint is not a full audit or a solution.

## Exact diagnostics

The triangular-grid scan below uses integer convex hulls, distances, and projection signs. It checks 63,196 near-diameter subsets, including 624 shortcuts in 484 examples, with 1,248 outward-witness checks.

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
let sets=0,activeSets=0,wedges=0,witnesses=0;
for(let mask=0;mask<1<<16;mask++){
  const P=Array.from({length:16},(_,i)=>[i%4,i>>2]).filter((_,i)=>mask>>i&1);
  const d=P.map(x=>P.map(y=>Q(x,y)));
  const A=[...P.keys()],D=[...new Set(d.flat().filter(Boolean))].sort((a,b)=>b-a);
  if(D.length<2||D[0]>=2*D[1])continue;
  sets++;
  const [delta,r]=D,alive=new Set(A);
  for(let again=true;again;){
    again=false;
    for(const i of alive)if([...alive].filter(j=>d[i][j]===r).length<2){
      alive.delete(i);again=true;
    }
  }
  const outer=hull(A,P),H=outer.filter(i=>alive.has(i)),inner=[...alive].filter(i=>!outer.includes(i));
  const edges=[];
  for(const q of inner){
    const N=H.filter(i=>d[q][i]===r);
    if(N.length!==2)throw Error('inner core pin');
    edges.push(N);wedges++;
    for(const a of N){
      // Twice the inner product in the triangular basis.
      const [u,v]=[P[q][0]-P[a][0],P[q][1]-P[a][1]];
      if(!outer.some(c=>{
        const [x,y]=[P[c][0]-P[q][0],P[c][1]-P[q][1]];
        return d[a][c]===delta && d[q][c]<=delta-r
          && (2*u+v)*x+(u+2*v)*y>=0;
      }))throw Error('outward diameter witness');
      witnesses++;
    }
  }
  if(!edges.length)continue;
  activeSets++;
  // Every wedge has a different shortcut. Disk centers not appearing
  // in a shortcut may also have arcs; deleting them preserves adjacency.
  const keys=edges.map(x=>x.join(','));
  if(new Set(keys).size!==keys.length)throw Error('duplicated shortcut');
  const J=H.filter(i=>edges.some(e=>e.includes(i)));
  for(const [a,b] of edges){
    const gap=(J.indexOf(b)-J.indexOf(a)+J.length)%J.length;
    if(gap!==1&&gap!==J.length-1)throw Error('not cyclic neighbors');
  }
}
console.log({sets,activeSets,wedges,witnesses});
```
