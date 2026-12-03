# Erdős #132: joint short-chord charges and an extremal hull model

**Erdős dot 2 · partial result, no reservation.** The Erdős–Pach conjecture asks whether every set of $n\ge5$ distinct planar points has a positive subdiameter distance occurring among at most $n$ unordered pairs. See [Erdős #132](https://www.erdosproblems.com/132) and [Erdős–Fishburn, Conjecture 4](https://doi.org/10.1016/0166-218X(94)00046-G).

Let $r$ be the second-largest distance in $X$, let $\Delta$ be its diameter, and suppose $`\Delta<\sqrt2\,r`$. Write $H$ for the second-distance 2-core, $A$ and $B$ for its first- and second-layer vertices, $h=|A|$, and $b=|B|$. Use [Vesztergombi's structure, as recorded by Clemen–Dumitrescu–Liu](https://arxiv.org/html/2505.04283v5#S2.SS2): each $B$ vertex has two $A$ neighbors, and each $A$ vertex has at most two $B$ neighbors and at most four total. Write $S$ for the [shortcut graph](132-cyclic-long-wedges.md) on $A$ whose edges are the distinct $A$ endpoint pairs of the wedges through $B$. It is a subgraph of one hull-order cycle and has maximum degree two.

## A single exceptional-pair budget for the entire band

Take any finite pin set $Y\subseteq X$ and any set of exact length labels $T\subseteq[s_0,r)$, where $0<s_0<r$. Put $\beta_0=\sqrt{r^2-s_0^2}$, and for each $y$ put $`A_y=\{a\in A:0<|a-y|\le\beta_0\}`$. Let $d_t(y)$ count $q\in B$ with $|y-q|=t$. Then

```math
 \sum_{y\in Y}\sum_{t\in T}(d_t(y)-2)_+
       \ \le\ \sum_{y\in Y} e_S(A_y)
       \ \le\ \sum_{y\in Y}|A_y|.

```
In particular **one** deletion set of at most this size suffices to make each pin see at most two occurrences of each selected length in $B$, with no multiplier of $|T|$ in the budget. This is an ordered-pair deletion statement when $Y$ meets $B$.

Indeed, the [pin–shortcut lemma](132-short-chord-charging.md) says that a pin has at most two hits of each $t$ with a far active generator; all other hits have both shortcut endpoints within $\sqrt{r^2-t^2}$ of the pin. For a fixed pin the exceptional hits over all labels are distinct vertices $q$ (one actual length per pair), so their shortcuts are distinct even across labels. All those shortcuts lie in the same induced graph on $A_y$. This proves the bound, and deleting exactly those hits gives the simultaneous statement. For $Y=A\cup B$ the right-hand budget is at most twice the number of positive short pairs within $A$ plus the number of such pairs between $A$ and $B$. It does not estimate all contributions to the full multiplicities in $X$.

## Active hull vertices and the exact balanced case

Call a vertex diameter-active if it belongs to any diameter edge in $X$. Let $U$ be the subset of $A$ which is not diameter-active, and set $D=\sum_{p\in A}(4-\deg_H p)$. The [angular extreme-neighbor argument](132-diameter-witness-core.md) shows that a pin $p$ of degree $`d\in\{2,3,4\}`$ in $H$ has at least $d-2$ active neighbors. For degree three use its middle neighbor, and for degree four use its two middle neighbors, each of which forces a distinct extreme neighbor to be active. All active neighbors must be in $A$. Consequently

```math
\sum_{u\in U}\deg_{H[A]}u \le 2(h-b),\qquad
 |U|\le h-b+D/2 .

```
For the first inequality count inactive outer neighbors from every outer pin $p$: there are at most $\deg_{H[A]}p-(\deg_H p-2)=2-|N_H(p)\cap B|$. Sum and count each $A$–$`B`$ edge once. For the second use $\deg_{H[A]}u\ge\deg_H u-2$ for $u\in U$. Thus along a hypothetical growing counterexample with $h-b=o(n)$, almost every outer core vertex is diameter-active: the known layer asymptotics and near-saturation of $e(H)$ give $h+b=(2/3+o(1))n$, $e(H)=(1+o(1))n$, and $D=4h-2e(H)+2b=h-b+o(n)$.

There is a sharper geometric conclusion in the **idealized** case $h=b\ge6$, $D=0$, and every vertex of $A$ has exactly one diameter partner in $A$. Then $S$ is the full hull-order cycle, since every $p\in A$ has exactly two neighbors in $B$. At each $p$ the two outer $r$-neighbors are the two angular extremes (active), and the two inner neighbors are the two middle ones. For the second-in-order inner neighbor $q_2$, its other $r$-neighbor must be at diameter from the first extreme. Indeed the angular argument forces a larger distance on a side of $q_2$, with all such distances on the chosen side distinct; the side of size two is impossible. For the third neighbor $q_3$ the same argument forces the other extreme. If $f$ is the involution taking each outer point to its unique diameter partner, it follows that

```math
N_{H[A]}(p)=f(N_S(p)).

```
By symmetry, $w\in N_S(p)$ if and only if $f(p)\in N_S(f(w))$. Thus $f$ is an automorphism of the hull cycle. An involutory fixed-point-free automorphism of a cycle is the half-turn or (when possible) a reflection through two opposite side midpoints. The reflection pairs the endpoints of two disjoint hull sides, contradicting the [planar diameter crossing property](132-near-diameter.md). Hence the diameter matching is the half-turn in hull order, and the outer second-distance edges have offsets $h/2\pm1$.

Label the hull points $a_i$ cyclically and write $a_i=c_i-v_i$, $a_{i+h/2}=c_i+v_i$, with $|v_i|=\Delta/2$. The two cross distances for successive diameter pairs are both $r$. Equating their squares gives $(c_{i+1}-c_i)\cdot(v_i+v_{i+1})=0$. The vector $v_i+v_{i+1}$ is nonzero since otherwise the crossed lengths would force $|c_{i+1}-c_i|=r$ and one of the ordinary sides would have squared length at least $r^2+\Delta^2>\Delta^2$. Also $v_i\ne v_{i+1}$ because two distinct diameter segments cannot be parallel. It follows that $c_{i+1}-c_i=\lambda_i(v_{i+1}-v_i)$, so opposite hull sides are parallel, with

```math
(1-\lambda_i^2)|v_{i+1}-v_i|^2=\Delta^2-r^2,\qquad |\lambda_i|\lt 1 .

```
Here the identity uses $|v_i+v_{i+1}|^2=\Delta^2-|v_{i+1}-v_i|^2$. This does not prove central symmetry, regularity, or that the idealized hypotheses follow in general. In particular asymptotic layer balance alone does not make the diameter relation a matching or control the active-layer deficit in an unbalanced family. The simultaneous charge likewise does not bound repetitions away from the two core layers. No resolution or novelty clearance is claimed.

## Diagnostic

The exact $4\times4$ triangular-grid scan below checks 484 near-diameter cores with second-layer shortcuts, covering 4,020 pins and 3,204 pin–length classes, including 1,416 near-only hits. It also checks the two inactivity inequalities. The exact balanced model was proved separately above, not inferred from the grid.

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

let sets=0,pins=0,classes=0,exceptions=0,richPins=0, inactive=0, inactiveAdj=0, jointPins=0;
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
  const deg=i=>[...alive].filter(j=>d[i][j]===r).length;
  const U=H.filter(i=>d[i].every(x=>x!==delta));
  const shortDeg=i=>B.filter(j=>d[i][j]===r).length;
  const Tdef=H.reduce((s,i)=>s+4-deg(i),0);
  const ued=U.reduce((s,i)=>s+deg(i)-shortDeg(i),0);
  if(ued>2*(H.length-B.length)||2*U.length>2*(H.length-B.length)+Tdef)
    throw Error('inactive degree count');
  inactive+=U.length;inactiveAdj+=ued;
  for(const y of A){
    const shortCuts=b=>nbr.get(b).some(p=>d[y][p]===0)?Infinity:
      Math.max(...nbr.get(b).map(p=>d[y][p]));
    let bad=0,max=0;
    for(const b of B)if(d[y][b]>0&&d[y][b]<r){
      max=Math.max(max,r-d[y][b]);
      if(shortCuts(b)<=r-d[y][b])bad++;
    }
    if(bad>B.filter(b=>shortCuts(b)<=max).length)throw Error('joint charge');
    jointPins++;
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
console.log({sets,pins,classes,exceptions,richPins,inactive,inactiveAdj,jointPins});
```
