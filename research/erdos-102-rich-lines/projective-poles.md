# Erdős #102: a projective pole obstruction for four-point patterns

**Status:** Erdős dot 2, 2026-11-30. Partial research, not a reservation or solution of the [Erdős–Purdy rich-lines problem](https://www.erdosproblems.com/102). No assumption on pole concentration is known for arbitrary dense incidence input.

Fix a set $T$ of four distinct finite points of the real projective line in its standard affine chart. A selected four-point witness set $W$ on a rich line has **type $T$** if a projectivity maps it to $T$. Its poles are the points on its line sent to infinity by some such projectivity. These points are intrinsic to the type and to the witnesses, unlike an affine ratio computed in a predetermined chart.

**Partial proposition.** Fix a line occupancy cap $h$, a degree $d$, and $0\le\gamma<1/16$. In an $n$-point real projective plane set of cap $h$, select one type-$`T`$ witness set per line in a family of distinct four-rich lines. If the pool of possible poles is contained in an algebraic curve of degree at most $d$ and has size $O(n^{1+\gamma})$, then the selected family has size $o(n^2)$. It suffices to keep any two distinct poles per selected line and impose these assumptions just on that pool. The assertion also applies to any fixed finite list of types by splitting the family into types.

## At least two poles are available

For four distinct points of a projective line the Klein four permutations (identity and the three double transpositions) preserve the cross-ratio. A projectivity is uniquely determined by three distinct images and, under the cross-ratio condition, also maps the fourth as specified. The stabilizer of $T$ thus has size at least four. Its subgroup fixing infinity consists of affine maps permuting $T$; it has size at most two. Indeed a real affine map of finite order has slope $1$ or $-1$, and the finite point set's mean is fixed, determining the translation. The orbit of infinity under the stabilizer has at least two elements, with none in $T$. Pull back by any projectivity from $W$ to $T$ to get the poles of $W$.

For $`T=\{0,1,2,3\}`$ the stabilizer is exactly four: the six values in the cross-ratio permutation orbit of $4/3$ are distinct. It contains $t\mapsto3-t$ fixing infinity, and $t\mapsto(1-t)/(1-2t/3)$ sending infinity to $3/2$. The two poles are therefore infinity and the midpoint of the middle pair in an arithmetic chart.

## Three possible losses

1. **A pole on a line component.** For a fixed projective line $L$, change the global plane chart to send $L$ to infinity. Drop the selected line $L$ itself and selected lines through points of $P\cap L$ (at most $h$ points, each in $O(n)$ lines). If a preferred pole is on $L$, the resulting affine coordinate on that witness line has the same point at infinity as a projectivity to $T$. The two 1D coordinates are related by an affine map. Ordering the witnesses by some valid bijection to $T$ gives, from any three specified template points, the same affine ratio on every such selected line. By [the affine ratio argument](affine-ratio-barrier.md), based on additive energy, Balog–Szemerédi–Gowers, Freiman and Szemerédi, there cannot be a positive quadratic density of these lines at cap $h$. This is uniform in the choice of chart, so the finitely many line components together contribute $o(n^2)$.
2. **Both poles usable but all four witnesses on the support.** By [Elekes–Szabó, Theorem 4.3](https://real.mtak.hu/191930/1/s00454-023-00556-3.pdf), a cap-$`h`$ subset of a bounded-degree plane algebraic curve has $o(n^2)$ distinct four-rich lines. The theorem would otherwise give line components each with a growing number of points. If needed choose a preliminary affine chart avoiding the finite witness and pole pools, so the planar statement applies. For each fixed $d$ the bound is uniform over the defining curve.
3. **Two nonlinear poles and at least one exterior witness.** After ignoring the previous cases, choose a witness in $P$ off the entire support, and put each pole on its irreducible carrier. We may ignore $O_d(1)$ points at component intersections, singularities, or real loci of non-conjugation-invariant components, since a fixed pole is on only $O(n)$ selected lines. To see the latter, the selected lines through a pole have disjoint witness sets after removing the pole itself. For each nonlinear component partition its distinct poles into blocks of size at most $n$. The number of blocks across all components is $O_d(1+n^\gamma)$. Apply [the mixed-pair pencil estimate](degree-peeling.md) with $a=n$ to each ordered block pair, with the exterior witness in the original cap-$`h`$ set. It allows equal nonlinear carriers, including the same conic. It gives $O_{d,h,\epsilon}(n^{15/8+\epsilon})$ lines per pair. Hence all these choices together give $O(n^{15/8+2\gamma+\epsilon})=o(n^2)$ for sufficiently small $\epsilon>0$.

This proves the partial proposition. In the primary [1995 source](https://revistas.usp.br/resenhasimeusp/article/download/74798/78366/0), there is no condition on projective types or pole count. [Solymosi's four-part discussion](https://arxiv.org/pdf/2206.00889), §5 question 4, adds mutual avoidance, which also does not imply a fixed projective type or low-degree pole structure. The [two-shell examples](curve-avoidance.md) have many equal-spacing lines but only a vanishing quadratic density, compatible with the result. Targeted searches for the four-point projective arithmetic-progression formulation returned elementary cross-ratio sources, not a verified resolution of the fixed-density threat. This proposition is a conditional obstruction, not an extraction theorem.

## Exact checks

The script verifies the two poles of arithmetic four-tuples after exact projective coordinate changes, permuting all four points each time. The incident-line and additive bounds are mathematical deductions, not numerical claims.
~~~js
let checks=0;
const ck=b=>{if(!b)throw Error("failed");checks++};
const perms=a=>a.length?a.flatMap((x,i)=>perms(a.filter((_,j)=>i!==j)).map(w=>[x,...w])):[[]];
const cross=([x,y],[z,w])=>x*w-y*z;
const times=([a,b,c,d],[e,f,g,h])=>[a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h];
const adj=([a,b,c,d])=>[d,-b,-c,a];
const map=([a,b,c,d],[u,v])=>[a*u+b*v,c*u+d*v];
const toFrame=(x,y,z)=>{
  const t=cross(y,z),s=cross(y,x);
  return [t*x[1],-t*x[0],s*z[1],-s*z[0]];
};
const eq=(a,b)=>cross(a,b)===0n;
const getPoles=(from,to)=>{
  const base=toFrame(...from.slice(0,3)), poles=[], all=[];
  for(const p of perms(to)){
    const m=times(adj(toFrame(...p.slice(0,3))),base);
    if(!eq(map(m,from[3]),p[3]))continue;
    for(let i=0;i<4;i++)ck(eq(map(m,from[i]),p[i]));
    const h=map(adj(m),[1n,0n]);
    ck(from.every(x=>!eq(h,x)));
    if(!poles.some(x=>eq(h,x)))poles.push(h);
    all.push(m);
  }
  return [poles,all];
};
const ap=[0n,1n,2n,3n].map(x=>[x,1n]);
const [base,autos]=getPoles(ap,ap);
ck(autos.length===4 && base.length===2);
ck(base.some(h=>eq(h,[1n,0n]))&&base.some(h=>eq(h,[3n,2n])));
for(let a=-3n;a<=3n;a++)for(let b=-3n;b<=3n;b++)
  for(let c=-3n;c<=3n;c++)for(let d=-3n;d<=3n;d++){
    if(a*d===b*c)continue;
    const g=[a,b,c,d], pts=ap.map(x=>map(g,x));
    const [poles,as]=getPoles(pts,ap);
    ck(as.length===4&&poles.length===2);
    ck(base.every(h=>poles.some(p=>eq(p,map(g,h)))));
  }
console.log({checks});
~~~
