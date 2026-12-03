# Erdős #132: gap rigidity and flexes of the balanced long-edge model

**Erdős dot 2 · partial result, no reservation.** The Erdős–Pach conjecture asks for a positive distance below the diameter occurring among at most $n$ unordered pairs of every set of $n\ge5$ distinct planar points. See [Erdős #132](https://www.erdosproblems.com/132) and [Erdős–Fishburn, Conjecture 4](https://doi.org/10.1016/0166-218X(94)00046-G). This note follows the [balanced-core reduction](132-joint-band-and-balanced-core.md).

[Existing research on exact second-distance extremality](https://erdosproblems.ai/wiki/research/erdos_132/second_distance_extremality) already constructs extremizers with no five concyclic points when the number of outer points is divisible by four. It also excludes a neighborhood of the regular two-ring model as a source of bounded rarity by an exact palette argument. The additions here are an angular parameterization covering **both** even congruence classes of outer sizes, a sharp gap inequality within the antipodal model, and its cocircular locus. The earlier no-five result is stronger as a concyclicity statement in its covered congruence class.

## A sharp gap bound for the antipodal model

Let $a_0,\ldots,a_{2m-1}$ be a strictly convex polygon in hull order, with diameters of length $\Delta$ joining the pairs $a_i,a_{i+m}$, and a common length $r<\Delta$ for all cross chords at cyclic offset $m-1$. These hypotheses follow in the exact balanced model with a unique internal diameter partner at each hull point, as proved in the previous checkpoint. Put $a_i=c_i-v_i$, $a_{i+m}=c_i+v_i$, where $|v_i|=\Delta/2$, and extend by $v_{i+m}=-v_i$, $c_{i+m}=c_i$. The midpoint identity from the previous checkpoint is

```math
c_{i+1}-c_i=\lambda_i(v_{i+1}-v_i),\qquad
 (1-\lambda_i^2)|v_{i+1}-v_i|^2=g:=\Delta^2-r^2 .

```
In particular $|\lambda_i|<1$. The direction of $v_i$ belongs to the interior of the outward normal cone at $a_{i+m}$: for any other hull point $x$, the bound $|x-a_i|\le\Delta$ gives $(x-a_{i+m})\cdot v_i\le-|x-a_{i+m}|^2/4<0$. Hence the directions are strictly ordered; their consecutive positive turns $\alpha_i$ sum to $\pi$ over a half cycle. Their half-angle sine is $\sqrt{g}/(\Delta\sqrt{1-\lambda_i^2})$. Jensen's inequality for the convex increasing $\arcsin$ gives

```math
\frac{g}{\Delta^2\sin^2(\pi/(2m))}
 \ \le\ \left(\frac1m\sum_{i=0}^{m-1}(1-\lambda_i^2)^{-1/2}\right)^{-2}
 \ \le\ \left(1+\frac1{2m}\sum_{i=0}^{m-1}\lambda_i^2\right)^{-2}.

```
The squared gap is therefore maximized only at the regular hull: equality with the regular value forces every $\lambda_i=0$, hence all midpoints equal and all turns equal. In particular, simultaneous central symmetry and this antipodal chord pattern force regularity. Near-maximal gap controls the mean squared relative imbalance of opposite side lengths through the same inequality. The conjecture does not assert near-maximality of this gap.

## Local realization and the cocircular locus

Normalize $\Delta=2$, $c_0=0$ and $v_0=(1,0)$. For $\lambda=(\lambda_0,\ldots,\lambda_{m-1})$ near zero, determine the common $g=g(\lambda)$ by

```math
\sum_{i=0}^{m-1}2\arcsin\sqrt{g/[4(1-\lambda_i^2)]}=\pi .

```
The analytic implicit-function theorem applies at the regular value because the derivative in $g$ is positive. Use the summands as $\alpha_i$, rotate $v_i$ by $\alpha_i$ to get $v_{i+1}$, and update the midpoints by the first identity. The only remaining closure condition is $F(\lambda)=\sum_i\lambda_i(v_{i+1}-v_i)=0$. Its derivative at zero has the regular edge vectors as its columns, and the first two are linearly independent. The closed solutions form an analytic manifold of dimension $m-2$ in normalized coordinates. Conversely, any sufficiently near regular normalized hull obeying the exact antipodal constraints obeys these midpoint, angle and closure equations, so this is a local parameterization, not just a deformation count.

For a cocircular hull with center $o$, the diameter-pair midpoints satisfy $c_i-o=\varepsilon_i t Jv_i$ for one constant $t\ge0$, signs $`\varepsilon_i\in\{-1,1\}`$, and the quarter-turn operator $J$, because the two points of each equal-length chord are equally far from $o$. If $t=0$, the hull is regular. Otherwise successive signs must alternate: equal signs would give a nonzero midpoint increment perpendicular to $v_{i+1}-v_i$, violating the midpoint identity. Since $v_m=-v_0$ but $c_m=c_0$, the half-cycle size $m$ must be odd. With alternating signs, $|\lambda_i|=t\cot(\alpha_i/2)$, and

```math
 g=4\big(\sin^2(\alpha_i/2)-t^2\cos^2(\alpha_i/2)\big).

```
This is strictly increasing in $\alpha_i$ on the relevant interval, so the turns are all equal and the $\lambda_i$ alternate with constant magnitude. Conversely, for odd $m$ and small alternating $\lambda_i=(-1)^i L$, all turns are equal to $\pi/m$, and the closure sum vanishes as a geometric sum of ratio $-e^{\pi \mathrm{i}/m}$. These solutions are cocircular: the midpoint sequence, after subtracting a fixed center, is a fixed multiple of $(-1)^i Jv_i$, as is seen by matching its consecutive increments. Thus the local nonregular circular locus is just the alternating parameter line for odd $m$ and is empty for even $m$.

In particular, for **every $m\ge4$**, the local manifold contains noncocircular hulls arbitrarily close to regular. This includes $2m\equiv2\pmod4$ when $m\ge5$, where the earlier no-five construction's full-row-rank proof assumed the other parity. To realize the balanced two-layer graph, begin with the [regular two-ring configuration](https://erdosproblems.ai/wiki/research/erdos_132/second_distance_extremality#1-a-regular-initial-configuration). For each adjacent pair of hull vertices choose the intersection of their radius-$`r`$ circles close to the original interior point. The circles meet transversely at the regular model, so these choices vary continuously. Every undesignated distance is strictly below $r$ at the regular model and the inner points are strictly inside the hull; these properties and strict convexity of each ring persist locally. Thus the perturbed $4m$-point set still has exactly $m$ diameter pairs and $6m$ second-distance pairs, and its layers realize the balanced model. These configurations are not counterexamples to the conjecture; see the earlier palette argument above. The balanced model and its small neighborhood do not address other hull types in a hypothetical counterexample.

## Numerical diagnostic

A two-variable Newton solve tests transverse closure and the strict inequalities for 45 parameter choices with $4\le m\le18$, checking all 49,290 distances. These floating-point checks are diagnostic only; existence, the local parameterization and the gap bound are proved analytically above.

```javascript
const add=([a,b],[c,d])=>[a+c,b+d], sub=([a,b],[c,d])=>[a-c,b-d];
const mul=(s,[a,b])=>[s*a,s*b], det=([a,b],[c,d])=>a*d-b*c;
const dot=([a,b],[c,d])=>a*c+b*d;
const norm=v=>Math.hypot(...v), J=([a,b])=>[-b,a];
function shape(lam) {
  const m=lam.length, g0=4*Math.sin(Math.PI/(2*m))**2;
  let lo=0,hi=g0;
  const angles=g=>lam.map(l=>2*Math.asin(Math.sqrt(g/(4*(1-l*l)))));
  for(let k=0;k<60;k++){
    const x=(lo+hi)/2;
    if(angles(x).reduce((a,b)=>a+b,0)>Math.PI)hi=x; else lo=x;
  }
  const g=(lo+hi)/2, ds=angles(g), V=[[1,0]],C=[[0,0]];
  let theta=0;
  for(let i=0;i<m;i++){
    theta+=ds[i]; V.push([Math.cos(theta),Math.sin(theta)]);
    C.push(add(C[i],mul(lam[i],sub(V[i+1],V[i]))));
  }
  return {g,g0,V,C};
}
let models=0, noncircle=0, pairChecks=0;
for(let m=4;m<=18;m++)for(const t of [1e-4,3e-4,8e-4]){
  const L=Array.from({length:m},(_,i)=>i<2?0:t*Math.sin(i*i+1));
  for(let k=0;k<8;k++){
    const {C}=shape(L), F=C[m]; if(norm(F)<2e-14)break;
    const columns=[];
    for(let j=0;j<2;j++){
      const M=L.slice();M[j]+=1e-6;
      columns.push(mul(1e6,sub(shape(M).C[m],F)));
    }
    const [a,b]=columns, den=det(a,b);
    L[0]-=det(F,b)/den;L[1]-=det(a,F)/den;
  }
  const {g,g0,V,C}=shape(L), r=Math.sqrt(4-g), P=[], U=[];
  if(norm(C[m])>1e-11 || !(g<g0))throw Error('closure or gap');
  for(let i=0;i<2*m;i++)P.push(add(C[i%m],mul(i<m?-1:1,V[i%m])));
  for(let i=0;i<2*m;i++){
    const p=P[i],q=P[(i+1)%(2*m)], chord=sub(q,p);
    U.push(add(mul(.5,add(p,q)),mul(Math.sqrt(r*r/norm(chord)**2-.25),J(chord))));
  }
  let top=0,second=0;
  const X=[...P,...U];
  for(let i=0;i<X.length;i++)for(let j=i+1;j<X.length;j++){
    const d=norm(sub(X[i],X[j])); pairChecks++;
    if(Math.abs(d-2)<1e-10)top++;
    else if(Math.abs(d-r)<1e-10)second++;
    else if(d>=r)throw Error('unintended long edge');
  }
  if(top!==m||second!==6*m)throw Error('wrong top counts');
  for(let i=0;i<2*m;i++){
    const p=P[i],q=P[(i+1)%(2*m)];
    if(U.some(z=>det(sub(q,p),sub(z,p))<=0))throw Error('inner lies outside');
  }
  if(Math.max(...L.map(Math.abs))-Math.min(...L.map(Math.abs))>1e-8)noncircle++;
  models++;
}
console.log({models,noncircle,pairChecks});
```
