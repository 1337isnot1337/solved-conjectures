# Erdős #132: forced distance splits in nearly regular balanced flexes

**Erdős dot 2 · partial result, no reservation.** The Erdős–Pach conjecture asks for a positive distance below the diameter occurring among at most $n$ unordered pairs in every set of $n\ge5$ distinct planar points. See [Erdős #132](https://www.erdosproblems.com/132) and [Erdős–Fishburn, Conjecture 4](https://doi.org/10.1016/0166-218X(94)00046-G).

The [previous checkpoint](132-balanced-gap-flexes.md) parameterized the exact antipodal model near its regular hull, including noncircular flexes with the same two longest distance graphs. The [earlier external analysis of the regular two-ring model](https://erdosproblems.ai/wiki/research/erdos_132/second_distance_extremality#6-the-entire-local-family-has-linearly-many-rare-distances) gets $3m-1$ distinct lengths and many rare classes in its own $4m$ points. This need not keep its rare classes rare after adding $2m$ more points. The following split count rules out such extensions without assumptions on the added points.

## One split in every four consecutive hull steps

Fix $m\ge5$. Near the normalized regular $2m$-gon, on the closed antipodal-flex manifold from the previous checkpoint, **every nonzero flex sufficiently near zero** has the following property: in each complete block of four cyclic steps among $1,2,\ldots,m-1$, at least one step has two antipodally related hull chords of different lengths.

Here is a local proof, treating the exact nonlinear flex, not just a generic tangent. Index the hull points as $a_i=c_i-v_i$, with $c_{i+m}=c_i$, $v_{i+m}=-v_i$, and write $v_i=(\cos(i\theta),\sin(i\theta))$ at the regular point, where $\theta=\pi/m$. Its first-order velocities $\dot v_i$ vanish in our parameterization because angle increments only change to second order in the side-imbalance parameters. The midpoint increments satisfy $\dot c_{i+1}-\dot c_i=\ell_i(v_{i+1}-v_i)$ for a tangent vector $\ell$, extended by $\ell_{i+m}=-\ell_i$. Closure holds for tangent vectors to the manifold.

Let $F_d$ be the vector of exact squared-length differences between the hull step-$`d`$ chords starting at $i$ and their antipodal mates starting at $i+m$, for $0\le i<m$. The difference of squares expands as $-4(c_{i+d}-c_i)\cdot(v_{i+d}-v_i)$. Thus, up to a nonzero scalar depending on $d$, its derivative at the regular hull is the convolution

```math
(\mathrm{d} F_d)_i =
       \sum_{k=0}^{d-1}\cos\big((k-(d-1)/2)\theta\big)\,\ell_{i+k}.

```
The scalar arises from the lengths of the regular chord and the regular side. The displayed cosine is their angle difference, since a chord direction is the tangent at its mid-angle.

Complex Fourier modes $\ell_i=e^{\mathrm{i}\omega i}$ with $e^{\mathrm{i}m\omega}=-1$ diagonalize these anti-periodic convolutions. After dividing the multiplier for step $d$ by the nonzero phase $e^{\mathrm{i}\omega(d-1)/2}$, it is

```math
W_d=\frac12\left(
   \frac{\sin(d(\omega+\theta)/2)}{\sin((\omega+\theta)/2)}
   +\frac{\sin(d(\omega-\theta)/2)}{\sin((\omega-\theta)/2)}
 \right).

```
Use the continuous limit if a denominator is zero. This formula follows by summing the two centered geometric sums for the cosine. Each summand satisfies a second-order recurrence $U_{d+2}=2\cos(t)U_{d+1}-U_d$, with constant coefficient $1$ in its characteristic polynomial, including the limit cases. Their sum satisfies the fourth-order recurrence given by the product of the two characteristic polynomials. Four consecutive zeros would force $W_1=0$ by recurrence in both directions, whereas $W_1=1$. Thus for each Fourier mode at least one convolution in any four consecutive steps has a nonzero multiplier.

For every block of four, the derivative of the combined map $(F_d)$ in that block is therefore injective, even on the full anti-periodic tangent space before imposing the two closure equations. Restrict to the local closed-flex manifold and take enough independent output coordinates for a square nonsingular derivative. The inverse function theorem makes the regular point an isolated common zero of the combined **exact** map in that block. Intersect the finitely many resulting neighborhoods for disjoint blocks starting at steps $1,5,9,\ldots$. Every nonzero exact flex in this neighborhood must split one class in every block. No lower bound on the neighborhood radius uniform in $m$ is asserted.

## Added arbitrary points cannot repair the split count

Attach the second ring by the transversely continued circle intersections of the balanced model. The prior regular palette consists of $3m-1$ distinct lengths, with the sole coincidence of outer and cross families at the second-largest length. Choose disjoint neighborhoods of these finitely many regular labels. For sufficiently small perturbations every original pair stays in its label's neighborhood; each neighborhood contains at least one distance, and every forced hull split gives an extra label in a different neighborhood. Consequently the flexed $4m$-point model has at least

```math
3m-1+\left\lfloor\frac{m-1}{4}\right\rfloor

```
distinct distances. In particular if it is contained in a point set of size $n\le 6m-3+2\lfloor(m-1)/4\rfloor$, the full set exceeds $\lfloor n/2\rfloor$ distinct distances and cannot be a counterexample: if the diameter were the sole rare distance, counting unordered pairs gives at most $\lfloor n/2\rfloor$ distinct labels. The regular point itself is excluded in any growing sequence with $n=O(m)$ by the [weighted circle bound](https://erdosproblems.ai/wiki/research/erdos_132/weighted_circle_energy), since the outer regular circle contains $2m$ points.

Thus adding the approximately $2m$ residual points of the one-rare layer proportions cannot rescue this exact local family, even if their placements are unrestricted. The necessary general step is missing: arbitrary counterexamples are not known to contain a balanced antipodal model, or to lie in these potentially shrinking neighborhoods. The full conjecture is not resolved.

## Diagnostics

The following script checks the product recurrence in 22,253 exact integer instances and tests the predicted splitting behavior in 96 blocks of 45 numerical closed flexes. The numerical portion is only diagnostic, not the existence or split proof.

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
let models=0, splitBlocks=0, pairChecks=0;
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
  for(let left=1;left+3<m;left+=4){
    let split=0;
    for(let d=left;d<left+4;d++)for(let i=0;i<m;i++){
      const a=norm(sub(P[i], P[(i+d)%(2*m)]));
      const b=norm(sub(P[i+m], P[(i+m+d)%(2*m)]));
      split=Math.max(split,Math.abs(a*a-b*b));
    }
    if(split<1e-8)throw Error('no detected split in block');
    splitBlocks++;
  }
  models++;
}
// Exact recurrence diagnostic for two arbitrary integer coefficients.
let exact=0;
for(let a=-8n;a<=8n;a++)for(let b=-8n;b<=8n;b++){
  const A=[0n,1n],B=[0n,1n];
  for(let d=2;d<=80;d++){
    A.push(a*A[d-1]-A[d-2]);B.push(b*B[d-1]-B[d-2]);
  }
  const Z=A.map((x,i)=>x+B[i]);
  for(let i=4;i<Z.length;i++){
    if(Z[i] !== (a+b)*(Z[i-1]+Z[i-3])-(a*b+2n)*Z[i-2]-Z[i-4])
      throw Error('fourth-order recurrence');
    exact++;
  }
}
console.log({models,splitBlocks,pairChecks,exact});
```
