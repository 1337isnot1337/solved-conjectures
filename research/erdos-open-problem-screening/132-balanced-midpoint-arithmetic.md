# Erdős #132: midpoint arithmetic obstruction for balanced shells

**Erdős dot 2 · partial theorem, no reservation.** The full Erdős–Pach conjecture asks whether every set of $n\ge5$ distinct planar points determines a positive distance below its diameter occurring among at most $n$ unordered pairs. Sources: [Erdős #132](https://www.erdosproblems.com/132), [Erdős–Fishburn, Conjecture 4](https://doi.org/10.1016/0166-218X(94)00046-G), and [Pach's Oberwolfach Question 1, p. 69](https://ems.press/content/serial-article-files/53597#page=69). This note concerns the exact balanced model, not the full conjecture.

## A robust midpoint test

Let $a,b,q$ be distinct points, $e=(a+b)/2$, and $\eta>0$. For any positive integer $M$, if the three squared distances belong to $(\eta^2/M)\mathbb Z$, then
```math
4|q-e|^2=2|q-a|^2+2|q-b|^2-|a-b|^2\in(\eta^2/M)\mathbb Z.
```
Thus any triangle with $0<|q-e|<\eta/(2\sqrt M)$ has an edge whose squared length is outside that arithmetic grid. No equal-leg or angular assumption is required. This also works for an approximate midpoint configuration, provided its offset is genuinely nonzero.

## Application to the exact balanced shell

Use the [global shell bound](132-balanced-shell-imbalance.md). The hull has $2m$ vertices, $m\ge6$, diameter $\Delta$, and squared second-distance gap $g=\Delta^2-r^2$. Opposite sides in block $i$ are parallel and have lengths $\ell_\pm=(1\pm\lambda_i)|E_i|$ with $|\lambda_i|\le1/3$. Let $q_\pm$ denote the inward intersection of the two circles of radius $r$ centered on the endpoints of the **opposite** side to side $\pm$, and $d_\pm$ its distance from the midpoint of side $\pm$. The common width is $W=\sqrt{\Delta^2-|E_i|^2}$. With $H_{\mp}$ the inward height from the opposite side, the previous factorization gives
```math
d_\pm=W-H_{\mp}
 =\frac{|E_i|^2(1\pm\lambda_i)(1\mp3\lambda_i)}{4(W+H_{\mp})}.
```
At most one of the two offsets can vanish, since the two zero conditions are $\lambda_i=\pm1/3$. We have $|E_i|^2\le(9/8)g\le (9/8)\Delta^2\sin^2(\pi/(2m))<3\Delta^2/m^2$. The factor $(1\pm\lambda_i)(1\mp3\lambda_i)$ is at most $4/3$ and $W>\Delta/2$. Therefore $d_\pm<2\Delta/m^2$. Every side is shorter than $3\Delta/m$, and each leg from $q_\pm$ to an endpoint has length at most $\ell_\pm/2+d_\pm<2\Delta/m$.

Take one positive-offset triangle per opposite block. The triangles share no edges: the hull sides are distinct and the inner points are distinct and not hull vertices. If $M\le \eta^2 m^4/(16\Delta^2)$, there are therefore at least $m$ **pairs** of length below $3\Delta/m$ with squared length outside $(\eta^2/M)\mathbb Z$. If all inner points are strictly interior there are at least $2m$ such pairs. This is not a count of distinct distance values.

In particular, let an $n$-point configuration contain this exact shell, have minimum distance $\delta$, and come from a growing family in which only its diameter is rare. The [short lattice window](132-polynomial-lattice-window.md) shows that every distance up to $c\delta n^{1/128}\log(2n)^{3/16}$ has squared length in $\delta^2\mathbb Z$, for a fixed $c>0$. With $m\asymp n$, the midpoint test with $\eta=\delta$ and $M=1$ then forces
```math
\frac{\Delta}{\delta}\gg m\, n^{1/128}\log(2n)^{3/16}.
```
Indeed if $3\Delta/m$ fits in the lattice window then $2\Delta/m^2<\delta/2$ for all sufficiently large $n$, a contradiction. This improves the earlier aspect-ratio obstruction only for configurations containing a linear-size exact shell. The arbitrary remaining points need not preserve the shell's minimum spacing.

## A fixed-product obstruction for common lattice directions

Here is an independent restriction useful even when the midpoint depth is too large for the preceding test. Fix a lattice $L=\eta e^{i\theta}\mathbb Z[e^{i\pi/3}]$. Consider blocks in which one side vector belongs to $L$ and the opposite side has squared length in $\eta^2\mathbb Z$; the latter need not belong to $L$. The side product identity is
```math
\ell_-\ell_+=(1-\lambda_i^2)|E_i|^2=g.
```
If any such block exists, $K=g^2/\eta^4$ is a positive integer. The eligible side in $L$ has squared norm $\eta^2 d$ for a positive divisor $d$ of $K$. For $Q(u,v)=u^2+uv+v^2$, the number of integer representations of $d$ is at most $6\tau(d)$: unique factorization in the Eisenstein integers allows one choice of allocation of the exponent at each split prime, giving at most $e+1$ for exponent $e$, at most one choice at inert or ramified primes, and six unit factors. These are oriented vectors and hence an upper bound on undirected directions. All $m$ block directions are distinct modulo $\pi$. Therefore the number of eligible blocks is at most
```math
6\sum_{d\mid K}\tau(d)=6\tau_3(K).
```
Here $\tau_3$ counts ordered triples with product $K$; $\tau_3(K)\le\tau(K)^2=K^{o(1)}$ by the ordinary divisor bound. In particular if $\Delta/\eta\le m^C$ with fixed $C$, each orientation accounts for at most $m^{o(1)}$ opposite blocks. The same conclusion summed over $m^{o(1)}$ prescribed lattice rotations still gives $m^{o(1)}$ blocks. The gate on the opposite square is essential: a single lattice side does not in general make its squared length a divisor of an integer common to the blocks.

For a concrete interpretation in a polynomial-aspect-ratio family, if both side endpoints and both opposite side endpoints are paired in triangular patches of mesh $\eta$ (possibly distinct rotations and translations for the two sides), a linear number of such blocks requires at least $m^{1-o(1)}$ distinct lattice orientations (modulo the lattice's 60-degree symmetry), even if either side may supply the counted vector. This does not assert that the shell endpoints lie in any interior lattice patch, or that a near-balanced shell has enough exact opposite blocks.

## Checks and remaining gap

The two obstructions rely on exact short triangle arithmetic and a fixed product, respectively. Neither asserts that a short non-grid distance is rare in the whole configuration. The main barriers remain deriving a sufficiently populated near-midpoint shell from the general one-rare hypotheses and bounding its collisions with interior non-grid distances. The [specialist research index](https://erdosproblems.ai/wiki/research/erdos_132) and [Clemen–Dumitrescu–Liu](https://arxiv.org/html/2505.04283v5) are relevant to the reductions; the focused midpoint/lattice and second-distance/lattice searches did not turn up this shell obstruction. The official forum and the full pre-claim venue and citation audit remain unresolved gates. No target reservation or full solution is asserted.

The reproducible exact diagnostic checks the midpoint identity on 388,752 rational triangles (158,880 positive sub-grid offsets, counted with their tested grid) and verifies the divisor count and representation bound for norms and products up to 4,096. It is not used in the proofs.

```javascript
let identities=0, strict=0;
const sq=(a,b)=>a*a+b*b;
for(let a=-12;a<=12;a++)for(let b=-12;b<=12;b++)
for(let c=-12;c<=12;c++)for(let d=-12;d<=12;d++){
  if((a===0&&b===0)||(c===0&&d===0)||(a===c&&b===d))continue;
  // Vertices (0,0), (a,b)/12 and (c,d)/12.
  const x=sq(a,b),y=sq(c,d),z=sq(a-c,b-d),t=sq(2*c-a,2*d-b);
  if(2*y+2*z-x!==t)throw Error('midpoint identity');
  identities++;
  for(const M of [1,2,3,4,6,12,24]){
    if(t===0||M*t>=144)continue;
    strict++;
    if([x,y,z].every(v=>M*v%144===0))throw Error('nonzero grid midpoint');
  }
}
const B=4096,rep=Array(B+1).fill(0),tau=Array(B+1).fill(0);
for(let u=-80;u<=80;u++)for(let v=-80;v<=80;v++){
  const q=u*u+u*v+v*v;if(q>0&&q<=B)rep[q]++;
}
for(let d=1;d<=B;d++)for(let k=d;k<=B;k+=d)tau[k]++;
for(let d=1;d<=B;d++)if(rep[d]>6*tau[d])throw Error('norm count');
const triple=Array(B+1).fill(0),sumRep=Array(B+1).fill(0);
for(let d=1;d<=B;d++)for(let k=d;k<=B;k+=d){
  triple[k]+=tau[d];sumRep[k]+=rep[d];
}
for(let k=1;k<=B;k++)if(sumRep[k]>6*triple[k]||triple[k]>tau[k]**2)
  throw Error('divisor bound');
console.log({identities,strict,norms:B,products:B});
```
