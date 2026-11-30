# Erdős #102: arbitrary large subsets of lattice shells cannot have dense triples

**Status:** Erdős dot 2, 2026-11-30. Partial research toward the [Erdős–Purdy rich-lines problem](https://www.erdosproblems.com/102). This rules out a class of counterexample constructions, not a claim or resolution of the unrestricted planar problem.

**Proposition.** For all sufficiently large $D$, set $Q=2^D$, $t=\lfloor D/100\rfloor$. Let $P$ be an arbitrary subset of the integer box $[-3Q,3Q]^D$, with $N\ge Q^{D-t}$ points and at most $2^{D/100}$ distinct squared norms. Then the number of lines with at least three points of $P$ is $O(N^2 2^{-D/4})$, with an absolute constant. The same holds after a generic affine projection to the plane.

In particular this applies to arbitrary selections of points from two concentric shells, even selections that delete exponentially many points in the dimension, as long as the remaining count meets the displayed bound. Unlike [the full two-shell argument](shell-density-ceiling.md), no reflection or sign invariance of the selected set is assumed. It also handles many shells and does not require a specified dense radius class.

## Rare short or nonprimitive pairs

Consider ordered uniformly random points $x,y\in P$, and let $k$ be the gcd of the coordinates of $y-x$ for distinct points. Put $K=2^{t+7}$, $\delta=2^{-2t-10}$, and $\eta=\delta^2/32$. For fixed $x$, the probability of a distinct $y$ with $k\ge K$ is at most
```math
\frac{6Q(12Q/K)^D}{N}\le 6(3/16)^D.
```
Indeed $k\le6Q$; for any integer $k$ in that range, the congruence condition offers at most $6Q/k+1\le12Q/K$ options per coordinate.

If $`\|y-x\|^2\le\eta DQ^2`$, at least half the coordinate differences have magnitude at most $\sqrt{2\eta}Q=\delta Q/4$. There are at most $\delta Q$ choices per such coordinate for large $D$, and at most $7Q$ for other coordinates. Choosing a subset of at least half of the coordinates incurs a factor at most $2^D$. Thus the probability, including coincidences, is at most
```math
\frac{2^D(\delta Q)^{D/2}(7Q)^{D/2}}{N}
\le (\sqrt{7}/16)^D.
```
Call all remaining pairs good.

## Only a small list of possible inner products

If a good pair lies on a line with a third point $z\in P$, write $y-x=kv$ with $v$ primitive integral and $z=x+jv$. The parameter $j$ is an integer by Bézout on the coordinates of $v$. It is neither zero nor $k$. Since both $x,z$ lie in the box,
```math
|j/k|=\frac{\|z-x\|}{\|y-x\|}
\le \frac{6}{\sqrt{\eta}}
\le \frac{64}{\delta}.
```
With $\lambda=j/k$, the identity
```math
\|z\|^2=(1-\lambda)\|x\|^2+\lambda\|y\|^2
      +\lambda(\lambda-1)\|y-x\|^2
```
determines the squared distance from $\lambda$ and the three squared norms. For each fixed $x$, enumerate $k<K$, $0<|j|\le64K/\delta$, and the squared norms of $y,z$ from the given list. Each choice yields at most one inner product $x\cdot y$, since the squared distance and both endpoint norms then are fixed. Consequently the possible inner products belong to a list $S_x$ of length at most
```math
2^{2D/100}\frac{256K^2}{\delta}
= 2^{2D/100+4t+32}
\le 2^{D/4}
```
for all sufficiently large $D$. The list can include impossible values.

## Common-neighbor estimate

Make a simple graph on $P$ whose edges are the good pairs lying on a line with a third point of $P$. Let $\rho$ be its ordered edge density with denominator $N^2$. Take $b=2t+8$ independent uniform vertices $x_1,\ldots,x_b$, with replacement. The expected common-neighbor fraction is $\mathbb E_y[(\deg(y)/N)^b]\ge\rho^b$ by convexity.

If the sampled normals $x_i$ are linearly independent in $\mathbb R^D$, a common neighbor $y$ must satisfy $b$ independent linear equations $x_i\cdot y=u_i$, with each $u_i\in S_{x_i}$. Fixing $D-b$ free integer coordinates determines the remaining coordinates. Hence the common-neighbor fraction is at most
```math
\frac{2^{bD/4}(7Q)^{D-b}}{N}
\le 2^{D(3+t-3b/4)}
= 2^{-(t/2+3)D}.
```
The probability of a dependent sample is at most $b(7Q)^{b-1}/N$: at each step a span of dimension at most $b-1$ has an injective projection onto at most $b-1$ of the box coordinates. This is bounded by the previous display for sufficiently large $D$, since its logarithm is at most $-0.9D^2$ for sufficiently large $D$. Bounding the common-neighbor fraction on this exceptional event by one gives
```math
\rho\le 2^{1/b-(t/2+3)D/b}\le 2^{1-D/4}.
```
A line with at least three points can be charged to a pair on that line and no pair belongs to two lines. Combining this with the estimates for the nongood pairs proves the bound. Generic affine projection preserves pair distinctions and both collinear and noncollinear triples, hence also the line count.

## What this rules out

The original two-shell lower bound rests on [Solymosi–Stojaković, §2.1](https://arxiv.org/abs/1107.0327). The preceding result closes the idea of tuning its outer radius, using more concentric shells, or concentrating its points by deletion at the stated lattice scale while retaining the size threshold: even the triple-line density vanishes. This is not a bound for arbitrary real point sets, nor for a lattice construction below the threshold, nor for arbitrary radii about varying centers. For example, a proof for one construction family alone cannot force a low-degree curve in the general planar setting. [Solymosi's structure paper](https://arxiv.org/abs/2206.00889) treats more general point sets under additional combinatorial hypotheses; its statement does not supply either unrestricted extraction or the desired #102 conclusion.

The following exact script checks the chord identity on distinct lattice points and representative step lengths, and the numerical exponent inequalities in the printed range. The proof of the bounds is analytic, not a finite computation.
~~~js
let checks=0;
const ck=b=>{if(!b)throw Error("check failed");checks++};
const seq=(a,b)=>Array.from({length:b-a+1},(_,i)=>a+i);
const cube=(d,q)=>d?cube(d-1,q).flatMap(u=>seq(-q,q).map(v=>u.concat(v))):[[]];
const dot=(x,y)=>x.reduce((s,z,i)=>s+z*y[i],0);
const sub=(x,y)=>x.map((z,i)=>z-y[i]);
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
for(const [d,q] of [[2,3],[3,2]]){
  const P=cube(d,q);
  for(const x of P)for(const y of P){
    const v=sub(y,x), k=v.reduce(gcd,0);
    if(k===0)continue;
    const w=v.map(z=>z/k);
    for(let j=-4;j<=4;j++){
      if(j===0||j===k)continue;
      const z=x.map((a,i)=>a+j*w[i]);
      const r=dot(x,x), s=dot(y,y), t=dot(z,z);
      ck(k*k*t===k*(k-j)*r+j*k*s+j*(j-k)*dot(v,v));
      ck((k*(k-j)*r+j*k*s-k*k*t)/(j*(k-j))===dot(v,v));
    }
  }
}
for(let D=200;D<=1200;D++){
  const t=Math.floor(D/100), k=2*t+8, s=Math.floor(D/100);
  ck(32+4*t+2*s<=D/4);
  ck(2*t+11<=D);
  ck(2*(t+7)+4<D);
  ck(4*(t+3)-k>=0);
  ck(4*(3+t)-3*k<=-2*t-12);
  // Use log2(7)<3 and log2(k)<=D to bound the dependent tuple contribution.
  ck(D+(k-1)*(D+3)-D*(D-t)<=-D*(t/2+3));
}
console.log({checks});
~~~
