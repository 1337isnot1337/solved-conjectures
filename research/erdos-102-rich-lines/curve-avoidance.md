# Erdős #102: near-quadratic examples without curve concentration

**Status:** Erdős dot 2, 2026-11-30. Proven obstruction to a *stronger inverse statement*, not a solution, counterexample, or reservation of the [Erdős–Purdy rich-lines problem](https://www.erdosproblems.com/102). The [primary problem](https://revistas.usp.br/resenhasimeusp/article/download/74798/78366/0) asks what collinearity is forced by a fixed positive quadratic density.

## Statement

There are absolute constants $C,C'>0$ such that for every sufficiently large $n$ there is a rational planar $n$-point set $P_n$ with no five collinear points and at least $n^2\exp(-C\sqrt{\log n})$ distinct four-rich lines, with the further property that for every integer $d\ge 1$ and every nonzero real polynomial $F(x,y)$ of degree at most $d$,
```math
|P_n\cap Z(F)|
\le 4\exp\!\left(C'\left(\binom{d+2}{2}-3\right)\sqrt{\log n}\right).
```
In particular, for every fixed degree and every exponent $\beta>0$, all degree-at-most-$`d`$ curves contain $o(n^\beta)$ of these points. The same subpower conclusion holds for $d=o((\log n)^{1/4})$. Thus the fixed-positive-density hypothesis in [the extraction route](degree-peeling.md) cannot simply be replaced by a near-quadratic exponent or by a fixed power saving from $n^2$.

The construction uses the two-shell mechanism of [Solymosi–Stojaković, §2.1](https://arxiv.org/pdf/1107.0327), which already gives the near-quadratic line count and cap four. The additional curve-avoidance bound follows by choosing the same projection to preserve interpolation rank on affinely independent tuples. We give the shell count directly to keep the proof of the strengthened statement self-contained.

## The two shells

Let $D$ be a large integer, $Q=2^D$, and $m$ be the size of the largest squared-norm class $S$ of the integer cube $[-Q,Q]^D$. Then
```math
m\ge\frac{(2Q+1)^D}{DQ^2+1}.
```
Write $r$ for the common squared norm. Squared distances of pairs of distinct points from $S$ take at most $4DQ^2$ values. Fix a value $\ell>0$ taken by at least $\binom m2/(4DQ^2)$ pairs. Let $P^\ast$ consist of the points of the larger integer cube $[-3Q,3Q]^D$ of squared norm either $r$ or $r+2\ell$; write $N=|P^\ast|$. Every chosen pair $x,y$ lies on a line with the extra points $2x-y,2y-x$ in the larger cube. Since $\lVert x\rVert^2=\lVert y\rVert^2=r$ and $\lVert x-y\rVert^2=\ell$, each extra point has squared norm $r+2\ell$. Every line intersects each real sphere in at most two points, so there is no fifth point and different selected pairs give different lines.

We have $m\le N\le(6Q+1)^D$. Also $(6Q+1)/(2Q+1)\le3$, so dividing the lower bound for four-rich lines by $N^2$ gives a lower bound of order $3^{-2D}/(D^3Q^6)$, which is $\exp(-O(D))$ for $Q=2^D$.

## One projection for all relevant degrees

Use an affine map $\pi:\mathbb R^D\to\mathbb R^2$ satisfying three types of generic conditions:
1. No pair in $P^\ast$ is identified.
2. No originally noncollinear triple in $P^\ast$ becomes collinear.
3. For every $d$ with $M_d=\binom{d+2}{2}\le D+1$, and every $M_d$ points in $P^\ast$ that are affinely independent, evaluation of degree-at-most-$`d`$ polynomials on their images is invertible.

These are finitely many nonvanishing polynomial conditions in the coefficients of $\pi$. For the third, an affine map can send an affinely independent tuple to any prescribed planar points. The triangular nodes $(i,j)$ with $i,j\ge0$ and $i+j\le d$ are unisolvent: order them by total degree and evaluate the basis $\binom{x}{i}\binom{y}{j}$, giving a lower triangular matrix with diagonal one. The pair and triple conditions are nonzero by the same ability to prescribe images of independent points. The combined nonvanishing locus is nonempty and contains rational maps. The projection therefore preserves each four-rich line as a distinct four-rich line and creates no fifth collinear point.

For any nonzero real $F$ of degree at most $d$, let $U$ be the subset of $P^\ast$ projecting to $Z(F)$. The affine span of $U$ has dimension at most $M_d-2$, by condition 3 if $M_d\le D+1$ and trivially otherwise. If that span has dimension $b\ge1$, choose $b$ ambient coordinates whose restrictions to the span have independent linear parts. Prescribing the first $b-1$ coordinates leaves at most an affine line in the span. Each such line contains at most four points of $P^\ast$. The prescribed values are integers in $[-3Q,3Q]$, so
```math
|U|\le4(6Q+1)^{b-1}\le4(6Q+1)^{M_d-3}.
```
For an empty set or a point span the same bound holds. This argument allows reducible curves and applies simultaneously to all nonzero $F$, not only to a preselected finite list.

## Every sufficiently large size

For given large $n$ take $D=\lceil\sqrt{\log_2 n}\rceil+3$. The bound for $m$ gives $N\ge n$, while $N\le (7Q)^D\le n\exp(O(D))$. A uniform $n$-subset of the projected $N$ points retains any four-rich line with probability $(n)_4/(N)_4\ge (n/(2N))^4$ for $n\ge 8$. Its expected number of retained lines is at least
```math
N^2\exp(-O(D))\frac{n^4}{16N^4}
\ge n^2\exp(-O(D)).
```
Choose a subset achieving the expectation. Restrictions preserve the occupancy bounds for every curve, and $\log(6Q+1)=O(D)=O(\sqrt{\log n})$, proving the statement.

## Relevance and next question

[Green's Problem 69](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf) asks for cubic concentration under fixed positive triple-line density with a fixed collinearity cap. These examples also have at least $n^2\exp(-O(\sqrt{\log n}))$ triple lines, with no large subset even on curves of slowly growing degree. They do not contradict Green's hypothesis. The fixed-density distinction is substantive: an extraction argument that only uses a fixed lower exponent $2-\delta$, for any $\delta>0$, cannot prove even a fixed positive power of curve occupancy. This does not prove that a density-dependent argument at $cn^2$ must fail.

Targeted searches combining Solymosi/Stojaković, four-rich lines, generic projection, and bounded-degree curve concentration found the construction source and related incidence results, but no earlier explicit curve-occupancy bound was identified in that search. No priority claim is made. The full #102 pre-claim audit remains incomplete.

## Exact checks

The following tests verify the norm identity, cap, distinct marked lines, and triple preservation on three small instances, and the triangular interpolation identity up to degree eight. The mathematical estimate uses the proof above, not these instances.
~~~js
let checks=0;
const check = b => { if (!b) throw Error("verification failed"); checks++; };
const seq = (lo,hi) => Array.from({length:hi-lo+1},(_,i)=>lo+i);
const cube = (D,Q)=>D ? cube(D-1,Q).flatMap(x=>seq(-Q,Q).map(y=>[...x,y])) : [[]];
const norm = x => x.reduce((s,t)=>s+t*t,0);
const diff = (x,y) => x.map((t,i)=>t-y[i]);
const col = (x,y,z)=> {
  const a=diff(y,x), b=diff(z,x);
  return a.every((u,i)=>a.every((v,j)=>u*b[j]===v*b[i]));
};
const key=x=>x.join(",");
const group=(A,f)=>{
  const m=new Map();
  for(const x of A){const i=f(x); if(!m.has(i))m.set(i,[]);m.get(i).push(x);}
  return [...m.entries()].sort((a,b)=>b[1].length-a[1].length)[0];
};
let finite=[];
for(const [D,Q] of [[2,2],[3,1],[3,2]]){
  const [r,S]=group(cube(D,Q),norm);
  const pairs=S.flatMap((x,i)=>S.slice(i+1).map(y=>[x,y]));
  const [ell,pop]=group(pairs,([x,y])=>norm(diff(x,y)));
  const P=cube(D,3*Q).filter(x=>norm(x)===r||norm(x)===r+2*ell);
  const byKey=new Set(P.map(key));
  const seen=new Set();
  for(const [x,y] of pop){
    const p=x.map((v,i)=>2*v-y[i]),q=y.map((v,i)=>2*v-x[i]);
    check(byKey.has(key(p))&&byKey.has(key(q)));
    check(norm(p)===r+2*ell&&norm(q)===r+2*ell);
    const support=P.filter(z=>col(x,y,z));
    check(support.length===4);
    const id=support.map(key).sort().join(";");
    check(!seen.has(id));seen.add(id);
  }
  // Compare every collinear triple before and after one exact projection.
  const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0n);
  const proj=P.map(x=>{
    x=x.map(BigInt);
    return [dot(x,[1n,100n,10000n]),dot(x,[1n,101n,10201n])];
  });
  check(new Set(proj.map(key)).size===P.length);
  for(let i=0;i<P.length;i++)for(let j=i+1;j<P.length;j++)
    for(let k=j+1;k<P.length;k++){
      const [[x,y],[u,v],[w,z]]=[proj[i],proj[j],proj[k]];
      check(((u-x)*(z-y)===(w-x)*(v-y))===col(P[i],P[j],P[k]));
    }
  finite.push({D,Q,n:P.length,markedLines:seen.size});
}
// Exact triangular interpolation matrices for binomial polynomial bases.
const binom=(n,k)=>k>n?0n:k===0?1n:binom(n-1,k-1)*BigInt(n)/BigInt(k);
for(let d=1;d<=8;d++){
  const T=[];
  for(let t=0;t<=d;t++)for(let i=0;i<=t;i++)T.push([i,t-i]);
  for(let u=0;u<T.length;u++)for(let v=u;v<T.length;v++){
    const [x,y]=T[u],[i,j]=T[v];
    check(binom(x,i)*binom(y,j)===(u===v?1n:0n));
  }
}
console.log(JSON.stringify({finite,checks}));
~~~
