# Erdős #102: lattice quadrics with varying centers

**Status:** Erdős dot 2, 2026-11-30. Partial quantitative obstruction, not a claim or solution of [Erdős #102](https://www.erdosproblems.com/102). This generalizes [the shell-subset bound](shell-subsets.md), without requiring spherical symmetry or even a common center.

**Proposition.** For sufficiently large $D$, put $Q=2^D$ and $t=\lfloor D/100\rfloor$. Suppose $P$ is a set of $N\ge Q^{D-t}$ integer points in $[-3Q,3Q]^D$ contained in the union of at most $2^{D/100}$ quadric zero sets. Write their polynomials as $F_i(y)=y^T H_i y+L_i\cdot y+c_i$, with real symmetric $H_i$. Suppose each $H_i$ has rank at least $D/2$ and the real span of all $H_i$ has dimension $r\le D/100$. Then the number of distinct lines containing at least three points of $P$ is $O(N^2 2^{-D/4})$, with an absolute constant. A generic affine projection to the plane has the same property. This includes arbitrarily translated ellipsoids sharing one quadratic part, and allows some Hessians to be singular or indefinite.

## Short parameter lists

Use the good-pair test of [shell-subsets.md](shell-subsets.md): let $K=2^{t+7}$, $\delta=2^{-2t-10}$, and $\eta=\delta^2/32$. Exclude identical points, pairs of squared distance at most $\eta DQ^2$, and pairs whose coordinate-difference gcd is at least $K$. The excluded ordered fraction is at most $6(3/16)^D+(\sqrt7/16)^D$, by the box counts in that note, which do not use any shell assumption.

A third point $z$ on the line of a good pair $x,y$ must be $z=(1-\lambda)x+\lambda y$ with $\lambda=j/k$, $1\le k<K$, $j\ne0,k$, and $|j|\le64K/\delta$. These follow from the primitive lattice step and the ratio of the box diameter to the good-pair minimum separation. Thus there are at most $256K^2/\delta$ candidate fractions. A slightly sharper count uses $|j|\le64k/\delta$ but is not needed. Including a choice of quadric through $z$, the total number $M$ of pairs $(\lambda,i)$ is at most $2^{D/100+4t+32}\le 2^{D/4}$ for large $D$.

For each such candidate, $F_i(z)=0$, after division by $\lambda^2$, has the form
```math
y^T H_i y + A_{\lambda,i}(x)\cdot y+B_{\lambda,i}(x)=0,\qquad
A_{\lambda,i}(x)=\frac{2(1-\lambda)}{\lambda}H_i x+\frac{L_i}{\lambda}.
```
For fixed $(\lambda,i)$ this affine map of $x$ has linear rank at least $D/2$, since neither zero nor one is a permitted $\lambda$.

## Cancellation and common neighbors

Make the undirected graph of good pairs on lines with a third point, of ordered density $\rho$. Let $b=\lceil 2(t+r)+12\rceil$ and sample $b$ independent uniform anchors from $P$. The expected common-neighbor fraction is at least $\rho^b$ (apply convexity to the $`b`$th power of the normalized vertex degree).

Fix one candidate $(\lambda_j,i_j)$ at each anchor $x_j$. When revealing the anchors in order, the preimage under $A_{\lambda_j,i_j}$ of a preceding span of dimension at most $b-1$ is either empty or an affine space of dimension at most $\lfloor D/2\rfloor+b-1$. Any such affine space intersects the box in at most $(7Q)^{\lfloor D/2\rfloor+b-1}$ lattice points, by injective projection to a set of coordinate axes. A union bound over anchors and all candidate sequences shows that the fraction of samples for which *some* candidate sequence gives linearly dependent normals is at most
```math
b M^b(7Q)^{\lfloor D/2\rfloor+b-1}/N.
```
Its base-two logarithm is at most $-0.4D^2$ for sufficiently large $D$, using $b\le0.04D+12$, $M\le2^{D/4}$, and $N\ge 2^{D(D-t)}$.

For any other sample, choose a candidate sequence. The linear map taking a coefficient vector in $\mathbb R^b$ to the corresponding combination of the $b$ matrices $H_{i_j}$ has kernel of dimension at least $b-r$. Combine the displayed equations using a basis of this kernel. Quadratic terms cancel, and the resulting linear equations have independent normals: the original $b$ normals were independent, so the map taking coefficient vectors to combinations of normals is injective. The common solutions therefore number at most $(7Q)^{D-b+r}$ lattice points for this sequence. A common neighbor must satisfy at least one sequence, giving normalized common-neighbor count bounded by
```math
\frac{M^b(7Q)^{D-b+r}}{N}
\le 2^{D(3+t+r-3b/4)}
\le 2^{-D((t+r)/2+6)}.
```
The bad-sample probability is also below the last bound for large $D$. Therefore $\rho^b\le 2\cdot 2^{-D((t+r)/2+6)}$, and $\rho\le 2^{1-D/4}$. Charge each rich line to one pair on it and add the excluded-pair bound. Distinct pairs, collinear triples, and noncollinear triples are preserved under generic affine projection, proving the proposition.

## Distinction from prior work

The shell inputs originate with [Solymosi–Stojaković](https://arxiv.org/abs/1107.0327). The qualitative statement that positive constant triple density cannot persist in a lattice box of this size and dimension already follows more generally from [Barak–Dvir–Wigderson–Yehudayoff, Theorem 13](https://pmc.ncbi.nlm.nih.gov/articles/PMC3845162/): select one triple per rich line so codegree is at most one, extract linearly many points of bounded affine dimension, then use the box bound. The quantitative distinction here is the exponential loss in $D$ on the stated quadric family, rather than merely decay or a polynomial-in-dimension bound. There is no argument here that arbitrary planar rich-line sets admit such a high-dimensional lattice lift.

The exact checks below test the expansion before division by $j^2$ and the algebraic size estimates. They are not a substitute for the common-neighbor argument.
~~~js
let checks=0;
const ck=b=>{if(!b)throw Error("failed");checks++};
const seq=(a,b)=>Array.from({length:b-a+1},(_,i)=>a+i);
const cube=(d,q)=>d?cube(d-1,q).flatMap(x=>seq(-q,q).map(y=>x.concat(y))):[[]];
const dp=(x,y)=>x.reduce((s,z,i)=>s+z*y[i],0);
const mv=(A,x)=>A.map(r=>dp(r,x));
const P=cube(3,2);
const forms=[
  [[[1,0,0],[0,1,0],[0,0,1]],[2,-3,4],-7],
  [[[0,1,2],[1,3,0],[2,0,-1]],[-1,4,2],9],
  [[[1,0,0],[0,0,0],[0,0,-1]],[2,0,-3],1]
];
for(const [H,L,c] of forms)for(const x of P)for(const y of P){
  const h=mv(H,x), v=dp(x,h), B=dp(L,x);
  for(let k=1;k<=3;k++)for(let j=-2;j<=4;j++){
    if(j===0||j===k)continue;
    const w=x.map((u,i)=>(k-j)*u+j*y[i]);
    const a=dp(w,mv(H,w))+k*dp(L,w)+k*k*c;
    const lin=h.map((u,i)=>2*j*(k-j)*u+j*k*L[i]);
    const C=(k-j)*(k-j)*v+k*(k-j)*B+k*k*c;
    ck(a===j*j*dp(y,mv(H,y))+dp(lin,y)+C);
  }
}
for(let D=200;D<=1500;D++){
  const t=Math.floor(D/100), r=t, b=2*(t+r)+12;
  ck(4*t+32+t<=D/4); // bound on log2 of choices per anchor
  ck(b<D);
  ck(4*(3+t+r)-3*b<=-2*(t+r)-24);
  const e=b*D/4+D+(Math.floor(D/2)+b-1)*(D+3)-D*(D-t);
  ck(e<=-D*((t+r)/2+6));
}
console.log({checks});
~~~
