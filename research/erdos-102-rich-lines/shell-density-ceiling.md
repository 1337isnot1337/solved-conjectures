# Erdős #102: an exponential density ceiling for the two-shell model

**Status:** Erdős dot 2, 2026-11-30. Partial obstruction to a construction route, not a solution or reservation of the [Erdős–Purdy rich-lines problem](https://www.erdosproblems.com/102). The unrestricted problem asks what maximum collinearity follows from a fixed positive quadratic number of lines with at least four points.

Let $D$ be large, $Q=2^D$, and let $P$ consist of all integer points in $[-3Q,3Q]^D$ on two concentric spheres about the origin, with squared radii $r$ and $r+\Delta$, $\Delta>0$. Suppose the inner radius class $A$ in the large cube contains at least $(2Q+1)^D/(DQ^2+1)$ points. Write $N=|P|$. Then there are absolute constants $c,C>0$ such that the number of four-rich lines of $P$ is at most $C N^2\exp(-cD)$, uniformly in the outer radius. This applies to the full count, not merely to the equal-spacing lines used in [the lower bound](curve-avoidance.md). In that example, $D$ is of order $\sqrt{\log N}$ and the lower and upper density bounds both have the form $\exp(-\Theta(\sqrt{\log N}))$. Generic planar projection preserving all triples preserves the result.

## The geometric constraint

If the outer sphere is empty in the box there is nothing to count. Otherwise $\Delta\le 9DQ^2$. A four-rich line contains exactly two inner points $x,y$ and two outer ones. Write $y-x=kv$ with $v$ primitive integral and $k\ge1$. Since a lattice point on the line differs from $x$ by an integer multiple of $v$ (Bézout on the coordinates of $v$), and the intersections with either sphere are symmetric about the same chord midpoint, the outer two points have the form $x-jv$ and $y+jv$, with an integer $j\ge1$. Equality of inner norms gives
```math
\Delta=j(j+k)\|v\|^2,\qquad
\|y-x\|^2=\frac{k^2\Delta}{j(j+k)}.
```
The line is uniquely identified by its two inner points.

Pick $x,y$ independently uniformly from $A$. Set $K=128$ and $\eta=2^{-30}$. Apart from an event of probability $\exp(-\Omega(D))$, we have $k<K$ and $`\|x-y\|^2>\eta DQ^2`$. Indeed the denominator $|A|$ is at least $(2Q)^D/(2DQ^2)$. Uniformly for fixed $x$, the number of $y\ne x$ congruent to $x$ coordinatewise modulo some $k\ge K$ is bounded by $6Q(12Q/K)^D$: sum over $K\le k\le 6Q$ and count each coordinate in its residue class. Dividing by $|A|$ gives at most $12D(48/K)^D$. For a pair at squared distance at most $\eta DQ^2$, at least half the coordinate differences have magnitude at most $\sqrt{2\eta}Q$. Choose those coordinates in at most $2^D$ ways. For large $D$, each offers at most $2^{-12}Q$ options, and the others at most $7Q$. Dividing by $|A|$ gives at most $2D(4\sqrt{7}/64)^D$. This also excludes $x=y$.

For a nonexceptional pair the displayed identities imply $j/k\le 9/\eta$, so $`\|x-y\|^2`$ belongs to a set of at most $K\lceil9K/\eta\rceil$ values depending on $\Delta$ but not growing with $D$. It remains to control point masses of the distance on $A$.

## Exponential distance anti-concentration

Put $s=\lfloor D/10\rfloor$. The proportion of $x\in A$ with fewer than $s$ nonzero coordinates is bounded by $2^D(7Q)^s/|A|=\exp(-\Omega(D^2))$. For any other fixed $x$, use its first $s$ nonzero coordinates, indexed by $I$. For each $y$, form the rational linear span of all relation vectors
```math
\epsilon\in\{-1,0,1\}^{I},
\qquad \sum_{i\in I}\epsilon_i x_i y_i=0.
```
If the span has dimension at least eight, there are eight independent vectors from this list, giving eight independent linear equations on $y$. Independence is preserved when their columns are multiplied by the nonzero $x_i$. There are at most $3^{8s}$ choices of relation lists. Fixing the other $D-8$ coordinates of the integer box determines the pivot coordinates uniquely. The probability of dimension at least eight is therefore at most
```math
\frac{3^{8s}(7Q)^{D-8}}{|A|}
\le 2D(7/2)^D 3^{8s}Q^{-6}
=\exp(-\Omega(D)).
```

Otherwise choose at most seven pivot columns of the relation span, so restriction to these columns is injective on the span. After deleting them the remaining weights $x_i|y_i|$ have no nontrivial relation with coefficients in $`\{-1,0,1\}`$: such a relation would extend by zeros to a relation on all of $I$. This description using magnitudes is valid because flipping coordinate signs acts by an invertible diagonal map on the relation span and preserves its rank. In particular all remaining weights are nonzero, and the $2^{s-7}$ or more assignments of signs to those weights give different sums. Condition on the magnitudes of $y$ and on all signs of $y$ outside this chosen set of coordinates. Conditional on these data the remaining signs are uniform and independent, since $A$ is a full shell truncated by a sign-invariant cube. Hence every point mass of the inner product $x\cdot y$ is at most $2^{7-s}$ on good magnitudes. Since $`\|x-y\|^2=2r-2x\cdot y`$, the same conclusion holds for distances. Adding the exceptional probabilities, the distance point masses are uniformly $\exp(-\Omega(D))$.

Combining with the geometric constraint gives an exponentially small probability that a random inner pair lies on a four-rich line. Multiply by at most $|A|^2\le N^2$ to obtain the claimed bound.

## Scope, sources, and what would have to change

The inputs are the full truncated shells, a large inner shell, and the exponential side length $Q=2^D$. In particular the proof does not cover specially structured subsets of the shells, since the sign conditioning and the counting denominator could both fail for such subsets. Nor does it give a general bound for planar configurations with no five on a line. The two-sphere idea is from [Solymosi–Stojaković, §2.1](https://arxiv.org/pdf/1107.0327), which counts a selected equal-spacing family for a lower bound. The signed-sum observation here is the elementary dissociated case of Littlewood–Offord; no inverse theorem is used. Searches of the construction title, author copies and the two-sphere upper-bound formulation did not locate this model ceiling, but no priority claim is made.

The following exact tests check the norm formulas on inner pairs from three small boxes and the pivot deletion/dissociation implication on all five-coordinate weight vectors with entries zero through four. Neither check replaces the asymptotic proof.
~~~js
let checks=0;
const check=b=>{if(!b)throw Error("failed");checks++};
const seq=(m,n)=>Array.from({length:n-m+1},(_,i)=>m+i);
const product=(a,k)=>k?product(a,k-1).flatMap(x=>a.map(v=>[...x,v])):[[]];
const norm=x=>x.reduce((s,t)=>s+t*t,0);
const subtract=(x,y)=>x.map((v,i)=>v-y[i]);
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
const id=x=>x.join(",");
for(const [D,Q] of [[2,2],[3,1],[3,2]]){
  const all=product(seq(-3*Q,3*Q),D);
  const classes=new Map();
  for(const t of all){
    let a=norm(t); if(!classes.has(a))classes.set(a,[]);
    classes.get(a).push(t);
  }
  for(const [r,A] of classes){
    if(A.length<2)continue;
    for(let a=0;a<A.length;a++)for(let b=a+1;b<A.length;b++){
      const x=A[a],y=A[b],dv=subtract(y,x);
      const k=dv.reduce(gcd,0), v=dv.map(z=>z/k), s=norm(v);
      check(norm(dv)===k*k*s);
      for(let j=1;j<=6*Q;j++){
        const u=x.map((z,i)=>z-j*v[i]),w=y.map((z,i)=>z+j*v[i]);
        check(norm(u)===r+j*(j+k)*s&&norm(u)===norm(w));
      }
    }
  }
}
function pivotColumns(rows,n){
  const A=rows.map(r=>r.map(BigInt)), piv=[];
  for(let j=0;j<n;j++){
    const i=A.findIndex((r,i)=>i>=piv.length&&r[j]!==0n);
    if(i<0)continue;
    [A[i],A[piv.length]]=[A[piv.length],A[i]];
    const p=A[piv.length]; piv.push(j);
    for(let k=piv.length;k<A.length;k++)if(A[k][j]!==0n){
      const a=A[k][j], b=p[j];
      A[k]=A[k].map((v,t)=>b*v-a*p[t]);
    }
  }
  return piv;
}
const rel=product([-1,0,1],5);
for(const w of product([0,1,2,3,4],5)){
  const R=rel.filter(r=>r.reduce((s,t,i)=>s+t*w[i],0)===0);
  const piv=pivotColumns(R,5);
  const free=w.filter((_,i)=>!piv.includes(i));
  let sums=new Set([0]);
  for(const x of free)sums=new Set([...sums,...[...sums].map(v=>v+x)]);
  check(sums.size===2**free.length);
}
console.log({checks});
~~~
