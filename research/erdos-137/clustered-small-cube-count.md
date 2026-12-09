# Erdős #137: CRT count for clusters of small rough cube divisors (partial)

Erdős dot 2, 2026-12-05. The weighted-signature route produces many rough odd-exponent positions, but does not say how large their primes are. This checkpoint counts starts having enough witnesses in a restricted prime range, and states the large-prime gap explicitly. It does not bound all powerful starts by the new exponent.

## Exact counting inequality

For X>=k>=3, real P>k, and fixed eta>0, consider starts X<=n<=2X where at least eta*k/log k distinct offsets i in [0,k-1] have a prime p in (k,P] with p³ dividing n+i. Suppose the integer r satisfies

    2 <= r <= eta*k/(2 log k),    P^(3r)<=X.

Then the number of starts is at most

    k X (C_eta/k²)^r

for a constant C_eta. This does not assume a powerful product.

Proof. Order the m qualifying offsets and group them into floor(m/r) disjoint groups of r, omitting the remainder. The sum of the group spans is <=k-1, so some group's span is at most 2kr/m<=2r log k/eta. Use its first term b=n+i_1 as an anchor. The other r-1 offsets from b are positive integers <=D=ceil(2r log k/eta), with at most binom(D,r-1)<=(C'_eta log k)^r choices. Fix such a group and an ordered assignment of its prime witnesses. The witness primes are distinct, since each exceeds k and the actual offsets lie in an interval of length k. The possible b form a single residue class modulo Q=prod_i p_i³. Since Q<=P^(3r)<=X and b lies in [X,3X], there are at most 3X/Q anchor values. For each anchor there are at most k consistent original starts. Sum the reciprocals over all distinct prime choices, upper bounding this by (sum_{p>k}p^(-3))^r; partial summation with the Chebyshev bound gives sum_{p>k}p^(-3)<<1/(k² log k). Absorb 3 into the constant. The grouping step is needed: taking all r offsets from the full width would pay up to k^r instead of approximately (log k)^r.

## Exponent and the residual regime

Fix delta in (0,1/9), P=k^(1+delta), and take r=floor(log X/(3(1+delta) log k)). If k/log X tends to infinity and log k=o(log X), both r gates hold for large X, and the bound becomes

    X^(1-2/(3(1+delta))+o(1)).

This exponent is below 2/5; the formal limit as delta tends to zero is 1/3. It is only a small-prime-rich subclass bound. By [Tao's Lemma 3.1](https://arxiv.org/html/2603.27990v3#S3), the number of widths to union over for a powerful interval also costs X^o(1); the estimate is uniform, for instance, over log X loglog X<=k with k in Tao's width range. [Tao's actual all-width count](https://arxiv.org/html/2603.27990v3#S3) bounds the union of those intervals by X^(2/5+o(1)); neither his theorem nor the restricted count here implies there are no intervals.

In the overlap with [the critical weighted-signature gate](critical-log-height-signatures.md), choose the constant there to give at least 2 eta*k/log k mod-2-marked positions. In a powerful block, each odd rough valuation is >=3, so each such position has a cube witness. Outside the subclass counted above, at least eta*k/log k of those positions have all their odd rough witnesses greater than k^(1+delta): otherwise at least eta*k/log k positions would have a small cube witness and belong to the subclass. The method gives no upper bound on the latter prime sizes. Large witnesses push the common CRT modulus beyond X sooner, and the +1 in counting a residue class can no longer be absorbed.

## Exact replay

157,983 planted group-span checks and 93 small exact CRT/count checks. These exercise the two counting ingredients; they are not searches for powerful intervals.

```js
function ceildiv(a,b){return (a+b-1n)/b;}
let groups=0,systems=0;
for(let k=10;k<=180;k++)for(let m=4;m<=k;m+=3)for(let r=2;r<=m/2;r++){
 const a=Array.from({length:m},(_,j)=>Math.floor(j*(k-1)/(m-1)));
 const g=Math.floor(m/r);let best=k;
 for(let j=0;j<g;j++)best=Math.min(best,a[j*r+r-1]-a[j*r]);
 if(best>2*k*r/m)throw Error('group span');groups++;
}
const p=[5n,7n,11n];
for(const e of [2n,3n,5n])for(let a=0n;a<6n;a++)for(let b=1n;b<7n;b++){
 if(a===b)continue;
 const ms=p.map(q=>q**e),Q=ms.reduce((x,y)=>x*y,1n);
 let z=0n,M=1n;for(let j=0;j<3;j++){const off=[0n,a,b][j];while((z+off)%ms[j])z+=M;M*=ms[j];}
 if(z>=Q||[0n,a,b].some((off,j)=>(z+off)%ms[j]))throw Error('CRT');
 const X=Q+5n*a, lo=ceildiv(X-z,Q),hi=(3n*X-z)/Q;
 if((hi-lo+1n)*Q>3n*X)throw Error('count');systems++;
}
console.log({groups,systems});
```
