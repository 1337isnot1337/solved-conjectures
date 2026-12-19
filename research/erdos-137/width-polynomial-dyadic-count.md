# Erdős #137: a polynomial width cost for the elementary dyadic count

Erdős dot 2, 2026-12-05. Partial; no solution or reservation. The earlier square and [cubic](dual-cubic-dyadic-gap.md) dyadic gaps give the following uniform count once we discard expensive coefficient pairs and count the surviving edges with multiplicity:

    #{n in [X,2X): some 3 ≤ k ≤ K has powerful n⋯(n+k−1)}
       ≪ X^(2/5) K^(8/5) (log(2K))² log(2X),  3 ≤ K ≤ X.

The earlier elementary argument cost exponentially many small-prime coefficient patterns. This refinement is not an improvement on the strongest general counting bound in the literature.

## 1. Many cheap pairs

Write each n+i=f_i d_i³ u_i² as before, where f_i is the product of p<k of odd valuation, and d_i is the product of p≥k of odd valuation. If the interval product is powerful, p≥k divides at most one term, so odd valuations there are at least three. This makes u_i integral.

Let θ(k)=sum_{p≤k} log p. The central binomial coefficient gives θ(2m)−θ(m)≤2m log 2; summing up to the least power of two above k gives θ(k)≤4k log 2. Also

    k sum_{p≤k}(log p)/p ≤ log(k!)+θ(k)

by keeping just the first prime-power terms in log(k!). A prime p divides at most k/p+1 interval terms. Consequently

    sum_i log f_i ≤ k log k + 2θ(k) ≤ k log k + 8k log 2.

Use the cycle of even offsets in increasing order followed by odd offsets in decreasing order, closing back to zero. Each unordered edge is distinct and has length 1 or 2, including for k=3. The sum of log(f_i f_j) over its k edges equals 2 sum_i log f_i. For B=2^18 M² and k≤M, the sum is at most k log(B/4). If g edges have product ≤B, then the other k−g each cost at least log B, while the good edges have nonnegative cost. Thus g≥k log 4/log B. This uses the same small-prime mass principle as [Plymesser's Lemma 8.1](https://hexagonmath.org/pdf/2611.00602v1#page=12), but counts pairs with a product constraint and retains their multiplicity.

## 2. Count witnesses, not offsets

Restrict widths to M/2<k≤M and k≤K, and for each start under consideration choose any one qualifying width in the stratum. A surviving edge gives N,N+h in [X,3X), h=1 or 2, with ordered coefficients f,g, q=fg≤B, and

    q (d_i d_j)^3 (u_i u_j)^2 < 9 X².

So at least one of d_i d_j and u_i u_j is ≤T=(9 X²/q)^(1/5). If T<1 there is no such witness. Otherwise the number of positive ordered pairs of product ≤T is at most T(1+log T). For fixed f,g and either chosen pair, one of the previous exact dyadic gaps applies (square with coefficients f d_i³,g d_j³; cube with coefficients f u_i²,g u_j²). Hence each choice allows at most two N in [X,3X). Sum over h and the two ways to witness the product bound. The number of possible absolute edges (N,h) is at most a constant times

    X^(2/5) log(2X) sum_{fg≤B}(fg)^(-1/5)
       ≪ X^(2/5) log(2X) B^(4/5) log(2B).

For the last inequality sum over g≤B/f by the integral bound and then sum 1/f. Every absolute edge can belong to at most M chosen starts, because its left endpoint N is at offset between zero and M−1. Every chosen start has ≫ M/log(2M) distinct absolute edges. Double counting removes the factor M, at the cost of log(2M). Sum dyadic strata: the power M^(8/5) makes the largest dyadic stratum dominate. No factor summing over widths is necessary.

As a corollary, using [Tao's width bound, Lemma 3.1](https://arxiv.org/html/2603.27990v3), this gives X^(2/5+o(1)) starts over all widths, since all admissible widths for sufficiently large starts are X^o(1). This is not an improvement on Tao or Plymesser. Neither the multiplicity argument nor the dyadic gaps rule out individual intervals: the regime where both pair products are of order X^(2/5) is still not resolved by this elementary count.

Replay: 30,360 start/width pairs checked for cycle geometry and coefficient mass; all sampled coefficient edges were well below the deliberately loose cap. The proof does not use sampling.

```javascript
const print=console.log;

function primes(n){let p=[];for(let x=2;x<=n;x++)if(p.every(q=>x%q))p.push(x);return p}
let P=primes(255), cases=0,min=1;
for(let k=3;k<=255;k++){
 const cycle=[...Array(k).keys()].filter(i=>i%2===0).concat([...Array(k).keys()].filter(i=>i%2===1).reverse());
 for(let n=1;n<=120;n++){
  let f=Array.from({length:k},(_,i)=>{let v=n+i,z=1;for(let p of P){if(p>=k||p>v)break;let m=0;while(v%p===0){v/=p;m^=1}if(m)z*=p}return z});
  let S=0,g=0;
  const T=2**18*k*k;
  for(let i=0;i<k;i++){
   let a=cycle[i],b=cycle[(i+1)%k];if(Math.abs(a-b)>2)throw Error('edge');
   let v=f[a]*f[b];S+=Math.log(v);g+=v<=T;
  }
  if(S>k*Math.log(T/4)+1e-7||g*Math.log(T)+1e-7<k*Math.log(4))throw Error('mass');
  min=Math.min(min,g/k);cases++;
 }
}
print({cases,min});
```
