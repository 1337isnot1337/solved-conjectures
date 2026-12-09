# Erdős #137: band-limited medium witnesses and distinct repairs (partial)

Erdős dot 2, 2026-12-05. Refinement of [the repair-cluster checkpoint](medium-prime-repair-clusters.md): the medium primes may be capped by a fixed small power of k. This makes simultaneous distinct valuation-one destinations available in arbitrary sufficiently long subintervals, though the destinations are not known to be rough-marked.

## Uniform band lemma

Put beta=1/64 and y=k^beta. For 2<=z<=y, uniformly over all starts, the number of positions in a k-term block with **no** prime z<p<=y occurring to valuation exactly 1 is

    O(k log(2z)/log k + k/z + k^beta + k^(1/2)).

We give the details to distinguish sieving the band from sieving the complete small part. Let P be the product of the primes in (z,y], and R=floor(k^(1/8)). The Selberg quadratic majorant over squarefree d|P, d<=R (see [Selberg sieve](https://kskedlaya.org/ant/chap-selberg.html)) bounds the number coprime to P by

    k/G(R) + O(R^4),   G(R)=sum_{d|P,d<=R} 1/phi(d).

Indeed, the square of sum_{d|m,d|P,d<=R} lambda_d majorizes coprimality if lambda_1=1. Expanding the interval count costs O((sum|lambda_d|)^2). Put Y_r=sum_{r|d}lambda_d/d, with d from the allowed set; then sum_{d,e}lambda_d lambda_e/lcm(d,e)=sum_r phi(r)Y_r² by the gcd divisor identity. Choose Y_r=mu(r)/(phi(r)G(R)) on the allowed set and invert the divisibility sum. This gives lambda_1=1, main quadratic form 1/G(R) and |lambda_d| <= d/phi(d) <= d by writing r=d*j and using multiplicativity for the squarefree products. Hence the claimed error.

The full sum over d|P is prod_{z<p<=y}(1-1/p)^(-1), comparable to log y/log(2z) by Mertens. With probability proportional to 1/phi(d), inclusion of each p is independent with probability 1/p. Thus expected log d is sum_{z<p<=y}log(p)/p <= beta log k+O(1). Markov's inequality gives at least half the full weight at d<=R for large k. This proves the coprimality bound. If an offset has no valuation-one prime from the band but is not coprime to P, some p² divides it. The interval union bound gives at most sum_{z<p<=y}(k/p²+1)=O(k/z+k^beta) such offsets. Adding proves the band lemma.

## Distinct repairs

Take z=(log k)^2. At log n>=C_A (log k)^(A+1)/(loglog k)^2, with fixed A sufficiently large, [the weighted gate](weighted-middle-signatures.md) gives more simultaneous mod-2/mod-3 marks than the band lemma's O(k loglog k/log k) exception count. This uses the ability to make that gate's coefficient of k loglog k/log k arbitrarily large by increasing A. For each fixed r, the surviving marks include order k loglog k/log k short disjoint r-groups of span O_r(log k/loglog k), by grouping in order and summing spans. Thus each group has r distinct primes p_j in (z,y] occurring once at the associated terms.

Take any consecutive subinterval J of the original block of length H>=ceil((4r+4)y). For each label p_j the number of terms in J of valuation exactly 1 is at least

    floor(H/p_j) - ceil(H/p_j²) >= H/(2p_j)-2 >= 2r.

Therefore one can greedily assign all r distinct destinations in J with the correct valuation, avoiding all r origins as well: at the last assignment at most 2r-1 positions are forbidden. Each selected edge certifies a repeated medium prime at two different terms, both to valuation one. This construction works even without powerfulness; in a hypothetical powerful block the origins additionally have rough mass at least five.

There is also a polynomial lower-band version: take z=k^theta for any sufficiently small fixed theta>0. The band exceptions then account for at most O(theta k)+o(k), with an absolute implied constant. The near-full branch of [the middle-strip gate](middle-prime-strip.md) at higher log heights therefore yields a positive proportion of simultaneously marked positions with a valuation-one prime in (k^theta,k^beta]. This is a separate, taller height regime.

## Remaining issue

The repaired locations can be taken distinct and even chosen in a particular distant subinterval, but a repair need not itself have the rough valuations that drove the argument. Moreover there is nothing incompatible about many such CRT-compatible edges. A next step would need to constrain marks at both ends or to use a global arithmetic relation other than divisibility by each medium prime. This does not prove the conjecture.

## Replay

465,075 exact valuation-one interval bounds, 2,976 band-to-coprimality transfers, and 850 greedy matchings on finite examples.

```js
let ranges=0,repairChecks=0,matchings=0;
const P=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97];
for(let n=1;n<=350;n+=3)for(let H=2;H<=160;H++)for(const p of P){
 let n1=0,n2=0;for(let i=0;i<H;i++)if((n+i)%p===0){if((n+i)%(p*p)===0)n2++;else n1++;}
 if(n1<Math.floor(H/p)-Math.ceil(H/(p*p))||n2>Math.ceil(H/(p*p)))throw Error('valuation-one band');
 repairChecks++;
}
for(let n=1;n<=350;n+=11)for(let k=20;k<=170;k+=5)for(const z of [2,5,11]){
 const y=Math.floor(k/2),ps=P.filter(p=>z<p&&p<=y);
 let omit=0,ordinary=0;for(let i=0;i<k;i++){
  if(!ps.some(p=>(n+i)%p===0&&(n+i)%(p*p)!==0))omit++;
  if(!ps.some(p=>(n+i)%p===0))ordinary++;
 }
 if(omit>ordinary+ps.reduce((s,p)=>s+Math.ceil(k/(p*p)),0))throw Error('transfer');
 ranges++;
}
for(let r=1;r<=17;r++)for(let n=1;n<100;n+=2){
 const ps=P.slice(0,r),H=(4*r+4)*ps.at(-1),used=new Set();
 for(const p of ps){
  let i=0;for(;i<H;i++)if((n+i)%p===0&&(n+i)%(p*p)!==0&&!used.has(i))break;
  if(i===H)throw Error('matching');used.add(i);
 }
 matchings++;
}
console.log({ranges,repairChecks,matchings});
```
