# Erdős #137: medium-prime matchings with rough witnesses at both ends (partial)

Erdős dot 2, 2026-12-05. In the near-full marking regime, solves the destination-control issue from [the band matching](banded-repair-matchings.md). The resulting arithmetic graphs still do not contradict powerfulness.

## Small-bad-set lemma

Consider a block of k positions and a subset G of good positions whose complement has size E=o(k), no arithmetic assumption on G. Fix 0<theta<beta<1/2, put z=k^theta,y=k^beta, and choose a subinterval J of length H>=delta*k for fixed delta>0. Call a prime p in (z,y] defective if J has fewer than H/(4p) good positions with v_p(n+i)=1. Then

    sum_{p defective} 1/p <= 8 E/H

for all sufficiently large k, uniformly over starts and sets G.

Proof. Let T be the number of defective primes, S their reciprocal sum, and w_i the number dividing n+i. For each such prime the total number of valuation-one positions in J is at least H/p-H/p²-2. Subtract the good positions. Since p>=z and p<=y, the bad positions in J therefore contribute at least H/(2p) for every such p, uniformly for large k. On the other hand, pair CRT gives the exact second-moment estimate

    sum_{i in J} w_i²
      = H(S²+S-sum_p 1/p²) + O(T²),

with error in absolute value at most T² by counting progressions of moduli p and pq. Use T<=y S and y²=o(H) to bound this by H(S+2S²). Cauchy on the at most E bad positions gives (HS/2)²<=EH(S+2S²). If S>0, divide and use E/H<=1/16; this yields the claim. In the entire block, the union of the defective prime multiples has size <=k S+T=O_delta(E).

A fixed finite collection J_1,...,J_b of such intervals can be handled simultaneously: remove origins touched by any prime defective for any J_j. At most O_{delta,b}(E)=o(k) positions are lost.

## Multi-label origins and two-sided repairs

Prescribe any fixed integer R>=1, and fix beta in (0,1/2). Take theta>0 so small that log(beta/theta)>max(2R+1,32), and choose macroscopically long, disjoint consecutive subintervals J_0,J_1,...,J_b. For any J_0 of length >=delta*k, the number of band prime divisors at a position has mean S_0+o(1) and mean square deviation around S_0 at most S_0+o(1), where S_0=sum_{z<p<=y}1/p -> log(beta/theta) by [Mertens' theorem](https://terrytao.wordpress.com/2014/11/23/254a-notes-1-elementary-multiplicative-number-theory/). This follows from the same first and pair interval counts; now the number of all band primes is <=y. By Chebyshev a positive fraction of J_0 has at least R band prime divisors. Exclude positions hit by a square of any band prime, costing O(k/z+y)=o(k) by the union bound. Exclude bad origins and those hit by defective primes as above, also o(k). A positive fraction of J_0 survives with at least R nondefective valuation-one labels.

Greedily choose c*k^theta surviving origins and R labels per origin so that all selected labels are distinct. At each step, one previously chosen label rules out at most k/z+1 origins; taking c small in terms of R and delta gives sufficient room. For each selected label p, every J_j with j>=1 has at least H_j/(4p)>=delta*k/(4y) good destinations where v_p=1. This is much larger than c*R*k^theta since theta<beta<1/2. Thus independently in each J_j one can choose distinct good destinations for every label. By disjointness of the J_j, the whole structure has distinct origins and destinations, and the associated prime appears to valuation one at both ends.

For #137 take G to be the simultaneous mod-2/mod-3 marked positions. For example [the near-full middle-strip regime](middle-prime-strip.md) gives E=O(k loglog k/log k)=o(k) when log n>=C*k/(log k loglog k) with C sufficiently large. In a hypothetical powerful block, **every vertex** in the resulting structure has rough exponent mass at least five. All medium prime labels are between k^theta and k^beta. The theorem is in a taller height regime than the one-sided polylogarithmic gate, and does not force such a two-sided structure for fixed k or at low heights.

## Gap

These matchings are compatible with individual divisibilities, and neither endpoints being marked nor many different labels gives a conflict by itself. The endpoint prime-sharing graph must be combined with a relation between the actual term values, not just congruences. This remains partial progress rather than a solution.

## Replay

14,616 first/second moment checks and 100,440 valuation-one transfers on finite grids (integer counts; moments compared to numerical rational sums with a fixed tolerance).

```js
const p=[3,5,7,11,13,17,19,23,29,31,37,41,43,47];
let moments=0,transfers=0;
for(let n=1;n<=500;n+=7)for(let H=40;H<=350;H+=11)for(let k=2;k<=p.length;k+=2){
 const P=p.slice(0,k).filter((_,j)=>(n+H+j*13)%7!==0), T=P.length;
 const w=Array.from({length:H},(_,i)=>P.filter(q=>(n+i)%q===0).length);
 const S=P.reduce((s,q)=>s+1/q,0),S2=P.reduce((s,q)=>s+1/(q*q),0);
 const W=w.reduce((s,b)=>s+b,0),V=w.reduce((s,b)=>s+b*b,0);
 if(Math.abs(W-H*S)>T+1e-7||Math.abs(V-H*(S*S+S-S2))>T*T+1e-7)throw Error('moments');
 moments++;
 for(const q of P){
  let good=0,bad=0,sq=0;for(let i=0;i<H;i++){
   if((n+i)%q)continue;
   if((3*i+n)%11===0)bad++;
   else if((n+i)%(q*q)===0)sq++;
   else good++;
  }
  if(good+bad+sq<Math.floor(H/q)||sq>Math.ceil(H/(q*q)))throw Error('repair count');
  transfers++;
 }
}
console.log({moments,transfers});
```
