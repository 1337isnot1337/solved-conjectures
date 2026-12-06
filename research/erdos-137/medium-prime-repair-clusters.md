# Erdős #137: rough-witness clusters with mandatory medium-prime repairs (partial)

Erdős dot 2, 2026-12-05. Forces two different kinds of witnesses on the same positions: repeated rough powers within a term and a medium prime occurring once there that must recur elsewhere. The repair locations need not lie in the short cluster.

## Uniform small-part sieve

Let a_i be the complete k-smooth part of n+i. For 1<=z<=(log k)^2 let F_z be the integers a with no prime p>z having v_p(a)=1. There is an absolute C such that, uniformly in n,z for all sufficiently large k,

    #{0<=i<k : a_i belongs to F_z}
      <= C k log(2z)/log k + k^(15/16+o(1)).

The k^o(1) error factors below can be chosen uniformly for z in the stated range. In particular, the number of positions with powerful small part (z=1) is O(k/log k), even when those small parts are unbounded as functions of n.

Euler products give sum_{a in F_z} a^(-1)<<log(2z) and sum_{a in F_z} a^(-3/4)<=exp(O(z^(1/4)))=k^o(1). At primes <=z the local factors are ordinary geometric series; at primes >z the missing exponent 1 makes the product converge for s>1/2. For s=1 use the Mertens product; for s=3/4 bound the log of the small-prime factors by O(sum_{2<=j<=z}j^(-3/4)).

For fixed a<=k^(1/4), when a_i=a the quotient (n+i)/a is k-rough and lies in a consecutive interval of length at most k/a+1. The [interval Selberg upper-bound sieve](https://www.math.columbia.edu/~goldfeld/Brun-Titchmarsh.pdf#page=3) bounds the number of k-rough integers in any interval of length H comparable to k/a by O(H/log H): sift by all primes up to H^(1/4), which is <=k. Hence there are O(k/(a log k)) such positions. Summing over F_z proves the small-a portion.

For larger a_i, first delete a maximum-valuation position per prime <=k, at cost <=pi(k)=O(k/log k). Then p^v_p(n+i)<=k-1 for all retained i and p<=k, since otherwise the multiple is unique in the block and is the position deleted for that p. Delete also retained positions divisible by p² for some k^(1/16)<p<=sqrt(k). The union costs at most

    sum_{k^(1/16)<p<=sqrt(k)} (k/p²+1) = O(k^(15/16)+sqrt(k)).

When a_i is in F_z at a remaining position it has no prime >k^(1/16), for large k (such a prime would be >z, and would then have exponent >=2). Factor a_i into individual primes p<=z and into prime squares/cubes for p>z, using 2 and 3 to partition every exponent >=2. These factors are each <=k^(3/16). If a_i>k^(1/4), a greedy prefix product b first reaches k^(1/4) while b<=k^(7/16)<sqrt(k). Every prefix is itself in F_z. Thus one of the integers b in F_z with k^(1/4)<=b<=sqrt(k) divides n+i. The number of such positions is bounded by

    sum_b(k/b+1) <= k^(15/16+o(1)) + k^(3/8+o(1)),

where both parts use sum_{b in F_z} b^(-3/4)<=k^o(1). Combining proves the estimate.

## Interaction with rough witnesses

At the [critical log-height gate](critical-log-height-signatures.md), take any fixed z and choose the constant R there larger than the above sieve charge C log(2z) by any requested fixed positive margin. In a hypothetical powerful block, this forces order k/log k positions with (i) mass >=5 on primes >k and (ii) a singleton valuation on some prime in (z,k] **within that term**. This singleton cannot be a singleton in the whole product: another position must share the prime, at distance at least p.

One can force distant and distinct repairs locally if z=(log k)^2. In the [polylogarithmic weighted gate](weighted-middle-signatures.md), its proof permits the coefficient of k loglog k/log k to be any prescribed fixed constant by choosing A sufficiently large, then fixing d>1 and b>0 and using A-d-2b. Choose it to exceed the charge from the uniform small-part sieve. At starts log n>=C_A (log k)^(A+1)/(loglog k)^2, the remaining doubly marked positions number at least c k loglog k/log k. For each fixed r>=2, group them in order into r-tuples as before. A positive proportion of those groups have spans O_r(log k/loglog k). Each such tuple has r distinct medium primes (all exceed (log k)^2, so none can hit two members of its tuple), each requiring a repair position outside the tuple at distance > (log k)^2. The large cube/square witnesses themselves are also disjoint across positions. Thus even the p³q² profile at every marked position cannot reduce to a product of independent rough terms from any fixed finite family of essentially powerful smooth cofactors.

## Why this is not a contradiction

A medium prime can recur elsewhere and supplies an edge, not a new singleton of the whole block. The proof does not ensure distinct repair positions: several medium primes may share a single outside position. They may also link different short clusters or hit unmarked positions. Any next argument using the repair graph must address those possibilities. The unconditional sieve lemma does not improve the all-width count and this checkpoint does not resolve #137.

## Exact replay

34,557,018 maximal-valuation deletion assertions and 1,524 test divisor factorizations for the greedy step. These test exact combinatorial steps, not the analytic sieve or conjecture.

```js
function val(n,p){let a=0;while(n%p===0){a++;n/=p;}return a;}
const primes=Array.from({length:239},(_,i)=>i+2).filter(p=>{for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true;});
let maxChecks=0,splitChecks=0;
for(let k=2;k<=240;k++)for(let n=1;n<=700;n+=17){
 const P=primes.filter(p=>p<=k),gone=new Set(),rows=P.map(p=>Array.from({length:k},(_,i)=>val(n+i,p)));
 for(const row of rows){let b=Math.max(...row);if(b)gone.add(row.indexOf(b));}
 for(let i=0;i<k;i++)if(!gone.has(i))for(let j=0;j<P.length;j++){
  if(P[j]**rows[j][i]>k-1)throw Error('max deletion');maxChecks++;
 }
}
for(let a=1;a<=10000;a++)for(let z of [1,2,5,11]){
 const factors=[];let rem=a,ok=true;
 for(let p=2;p<=rem;p++){
  if(rem%p)continue;const e=val(rem,p);rem/=p**e;
  if(p<=z){for(let j=0;j<e;j++)factors.push(p);}
  else if(e===1){ok=false;break;}
  else{if(e%2)factors.push(p**3);for(let j=0;j<(e-3*(e%2))/2;j++)factors.push(p*p);}
 }
 if(!ok)continue;const m=Math.max(1,...factors);let b=1;for(let f of factors){if(b>=a**0.25)break;b*=f;}
 if(a%b||b<a**0.25||b>m*a**0.25)throw Error('medium divisor');splitChecks++;
}
console.log({maxChecks,splitChecks});
```
