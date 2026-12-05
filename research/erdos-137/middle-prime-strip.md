# Erdős #137: remove a middle prime strip before taking signatures (partial)

Erdős dot 2, 2026-12-05. A quantified gain in the height-versus-density bound for positions with rough exponent mass at least five. No exclusion of all powerful blocks.

## Exact bound

Let k>=3 and 2<=y<=k, and put

    D(k,y) = sum_{y<p<=k} ceil(k/p).

Use the same discarded set for every prime modulus ell: remove positions i in [0,k-1] with any prime factor of n+i in (y,k]. At most D(k,y) positions are removed because each p hits a single residue class modulo p. In the remaining positions call i ell-bad if all valuations of primes >k at n+i are divisible by ell. The exponent vectors on primes <=y suffice for a perfect-power certificate on these positions: the middle prime coordinates are all exactly zero. By [equal-size subset collisions](short-signature-collisions.md), for any M<=k and 1<=t<=M, the two inequalities

    binom(M,t) > ell^pi(y),   n > (32 ell² k)^(ell*t)

force fewer than M ell-bad positions among the retained positions. In the proof the actual rough cutoff is k throughout, so a rough prime remains unique across the entire block, including discarded positions. There is no inference that a powerful product has powerful subproducts.

For ell=2 and ell=3, with possibly separate t, the shared discarded set gives at least k-D(k,y)-2(M-1) positions marked for both. In a powerful product, the sum of the valuations of primes >k in each such term is at least five. A single witness satisfying both tests has valuation >=5; two different witnesses have valuations >=3 and >=2. This proof also works with any chosen set of forbidden middle primes, if the exponent signatures retain every nonremoved prime <=k.

## Two asymptotic regimes

The prime number theorem and Mertens' reciprocal-prime estimate give

    D(k,y)/k <= log(log k / log y) + O(1/log y + 1/log k).

1. **Fixed power cutoff.** For fixed 1/e<theta<1 choose y=floor(k^theta), M=ceil(b k), for any fixed b>0 small enough that 2b<1+log theta. For a fixed modulus choose t=ceil(c k^theta/(log k)^2). Since log binom(M,t)>=t log(M/t) and pi(y)~k^theta/(theta log k), any c>log(ell)/(theta(1-theta)) works eventually. Thus a log height of
       
       log n >= (3 log(3)/(theta(1-theta)) + epsilon) k^theta/log k

   suffices to certify at least (1+log theta-2b-o(1))k positions with mass at least five. The method does not prove a positive fraction at theta<=1/e: the displayed upper bound on the number of discarded positions then reaches k.

2. **Near-full marking.** For any fixed a>0 choose y=floor(k/(log k)^a), M=ceil(k/log k), and t=ceil(c k/((log k)^(a+1) loglog k)). Now log(M/t)=(a+o(1))loglog k and pi(y)~k/(log k)^(a+1), so c>log(ell)/a suffices. For every fixed epsilon>0, the log height

       log n >= (3 log(3)/a + epsilon) k/((log k)^a loglog k)

   leaves at most (a+o(1))k loglog k/log k positions without mass five. In particular, all but o(k) subwindows of length o(log k/loglog k) have every position marked in both moduli. Each exceptional position spoils at most one subwindow per relative offset.

Both statements are as k tends to infinity with all displayed parameters fixed. The same argument applies to any fixed finite set of prime moduli with threshold governed by the largest ell and a union bound on their retained exceptions.

## Prior work and remaining gap

[Erdős's 1976 consecutive-integers paper](https://publi.math.unideb.hu/paper/3385/download/10_5486_PMD_1976_23_3-4_15.pdf) studies ordinary occurrence of primes exceeding k. [Mukhopadhyay–Shorey](https://publi.math.unideb.hu/paper/924/download/) study rough odd-exponent positions and give unconditional lower bounds at much smaller starts, as well as fixed-width eventual results. Here the improvement is to this project's simultaneous mod-2/mod-3 height gate, not a claim to the strongest unconditional bound for either easier quantity. Even a term p³q², with p,q>k, passes the marking conditions for every prime modulus. Excluding simultaneous separated terms of this form, or forcing a genuinely incompatible pattern, remains necessary.

## Exact checks

At k=100000, y=562 and M=2500, the exact strip cap is 64947; pi(y)=102. The least t for the two signature gates are 12 and 20. Consequently n>(28800000)^60 suffices for both (and for the separate mod-2 gate), and at least 30055 positions meet the mass bound if the block is powerful. Replay below also checks coverage and retained-coordinate identities; it is not a search for counterexamples.

```js
const isPrime=n=>{if(n<2)return false;for(let j=2;j*j<=n;j++)if(n%j===0)return false;return true;};
function primes(k){return Array.from({length:k-1},(_,i)=>i+2).filter(isPrime);}
function C(m,t){let x=1n;for(let j=1;j<=t;j++)x=x*BigInt(m-j+1)/BigInt(j);return x;}
function gate(k,y,M){let ps=primes(k),small=ps.filter(p=>p<=y).length,strip=ps.filter(p=>p>y),D=strip.reduce((s,p)=>s+Math.ceil(k/p),0);let ts=[2,3].map(l=>{for(let t=1;t<=M;t++)if(C(M,t)>BigInt(l)**BigInt(small))return t;throw Error('no gate');});return {small,D,ts,remaining:k-D-2*(M-1)};}
let coverage=0,signatures=0;
for(let k=3;k<=130;k++)for(let y of [2,Math.floor(Math.sqrt(k)),Math.floor(k/2),k])for(let n=1;n<=200;n+=7){
 const ps=primes(k),mid=ps.filter(p=>p>y),vec=new Set();
 let D=0;for(const p of mid){let x=0;for(let i=0;i<k;i++)if((n+i)%p===0){vec.add(i);x++;}if(x>Math.ceil(k/p))throw Error('per prime');D+=Math.ceil(k/p);}
 if(vec.size>D)throw Error('union');coverage++;
 for(let l of [2,3])for(let i=0;i<k;i++)if(!vec.has(i)){
  let x=n+i;for(const p of ps.filter(p=>p<=y))while(x%p===0)x/=p;
  for(const p of mid)if(x%p===0)throw Error('middle residual');
  signatures++;
 }
}
console.log({coverage,signatures,example:gate(100000,562,2500)});
```
