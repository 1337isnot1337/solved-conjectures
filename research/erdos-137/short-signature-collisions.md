# Erdős #137: shorter power certificates from subset signatures (partial)

Erdős dot 2, 2026-12-05. In a hypothetical powerful block, almost all terms carry rough exponent mass at least five already at a smaller explicit start height than in [the vector-rank checkpoint](vector-rank-rough-power-mass.md). This neither produces a singleton nor bounds the height of an isolated counterexample.

## Exact statement

Use the preceding checkpoint's separation lemma: for distinct offsets in [0,k-1], weights in [1,ell-1] and weight sum S divisible by the prime ell, the weighted product cannot be an ellth power at integer n > (32 ell² k)^S. Fix cutoff y>=k. Put m=pi(y), and let U be the set of offsets i where all valuations at primes >y are divisible by ell (zero allowed).

For integers 1<=t<=M<=k, the two inequalities

    binom(M,t) > ell^m
    n > (32 ell² k)^(ell t)

imply |U|<M. To see this, if there are M offsets in U, map each of their t-subsets to the sum of its small-prime exponent vectors in F_ell^m. Two distinct subsets have the same signature. Cancel their intersection to get disjoint A,B of the same positive size u<=t. Then the product of n+i on A times the (ell-1)st powers of n+j on B is an ellth power: the signature checks primes <=y, the definition of U checks all others. Its total weight is exactly ell*u, not the worst-case 2(ell-1)t. The separation lemma contradicts this. The strict binomial inequality matters. One can take the better of this and the previous rank bound without changing any hypotheses.

This is a constant-weight packing argument in the spirit of [Hamming's sphere-packing bound](https://www.isiweb.ee.ethz.ch/archive/massey_pub/pdf/BI206.pdf#page=3); equal subset sizes eliminate the augmented row and control total weight. It is not an improvement on the Erdős–Selfridge theorem that guarantees at least one odd-valuation rough prime. It improves the height in our specific dense simultaneous conclusion.

## Consequence at y=k

Fix 0<=a<1 and 0<b<1. Take M=ceil(b k/(log k)^a) and t=ceil(c k/(log k loglog k)). For fixed c>0 we have

    log binom(M,t) >= t log(M/t)
                    = ((1-a)c+o(1)) k/log k.

The first inequality follows by comparing each term (M-i)/(t-i) to M/t. By the prime number theorem any c>log(ell)/(1-a) works for all sufficiently large k. Thus, for every fixed epsilon>0,

    log n >= (3 log(3)/(1-a)+epsilon) k/loglog k

suffices for the conclusion in both moduli 2 and 3. In a powerful product at most 2(M-1) of its k positions can have total exponent mass below five on primes >k. Indeed, these primes occur in only one term and must have exponents >=2; the two witnesses are either distinct with exponents >=2 and >=3, or coincide with exponent >=5. For a>0 the marked density tends to one, and all but o(k) subwindows of length o((log k)^a) are entirely good (each bad position spoils at most one window per possible relative offset). For a=0 the constant b can be arbitrarily small without changing the leading height constant. The resulting log-height order k/loglog k is smaller than the previous O(k) gate. It is still much bigger than the lower range left by [Tao's Lemma 3.1](https://arxiv.org/html/2603.27990v3#S3).

For example at k=10^6 with M=250000 the least t on the increasing side of the binomial coefficients is 14164 for ell=2 and 27317 for ell=3 (m=78498). The exact integer gates above apply; their natural logarithms are approximately 528814 and 1596280 respectively. These tests concern the conditional bound, not a counterexample search.

## Why unrestricted signature counting stops at this scale

For arbitrary vectors v_1,...,v_M in F_ell^m, choose them uniformly and independently. A fixed nonzero coefficient vector e has probability ell^(-m) of summing to zero. Let s=floor(c k/(log k loglog k)) for c<log(ell)/(1-a). The number of nonzero coefficient vectors of support <=s is at most (s+1)(e M(ell-1)/s)^s for large k (e here is Euler's number), by binomial estimates and monotonicity in the small-weight range. Its log is <=((1-a)c+o(1))k/log k < m log(ell). The union bound thus gives matrices with no nonzero dependence of support <=s, including equal-cardinality collision certificates. This is a model obstruction, not a claim that arithmetic valuations are random or that their matrices attain it. A stronger height order via this method needs their actual structure, or a stronger power-separation step. The local mass-five pattern (p³q²) also survives every modular marking test.

## Exact replay

The script checks 621 finite toy collisions with modular signatures and certifies the two numerical binomial thresholds with BigInt. It is independent of the asymptotic proof.

```js
function binom(a,t){let x=1n;for(let j=1;j<=t;j++)x=x*BigInt(a-j+1)/BigInt(j);return x;}
let toy=0,pairs=0;for(let l of [2,3,5,7]) for(let m=1;m<=4;m++)for(let M=3;M<=14;M++)for(let t=1;t<=Math.floor(M/2);t++){
 if(binom(M,t)<=BigInt(l)**BigInt(m-1))continue;
 const v=Array.from({length:M},(_,i)=>Array.from({length:m-1},(_,j)=>(i**(j+2)+7*i+13*j+i*j)%l));
 const table=new Map();let found=false;
 function visit(start,S){if(found)return;if(S.length===t){
  const key=v[0].map((_,j)=>S.reduce((a,i)=>a+v[i][j],0)%l).join(',');
  if(!table.has(key)){table.set(key,S);return;}
  const T=table.get(key),A=S.filter(i=>!T.includes(i)),B=T.filter(i=>!S.includes(i)); 
  if(!A.length||A.length!==B.length||l*A.length>l*t)throw Error('weights');
  for(let j=0;j<m-1;j++)if((A.reduce((a,i)=>a+v[i][j],0)+(l-1)*B.reduce((a,i)=>a+v[i][j],0))%l)throw Error('signature');
  found=true;pairs++;return;
 }
 for(let i=start;i<=M-t+S.length&&!found;i++)visit(i+1,[...S,i]);}
 visit(0,[]);if(!found)throw Error('missing collision');toy++;
}
const k=1000000,M=250000,pi=78498;
const thresholds=[2,3].map(l=>{let L=1,R=Math.floor(M/2),rhs=BigInt(l)**BigInt(pi);while(L<R){let t=(L+R)>>1;if(binom(M,t)>rhs)R=t;else L=t+1;}if(binom(M,L)<=rhs||binom(M,L-1)>rhs)throw Error('threshold');return {l,t:L,logGate:l*L*Math.log(32*l*l*k),oldLogGate:(l-1)*(pi+2)*Math.log(32*l*l*k)};});
console.log({toy,pairs,thresholds});
```
