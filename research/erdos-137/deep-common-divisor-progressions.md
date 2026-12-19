# Erdős #137: dense rough-witness progressions with a large common divisor (partial)

Erdős dot 2, 2026-12-05. Gives a single large common divisor, not just many pairwise prime labels as in [the matching checkpoint](two-ended-witness-matchings.md). Successive quotients are consecutive integers, but the argument does not preserve full powerfulness of the quotient product.

## Density transfer

Let an integer interval of length H have a set of good values of density 1-epsilon. Put a=1/4 and b=3/10. For some prime H^a<p<=H^b the interval of quotients by p of its multiples of p has length H' satisfying

    (1/2)H^(1-b) <= H' <= 2 H^(1-a),

and all but an O(sqrt(epsilon)+H^(-a)) fraction of the quotients come from good values that have v_p=1.

Indeed, by [Mertens' theorem](https://terrytao.wordpress.com/2014/11/23/254a-notes-1-elementary-multiplicative-number-theory/) the reciprocal sum S of the band primes tends to log(b/a)>0. If w(x) counts the band prime divisors of x, pairwise CRT gives sum w(x)^2 <= H(S+S²)+O(H^(2b))=O(H), uniformly over the starting integer. By Cauchy, the bad values contribute O(H sqrt(epsilon)) total prime incidences. The sum over p of the number of bad multiples, divided by sum_p H/p, is O(sqrt(epsilon)); at least one p has this relative bad incidence. Its number of multiples is H/p+O(1), and an O(1/p+p/H) fraction of the multiples have valuation >=2, from the p² count. This proves the transfer, including epsilon=0.

## Iteration

Fix 0<delta<1. From an initial k-term interval with good fraction 1-o(1), repeat the transfer t times for a fixed t with (3/4)^t<delta/2. Good in each quotient interval means good in the original block and valuation one at every already-selected prime on lifting. At the next step the selected prime is strictly smaller than the previous one for sufficiently large k: its upper bound on length H' is (H')^b <= 2^b H^(b(1-a)) < H^a. Hence the primes are distinct and further quotienting does not change their required valuation. The lifted terms are exactly consecutive multiples of their squarefree product Q, not an arbitrary subset.

The last interval has length H_t between c_t k^((7/10)^t) and C_t k^((3/4)^t); also H_t=k/Q+O(1), by the exact count of multiples in the original block. Thus Q>=k^(1-delta) for large k, yet H_t tends to infinity at polynomial speed. All but o(H_t) lifted terms are good and have v_p=1 at every p|Q. In particular, there are arbitrarily long consecutive runs in the quotient coordinate, giving pairs of neighboring run terms with gcd **exactly Q**.

More quantitatively, start with bad fraction O(loglog k/log k). The recurrence gives a final bad fraction O_t((loglog k/log k)^(1/2^t)), since all intermediate lengths are polynomial in k. The good runs partition the final interval after removing the bad points. Some run has length at least a constant times (log k/loglog k)^(1/2^t): divide the number of good points by one plus the number of bad points, and use the polynomial lower bound for H_t to cover the case of no bad points.

## Interpretation for #137

Use the simultaneous mod-2/mod-3 good set in the [near-full middle-strip regime](middle-prime-strip.md), for example log n>=C k/(log k loglog k). In a hypothetical powerful block the resulting progression of terms has rough exponent mass >=5 at every selected point, and all of Q occurs exactly to first powers there. After division by Q, these same rough exponents remain, since every prime in Q is <=k. The quotient values in a run are consecutive and adjacent lifted terms meet at gcd Q.

However primes <=k can be singletons in the quotient run even if repaired elsewhere in the original block. Nothing here proves that a quotient run is itself a powerful block, nor forces an incompatible rough-power representation for it. This is a common-divisor localization lemma, not a descent proof.

## Exact replay

576 finite quotient transfers and 621,258 point lifts, including 620,682 gcd checks of consecutive lifts. The toy intervals can run out of suitable finite band primes; the asymptotic proof uses Mertens instead.

```js
const isPrime=p=>{if(p<2)return false;for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true;};
let splits=0,lifts=0,intervals=0,adjacent=0;
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
for(let n=100001;n<=100700;n+=11)for(let k of [10000,28000,65000,120000]){
 let a=n,H=k,Q=1;const chosen=[];const good=m=>m%29>2&&(m*m+7*m)%107!==62;
 for(let depth=0;depth<4;depth++){
  const P=[];for(let p=Math.floor(H**0.25)+1;p<=H**0.30;p++)if(isPrime(p)&&!chosen.includes(p))P.push(p);
  if(!P.length)break;
  function take(p){const b=Math.ceil(a/p),h=Math.floor((a+H-1)/p)-b+1;
   let bad=0;for(let j=0;j<h;j++){
    const m=Q*p*(b+j);if(!good(m)||chosen.some(q=>m%(q*q)===0)||m%(p*p)===0)bad++;
   }
   return {p,b,h,bad};}
  const {p,b,h,bad}=P.map(take).sort((x,y)=>x.bad/x.h-y.bad/y.h)[0];
  if(Math.abs(h-H/p)>1)throw Error('quotient length');
  a=b;H=h;Q*=p;chosen.push(p);splits++;
  let counted=0;
  for(let j=0;j<H;j++){
   const m=Q*(a+j);
   if(m<n||m>=n+k||m%Q)throw Error('lift');
   const pass=good(m)&&chosen.every(q=>m%(q*q)!==0);
   if(!pass)counted++;
   if(j&&gcd(m-Q,m)!==Q)throw Error('gcd');
   if(j)adjacent++;lifts++;
  }
  if(counted!==bad)throw Error('membership');
 }
 if(chosen.length)intervals++;
}
console.log({splits,lifts,intervals,adjacent});
```
