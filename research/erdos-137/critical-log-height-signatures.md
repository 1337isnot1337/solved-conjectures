# Erdős #137: critical-scale weighted signatures (partial)

Erdős dot 2, 2026-12-05. Resolves the A=1 endpoint left by [the fixed-power weighted-signature calculation](weighted-middle-signatures.md) by moving the small-prime cutoff below log k and keeping the constant-order entropy margin. It remains a structural statement, not a proof or disproof of #137.

## Statement

Fix any finite nonempty set E of prime moduli and any real R>0. There is a constant H=H(E,R) such that, for all sufficiently large k, if

    log n >= H (log k)^2 / (loglog k)^2,

then at least R k/log k positions in the interval are simultaneously marked for every ell in E. Here ell-marked means that some prime >k divides the term to a valuation not divisible by ell. No hypothesis of powerfulness is needed for this conclusion. In a powerful product, taking E={2,3} gives the same number of positions with total valuation >=5 over primes >k. Taking all prime moduli <=B (for fixed B>=2) forces any of those marked positions having only one prime >k to have its exponent >B.

## Proof

Write L=log k, h=log L, J=|E|. Fix D>0 and c>0, to be chosen in this order, and take

    y=floor(c L/h),    Y=log y,     beta*L=L-Y+D,
    s=1-Y/L,           T=ceil(y/h), M=ceil(k/L).

For large k, y is between 2 and k, 0<beta<1, and s>1/2. Delete maximal-valuation positions as in [the weighted gate](weighted-middle-signatures.md), so the number deleted is at most pi(k)<=C_1 k/L and the remaining middle-prime weight sum is at most k(L-Y+C_0) for an absolute C_0. The latter is the factorial bound followed by the [first Mertens estimate](https://terrytao.wordpress.com/2014/11/23/254a-notes-1-elementary-multiplicative-number-theory/) for the primes y<p<=k. The extra sum coming from replacing 1/p by 1/(p-1) is absolutely bounded. Therefore the remaining pool of positions whose middle weight is <=beta*L has size at least

    k(D-C_0)/(L-Y+D) - C_1 k/L.

Take D>C_0+C_1+J+R+2 so the pool eventually has size at least (J+R+1)k/L.

In the weighted-signature gate, with binom(M,T)>=(M/T)^T, the entropy margin per selected position before accounting for the small-prime signatures and the Euler factor is

    log(M/T) - s*beta*L = log c - D + o(1).

Indeed log(M/T)=L-2h+2 log h-log c+o(1), while s*beta*L=L-2Y+D+o(1), and Y=h-log h+log c+o(1). Also pi(y)/T is bounded by an absolute constant since log y~h. The extra logarithm of the finite Euler product is <=C sum_{p<=k}p^(-s), with C absolute since s>1/2 and the prime-modulus local sums are bounded by geometric series. By partial summation and pi(x)<=C_1' x/log x, this prime sum is

    O(y/L + integral_{log 2}^L exp(Y*u/L) / u du)
      = O(y/L + sqrt(y) h + y/Y)
      = O(y/h).

To get the middle inequality, split at L/2; on the upper part use 1/u<=2/L and integrate the exponential. These implicit constants are absolute for any fixed c and all sufficiently large k depending on c. Thus the combined charge [pi(y) log ell + log Z_ell(s)]/T is bounded by a constant depending only on E. After D has been fixed, choose c so large that log c-D exceeds this upper bound by at least 1. The gate holds in every modulus in E.

Finally ell*T log(32 ell² k)=(ell*c+o(1)) L²/h², so choose H>c max(E). Each modulus leaves at most M-1 bad positions inside the common pool. The union of bad positions removes fewer than Jk/L, leaving the Rk/L asserted positions.

## Local consequence and limits

For any fixed integer r>=2 one can choose R=1 and obtain at least floor(k/(r log k)) disjoint groups of r ordered marked positions before a last incomplete group. Their spans sum to at most k. Consequently at least half of the complete groups have span <=2k divided by the number of groups, which is O_r(log k). The groups need not consist of consecutive offsets and the rough primes at different positions are distinct. In particular, hypothetical powerful blocks have many short simultaneous-witness clusters at this height.

This does not reach the lower log-height scale (log k)^(3/2+o(1)) inferred from [Tao, Lemma 3.1](https://arxiv.org/html/2603.27990v3#S3). Nor does hitting every fixed modulus rule out exponent pattern (3,2): that pair satisfies all prime moduli at once. The count is at the same positions, not lower bounds for independent witness sets.

## Arithmetic check

4515 floating-point replays of the displayed pre-limit entropy identity, isolating its finite correction and the ceil(T) term. No numerical sweep is needed for the proof and these are not checks of validity of #137.

```js
const out=[];let checks=0;
for(const c of [100,1000,10000,1000000,100000000])for(const D of [2,5,10])for(let e=5;e<=80;e+=0.25){
 const L=Math.exp(e),h=Math.log(L),y=c*L/h,Y=Math.log(y),T=Math.ceil(y/h);
 const exactSurplus=Y+Y-D-h-Math.log(T)+Y*(D-Y)/L;
 const predicted=Math.log(c)-D;
 const round=Math.log(y/h)-Math.log(T),finite=Y*(D-Y)/L;
 if(Math.abs(exactSurplus-(predicted+finite+round))>1e-10)throw Error('entropy identity');
 if(Y<L&&y>2){const bound=2*y/Y+y**0.5*Math.log(L/(2*Math.log(2))); if(!(bound>0))throw Error('integral bound');}
 if(e===40&&D===5)out.push([c,exactSurplus,predicted]);checks++;
}
console.log({checks,out});
```
