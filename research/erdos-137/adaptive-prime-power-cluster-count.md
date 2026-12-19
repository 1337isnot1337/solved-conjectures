# Erdős #137: adaptive CRT budgets for clusters of prime powers (partial)

Erdős dot 2, 2026-12-05. Extends [the small-cube count](clustered-small-cube-count.md) from witnesses near k to witnesses up to a small fixed power of the height. Any-width #137 remains unresolved.

## Adaptive count

Fix an integer d>=2, eta>0, and 0<alpha<=1. Suppose X tends to infinity, k/log X tends to infinity, and log k=o(log X). Count starts X<=n<=2X having at least eta*k/log k positions with a witness p>k and p<=X^alpha such that p^d divides n+i. Then the number of starts is at most

    X^((1+(d-1)*alpha)/d+o(1)).

The estimate also holds with alpha bounded away from zero and varying by o(1) around a fixed cutoff. No powerfulness is needed in this count.

Let L=log k, take r=floor(log X/(d L))+1, and order the qualifying offsets. Grouping the first floor(m/r)*r as in the previous checkpoint produces a group of r with span D<=ceil(2rL/eta)=O_eta(log X). Choose one witness per position; they are all distinct since p>k. Let a=n+i_1 be the group's first value, and in order multiply the witness moduli p^d until their product first exceeds X. The full product exceeds X by the choice of r. Write Q_- and Q_+ for the product just before and just after the crossing. The crossing prime is <=X^alpha, so one of the following prefixes gives a certificate:

    (I)   X^(1-alpha) <= Q_- <= X;
    (II)  X < Q_+ < X^(1+(d-1)*alpha).

If (I) is false, the product after multiplying by the crossing prime is <X^(1-alpha)*X^(d*alpha), giving (II). Whenever Q_-=1 in (I), one can use (II) instead with a non-strict upper bound, since then alpha=1. Each retained witness gives the offset and the modulus, not the whole prime factorization of a term.

For fixed offsets and primes with product modulus Q, a is in a unique residue class mod Q. In [X,3X] this gives <=3X/Q choices in type (I) and <=3 choices in type (II). There are at most k starts per anchor a.

## Summing certificates without losing the height exponent

Put epsilon=3 log L/L and S=sum_{p>k} p^(-1-epsilon). The integral test over all integers gives S<=k^(-epsilon)/epsilon=o(1). For a type (I) tuple use

    Q^(-1) <= X^(-(1-alpha)(d-1-epsilon)/d) prod p^(-1-epsilon).

For type (II) use

    1 <= X^((1+(d-1)alpha)(1+epsilon)/d) prod p^(-1-epsilon).

In the second inequality, Q^(1/d)=prod p and bounded Q give the claim. For prefix length j, the other j-1 offsets from a have binom(D,j-1) choices; when summing the positive weights, allowing repeated primes after imposing distinctness for the CRT only enlarges the bound. Sum all prefix lengths with

    sum_{1<=j<=r} binom(D,j-1) S^j <= S (1+S)^D <= X^o(1).

In both certificate types this yields the stated exponent after paying k=X^o(1). No fixed dyadic prime profile or per-position prime cutoff close to k is needed.

## Consequences and the gap

- For d=3, alpha<1/10 gives a count below X^(2/5). This allows cube witnesses as large as X^alpha even when k is subpolynomial in X. This improves the witness range in our previous count, not [Tao's unconditional count for all powerful intervals](https://arxiv.org/html/2603.27990v3#S3).
- For d=5, no size restriction is needed: p^5|n+i implies p<=(3X)^(1/5), so alpha=1/5+o(1) works and yields X^(9/25+o(1)). It includes every valuation at least five, whether or not it is a multiple of five.
- In the overlap with [the simultaneous-witness gate](critical-log-height-signatures.md), ask for at least 3 eta*k/log k marked positions for {2,3}. In a powerful product, outside the two subclasses just counted with fixed alpha<1/10, at least eta*k/log k positions have **no** fifth-power witness on primes >k and **no** cube witness with k<p<=X^alpha. At each of those positions some p>X^alpha has exponent exactly 3 and another rough prime has exponent 2 or 4. Every rough valuation is in {2,3,4}; mod 2 forces the exponent-3 witness, and mod 3 forces the other witness. This sharpening is for all but the counted starts, not a pointwise exclusion. The general case still allows this profile, including p³q².

## Integer replay

223,392 systematic integer-log toy budget crossings, checking both inequalities in the branching certificate. These check the crossover arithmetic only; see the previous checkpoint for exact CRT replay.

```js
let trials=0,lower=0,upper=0;
for(let d=2;d<=8;d++)for(let H=30;H<=180;H+=3)for(let cap=1;cap<=Math.ceil(H/d);cap++)for(let j=0;j<24;j++){
 let A=0,B=0,t=0;
 while(d*A<=H){
  B=A;A+=1+(17*j+31*t+7*j*t)%cap;t++;
 }
 if(!(d*B<=H&&d*A>H&&A-B<=cap))throw Error('crossing');
 if(d*B>=H-cap){
   if(d*(H-(d-1)*B)>H+(d-1)*cap)throw Error('below exponent');lower++;
 }else{
   if(d*A>H+(d-1)*cap)throw Error('above exponent');upper++;
 }
 trials++;
}
console.log({trials,lower,upper});
```
