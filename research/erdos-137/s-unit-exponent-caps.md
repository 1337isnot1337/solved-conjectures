# Erdős #137: uniform caps for shared rough exponents (partial)

Erdős dot 2, 2026-12-05. Uses S-norm-dependent bounds to allow missed prime moduli that are not fixed in advance. This does not handle arbitrary unrelated missed odd primes without an anchor.

For fixed k>=3 and y>=k, set g_i=gcd of the valuations of primes >y in n+i, with g_i=0 if there are none. A prime is a missed modulus at i exactly when it divides g_i, with every prime dividing 0 by convention. Work in Q with S consisting of infinity and all primes <=y. An integer supported on these primes is an S-unit and has S-norm 1.

## Two positions cannot share any missed large exponent

Suppose positions i,j share a missed modulus ell>=3. Put F(X)=(X+i)(X+j), a fixed squarefree quadratic. Then F(n)=b u^ell, where b is an S-unit and u is the positive ellth root of the part of F(n) on primes >y. If u>1, it is not an S-unit. Theorem 2.2 of [Bérczes, Bugeaud, Győry, Mello, Ostafe and Sha](https://arxiv.org/html/2310.09704v1#S2.SS3) then gives ell<=2C log C with C depending only on F,S: the factor log* N_S(b) is 1. This does not require any bound on the size of b itself. For all ell in the resulting finite range, their Theorem 2.1(ii) gives an effective height bound on n with the same S-norm independence, since F has at least two simple roots. If u=1, apply Theorem 2.1(ii) with exponent 3, b=F(n), and u=1; the hypothesis that u is not an S-unit is only needed for the exponent bound, not the height bound.

Thus, beyond an effective threshold uniform over offsets, **no odd prime divides two different g_i**. In addition, at most two g_i are even: if three are even, the product of their three linear terms is an S-unit times a square, and the cubic is squarefree, so Theorem 2.1(i) applies. This bounds all shared divisors, even when the missed moduli in possible inputs are unbounded. In particular there cannot be two y-smooth positions, and all pairwise gcds of g_i are 1 except possibly the gcd for the single pair of even positions.

## A position failing a fixed modulus bounds all other misses

Suppose at a specified position i we have ell_0|g_i for a fixed ell_0>=2. Write n+i=a x^ell_0 with a ell_0-power-free and supported on S, so only finitely many a are possible. For any other position j, if m|g_j with m>=3, then

    a x^ell_0+j-i = b u^m,

again with b an S-unit and u either a nonunit or 1. The polynomial in x is squarefree with degree ell_0 and a nonzero constant term. Apply the exact same exponent-cap followed by height-cap argument; in the unit case use exponent 3. Consequently, beyond another effective threshold depending on k,y,ell_0, all other g_j are positive powers of 2, including 1. If ell_0>=3, the polynomial has at least three simple roots, so Theorem 2.1(i) also excludes a missed modulus 2 at j. In that case every other g_j=1. If ell_0=2, a second even g_j can remain, but all other positions have g_j=1.

These conclusions extend [the bounded-moduli fixed-width result](effective-mixed-marking.md), but do not say that there is an anchor. Two positions with different, unbounded odd prime divisors of g_i need not give a common exponent on the quadratic product; this is analogous to the varying-exponent difficulty in [Pillai's problem](https://doi.org/10.1016/j.jnt.2025.11.007), not a reduction resolving it.

## Necessary cost for single-prime rough support

In a hypothetical powerful block, at most two positions have an even g_i at these heights. If r other positions each have exactly one prime p>y, its valuation is the odd integer g_i>=3 and must have an odd prime divisor. The above pair result makes these r prime divisors distinct. In particular log(n+k)/log y is at least the rth odd prime, and k*log(n+k) is at least log(y) times the sum of the first r odd primes. These are necessary costs, not a contradiction for arbitrarily large n. Profiles such as p³q² already have g_i=1 and escape the method entirely.

## Replay

57,600 anchor polynomial identities and 57,600 planted rough-gcd evaluations. The exponent and height theorems above, not these arithmetic checks, give the finiteness statements.

```js
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function val(a,p){let e=0;while(a%p===0n){a/=p;e++;}return e;}
let anchors=0,common=0;
for(let l=2;l<=9;l++)for(let m=2;m<=13;m++)for(let x=1;x<=30;x++)for(let j=1;j<=20;j++){
 const a=2n**BigInt(j%l)*3n**BigInt((j+1)%l), u=BigInt(x), h=BigInt(j);
 const n=a*u**BigInt(l),f=n+h;
 if(f!==a*u**BigInt(l)+h||h===0n)throw Error('anchor');
 anchors++;
 const A=2n**BigInt(j%7+1)*3n**BigInt((j+2)%5)*5n**BigInt(m)*7n**BigInt(2*m);
 const B=2n**BigInt(j%11+1)*3n**BigInt((j+3)%6)*11n**BigInt(3*m);
 const P=A*B;
 const G=[5n,7n,11n].map(p=>val(P,p)).reduce(gcd,0);
 if(G!==m)throw Error('S exponent');common++;
}
console.log({anchors,common});
```
