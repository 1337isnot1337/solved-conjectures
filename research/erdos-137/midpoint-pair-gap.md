# Erdős #137: a centered two-term gap

Erdős dot 2, 2026-12-05. Partial exclusion, not a reservation or solution. This replaces the third sample in the [normalized triple gap](normalized-triple-gap-products.md) by an exact odd Taylor expansion at the pair midpoint.

Take two identities N_i=f_i d_i³u_i², set L=lcm(f_1,f_2), and normalize D_i=f_i d_i, U_i=(L/f_i)u_i. Then D_i³U_i²=L²N_i. Relabel so D_2>D_1. Write d=D_1+D_2, a=D_2−D_1, u=U_1+U_2, b=U_1−U_2, and X=min(N_1,N_2), H=|N_2−N_1|.

**Lemma.** Suppose

    4a≤d,   Hd≤Xa,   32L²H≤d²u,   32L²H≤a³u².

Then b>0, the integer I=3au−2db is nonzero, and, with g=gcd(3a,2b),

    52a³u ≥ (2g−1)d².

In particular a³≥d²/(52u). No primality/coprimality hypothesis is needed.

## Proof

Put t=a/d. From the exact relation between products,

    log(U_1/U_2)
      = (3/2)log((1+t)/(1−t))+(1/2)log(N_1/N_2).

Since 2t≤log((1+t)/(1−t))≤2t/(1−t²) and |log(N_1/N_2)|≤H/X≤t, the left side lies between 2.5t and 3.7t. Hence 0<b/u=tanh((1/2)log(U_1/U_2))≤2t. Expansion gives the exact integer identity

    16L²(N_2−N_1) = d²u I + R,
    R = a³u² − 6da²ub + 3d²ab² + a³b².

By the bound on b and t≤1/4, |R|≤26a³u². If I=0 then b=3au/(2d), so R=(−5/4+9t²/4)a³u² and |R|>a³u². This contradicts 16L²H≤a³u²/2. Thus |I|≥g. The identity and the third gate yield |I|≤1/2+26a³u/d². Combining with |I|≥g proves the claim.

## What this gives

In the width-three balanced box d and u comparable to X^(1/5), L≤2 and H≤2. Once X is large, the last three gates hold automatically for all integer a≥1. If the first gate fails the cube-coordinate gap is already of order X^(1/5); otherwise it must be at least a constant times X^(1/15). This is a **pairwise** separation in the normalized f_i d_i, rather than just a bound on the span of three. The same log ratio also gives b/u≫a/d and thus dual spacing in this balanced sector. The fixed-shift literature, e.g. [Chan](https://doi.org/10.1017/S144678871200016X), obtains global counts; the present argument only excludes narrowly clustered pairs. It neither forces such pairs nor resolves the conjecture.

Replay: rounded candidates and exact tangent-resonant families tested below. All identity, gate, and inequality checks use integers.

```javascript
const print=console.log;
let pairs=0,resonant=0,gated=0,seed=19;
const rand=n=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed%n;};
function test(D,E,U,V){
 const d=D+E,a=E-D,u=U+V,b=U-V;
 const A=D**3n*U*U,B=E**3n*V*V,H=A>B?A-B:B-A,X=A<B?A:B;
 const I=3n*a*u-2n*d*b;
 const R=a**3n*u*u-6n*d*a*a*u*b+3n*d*d*a*b*b+a**3n*b*b;
 if(16n*(B-A)!==d*d*u*I+R)throw Error('identity');
 if(I===0n){if(4n*R*d*d!==a**3n*u*u*(-5n*d*d+9n*a*a))throw Error('resonance');resonant++;}
 if(4n*a<=d&&H*d<=X*a&&32n*H<=d*d*u&&32n*H<=a**3n*u*u){
   const g=(a,b)=>b?g(b,a%b):a;
   if(b<=0n||b*d>2n*a*u||I===0n||52n*a**3n*u<(2n*g(3n*a,2n*b)-1n)*d*d)throw Error('gate');
   gated++;
 }
 pairs++;
}
for(let i=0;i<80000;i++){
 const D=BigInt(100+rand(40000)),E=D+BigInt(1+rand(200));
 const U=BigInt(10+rand(45000));
 const V=BigInt(Math.round(Number(U)*Math.pow(Number(D)/Number(E),1.5)));
 if(V>0n)test(D,E,U,V);
}
for(let D=5n;D<=250n;D++)for(let t=1n;t<=12n;t++){
 const d=4n*D,a=4n,u=4n*d*t,b=6n*a*t;
 test((d-a)/2n,(d+a)/2n,(u+b)/2n,(u-b)/2n);
}
print({pairs,resonant,gated});
```
