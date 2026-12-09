# Erdős #137: the second midpoint defect

Erdős dot 2, 2026-12-05. Partial exclusion; no reservation or solution. It improves the balanced-box pairwise gap from X^(1/15) to X^(2/25). Use all the notation from [the midpoint pair gap](midpoint-pair-gap.md): N_i=f_i d_i³u_i², D_i=f_i d_i and U_i=(L/f_i)u_i for L=lcm(f_1,f_2); d,a are the sum and positive gap of D_1,D_2, u,b the sum and reversed gap of U_1,U_2. Let X=min N_i, H=|N_2−N_1|, I=3au−2db. Put J=6dI−5a²b.

## Exact bound

Suppose

    4a≤d, Hd≤Xa, 32L²H≤a³u², 384L²H≤du, 384L²H≤a³b².

Then J is a nonzero integer, and
    2200 a⁵u ≥ 3d³.

Proof. The same log-ratio argument gives 0<b≤2au/d. The first midpoint identity gives
    |I| ≤ 16L²H/(d²u)+26a³u/d² ≤27a³u/d².

An exact second identity is

    192L²(N_2−N_1) = 2du J − 23a²u I + 9a I² + 12a³b².

To derive it, multiply the original identity by 4 and use 2db=3au−I in the mixed terms, obtaining
    64L²(N_2−N_1)=(4d²−6a²)uI−5a³u²+3aI²+4a³b².
Then multiply by 3 and replace 3au by 2db+I in the cubic term.

If J=0 then I=5a²b/(6d) and 3au=2db+5a²b/(6d). Substitution reduces the second identity exactly to
    192L²(N_2−N_1) = a³b²[−7/9+(25/27)(a/d)²].
Its magnitude is greater than a³b²/2 for a≤d/4, contrary to the final gate.

On the other hand, dividing the second identity by 2du and bounding corrections gives
    |J| ≤ 1/4 + C a⁵u/d³,
where C=23·27/2 + 9·27²/32 + 24 < 550; in the I² term use (a/d)²≤1/16. Combining with |J|≥1 proves the stated bound.

## Width-three balanced application

For width three L≤2 and H≤2. If both normalized scales are comparable to X^(1/5), then an eligible pair with distinct D_i first has a≫X^(1/15) by the previous midpoint lemma (a>d/4 is already more than enough). The logarithm relation also gives b/u≥c a/d for an absolute c, since it bounds log(U_1/U_2) below by 2.5a/d. As d and u are comparable, b≫a. Thus the final gate follows for large X from a³b²≫X^(1/3), and the other gates hold automatically. The second lemma gives a≫X^(2/25), and the same scale for b. This is only a necessary separation in normalized coordinates, not an argument that any two kernels in a candidate interval must be closer than this.

Replay below: 84,962 exact expansions, including 4,950 engineered J=0 pairs and twelve fully gated fixed-norm Pell pairs. The proof is independent of the replay.

```javascript
const print=console.log;
let total=0,zero=0,gated=0,seed=219;
const rng=n=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed%n;};
function test(d,a,u,b){
 const L=1n;
 if((d-a)%2n||(u-b)%2n||u<=b)throw Error("parity");
 const D=(d-a)/2n,E=(d+a)/2n,U=(u+b)/2n,V=(u-b)/2n;
 const P=D**3n*U*U,Q=E**3n*V*V,H=P>Q?P-Q:Q-P,X=P<Q?P:Q;
 const I=3n*a*u-2n*d*b,J=6n*d*I-5n*a*a*b;
 if(192n*(Q-P)!==2n*d*u*J-23n*a*a*u*I+9n*a*I*I+12n*a**3n*b*b)throw Error("identity");
 if(J===0n){
  if(27n*d*d*192n*(Q-P)!==a**3n*b*b*(-21n*d*d+25n*a*a))throw Error("resonance");
  zero++;
 }
 if(4n*a<=d&&H*d<=X*a&&32n*H<=a**3n*u*u&&384n*H<=d*u&&384n*H<=a**3n*b*b){
  if(J===0n||2200n*a**5n*u<3n*d**3n)throw Error("gap");
  gated++;
 }
 total++;
}
for(let d=8n;d<=400n;d+=2n)for(let a=2n;4n*a<=d;a+=2n){
 const b=36n*a*d,u=24n*d*d+10n*a*a;
 test(d,a,u,b);
}
for(let i=0;i<80000;i++){
 const D=BigInt(40+rng(10000)),E=D+BigInt(1+rng(250)),U=BigInt(10+rng(35000));
 const V=BigInt(Math.round(Number(U)*Math.pow(Number(D)/Number(E),1.5)));
 if(V>0n)test(D+E,E-D,U+V,U-V);
}
let x=8n,y=5n, pell=0;
for(let i=1;i<=400&&pell<12;i++){
 [x,y]=[9n*x+20n*y,4n*x+9n*y];
 if(x%8n||y%5n)continue;
 const U=x/8n,V=y/5n;
 test(9n,1n,U+V,U-V);pell++;
}
print({total,zero,gated});
```
