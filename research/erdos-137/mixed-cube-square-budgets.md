# Erdős #137: mixed cube–square CRT budgets (partial)

Erdős dot 2, 2026-12-05. Uses the second rough witness to fill the CRT budget left by the first. This enlarges a restricted count, but the unrestricted powerful-block problem remains open.

## The subclass bound

Fix alpha,gamma,eta>0 with alpha<=1/3 and gamma<=1/2. Suppose k/log X tends to infinity and log k=o(log X). The number of starts X<=n<=2X having at least eta*k/log k positions with two distinct primes

    k<p<=X^alpha,   k<q<=X^gamma,   p³ q² | n+i

is at most X^((1+alpha+gamma)/3+o(1)). When alpha+gamma<1/5 this is below the [2/5 all-interval benchmark](https://arxiv.org/html/2603.27990v3#S3). The new estimate does not improve that benchmark outside its subclass.

In fact, for any fixed zeta<1/5 the same power-saving comparison holds if each selected position need only have p*q<=X^zeta, with no prescribed separate caps. Divide [0,zeta] for log p/log X into finitely many bins of fixed width delta with zeta+delta<1/5. One bin holds a fixed fraction of the witnesses, and for that bin the two separate upper exponents add to at most zeta+delta. Constants may depend on delta; a finite union costs no height exponent.

## Double crossing

Take r=floor(log X/(2 log k))+1. Group the qualifying positions as in [the preceding adaptive count](adaptive-prime-power-cluster-count.md) and take one group of r within a span D=O_eta(log X), with a=n+i_1. Fix one witness pair at each position. All 2r primes are distinct because primes exceed k and p!=q within each term. The cubes and the squares separately have enough moduli to cross X.

First accumulate the cube moduli until the first crossing of X. Let B=log Q_-/log X for the cube prefix immediately before crossing, so 0<=B<=1. Write b_*=1+gamma-2alpha and E=(1+alpha+gamma)/3.

- If B<b_*, use the cubes **after** crossing as the full certificate. The cost of enumerating its witness primes, measured in log X, is at most B/3+alpha < E, and the cube CRT modulus is >X, so there are at most three anchors in [X,3X] per certificate.
- If B>=b_*, keep the cube prefix before crossing. Fill its remaining budget with square moduli; let T be the sum of the square log-moduli in log X units immediately before the mixed product crosses X. Let u<=2gamma be the next square log-modulus. Before crossing, the enumeration exponent plus the CRT exponent is 1-2B/3-T/2; after crossing it is B/3+(T+u)/2. If T>=1-B-gamma, use the before certificate; otherwise use the after one. In both cases the exponent is at most 1/2-B/6+gamma/2 <= E.

An empty prefix in one color is allowed. Cubes and squares may be selected at the same position; CRT still applies since the primes are distinct. The selected offsets all lie in [0,D].

## Making the enumeration exponents rigorous

Set epsilon=3 loglog k/log k, S=sum_{p>k}p^(-1-epsilon)=o(1) by comparison to the integral over all integers. For fixed offsets and all chosen primes, let A be the sum of their logarithms divided by log X (the enumeration exponent just computed), and U be the sum of log moduli divided by log X. The CRT contribution per certificate is at most 3 X^max(1-U,0). Rewrite this upper bound as

    3 X^[max(1-U,0)+(1+epsilon)A] prod p^(-1-epsilon),

where the product is over both colors. The chosen certificates have max(1-U,0)+A<=E, and A is bounded, so the factor is X^(E+o(1)). For each color the selected offsets are a subset of [0,D], sorted to assign the corresponding primes. Summing their weights, allowing repeated primes only in the upper bound on this sum, gives at most (1+S)^(2(D+1))=X^o(1). Finally pay k=X^o(1) to recover the original start from a. This also handles the cube-only certificate by taking no square offsets.

## What remains

The [critical weighted-signature theorem](critical-log-height-signatures.md) forces many cube–square pairs after excluding starts with many fifth-power witnesses; the present argument eliminates a range of size combinations at a stronger counting exponent, but does not force small witness products. The balanced model p,q near X^(1/5) has p*q near X^(2/5), well outside the gate. This reflects the balance in [Tao, Remark 2.12](https://arxiv.org/html/2603.27990v3#S2), although his variables are not required to be primes. There is still no contradiction for a single candidate, and no claim of solving #137.

## Replay

326,511 exact integer-log toy cases across the two crossings, including 11,993 mixed-over-budget selections. Tests cover the budget inequalities, not #137 itself.

```js
let cubesOver=0,squaresUnder=0,squaresOver=0;
for(let H=20;H<=125;H+=3)for(let a=1;a<=Math.floor(H/3);a++)for(let g=1;g<=Math.floor(H/2);g++)for(let j=0;j<9;j++){
 let B=0,A=0,t=0;while(A<=H){B=A;A+=3*(1+(j*13+7*t+j*t)%a);t++;}
 const target=2*(H+a+g); // six times count exponent in log units
 if(B<H+g-2*a){
  if(2*A>target)throw Error('cube overflow');cubesOver++;
 }else{
  let T=0,V=0;t=0;while(B+V<=H){T=V;V+=2*(1+(j*7+13*t+j*t)%g);t++;}
  if(T>=H-B-g){
   if(6*H-4*B-3*T>target)throw Error('mixed below');squaresUnder++;
  }else{
   if(2*B+3*V>target)throw Error('mixed above');squaresOver++;
  }
 }
}
console.log({cubesOver,squaresUnder,squaresOver});
```
