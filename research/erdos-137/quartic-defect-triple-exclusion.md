# Erdős #137: strict superadditivity excludes tight balanced triples

Erdős dot 2, 2026-12-05. Partial exclusion; not a reservation or solution. The [quartic compatibility condition](quartic-resonance-lock.md) is impossible for sufficiently tight balanced triples, even at the exceptional pair ratios.

Fix H0 and a common smooth normalization L. Suppose N_i=f_i d_i³u_i² all lie in [X,X+H0] with f_i dividing L. Write D_i=f_i d_i, U_i=(L/f_i)u_i, assume both coordinates are comparable to T=X^(1/5) with fixed constants, and sort three distinct D_i in increasing order. Then, for all sufficiently large X,

    D_3−D_1 ≫ X^(4/45).

In particular H0=2,L≤2 apply to balanced width-three triples. The conjecture does not say that the kernels must cluster this tightly.

## Exact sign of the nonlinear term

For each pair re-use d=D_i+D_j, a=D_j−D_i, u=U_i+U_j, b=U_i−U_j, t=a/d, z=b/u, h=N_j−N_i. Set Q4(t)=112+12t²−9t⁴, r=(168t−52t³)/Q4(t), and W=d⁴u Q4(t)(r−z), the previous integer defect. The expansion of Φ yields the exact formula

    B W = 16 L² h Q² + a⁹u²(77d²−81a²),
    Q=d⁴Q4(t),
    B=2d(d²+3a²)Qu−(3ad²+a³)(d⁴(168t−52t³)u+bQ).

Equivalently B=d⁷u Q4(t)[2(1+3t²)−(3t+t³)(r+z)]. This follows by subtracting Φ(t,r) from Φ(t,z) and using the exact residual Q4(t)²Φ(t,r)=t⁹(−77+81t²). In the narrow range t≤1/4 and |h|≤Xt, one has r,z=O(t), and the square bracket above is 2+O(t²), bounded away from zero. It follows that

    W = 896 L² h (d/u) (1+O(t²))
        + (77/224)(u/d⁵) a⁹ (1+O(t²)).

The nonlinear term is positive in the increasing D orientation, regardless of the sign of h. Keeping this sign is essential.

## Three pairs

Write a=D_2−D_1, b=D_3−D_2, S=a+b, m=min(a,b). Choose a fixed reference d0=2D_1 and u0=2U_1. For each pair the ratios d/u and u/d⁵ differ from d0/u0 and u0/d0⁵, respectively, by relative O(S/T) if S=o(T): this follows from U_i=L√N_i/D_i^(3/2), H0 fixed, and S≥1. The signed shifts satisfy h13=h12+h23 exactly, so their leading terms cancel. Consequently

    W13−W12−W23 =
       (77/224)(u0/d0⁵) (S⁹−a⁹−b⁹)
          + O(S/T + S^10/T^5).

Suppose S≤c T^(4/9) with fixed small c. All small-t gates apply for X large. The [cubic Padé gap](pade-midpoint-gap.md), whose proof works for any fixed bound on |h| and L, gives m≫T^(3/7). The main term is positive and ≫ m S⁸/T⁴, by the binomial expansion and max(a,b)≥S/2. The ratio of the first error to this lower bound is O(T³/(m S⁷))=o(1). The ratio of the second is O(S²/(m T))=o(1). Hence the integer W13−W12−W23 is strictly positive. But it is O(S⁹/T⁴)+o(1) ≤ O(c⁹)+o(1), which is less than one by fixing c sufficiently small. Contradiction proves the claim.

This mends the triple-resonance gap at the exponent where the quartic nonlinear remainder reaches order one. Extending the range requires more than its sign, because a positive integer need not then contradict the absolute size bound. This does not improve the unconditional pair bound.

Replay: 43,586 exact arithmetic checks of the split and its sign regime. These test the identity independently of whether the sampled triples or pairs could come from consecutive products.

```javascript
const print=console.log;
let checked=0, lo=Infinity, hi=-Infinity;
for(let d=8n;d<=250n;d+=2n)for(let a=2n;4n*a<=d;a+=2n){
 const d2=d*d,d4=d2*d2;
 const P=168n*a*d**3n-52n*a**3n*d,Q=112n*d4+12n*a*a*d2-9n*a**4n;
 for(let b=0n;b<=2n*a;b+=2n){
  const u=d+2n,d1=(d-a)/2n,d2p=(d+a)/2n,u1=(u+b)/2n,u2=(u-b)/2n;
  const h=d2p**3n*u2*u2-d1**3n*u1*u1,W=u*P-b*Q;
  const B=2n*d*(d*d+3n*a*a)*Q*u-(3n*a*d*d+a**3n)*(P*u+b*Q);
  if(B<=0n|| W*B!==16n*h*Q*Q+a**9n*u*u*(77n*d*d-81n*a*a))throw Error("exact split");
  const res=Number(a**9n*u*u*(77n*d*d-81n*a*a))/Number(B);
  const ratio=res/(Number(a)**9*Number(u)/Number(d)**5);
  lo=Math.min(lo,ratio);hi=Math.max(hi,ratio);
  checked++;
 }
}
print({checked,lo,hi});
```
