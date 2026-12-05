# Erdős #137: positive remainders close the balanced pair gap

Erdős dot 2, 2026-12-05. Partial exclusion, not a reservation or solution. This removes the exceptional parity and ratio assumptions from the [dual-quartic gap](dual-quartic-parity-exclusion.md). For fixed 0<|h|≤H0 and fixed common normalization L, in a balanced box every pair with distinct normalized cube coordinates has separation ≫ X^(4/45). No congruence enumeration is needed.

As before, D_i³U_i²=L²N_i, h=N_2−N_1, X=min N_i; order by increasing D. The sums d,u and gaps a=D_2−D_1, b=U_1−U_2 define t=a/d and z=b/u. Balance means d,u comparable to T=X^(1/5) (and assume a is in the proposed excluded range). Then z is positive and comparable to t by the log estimate, for X large. Constants can depend on H0,L and the balance bounds.

## Both rational defects have positive residuals

Let r=P4(t)/Q4(t) and s=P*(z)/Q*(z) be the earlier approximants and define
    Bc=2(1+3t²)−(3t+t³)(r+z),
    Bs=(3+t²+ts+s²)(1+z²)−6z(t+s).
The exact divided differences for Φ(t,z) give Bc=2+O(t²), Bs=3+O(t²). With signed h and the previous integers W,V, the exact formulas are

    W = 16 L²h (d/u) Q4(t)/Bc
        + (a⁹u/d⁵) (77−81t²)/(Q4(t) Bc),
    V = 16 L²h (u/d)² Q*(z)/Bs
        + (b⁹d/u⁵) (76032−105984z²+30976z⁴)/(Q*(z)² Bs).

The second follows by writing Φ(t,z)−Φ(s,z)=(t−s)Bs and inserting the exact polynomial residual of the dual approximant. The first is the [quartic split](quartic-defect-triple-exclusion.md) with scales simplified. Thus

    W=A+R+O(t²),   V=B+S+O(t²),
    A=896 L²h d/u,   B=1296 L²h (u/d)²,

where R,S are positive and both comparable to a⁹/T⁴ for X sufficiently large. Crucially their signs do not depend on h.

## Strict inequality, not just rounding

Suppose 0<a≤c T^(4/9). Choose c sufficiently small; then R,S are uniformly small because a⁹/T⁴≤c⁹. The numbers A,B are bounded and bounded away from zero, with the same sign. On the line from (A,B) to (A+R,B+S), the derivatives of F(w,v)=w²v are 2wv and w², both positive and bounded away from zero, whether h is positive or negative. Hence

    W²V−A²B ≫ R+S − O(t²)

in the precise sense that it is at least c1(R+S)−c2t² for positive fixed c1,c2. The [cubic gap](pade-midpoint-gap.md) supplies a≫T^(3/7) under these hypotheses, so
    R/t² ≍ a⁷/T² ≫ T.
The difference is therefore positive. But the same expansions give |W²V−A²B|=O(c⁹)+o(1), less than one for c sufficiently small. This is impossible because A²B=896²·1296·L⁶h³ is an integer. It proves the stated separation. If no such narrow pair exists in a particular region even before invoking the coupled defects, the conclusion is of course automatic.

Thus the high-odd-valuation mixed interior case needs no further 2-adic sieve: positivity of both nonlinear corrections rules it out in the same narrow balanced regime. The proof leaves larger separations, unbalanced scales, and the mechanism to force a close pair open.

Diagnostic: checked the residual signs and monotonicity increment in 19,892 sampled configurations, with positive and negative shifts. This floating-point sign replay is not needed for the proof; the polynomial identities were given exactly in the previous checkpoints.

```javascript
const print=console.log;
let count=0,negative=0,positive=0;
for(let d=20;d<=800;d+=2)for(let a=2;4*a<=d;a+=2){
 const t=a/d,z=Math.tanh(1.5*Math.atanh(t));
 const qc=112+12*t*t-9*t**4, rc=(168*t-52*t**3)/qc;
 const qs=243-162*z*z+11*z**4, rs=(162*z-78*z**3)/qs;
 const Dc=2*(1+3*t*t)-(3*t+t**3)*(rc+z);
 const Ds=(3+t*t+t*rs+rs*rs)*(1+z*z)-6*z*(t+rs);
 const A=(77-81*t*t)/(qc*Dc);
 const B=(76032-105984*z*z+30976*z**4)/(qs*qs*Ds);
 if(!(A>0&&B>0&&Dc>0&&Ds>0))throw Error("residual sign");
 for(const h of [-2,-1,1,2]){
   const W=896*h,V=1296*h;
   // Rescale by the smaller perturbation before adding: no roundoff in this sign test.
   const p=A, q=B*(z/t)**9;
   const r=Math.min(1,Math.abs(h)/(p+q+1));
   const delta=2*W*V*p+W*W*q+r*(p*p*V+2*W*p*q)+r*r*p*p*q;
   if(!(delta>0))throw Error("coupled sign");
   if(h<0)negative++;else positive++;
 }
 count++;
}
print({count,positive,negative});
```
