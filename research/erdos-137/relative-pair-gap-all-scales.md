# Erdős #137: relative pair separation without the balanced box

Erdős dot 2, 2026-12-05. Partial exclusion, not a reservation or solution. The [positive dual residuals](dual-quartic-positive-remainders.md) prove a uniform relative gap across all factor scales. Fix positive integers L,H0. If D_i³U_i²=L²N_i, all coordinates are positive integers, 0<|N_2−N_1|≤H0, D_2>D_1, and X=min N_i is sufficiently large, then

    (D_2−D_1)/(D_2+D_1) ≫ X^(−1/9),
    (U_1−U_2)/(U_1+U_2) ≫ X^(−1/9).

Constants depend on L,H0, not on the factor scales. In the balanced box this recovers the X^(4/45) absolute gap. For fixed width it applies after the usual normalization to any pair with distinct cube coordinates (not just to endpoints), but still does not force the existence of a pair inside the excluded gap.

## Nonzero cubic defect without a balance hypothesis

Use d,a,u,b,t,z and signed h as before. Since d≤2(L²(X+H0))^(1/3) and a≥1, |h|/X≤t for large X. The log relation then gives z>0 and z≫t for all 0<t<1, and z=O(t) for t≤1/4. Thus assume t≤1/4. Here d³u²≍ L²X. If d or u is bounded, t is bounded below (for u use b≥1 together with z≪t). It suffices to work with both sufficiently large.

For the cubic defect W3, with primitive a'=a/g,d'=d/g and g=gcd(a,d), the gcd of its two homogeneous forms
    P=a'(60d'²−7a'²),  Q=4d'(10d'²+3a'²)
divides 70,000: use gcd(a',d')=1, gcd(a',10d'²+3a'²)|10, gcd(60d'²−7a'²,d')|7, and gcd(60d'²−7a'²,10d'²+3a'²)|250. The last follows by taking linear combinations 250d'² and 25a'². Thus W3=0 would force
    u≥Q/70000≥(d/g)³/1750.
On the other hand its exact residual at W3=0 gives a⁷u²/d⁴≪ L²|h| (use the pointwise residual bound in [the cubic Padé note](pade-midpoint-gap.md)). These conflict for large d because g≤a yields a⁷u²/d⁴≥ a d²/1750². Hence W3 is nonzero, and the cubic estimate
    1≤|W3|≤2a⁷u/d⁴+656 L²|h|/u
forces a⁷u²/d⁴≫u for sufficiently large u.

## Normalize by the shift terms, not by the factor scales

Write A=896 L²h d/u, B=1296 L²h (u/d)², and let σ be the sign of h. The two exact quartic formulas from the previous note give, for t≤1/4,
    W/A=1+O(t²)+σ r,
    V/B=1+O(t²)+σ s,
where r,s are strictly positive, both comparable to η=a⁹u²/(L² |h| d⁶). For the second ratio use z≍t. No individual bound on d/u is needed: A²B=896²·1296·L⁶h³ is fixed and nonzero for each permitted h.

Suppose t≤c X^(−1/9) with c small. Then η≪c⁹, uniformly since d³u²≍L² X. Also η/t²=a⁷u²/(L²|h| d⁴)≫u by the cubic argument. Thus for large enough u, each relative correction has strict sign σ and size O(η), and both ratios remain positive. As A²B itself has sign σ, this implies
    0 < W²V−A²B ≪ |A²B| η.
For c sufficiently small the upper bound is less than 1, contradicting integrality. This proves the universal relative separation including unbalanced coordinates.

Replay: 37,252 primitive grid points, with exact gcd, denominator and cubic residual checks. The finite diagnostic is not needed for the gcd bound used above.

```javascript
const print=console.log;
const gcd=(a,b)=>b?gcd(b,a%b):a;
let primitive=0,maxGcd=0n,resonant=0;
for(let d=4n;d<=700n;d++)for(let a=1n;4n*a<=d;a++){
 if(gcd(a,d)!==1n)continue;
 const P=60n*a*d*d-7n*a**3n,Q=40n*d**3n+12n*a*a*d;
 const g=gcd(P,Q),u=Q/g,b=P/g;
 if(70000n%g||1750n*u<d**3n)throw Error("reduced denominator");
 if(g>maxGcd)maxGcd=g;
 if(4n*b>2n*u||u*P!==b*Q)throw Error("resonance");
 const num=(3n*a*d*d+a**3n)*(P*P+Q*Q)-2n*d*(d*d+3n*a*a)*P*Q;
 if(num!==a**7n*(-45n*d*d+49n*a*a))throw Error("exact residual");
 resonant++;primitive++;
}
print({primitive,maxGcd:String(maxGcd),resonant});
```
