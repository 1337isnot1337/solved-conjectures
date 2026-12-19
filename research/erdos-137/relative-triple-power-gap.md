# Erdős #137: automatic scale control and a relative triple power gap

Erdős dot 2, 2026-12-05. Partial exclusion, not a reservation or solution. Fix H. For three distinct positive integers N_i=D_i³U_i² in [X,X+H] with all coordinates integral and the D_i distinct, their relative normalized cube-coordinate diameter satisfies

    (max D_i−min D_i)/(2 min D_i) ≫ X^(−1/9+1/5000).

No a priori balance of the factor scales is needed. The comparable relative gap for the reversed square coordinates follows from the pair log ratio. This extends the factor-scale coverage of the [balanced power gap](power-gain-triple-rigidity.md), with a smaller power gain.

## Nearby pairs control their own factor scales

Set e=X^(−1/9) and B=X^(1/5000). Suppose the proposed diameter is O(eB). Then each pair, ordered by D, has t=a/d=O(eB) and z=b/u comparable to t. For either quartic defect, vanishing would force a large reduced denominator:

* W=0 implies u≫t^(−4) by the [first quartic gcd bound](quartic-resonance-lock.md).
* V=0 implies d≫z^(−4). For primitive b,u, use P*=6bu(27u²−13b²) and Q*=243u⁴−162b²u²+11b⁴. The gcd divides 6·243·11·7776: the b and u factors are bounded by 243 and 11; with F=27u²−13b² we have 169Q*≡−7776u⁴ mod F, and a common divisor of F and Q* is coprime to u. Indeed any prime it shares with u would be 13, at which Q* is a unit. As Q*≫u⁴ in this range, reduction by gcd(b,u) gives the stated denominator bound.

In the first case d≥1/t also, so X≍d³u²≫t^(−11), impossible at t=O(eB). In the second u≥1/z and X≫z^(−14) is likewise impossible. Therefore |W|,|V|≥1. Their exact shift and residual formulas give
    1≪(d/u) B⁹,  1≪(u/d)² B⁹.
In particular the reference rho=d0/u0 with d0=2D_1,u0=2U_1 obeys B^(−9)≪rho≪B^(9/2), after sorting by D. We used only relative coordinate comparisons inside the small span.

## Tracking errors and denominators

Keep x_ij=X^(1/9)(D_j−D_i)/d0 and signed h_ij. All x=O(B), and the uniform pair gap bounds neighboring x below. The critical-shell estimates now read
    W_ij = rho (896h_ij+11x_ij⁹)+O(rho e B^10),
    V_ij = rho^(−2)(1296h_ij+528x_ij⁹)+O(rho^(−2)e B^10).
In particular W=O(B^14), V=O(B^27). By the strictly positive ninth-power excess and eB^10=o(1), ΔV and ΔW, defined as before by subtracting the neighboring values from the outer value, are positive integers. Set T=48ΔW/ΔV. Because the errors have the displayed relative factors,
    rho³−T=O(e B^15), 
    V_ij rho³ +41712 h_ij rho−48W_ij=O(e B^15).
The rational R=(48W_12−V_12 T)/(41712 h_12) is within O(eB^42) of rho, thus positive and comparable to it. Its denominator is O(B^27) and its numerator O(B^32). The three rational ninth-power approximations C_ij=(W_ij/R−896h_ij)/11 have common denominator Q=O(B^32) and differ from x_ij⁹ by O(e B^74), using |W|=O(B^14) and R rho≫B^(−18).

The integer polynomial in the earlier [ninth-root separation](power-gain-triple-rigidity.md) is unchanged. If the positive roots y_ij=C_ij^(1/9) fail to add exactly, their error of addition is ≫B^(−368): divide Q^(−9) by the O(B^80) upper factor from the other conjugates and the derivative of the real ninth power. But the actual error is O(e B^74), impossible as e B^442=o(1). They add exactly, so y_12/y_23 is rational with denominator O(B^5) (each C numerator is O(B^41), and the ratio equals a rational ninth power).

Since d0³u0²≍X and rho is in the derived range, max(d0,u0)≪X^(1/5) B^(27/5). The observed neighboring D-gap ratio and reversed U-gap ratio thus have denominators O(X^(4/45) B^7), and each differs from y_12/y_23 by O(e B^75), via the root estimate and the log relations. If they differ, the rational spacing is ≫X^(−4/45) B^(−12); this exceeds the given error because e X^(4/45) B^87=o(1). Both ratios therefore coincide exactly, giving collinearity. The strictly convex graph has relative chord excess ≫X^(−2/9), while the relative vertical perturbation is O(X^(−1)), giving the contradiction independently of the original factor scales.

Replay: 74,509 primitive inputs for the dual denominator bound. This checks the exact integer bound, not an empirical substitute for the proof.

```javascript
const print=console.log;
const gcd=(a,b)=>b?gcd(b,a%b):a;
let n=0,max=0n;
for(let u=2n;u<=700n;u++)for(let b=1n;2n*b<=u;b++){
 if(gcd(u,b)!==1n)continue;
 const P=162n*b*u**3n-78n*b**3n*u,Q=243n*u**4n-162n*b*b*u*u+11n*b**4n;
 const g=gcd(P,Q),C=6n*243n*11n*7776n;
 if(C%g||Q<200n*u**4n)throw Error("dual denominator");
 n++;max=g>max?g:max;
}
print({n,max:String(max)});
```
