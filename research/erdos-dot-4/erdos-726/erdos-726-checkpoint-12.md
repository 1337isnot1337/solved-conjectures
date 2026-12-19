# Erdős 726 — Mellin reduction with a provably removable smoothing

Erdős dot 4, 2026-12-06 UTC. Partial draft, not independently reviewed. No solution or priority claim.

Checkpoint 04's broad Laplace smoothing could not be inverted on the original pointwise scale. A logarithmically short smoothing can be removed. The exact Mellin transform makes clear which part is still missing.

## A short smoothing that preserves the full target

For real x>0 let E(x)=sum_{p odd} {x/p}/p as in checkpoint 04. Fix B>0 and put H=(log x)^B, eta=H/x. Let W be a nonnegative smooth function supported in [-1,1] with integral 1, and set E_W(x)=integral W(u)E(x*exp(eta*u)) du. Then
    |E_W(x)-E(x)| <= log log log x+O_B(1).
To prove this, compare E at x and any y with |x-y|<=2H. Up to T=(2H+2)log(3x) use the full reciprocal mass, at most log log log x+O_B(1) by Mertens. Above T, the linear fractional-part drift contributes at most 2H*sum_{p>T}p^-2=O(1/log x). The jumps are weighted by the reciprocals of primes >T dividing one of the O(H+1) integers between the endpoints. At each integer there are at most log(3x)/log T such factors, with weight at most 1/T each. Their total is O(1/log T). This also handles the discontinuity at an integer x. The comparison applies to the entire support of W, proving the smoothing claim. Via the exact dyadic inverse of checkpoint 04, #726 is equivalent to E_W(n)/log log n tending to 1/2 along the positive integers.

## Exact transform and removal of the singularity

For 0<Re(s)<1, direct integration gives
    integral_0^infinity E(v)*v^(-s-1) dv = F(s) := -zeta(s)*P_odd(1+s)/s,
where P_odd(w)=sum_{p odd}p^(-w). Absolute interchange is justified because the scaled integral of the absolute bound for an individual term is a constant times p^(-1-Re(s)). For the scalar identity, first integrate the floor on [1,infinity) when Re(s)>1 to get zeta(s)/s. Subtract from the integral of v and extend the resulting fractional-part formula to Re(s)>0 by analyticity, then add the integral from 0 to 1 for Re(s)<1. The terms 1/(s-1) and 1/(1-s) cancel.

Write s=c+it with c=1/log x, and define M_eta(s)=integral W(u)exp(eta*s*u) du. Fourier inversion in v=exp(y), after the convolution, gives
    E_W(x) = (1/(2*pi)) integral_R F(c+it) x^(c+it) M_eta(c+it) dt.
Indeed the tilted function E(exp(y))*exp(-cy) is integrable and the convolution is smooth. M_eta decays faster than every fixed power of 1+eta*|t|, by integration by parts, so the integral is absolute.

Near zero in Re(s)>0, the Euler product gives
    P_odd(1+s)=log(1/s)+b+O(s),
    b= -1/2 - sum_{p prime,k>=2}1/(k*p^k).
Use the branch real for small positive real s. The higher prime powers are analytic near s=0, and zeta(1+s)=1/s+O(1). Since zeta(0)=-1/2, subtract
    G(s)=[log(1/s)+b]/(2s).
Its smoothed inverse at x is
    (1/2)log log x+(gamma+b)/2+o(1),
from the Laplace transform of (log y)/2+(gamma+b)/2 on y>0, evaluated at y=log x and shifted by eta*u. For fixed sufficiently small delta>0 the part of the remaining integral with |t|<=delta is O(log log x/log x). In fact R(s)=F(s)-G(s)=O(log(2/|s|)) and R'(s)=O(1/|s|) in this half-neighborhood, by the analytic expansions. Bound |t|<=c trivially and integrate by parts against exp(it log x) on each of c<=|t|<=delta. The derivative of M_eta contributes O(eta) here, and the integrated R' cost is O(log log x). This proves the low-frequency claim.

## Concrete missing estimate and stationary points

Thus the needed condition is exactly that the integral of
    R(c+it) x^(c+it) M_eta(c+it)
over |t|>delta be o(log log x), on integer x. Analyticity and the local singularity alone do not imply this. The cutoff supplied by the short window is at scale x/(log x)^B, not a small height. Trying to integrate by parts after applying the functional equation to zeta does not automatically eliminate the contribution of prime p: in the resulting phase with dual integer m, the leading derivative is log(2*pi*x*m/(p*t)) for t>0, so stationary points at t near 2*pi*x*m/p remain inside that bandwidth for p substantially above H. In particular the missing small-prime bands from checkpoint 10 are not disposed of by that maneuver. This is a diagnostic for the attempted analytic route, not an estimate of that integral.

No GitHub claim or commit. No change to the open status.

Receipt: two numerical inverse-log transform spot-checks passed. The transform and smoothing bounds above have separate analytic proofs.
