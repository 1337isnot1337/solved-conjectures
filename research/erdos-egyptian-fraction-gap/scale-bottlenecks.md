# Erdős #287: what controls the starting scale

**Partial work.** The local occupancy calculation can run with substantially fewer forms. Separately, the literal divisor budget within [Peng's finite reduction](https://hexagonmath.org/pdf/2612.00039v1) can be verified at a double-log scale of order k^4, not k^8. Neither change lowers the published end-to-end cutoff as a black-box application.

## 1. A smaller 26-group kernel

Keep the 26-group row of Table 2 except for its sufficient occupancy threshold Tmin. In particular keep d=7, δ=1/3200, b_s=0.5399, u=10^−5, η=10^−7, and C_s=2/b_s+0.0003. Take
```
k = 26 · 2^(12,750,000),   ℓ = log k,
h = 0.998 δ/(kℓ),          T = k h ℓ²/(1−1/k).
```
In contrast, the displayed first row of the preprint uses k=26·2^(16,000,000) and h=0.9δ/(kℓ). Use the same smooth tensor construction (4) with h as above. Its positive weights are still supported in the δ simplex.

Let I0,J0,L0 be the moments of the rectangular product on [0,h(k−1)] in each dimension. The rectangular evaluations remain J0/I0=T/k and L0/I0=(T/k)². Enclosing the kernel in the larger rectangle [0,hk] gives each upper bound at its rectangular moment times 1+10/k: the changed one-dimensional ratios are log(k+1)/log k in at most four factors and 1+1/(k²−1) in the rest.

For the lower bounds, keep the outer coordinates for which sum hY_i≤0.999δ, where the independent Y_i on [0,k−1] have probability density (1+y)^−2/(1−1/k). Direct integration gives E Y_i≤ℓ and E Y_i²≤k. Thus the mean is at most 0.998δ and the variance at most (0.998δ)²/ℓ², so the excluded mass is at most (998/ℓ)². The at most two inner coordinates together with the rounding cost add at most 4kh, strictly less than 0.001δ, so the cutoff is identically one over their original rectangle when the outer coordinates are good. In particular each actual moment is between 1−(998/ℓ)² and 1+10/k times its rectangular value. These inequalities give (3) with η unchanged. They also give min(I,J,L)>k^−(4k): h(1−1/k)>2/k² and T>1 at the explicit k. For the elementary logarithm bracket used in the checker, the expansion log 2 = 2 sum_{j≥0} 3^(−2j−1)/(2j+1) gives log 2>0.6931 after four terms.

Do not substitute T>3100 into Proposition 3.1. Instead use its proof, with the actual T in the diagonal contribution. The ratio to compare to 26/7 is bounded by
```
26(1+u)/(T(1−u)(1−η)) +
 (C_s+u)(1+u)(1+η)/((1−u)^2(1−η)^2).
```
The strict rational certificate in [the checker](check-smaller-kernel.js) uses ℓ>12,750,000·0.6931. It gives T>2756.047, cutoff loss below 1.276·10^−8, and a ratio less than 3.714246<26/7. Therefore **if** the mass and prime moment estimates (2) are supplied at this smaller dimension, the same eight-group occupancy follows. This proof covers the kernel and occupancy only. The dimension is not substituted into a theorem stated for the old one.

## 2. An explicit matching-order test for the unrestricted divisor budget

Let v=log x, b0=10^−23, and compare the inequality (11) appearing on page 11 of the PDF. Write V=10kv and T0=log V. Uniformly in 1≤n≤exp(V) and T0≥100,
```
log τ(n) < 0.82 V/T0.
```
Split the divisors by prime factors at Z=V/T0³. For p≤Z, every exponent is at most V/log 2, so the total contribution to log τ is at most Z log(1+V/log 2)≤(V/T0³)(T0+1). For p>Z, use e+1≤2^e and sum e≤V/log Z. The sum, in units of V/T0, is bounded by
```
(T0+1)/T0² + log(2)/(1−3 log(T0)/T0) < 0.82 .
```
Both terms decrease for T0≥100, so it suffices to evaluate at 100.

A lower witness is the primorial up to z=V/1.017. The explicit bounds θ(z)<1.01624 z and π(z)>z/log z hold in the range (see [Rosser–Schoenfeld, (3.5) and (3.32)](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=6)). This integer is below exp(V), and its log divisor count exceeds (log 2/1.017) V/T0. Thus the displayed unrestricted maximum in (11), with its actual exponent k³, requires
```
log(10 k v) > (10 log 2)/(1.017 b0) · k^4 .
```
On the upper side, for k≥2 the conditions
```
log v ≥ 9·10^23 k^4,     v ≥ 5000 log(F)/b0
```
suffice for (11). The divisor term then costs less than 8.2/9 of b0 v. The F term costs at most 0.02 b0 v. At these scales 1000 v^(7/12) and 1000 log(2+v) each cost less than 0.01 b0 v (it already holds for v≥exp(200), and the ratios decrease). The two conclusions concern the exact budget in (11), not the entire proof.

A similar bound for the prime-to-F divisor count is cheaper if F contains all primes ≤U: log τ(n_{(F)})≤(log 2)log n/log U, where n_{(F)} is the largest divisor of n coprime to F. This follows by summing prime exponents. That directly applies to counts of admissible divisor choices, which exclude primes of F. It **does not** replace unrestricted weights on arbitrary frequency determinants or already-established divisor moment bounds without checking their supports separately.

## 3. Why this does not lower the existing published threshold

(8) requires half of v to be at least the old v_G. Even without that explicit floor, the other part of (8) forces log(v/2)>1000(k^8+4)log 2, since the bracket multiplying 2^(k^8+4) is greater than one. No improved graph height can remove that factor or justify using the old statement at new k. Also the 26-group computation above leaves a smaller safety margin than the published sufficient threshold, so explicit analytic error budgets must be checked rather than inferred from the occupancy proof. The next useful step is to replace the coarse (10) multiplier at each usage, especially the divisor-moment factors in Lemma 5.5 and the endpoint budgets in §6, or work on a route that does not need the same analytic cutoffs. No finite search range or unconditional conjecture resolution is claimed.
