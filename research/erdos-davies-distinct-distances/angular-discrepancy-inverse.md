# Angular discrepancy forces a two-phase grid near the linear floor

Partial result for [Erdős–Davies #657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This is a stability statement at growing Fourier frequencies, rather than a bound for each fixed mode.

Normalize A to centroid zero and diameter one, put K=Δ(A)−(n−1), and write δ=(K+1)/n. Suppose δ→0. Let D be the angular discrepancy: the supremum over arcs of the absolute difference between their empirical angular mass and their normalized arclength. Along any sequence with
~~~text
D / sqrt(δ log(2/δ)) → ∞,
~~~
there is an integer k→∞ with k=O(1/D) and a rotation such that every point lies at Euclidean distance o(1/k) from the union of two rotated regular k-gons of a common radius. More precisely, the angular error is at most
~~~text
O( (1/k) sqrt(δ log(2/D)/D²) ).
~~~
Neither regular polygon needs to have every vertex occupied. The two polygons may approach one another or have very unequal occupancies at individual sites.

## 1. Estimate high modes by averaging the derivative

Write M_k for the mean of exp(ikθ_q), with θ_q the argument of q. The [self-pin moment calculation](self-pin-angular-moments.md) gives squared radial variation O(δ) about the common mean squared radius R², with R→1/2. Compare the distance row at p after the bounded test
~~~text
x ↦ T_k(clip(1−x/(2R²), −1, 1)),
~~~
where x is squared distance and T_k is the kth Chebyshev polynomial. All these tests take values in [−1,1]; the exact label sets, including zero, miss only K labels of a common list. Thus the tested row means at any two pins differ by O(δ), uniformly in k.

The cosine law puts the unclipped argument within O(δ) of cos(θ_p−θ_q). Write v for the distance from θ_p−θ_q to the nearest multiple of π. The derivative bound |T'_k|≤k² on [−1,1] always applies. If v≥1/k and k≤c_0/√δ for a sufficiently small absolute c_0, the entire argument interval stays far enough from ±1 that |T'_k|≤O(k/v), using T'_k(cos θ)=k sin(kθ)/sin θ. Therefore the error at that pair is bounded by
~~~text
O(δ k min(k,1/v)).
~~~
This also holds for v=0 with the truncated interpretation. At a fixed pin the fraction of q with v≤t is O(t+D), since it comprises two short arcs. Partition the t-range into dyadic intervals above 1/k; the expectation of min(k,1/v) is O(log(2k)+Dk). Combining the error at both pins with the exact row-mean comparison yields
~~~text
osc_(p in A) Re(exp(ikθ_p) conjugate(M_k))
  ≤ C δ (k log(2k)+D k²)
  =: E_k
~~~
for the indicated range of k. Compared with a pointwise k² bound, this uses the rarity of near-zero and near-diameter angular gaps.

## 2. A large discrepancy chooses a high mode

The [Erdős–Turán discrepancy inequality](https://www.renyi.hu/~p_erdos/1948-03.pdf) gives D≤C_ET(1/M+sum_(k≤M)|M_k|/k). Choose M=ceil(4C_ET/D). This lies below c_0/√δ along the assumed sequence. Thus the sum of |M_k|/k is bounded below by a positive constant times D. On the other hand,
~~~text
sum_(k≤M) E_k/k = O(δ(M log(2M)+D M²))
                 = O(δ log(2/D)/D).
~~~
There is consequently some k≤M with M_k≠0 and E_k/|M_k|≤O(δ log(2/D)/D²), by comparing the two sums. This ratio tends to zero. The selected k tends to infinity: for any bounded k the earlier fixed-mode bound |M_k|=O_k(δ) and the definition of E_k give a ratio bounded away from zero. Indeed D tends to zero by the uniform weak limit on the compact circle, which implies uniform convergence of arc counts.

## 3. The pin angles lie in two phase classes

The mean of the real sinusoid in the oscillation bound over the pin angles is |M_k|². Its value at each pin differs from that mean by at most E_k. Writing M_k=|M_k| exp(iφ), divide the bound by |M_k| to get
~~~text
|cos(k θ_p−φ) − |M_k|| ≤ E_k/|M_k|.
~~~
The inverse cosine is uniformly 1/2-Hölder on [−1,1], so each kθ_p−φ is within O(sqrt(E_k/|M_k|)) modulo 2π of one of the two values ±arccos |M_k|. Dividing by k yields the asserted angular distances to the two phase grids. The radial error O(δ) is also o(1/k), since k=O(1/D). This gives the Euclidean statement.

**Remaining gap.** An inverse theorem for the two regular grids with arbitrary empty sites and overlapping chord bands is still needed. The bound does not assert that discrepancy is always O(sqrt(δ log(2/δ))); it identifies the structure if it is larger. Nor would low discrepancy at this mesoscopic scale alone settle the general conjecture.

The [checker](verify_angular_derivative_average.py) tests the dyadic truncated-inverse accounting on exact rational arc samples. The asymptotic deduction uses the written proof, not the check.
