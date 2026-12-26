# Goal read-back

`Prove2MeErdosSphericalCapDiscrepancy.sharp_uniform_discrepancy`

Let S be the unit sphere in three-dimensional real Euclidean space. An n-point configuration X assigns a point of S to each index from 0 through n − 1. Repetitions are allowed unless distinctness is required. For w in S, write Pₓ(w) for the product over these indices i of the Euclidean distances ‖w − Xᵢ‖.

For every real B > 0 there exists a real C > 0 such that for every natural number n ≥ 1 there exists a real a > 0 with the following properties.

First, a is the least attained maximum of the distance product among configurations of size n. More explicitly, some configuration has product at most a everywhere on S and equal to a somewhere on S. For every configuration whose product has an attained maximum m on S, one has a ≤ m.

Second, for every real b with 0 ≤ b ≤ B, both assertions below hold. Say that X meets the budget if Pₓ(w) ≤ exp(b) · a for every w in S. Write L for (3 · b · n² / 2) raised to the real power 1/3. For p in S and 0 ≤ t ≤ 1, let E(X,p,t) be the number of indices i satisfying ‖Xᵢ − p‖² ≤ 4t, minus n · t. The count includes boundary points and counts indices with multiplicity. All terms in the bounds are real.

1. **Uniform upper bound.** For every configuration X meeting the budget, every p in S and every real t in the closed interval [0, 1],

   |E(X,p,t)| ≤ L + C · √n.

2. **Existence of a positive-side lower bound.** There exists a configuration X meeting the budget such that if b > 0 then X is injective, and there exist p in S and a real t in the closed interval [0, 1] for which

   E(X,p,t) ≥ L − C · √n.

The same C works for all n and b at the chosen B. For each n the same a works for every b in [0, B]. The witnesses X, p and t in the second assertion may depend on b. At b = 0 the second assertion still requires a configuration and a cap satisfying the signed lower bound, with no distinctness requirement.
