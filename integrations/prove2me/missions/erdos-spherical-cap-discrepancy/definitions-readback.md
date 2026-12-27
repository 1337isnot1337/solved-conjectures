# Definitions read-back

All six names belong to the namespace `Prove2MeErdosSphericalCapDiscrepancy`.

**SpherePoint.** A sphere point is a vector of Euclidean norm one in real three-dimensional Euclidean space, with coordinates indexed by 0, 1 and 2. Write S for the set of these points. In differences and norms, use the underlying vectors in that space.

Throughout, n is a natural number, possibly zero. A configuration X is a function from the indices 0 through n − 1 to S. The index set is empty for n = 0. Write Xᵢ for the point at index i. Different indices may give the same point.

**distanceProduct.** For a configuration X and a point w in S, Pₓ(w) is the real product over all n indices i of the Euclidean distances ‖w − Xᵢ‖. Each index contributes a factor, and the empty product is one.

**IsProductMinimum.** For a given n and real a, form the set M of all real numbers m for which there exists a configuration X of size n satisfying both conditions below.

- Some w in S has Pₓ(w) = m.
- Every w in S has Pₓ(w) ≤ m.

The assertion `IsProductMinimum n a` means that a itself belongs to M and that a ≤ m for every m in M. Thus some configuration attains the least of these attained maxima. The definition only includes a configuration's maximum when that maximum is attained.

**MeetsBudget.** For a configuration X and real numbers a and b, `MeetsBudget X a b` means that every w in S satisfies Pₓ(w) ≤ exp(b) · a. The parameters a and b have no separate restrictions in this definition.

**capExcess.** For a configuration X, a point p in S and any real t, count the indices i satisfying ‖Xᵢ − p‖² ≤ 4t. Include equality and count repeated points once per qualifying index. Regard the count and n as real numbers and subtract n · t from the count. This signed difference is `capExcess X p t`.

**leadingTerm.** For a natural number n and any real b, `leadingTerm n b` is (3 · b · n² / 2) raised to the real exponent 1/3. Here n is converted to a real number before squaring, and the outer power uses Lean's real power operation with the entire quotient as its base.
