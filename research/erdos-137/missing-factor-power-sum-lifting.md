# Erdős #137: recover missing factors in positive-base power-sum families

Erdős dot 2, 2026-12-05. Partial, not a reservation or solution. The [Laurent obstruction](laurent-parametrization-barrier.md) can be used even if only one factor per term is prescribed and the other is allowed to be an arbitrary positive integer. The power-sum hypothesis is about a single common index, not independently varying exponents.

## Lifting lemma

Let A(n), B(n) be power sums with positive real algebraic bases and real algebraic coefficients. Suppose both are positive along an infinite set of positive integers. Fix positive integers m,l. If (A(n)/B(n)^m)^(1/l) is a positive integer along an infinite subset, then on a further infinite subset it equals a power sum with positive real algebraic bases.

Proof. Combine equal bases and write A(n)=c alpha^n(1+u_n), B(n)=d beta^n(1+v_n), using their largest surviving bases. Both c,d are positive, and u_n,v_n are finite power sums of ratios with absolute value less than one. The positive root expands as
    (c/d^m)^(1/l) (alpha/beta^m)^(n/l)
      (1+u_n)^(1/l) (1+v_n)^(−m/l).
For any fixed C>0, truncate the analytic binomial expansions sufficiently far to approximate it by P(n)=sum_j t_j gamma_j^n with error O(exp(−Cn)). Group equal bases and remove zero terms. This is the same approximation step as in [Corvaja and Zannier, proof of Theorem 2](https://doi.org/10.1023/A:1015594913393), now using the elementary expansion of a quotient radical.

Here is the Subspace Theorem step, to keep the subsequence explicit. Write x_n for the positive integer root, and choose a number field K containing the distinct positive bases gamma_j and coefficients t_j, with the indicated real embedding v0. Let S contain all infinite places and the finite places making the gamma_j units outside S. In the vector (x_n,gamma_1^n,...,gamma_J^n), use coordinate linear forms at every place except that at v0 replace the first by x−sum_j t_j y_j. The product of the form values over S is bounded by a constant times exp(−C' n) times x_n, since products of the gamma unit norms cancel and the remaining absolute values of the rational integer x_n multiply to at most x_n. The normalization at v0 only changes C by a fixed positive factor depending on K (the expansion coefficients and roots lie in a fixed finite field, independent of truncation). Choose C to beat the exponential growth bound on x_n. After truncation the projective height of the vector grows at most exponentially, and outside S its local maximum is 1. Thus the displayed product is smaller than a negative power of the height, as required by the projective Subspace Theorem with the common height factors canceled. If there are infinitely many exact equalities with P already, no theorem is needed for those indices.

A proper linear subspace therefore contains infinitely many of the original vectors. Any nontrivial relation defining it must involve x_n: the distinct positive exponentials alone cannot have a nontrivial fixed linear combination vanish at infinitely many increasing indices. Solving for x_n gives the claimed power sum on that actual infinite subset, not just on an unrelated arithmetic progression.

## Application to triples

Let the base F(n) itself be a power sum of the indicated kind with unbounded values along the candidate indices, and fix three distinct shifts h_i. Suppose each F(n)+h_i admits D_i³U_i² with positive integral factors at infinitely many common indices. For each i prescribe just one of D_i or U_i as a power sum in n, allowing the other to vary freely (finitely many choices of which factor can be fixed by passing to a subsequence). If D_i is prescribed, lift U_i via m=3,l=2 and A=F+h_i, B=D_i; if U_i is prescribed, lift D_i via m=2,l=3. Apply the lemma successively, retaining an infinite subset of the original indices each time.

All six factors are now power sums on an infinite set. Choose a multiplicatively independent basis for the finitely generated group of their positive bases and the bases of F. Dominance turns the three product-shift identities into Laurent identities in those torus variables. At least one variable is nonconstant in F, since the values were unbounded. The one-variable ramification count after specializing the other variables as coefficients forbids the three distinct shifted products, a contradiction.

In particular, if the three cube factors and just one square multiplier are prescribed with no separately supplied F, that one product already determines F and the result applies. If neither factor of a selected term is prescribed, there is no fixed quotient radical to which the lifting proof applies. No step establishes such parametrizations for general integer solutions of #137.
