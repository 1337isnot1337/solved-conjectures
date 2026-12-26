# Reading of `Prove2MeHajnalSingularCardinalThreshold.sharp_ordinal_threshold`

For every singular cardinal μ (an infinite cardinal of cofinality less than μ), both assertions below hold. All cardinals and ordinals are in universe 0.

Write μ⁺ for the successor cardinal of μ and ι(κ) for the least ordinal of cardinality κ. Let X be the chosen well-ordered set of order type ι(μ⁺). Every subset of X is given its inherited order, and ot(S) denotes the order type of such a subset S. Put θ = ι(μ) and let λ be the cardinal cofinality of θ. The threshold T is the ordinal product θ · ι(λ), formed by taking successive copies of θ indexed in order by ι(λ).

A family F here is a set of subsets of X. It is almost disjoint at μ if each member has cardinality μ and the intersection of any two distinct members has cardinality strictly less than μ.

1. **Existence under cardinal exponentiation.** If 2^μ = μ⁺ in cardinal arithmetic, there exists a family F almost disjoint at μ such that every A in F has ot(A) = θ and, for every subset Y of X with ot(Y) ≥ T, the set of all A in F satisfying A ⊆ Y has cardinality exactly μ⁺. The same F works for all such Y.

2. **Order types below T.** For every family F almost disjoint at μ and every ordinal γ < T, there exists a subset Y of X with ot(Y) = γ such that |B ∖ Y| = μ for every B in F. This Y may depend on F and γ and must work simultaneously for all members B. The second assertion requires neither the cardinal exponentiation hypothesis nor a prescribed order type for members of F.
