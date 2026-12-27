# Definitions and conventions

All names below belong to `Prove2MeErdosKleitmanMaximalUnions`. Fix any natural number n, including zero. The ground set X is `Fin n`, the natural numbers i with 0 ≤ i < n. For n = 0 it is empty. The same n is implicit in each predicate and is shared by every family in that predicate.

- **`Family n`** abbreviates the type of sets of subsets of X. Membership A ∈ F means the subset A of X belongs to the family F. Families have no order or multiplicities. Inclusion F ⊆ G allows equality and means that every member of F is a member of G.
- **`IsIntersecting F`** means that for every A ∈ F and every B ∈ F, there is an element of X in both A and B. The choices A = B are included, so the empty subset cannot be a member. The empty family satisfies this condition vacuously.
- **`IsMaximalIntersecting F`** means that F is intersecting and that for every family G on X, if G is intersecting and F ⊆ G, then G = F.
- **`IsTwoUnion U`** means there exist two distinct families F and G on X, each maximal intersecting, such that U = F ∪ G. For each subset A of X, A belongs to U exactly when it belongs to F or to G or to both. The distinctness requirement concerns the two families. They need not be disjoint, and there is no uniqueness requirement on the representation.
- **`IsMaximalTwoUnion U`** means that U is a two-union and that for every family V on X, if V is a two-union and U ⊆ V, then V = U. The families witnessing that V is a two-union can be any qualifying pair. Both notions of maximality use inclusion within the specified class.
- **`maximalUnionCount n`** is the natural-number cardinality (`Set.ncard`) of the set of all families U on X satisfying `IsMaximalTwoUnion U`. This set is finite since X is finite. Each distinct U counts once, regardless of the number or order of the pairs yielding it. The definition is marked `noncomputable`.
