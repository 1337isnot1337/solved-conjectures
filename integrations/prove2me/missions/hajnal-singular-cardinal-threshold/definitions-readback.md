# First reading of the definitions

The definitions are in the namespace `Prove2MeHajnalSingularCardinalThreshold`. Cardinals and ordinals here are in universe 0. Write ι(κ) for the initial ordinal of a cardinal κ, that is, the least ordinal of cardinality κ.

* **Ground(μ).** For any cardinal μ, take its successor cardinal μ⁺, the least cardinal strictly greater than μ. The ground set is the chosen well-ordered representative of the ordinal ι(μ⁺). Its elements carry that well-order.
* **ordinalThreshold(μ).** Put θ = ι(μ). Let λ be the cofinality of θ as a cardinal, the least size of a cofinal subset of θ. The threshold is the ordinal product θ · ι(λ). In order, this consists of ι(λ) successive blocks, each of order type θ.
* **subsetOrderType(S).** Let α be any type in universe 0 with a linear order whose strict order is well founded. For any subset S of α, this is the ordinal order type of the elements of S under the strict order inherited from α.
* **IsAlmostDisjointFamily(μ, F).** For a cardinal μ and a set F of subsets of Ground(μ), this predicate holds exactly when every A in F has cardinality μ and every two distinct A and B in F satisfy |A ∩ B| < μ. No size condition is imposed on F itself.

The definitions taking μ apply to every cardinal μ in the indicated universe.
