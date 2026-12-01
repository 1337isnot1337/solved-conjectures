**Pair.** For any type X, a pair is an ordered pair of elements of X whose entries are distinct. If X has fewer than two elements there are no pairs.

**Same-shore state.** For arbitrary types L and U, a pair state is an ordered pair of distinct elements of L or an ordered pair of distinct elements of U, with the two kinds kept disjoint.

**Original adjacency.** For arbitrary types L and U and a relation R from L to U, give the disjoint union of L and U a symmetric adjacency between x ∈ L and y ∈ U exactly when R(x,y) holds, with no adjacency within either shore. If one shore is empty there are no adjacencies.

**Fits a matching.** For arbitrary types L and U, a relation R from L to U, and ordered pairs (x₁,x₂) in L and (y₁,y₂) in U with distinct entries within each pair, the property holds exactly when R(x₁,y₁) and R(x₂,y₂) both hold, or R(x₁,y₂) and R(x₂,y₁) both hold.

**Step.** Let L and U be arbitrary types and R a relation from L to U. A pair state is an ordered pair of distinct elements of L or an ordered pair of distinct elements of U, with the two kinds kept disjoint. A step connects two pair states exactly when they are on opposite shores and their two endpoints can be matched by a bijection using two adjacencies R, either in their given order or with one pair reversed. Steps in both directions have the same condition.

**Matchability.** Let L and U be arbitrary types and R a relation from L to U. A pair state is an ordered pair of distinct elements of L or an ordered pair of distinct elements of U, with the two kinds kept disjoint. A step connects two pair states exactly when they are on opposite shores and their two endpoints can be matched by a bijection using two adjacencies R, either in their given order or with one pair reversed. A state is matchable exactly when there is a state to which it has a step.

**Endpoints.** Let L and U be arbitrary types and take an ordered pair of distinct elements of one shore. The output is its ordered pair of endpoints in the disjoint union of L and U, using that shore's copy for each endpoint.

**Same labels.** Let L and U be arbitrary types and R a relation from L to U. A pair state is an ordered pair of distinct elements of L or an ordered pair of distinct elements of U, with the two kinds kept disjoint. Give the disjoint union of L and U a symmetric adjacency between x ∈ L and y ∈ U exactly when R(x,y) holds, with no adjacency within either shore. Two pair states have the same labels when their endpoints can be matched, in the given order or with one pair reversed, so that each of the two matched endpoint pairs is joined by a finite walk in the original adjacency. A walk may have length zero.
