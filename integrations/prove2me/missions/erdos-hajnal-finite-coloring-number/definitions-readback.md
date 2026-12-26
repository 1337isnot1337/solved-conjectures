# Definitions reading

The file imports Mathlib and declares three names in the namespace `Prove2MeErdosHajnalFiniteColoringNumber`. The vertex type (V) is an implicit parameter in `Type` (universe 0) for both predicates. A simple graph (G) on (V) has symmetric, irreflexive adjacency, written `G.Adj u v`. All cardinals here are in `Cardinal.{0}`. For a type or subtype (S), `Cardinal.mk S` is its cardinality, written |S|.

## vertexCardinal

This noncomputable constant is the cardinal ℵ_{ω+1}. The index is an ordinal. Starting from the first infinite ordinal ω (`Ordinal.omega0`), one adds 1 to obtain its successor, then applies `Cardinal.aleph` to that index.

## AdmitsOrder G q

For any cardinal q, this holds exactly when there exists a binary relation r on V that is a strict well-order of V and satisfies the following bound for every vertex v in V.

> |{u ∈ V ∣ r(u,v) and u is adjacent to v in G}| < q.

Here r(u,v) means u precedes v. The order is strict and total, and every nonempty subset has a least element. The same order works for all vertices. The counted subtype consists of all earlier neighbors of v, with no restriction to immediate predecessors. The inequality is strict at each vertex.

## HasColoringNumber G n

The parameter n is a natural number, viewed as the finite cardinal n when comparing cardinals. This predicate says that n is the least member of the set of all cardinals q for which `AdmitsOrder G q` holds. Both of the following must hold.

1. Some strict well-order of V gives each vertex strictly fewer than n earlier neighbors.
2. For every cardinal q, if some strict well-order of V gives each vertex strictly fewer than q earlier neighbors, then n ≤ q.

The witnessing order for q may depend on q. The minimum is over cardinals and the definition imposes no positivity hypothesis on n. Neither predicate itself requires |V| to equal `vertexCardinal`.
