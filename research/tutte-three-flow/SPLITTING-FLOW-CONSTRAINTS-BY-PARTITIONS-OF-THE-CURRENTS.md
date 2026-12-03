# Splitting flow constraints by partitions of the currents

Let $`q=3`$ or $`5`$, let $`A=\mathbb F_q^\times`$ and write $`d=|A|=2h`$. Consider any finite network of fragments with named boundary edges. Take one variable in $`A`$ for each edge joining fragments, using opposite outward signs at its two ends. Each fragment specifies which boundary tuples extend over its interior. Its allowed and forbidden tuples are invariant under simultaneous multiplication by $`A`$. Thus we may forbid one projective tuple at a time. A forbidden tuple on a smaller set of variables may stand for all its extensions whenever all of them fail. This description is exact if the forbidden tuples cover precisely the infeasible assignments. It also works inside a construction that parametrizes selected currents. In that use a solution gives a physical flow, while failure concerns the selected parametrization.

Form a hypergraph on the variables. Each forbidden tuple up to simultaneous scaling gives one hyperedge on its set of variables, called its scope. Distinct restrictions on the same set count separately. A nonempty one-variable forbidden orbit precludes every value and can be reported immediately. An identically false local condition likewise ends the test. All remaining scopes have at least two variables. For $`W`$ a set of variables, let $`m(W)`$ count scopes contained in $`W`$.

**Sparsity suffices for a flow.** If every nonempty $`W`$ satisfies
```math
               m(W)\le h(|W|-1),                                        \tag{SC1}
```
then there is a simultaneous solution. More generally there is a unique finest partition $`\mathcal P`$ maximizing
```math
 \Phi(\mathcal P)=\sum_{B\in\mathcal P}\bigl(m(B)-h(|B|-1)\bigr).          \tag{SC2}
```
The full network is feasible exactly when the internal restrictions of each block of $`\mathcal P`$ are feasible. **Every** such choice of internal solutions extends by rescaling the currents once per block. Each nonsingleton block $`B`$ of this partition satisfies the following necessary density property for every partition of $`B`$ into $`t\ge2`$ nonempty pieces:
```math
  \#\{\text{scopes in }B\text{ crossing between the pieces}\}
                         > h(t-1).                                     \tag{SC3}
```
This identifies the part of the boundary problem that must be solved jointly. The bound holds at every arity and for arbitrary interiors.

## Why sparse forbidden tuples can all be avoided

First consider scopes of size two. Each previously assigned neighbor forbids at most one value. Every nonempty induced subgraph has average degree strictly less than $`2h=d`$ by (SC1). Remove a vertex of degree at most $`d-1`$, solve the smaller problem, then give this vertex one of its remaining values. Parallel constraints are counted in the degree.

For general scopes, induct lexicographically on the number of variables and the sum of the scope sizes. If there is a proper tight set $`W`$ of at least two variables, solve its internal constraints by induction. Fix the relative values of its solution and leave one free common multiplier on $`W`$. A crossing scope either becomes impossible to violate, or again forbids one orbit on the contracted variables. To see this, test proportionality between the fixed internal values and the prescribed entries on that intersection. When it holds, a single coordinate records the common multiplier. Every crossing scope still meets at least two variables. For a set of contracted variables containing the new symbol, its number of internal scopes is at most the original number on its expansion minus $`m(W)=h(|W|-1)`$. This is exactly the subtraction needed for (SC1). Other sets retain their bound. Apply induction and restore the internal assignment.

If there is no such tight set and a scope has at least three variables, erase one entry of that forbidden tuple. Avoiding its projection suffices to avoid the original orbit. In (SC1) the total number of scopes is unchanged. Any proper set newly containing the shortened scope has size at least two and previously had integer slack at least one. This proves the induction. If all scopes have size two, the preceding greedy procedure applies.

## The partition and a polynomial construction

Merging $`t`$ blocks of a maximizer of (SC2) cannot increase the objective. Therefore at most $`h(t-1)`$ scopes become internal in such a merger. After choosing any solution in each block and recording one multiplier per block, the remaining crossing restrictions satisfy (SC1), including on every subset of the blocks. This proves exact extension. Splitting a block of a finest maximizer cannot improve the objective or preserve it with more parts. This gives the strict bound (SC3).

Order partitions by coarsening. The objective is supermodular. The indicator that one scope is contained in a single block is supermodular: if it is contained in blocks of two partitions, it is contained in their common refinement, and if either partition contains it, so does their common coarsening. Block count is also supermodular. In the bipartite graph on the two sets of blocks, put an edge for each nonempty intersection. The edges count the common refinement and the components count the least common coarsening. The elementary forest bound gives the asserted inequality for the block counts. Thus the maximizers are closed under common refinement and have a unique finest element.

One minimum cut per new variable computes this partition, in time polynomial in the explicit list of scopes. Insert variables one by one, considering only scopes entirely present so far. Extend the preceding finest optimum by the singleton new variable $`v`$, calling the result $`\mathcal P_0`$. Any proper refinement of $`\mathcal P_0`$ has strictly smaller new objective, since it splits old blocks and keeps $`v`$ separate. Supermodularity with the new finest optimum implies that their common refinement equals $`\mathcal P_0`$. So the new optimum coarsens $`\mathcal P_0`$. A merged group avoiding $`v`$ could be split back without loss by old optimality. Such a group cannot occur in the finest optimum. It remains to choose the old blocks to merge with $`v`$.

For each scope crossing $`\mathcal P_0`$ make a node of weight $`+1`$. Draw an arc from it to each old block it touches, and give each old block weight $`-h`$. A set closed under the arcs collects precisely the available rewards for its selected blocks at optimality. Its weight is the gain from merging those blocks with $`v`$, including rewards for old crossing scopes now internal. To favor the finest tie, multiply the objective by $`1+|V|`$ and subtract one per selected block. Maximum-weight closure is a single source-sink minimum cut: connect positive nodes from the source, negative nodes to the sink with their absolute costs, and give implication arcs any capacity exceeding the sum of all positive weights. This proves the construction.

## What an indivisible obstruction requires

In a deletion-minimal infeasible family, discard unused variables. The finest maximizing partition then has a single block, because any infeasible component of a nontrivial optimal partition would already be a proper obstruction. If the only constraints were internal to that component, variables outside it would have been unused. This gives (SC3) for the whole instance.

There is a second test on any partition into $`t\ge2`$ parts of such a minimal instance. Some scope crosses the partition by (SC3), so all internal restrictions together admit an assignment by deletion minimality. Choose one and multiply the parts by independent uniform elements of $`A`$. A crossing forbidden tuple $`e`$ touching $`r_e`$ parts has probability either zero or $`d^{1-r_e}`$ of being matched. Since the whole instance is infeasible, the union of the crossing bad events covers the sample space. Hence
```math
                 \sum_{\text{crossing }e} d^{1-r_e}\ge1.                 \tag{SC4}
```
In particular every bipartition has at least $`d`$ crossing restrictions. If all restrictions are binary at $`q=3`$, forbidding one relative sign forces the other. Propagation along a spanning forest then reduces the entire feasibility question to products of the forced ratios on fundamental cycles.

Taking the full physical boundary tables makes this an exact reduction for the original flow on that graph. Enumerating a fragment's boundary table can itself be expensive. Conditions (SC3)–(SC4) lower-bound the density of a surviving component; they supply no absolute upper bound on its order. The opposite direction, in which a sufficiently sparse *allowed* support forces some connected wiring to have zero contraction, uses a different argument. [Random gluing of connected capped fragments](RANDOM-GLUING-OF-CONNECTED-CAPPED-FRAGMENTS.md).

[Partition algorithm and exact extension tests](verify_forbidden_orbit_partitions.py).
