# Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions of arbitrarily prescribed minimum out-degree.

Condition 1 says exactly that all cyclic strongly connected components of $`H`$ are induced directed cycles and are sinks. In any cyclic component a shortest cycle is induced; if it is out-closed, the component consists of it and no arc leaves it. Conversely any directed cycle lies in one cyclic component.

## Forced positive in-degree

Suppose 1 holds, and take $`v\in P(X)`$ with no incoming arc from $`P(X)`$. Let $`M=N_D^-(v)\cap X`$ and $`Y=N_D^+(v)\cap X`$. Here $`Y\ne\varnothing`$ and $`M\cap Y=\varnothing`$ because the graph is oriented. For every $`x\in M\cup Y`$ the incident arc between $`v`$ and $`x`$ has a common predecessor $`z`$. If $`z`$ were outside $`X`$, then $`z\to x`$ would put it in $`P(X)`$ and $`z\to v`$ would contradict our choice of $`v`$. Therefore $`z\in M`$.

In particular $`D[M]`$ has minimum in-degree at least one. Every vertex of $`M`$ can be reached from an induced cycle of $`D[M]`$ by a path in $`M`$: follow incoming arcs until a cycle occurs, take a shortest cycle in its strongly connected component, and then use reachability within that component. The shortest cycle is induced in $`H`$ since $`D[M]`$ is induced. By 1, a path starting on that cycle cannot leave it while remaining in $`X`$. Thus each vertex of $`M`$ belongs to a cycle entirely in $`M`$ that is out-closed in $`H`$. No vertex of $`M`$ can point to $`Y`$, contradicting the first paragraph. This proves 2; clearly 2 implies 3.

## Necessity with unbounded minimum out-degree

If 1 fails, choose an induced cycle $`C`$ in $`H`$ with an arc $`c\to y`$ to $`y\in X\setminus V(C)`$. Let $`m\ge1`$ be any prescribed degree bound. Add a vertex $`v`$ and seven vertex classes $`W_i`$ of size $`m`$ indexed by residues modulo seven. Put all arcs from $`W_i`$ to $`W_j`$ when $`j-i\in\{1,2,4\}`$ modulo seven, and no arcs within each class. Add the following arcs and no others:
- $`x\to w`$ for $`x\in X\cup\{v\}`$ and $`w\in W_0`$;
- $`w\to x`$ for $`w\in\bigcup_{i\ne0}W_i`$ and $`x\in X`$;
- $`x\to v`$ for $`x\in V(C)`$ and $`v\to y`$.

Every vertex has out-degree at least $`m`$ and the graph is oriented. The classes communicate by the step-one arcs. They can reach all vertices of $`X`$ and reach $`v`$ via $`C`$, while every vertex of $`X\cup\{v\}`$ can reach the classes through $`W_0`$. Hence the extension is strong.

To check arc domination among classes, by translation it is enough to note that residues 6, 5 and 3 are common predecessors of the pairs $`(0,1)`$, $`(0,2)`$ and $`(0,4)`$ respectively. Each arc of $`H`$ is dominated from any class other than $`W_0`$. An arc from $`W_i`$ to $`X`$ with $`i\ne0`$ is dominated from an in-neighbor class of $`i`$ other than class 0, which exists because each residue has three in-neighbor classes. An arc from $`X`$ to $`W_0`$ is dominated from any predecessor class of 0. An arc from $`C`$ into $`v`$ is dominated by its tail's predecessor on $`C`$; the arc $`v\to y`$ is dominated by $`c`$. An arc from $`v`$ to $`W_0`$ is dominated by any vertex of $`C`$. This exhausts the arc types. Finally $`v\in P(X)`$ via $`v\to y`$ but its only predecessors lie on $`C\subset X`$. This contradicts 3 at any $`m`$ and proves necessity.

## Relation to the conjecture

Lichiardopol, Pór and Sereni's [Proposition 4 and Corollary 5](https://iti.mff.cuni.cz/series/2007/339.pdf#page=5) give the predecessor-cycle argument for acyclic sets and single induced cycles. The exact characterization above concerns the stronger local statement that **every** boundary vertex has a predecessor inside the boundary; the extension may still have other directed cycles in the boundary when this statement fails. Thus it does not characterize when the boundary is cyclic. Related degree-arc-domination work: [Tan (2014)](https://doi.org/10.1016/j.ipl.2014.06.004). A bounded source search did not establish priority for this exact formulation.

At the first failing Bermond–Thomassen integer, a minimum-order counterexample is oriented and arc-dominated by the digon reduction and the classical one-arc contraction. Take any nonempty subcollection of a maximum packing and let $`X`$ be its union. Suppose every cyclic strongly connected component of $`D[X]`$ is a sink induced cycle, and no omitted packed vertex has an arc into $`X`$. If $`X`$ is proper, strong connectivity gives a nonempty exterior predecessor boundary. The theorem yields a cycle there, disjoint from all the packed cycles, a contradiction. If the whole packing spans and its cycles are mutually anticomplete, strong connectivity already fails whenever it has more than one cycle. Thus, for example, a maximum packing of induced cycles has no cycle receiving no arcs from the other packed cycles, provided there are at least two packed cycles. The characterization describes exactly when this particular local positivity argument works for an arbitrary induced patch; it does not guarantee the requested number of cycles.

Audit: checked vacuity for an empty exterior boundary, reachability from a shortest induced cycle in $`H[M]`$, and all extension arc types. The example violates positive in-degree at one specified exterior predecessor even when the extension is strong and has any minimum out-degree. No independent review.
