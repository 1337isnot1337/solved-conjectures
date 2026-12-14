# Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

The example can also have minimum in-degree at least # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

m`$. Add a disjoint regular circular tournament # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

Z`$ on # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

2m+1`$ vertices, direct all arcs from # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

V(C)`$ to # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

Z`$, and add all arcs from # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

Z`$ to # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

\{v\}\cup W_0`$, with no further arcs. The vertices of # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

Z`$ have in-degree at least # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

m`$ within the tournament and out-degree at least # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

m`$ to # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

W_0`$. The in-degree of # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

v`$ is now at least # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

2m+1`$; each vertex of # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

X`$ already received # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

6m`$ arcs and each class vertex received at least # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

3m`$ arcs. The same strong connectivity argument reaches # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

Z`$ from # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

C`$ and returns from # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

Z`$ through # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

W_0`$. New arcs from # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

C`$ to # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

Z`$ are dominated by cycle predecessors; new arcs within # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

Z`$ or leaving # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

Z`$ are dominated by any vertex of # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

C`$. No vertex of # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

Z`$ points into # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

X`$, so none belongs to # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

P(X)`$. Thus # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

v`$ still has zero in-degree inside # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

P(X)`$.

## Exact threshold for in-neighbors inside the patch

For each # Which induced patches force an arc-dominated predecessor boundary?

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

y\in X`$ let # Which induced patches force an arc-dominated predecessor boundary?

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

R_y`$ be the vertices reachable from any directed cycle of # Which induced patches force an arc-dominated predecessor boundary?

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

H-y`$ by a path in # Which induced patches force an arc-dominated predecessor boundary?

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

H-y`$, including the cycle vertices. Define
```math
b(H)=\max\{|R_y|:y\in X,\ R_y\cap N_H^-(y)\ne\varnothing\},
```
with maximum zero if the index set is empty. For any positive integer # Which induced patches force an arc-dominated predecessor boundary?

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

r`$, every exterior predecessor with at least # Which induced patches force an arc-dominated predecessor boundary?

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

r`$ in-neighbors **inside the patch** has an in-neighbor in the exterior predecessor set in all arc-dominated oriented extensions if and only if # Which induced patches force an arc-dominated predecessor boundary?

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

r>b(H)`$. If # Which induced patches force an arc-dominated predecessor boundary?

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

r\le b(H)`$, counterextensions can again be taken strongly connected with arbitrarily large minimum in-degree and out-degree.

Indeed, for a failing exterior predecessor # Which induced patches force an arc-dominated predecessor boundary?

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

v`$ and an out-neighbor # Which induced patches force an arc-dominated predecessor boundary?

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

y\in X`$, write # Which induced patches force an arc-dominated predecessor boundary?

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

M=N_D^-(v)\cap X`$. Ambient minimum in-degree would not suffice here, as predecessors outside the patch need not point into the patch. The set M`$ has minimum in-degree at least one inside # Which induced patches force an arc-dominated predecessor boundary?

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

H-y`$ and has a member sending an arc to # Which induced patches force an arc-dominated predecessor boundary?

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

y`$, by the forced-degree argument. Hence # Which induced patches force an arc-dominated predecessor boundary?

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

M\subseteq R_y`$ and # Which induced patches force an arc-dominated predecessor boundary?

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

r\le|M|\le b(H)`$. Conversely, choose a maximizing # Which induced patches force an arc-dominated predecessor boundary?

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

y`$ and let # Which induced patches force an arc-dominated predecessor boundary?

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

M=R_y`$. Every vertex of # Which induced patches force an arc-dominated predecessor boundary?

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

M`$ has an in-neighbor in # Which induced patches force an arc-dominated predecessor boundary?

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

M`$; that is clear on a cycle and along a path from a cycle. Replace # Which induced patches force an arc-dominated predecessor boundary?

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

C`$ by # Which induced patches force an arc-dominated predecessor boundary?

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

M`$ in the extension construction, and let # Which induced patches force an arc-dominated predecessor boundary?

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

c`$ be any member of # Which induced patches force an arc-dominated predecessor boundary?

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

M`$ with an arc to # Which induced patches force an arc-dominated predecessor boundary?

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

y`$. The same arc-domination audit works, including the added tournament # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

The example can also have minimum in-degree at least # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

m`$. Add a disjoint regular circular tournament # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

Z`$ on # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

2m+1`$ vertices, direct all arcs from # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

V(C)`$ to # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

Z`$, and add all arcs from # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

Z`$ to # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

\{v\}\cup W_0`$, with no further arcs. The vertices of # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

Z`$ have in-degree at least # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

m`$ within the tournament and out-degree at least # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

m`$ to # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

W_0`$. The in-degree of # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

v`$ is now at least # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

2m+1`$; each vertex of # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

X`$ already received # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

6m`$ arcs and each class vertex received at least # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

3m`$ arcs. The same strong connectivity argument reaches # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

Z`$ from # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

C`$ and returns from # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

Z`$ through # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

W_0`$. New arcs from # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

C`$ to # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

Z`$ are dominated by cycle predecessors; new arcs within # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

Z`$ or leaving # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

Z`$ are dominated by any vertex of # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

C`$. No vertex of # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

Z`$ points into # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

X`$, so none belongs to # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

P(X)`$. Thus # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

v`$ still has zero in-degree inside # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

P(X)`$.

## Exact threshold for in-neighbors inside the patch

For each # Which induced patches force an arc-dominated predecessor boundary?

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

y\in X`$ let # Which induced patches force an arc-dominated predecessor boundary?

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

R_y`$ be the vertices reachable from any directed cycle of # Which induced patches force an arc-dominated predecessor boundary?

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

H-y`$ by a path in # Which induced patches force an arc-dominated predecessor boundary?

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

H-y`$, including the cycle vertices. Define
```math
b(H)=\max\{|R_y|:y\in X,\ R_y\cap N_H^-(y)\ne\varnothing\},
```
with maximum zero if the index set is empty. For any positive integer # Which induced patches force an arc-dominated predecessor boundary?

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

r`$, every exterior predecessor with at least # Which induced patches force an arc-dominated predecessor boundary?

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

r`$ in-neighbors **inside the patch** has an in-neighbor in the exterior predecessor set in all arc-dominated oriented extensions if and only if # Which induced patches force an arc-dominated predecessor boundary?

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

r>b(H)`$. If # Which induced patches force an arc-dominated predecessor boundary?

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

r\le b(H)`$, counterextensions can again be taken strongly connected with arbitrarily large minimum in-degree and out-degree.

Indeed, for a failing exterior predecessor # Which induced patches force an arc-dominated predecessor boundary?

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

v`$ and an out-neighbor # Which induced patches force an arc-dominated predecessor boundary?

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

y\in X`$, write # Which induced patches force an arc-dominated predecessor boundary?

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

M=N_D^-(v)\cap X`$. Ambient minimum in-degree would not suffice here, as predecessors outside the patch need not point into the patch. The set M`$ has minimum in-degree at least one inside # Which induced patches force an arc-dominated predecessor boundary?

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

H-y`$ and has a member sending an arc to # Which induced patches force an arc-dominated predecessor boundary?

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

y`$, by the forced-degree argument. Hence # Which induced patches force an arc-dominated predecessor boundary?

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

M\subseteq R_y`$ and # Which induced patches force an arc-dominated predecessor boundary?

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

r\le|M|\le b(H)`$. Conversely, choose a maximizing # Which induced patches force an arc-dominated predecessor boundary?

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

y`$ and let # Which induced patches force an arc-dominated predecessor boundary?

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

M=R_y`$. Every vertex of # Which induced patches force an arc-dominated predecessor boundary?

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

M`$ has an in-neighbor in # Which induced patches force an arc-dominated predecessor boundary?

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

M`$; that is clear on a cycle and along a path from a cycle. Replace # Which induced patches force an arc-dominated predecessor boundary?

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

C`$ by # Which induced patches force an arc-dominated predecessor boundary?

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

M`$ in the extension construction, and let # Which induced patches force an arc-dominated predecessor boundary?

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

c`$ be any member of # Which induced patches force an arc-dominated predecessor boundary?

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

M`$ with an arc to # Which induced patches force an arc-dominated predecessor boundary?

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

y`$. Z`$: each tail in # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

The example can also have minimum in-degree at least # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

m`$. Add a disjoint regular circular tournament # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

Z`$ on # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

2m+1`$ vertices, direct all arcs from # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

V(C)`$ to # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

Z`$, and add all arcs from # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

Z`$ to # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

\{v\}\cup W_0`$, with no further arcs. The vertices of # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

Z`$ have in-degree at least # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

m`$ within the tournament and out-degree at least # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

m`$ to # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

W_0`$. The in-degree of # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

v`$ is now at least # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

2m+1`$; each vertex of # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

X`$ already received # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

6m`$ arcs and each class vertex received at least # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

3m`$ arcs. The same strong connectivity argument reaches # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

Z`$ from # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

C`$ and returns from # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

Z`$ through # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

W_0`$. New arcs from # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

C`$ to # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

Z`$ are dominated by cycle predecessors; new arcs within # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

Z`$ or leaving # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

Z`$ are dominated by any vertex of # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

C`$. No vertex of # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

Z`$ points into # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

X`$, so none belongs to # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

P(X)`$. Thus # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

v`$ still has zero in-degree inside # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

P(X)`$.

## Exact threshold for in-neighbors inside the patch

For each # Which induced patches force an arc-dominated predecessor boundary?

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

y\in X`$ let # Which induced patches force an arc-dominated predecessor boundary?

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

R_y`$ be the vertices reachable from any directed cycle of # Which induced patches force an arc-dominated predecessor boundary?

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

H-y`$ by a path in # Which induced patches force an arc-dominated predecessor boundary?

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

H-y`$, including the cycle vertices. Define
```math
b(H)=\max\{|R_y|:y\in X,\ R_y\cap N_H^-(y)\ne\varnothing\},
```
with maximum zero if the index set is empty. For any positive integer # Which induced patches force an arc-dominated predecessor boundary?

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

r`$, every exterior predecessor with at least # Which induced patches force an arc-dominated predecessor boundary?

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

r`$ in-neighbors **inside the patch** has an in-neighbor in the exterior predecessor set in all arc-dominated oriented extensions if and only if # Which induced patches force an arc-dominated predecessor boundary?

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

r>b(H)`$. If # Which induced patches force an arc-dominated predecessor boundary?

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

r\le b(H)`$, counterextensions can again be taken strongly connected with arbitrarily large minimum in-degree and out-degree.

Indeed, for a failing exterior predecessor # Which induced patches force an arc-dominated predecessor boundary?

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

v`$ and an out-neighbor # Which induced patches force an arc-dominated predecessor boundary?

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

y\in X`$, write # Which induced patches force an arc-dominated predecessor boundary?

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

M=N_D^-(v)\cap X`$. Ambient minimum in-degree would not suffice here, as predecessors outside the patch need not point into the patch. The set M`$ has minimum in-degree at least one inside # Which induced patches force an arc-dominated predecessor boundary?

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

H-y`$ and has a member sending an arc to # Which induced patches force an arc-dominated predecessor boundary?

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

y`$, by the forced-degree argument. Hence # Which induced patches force an arc-dominated predecessor boundary?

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

M\subseteq R_y`$ and # Which induced patches force an arc-dominated predecessor boundary?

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

r\le|M|\le b(H)`$. Conversely, choose a maximizing # Which induced patches force an arc-dominated predecessor boundary?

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

y`$ and let # Which induced patches force an arc-dominated predecessor boundary?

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

M=R_y`$. Every vertex of # Which induced patches force an arc-dominated predecessor boundary?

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

M`$ has an in-neighbor in # Which induced patches force an arc-dominated predecessor boundary?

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

M`$; that is clear on a cycle and along a path from a cycle. Replace # Which induced patches force an arc-dominated predecessor boundary?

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

C`$ by # Which induced patches force an arc-dominated predecessor boundary?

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

M`$ in the extension construction, and let # Which induced patches force an arc-dominated predecessor boundary?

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

c`$ be any member of # Which induced patches force an arc-dominated predecessor boundary?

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

M`$ with an arc to # Which induced patches force an arc-dominated predecessor boundary?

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

y`$. M`$ has a predecessor in # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

The example can also have minimum in-degree at least # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

m`$. Add a disjoint regular circular tournament # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

Z`$ on # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

2m+1`$ vertices, direct all arcs from # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

V(C)`$ to # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

Z`$, and add all arcs from # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

Z`$ to # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

\{v\}\cup W_0`$, with no further arcs. The vertices of # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

Z`$ have in-degree at least # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

m`$ within the tournament and out-degree at least # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

m`$ to # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

W_0`$. The in-degree of # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

v`$ is now at least # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

2m+1`$; each vertex of # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

X`$ already received # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

6m`$ arcs and each class vertex received at least # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

3m`$ arcs. The same strong connectivity argument reaches # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

Z`$ from # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

C`$ and returns from # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

Z`$ through # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

W_0`$. New arcs from # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

C`$ to # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

Z`$ are dominated by cycle predecessors; new arcs within # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

Z`$ or leaving # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

Z`$ are dominated by any vertex of # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

C`$. No vertex of # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

Z`$ points into # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

X`$, so none belongs to # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

P(X)`$. Thus # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

v`$ still has zero in-degree inside # Which induced patches force an arc-dominated predecessor boundary?

**Status:** completed scoped characterization extending the acyclic/induced-cycle cases of Lichiardopol, Pór and Sereni. Direct written self-audit, no independent review, no formalization or priority claim. Not a resolution of Bermond–Thomassen.

Call an oriented graph arc-dominated if every arc has a common predecessor of its two ends. Let $`H`$ be a nonempty finite oriented graph. In any arc-dominated oriented extension $`D`$ with $`D[X]=H`$, write $`P(X)`$ for the exterior vertices with an arc into $`X`$.

**Theorem.** These are equivalent.

1. Every induced directed cycle of $`H`$ is out-closed in $`H`$: no arc goes from that cycle to a vertex of $`H`$ outside it.
2. In every arc-dominated oriented extension, each vertex of $`P(X)`$ has an in-neighbor in $`P(X)`$.
3. The same as 2, restricted to strongly connected extensions whose minimum in-degree and out-degree both meet any prescribed bound.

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

P(X)`$.

## Exact threshold for in-neighbors inside the patch

For each # Which induced patches force an arc-dominated predecessor boundary?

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

y\in X`$ let # Which induced patches force an arc-dominated predecessor boundary?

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

R_y`$ be the vertices reachable from any directed cycle of # Which induced patches force an arc-dominated predecessor boundary?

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

H-y`$ by a path in # Which induced patches force an arc-dominated predecessor boundary?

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

H-y`$, including the cycle vertices. Define
```math
b(H)=\max\{|R_y|:y\in X,\ R_y\cap N_H^-(y)\ne\varnothing\},
```
with maximum zero if the index set is empty. For any positive integer # Which induced patches force an arc-dominated predecessor boundary?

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

r`$, every exterior predecessor with at least # Which induced patches force an arc-dominated predecessor boundary?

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

r`$ in-neighbors **inside the patch** has an in-neighbor in the exterior predecessor set in all arc-dominated oriented extensions if and only if # Which induced patches force an arc-dominated predecessor boundary?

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

r>b(H)`$. If # Which induced patches force an arc-dominated predecessor boundary?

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

r\le b(H)`$, counterextensions can again be taken strongly connected with arbitrarily large minimum in-degree and out-degree.

Indeed, for a failing exterior predecessor # Which induced patches force an arc-dominated predecessor boundary?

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

v`$ and an out-neighbor # Which induced patches force an arc-dominated predecessor boundary?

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

y\in X`$, write # Which induced patches force an arc-dominated predecessor boundary?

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

M=N_D^-(v)\cap X`$. Ambient minimum in-degree would not suffice here, as predecessors outside the patch need not point into the patch. The set M`$ has minimum in-degree at least one inside # Which induced patches force an arc-dominated predecessor boundary?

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

H-y`$ and has a member sending an arc to # Which induced patches force an arc-dominated predecessor boundary?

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

y`$, by the forced-degree argument. Hence # Which induced patches force an arc-dominated predecessor boundary?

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

M\subseteq R_y`$ and # Which induced patches force an arc-dominated predecessor boundary?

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

r\le|M|\le b(H)`$. Conversely, choose a maximizing # Which induced patches force an arc-dominated predecessor boundary?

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

y`$ and let # Which induced patches force an arc-dominated predecessor boundary?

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

M=R_y`$. Every vertex of # Which induced patches force an arc-dominated predecessor boundary?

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

M`$ has an in-neighbor in # Which induced patches force an arc-dominated predecessor boundary?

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

M`$; that is clear on a cycle and along a path from a cycle. Replace # Which induced patches force an arc-dominated predecessor boundary?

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

C`$ by # Which induced patches force an arc-dominated predecessor boundary?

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

M`$ in the extension construction, and let # Which induced patches force an arc-dominated predecessor boundary?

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

c`$ be any member of # Which induced patches force an arc-dominated predecessor boundary?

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

M`$ with an arc to # Which induced patches force an arc-dominated predecessor boundary?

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

y`$. M`$. Then # Which induced patches force an arc-dominated predecessor boundary?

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

v`$ has exactly # Which induced patches force an arc-dominated predecessor boundary?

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

b(H)`$ in-neighbors within the patch and no in-neighbor in # Which induced patches force an arc-dominated predecessor boundary?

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

P(X)`$. This gives the sharp threshold for **internal** in-neighbors; no ambient minimum in-degree equivalence is asserted. The value # Which induced patches force an arc-dominated predecessor boundary?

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

b(H)`$ is computable by strongly connected components and reachability in each # Which induced patches force an arc-dominated predecessor boundary?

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

H-y`$.

## Relation to the conjecture

Lichiardopol, Pór and Sereni's [Proposition 4 and Corollary 5](https://iti.mff.cuni.cz/series/2007/339.pdf#page=5) give the predecessor-cycle argument for acyclic sets and single induced cycles. The exact characterization above concerns the stronger local statement that **every** boundary vertex has a predecessor inside the boundary; the extension may still have other directed cycles in the boundary when this statement fails. Thus it does not characterize when the boundary is cyclic. Related degree-arc-domination work: [Tan (2014)](https://doi.org/10.1016/j.ipl.2014.06.004). A bounded source search did not establish priority for this exact formulation.

At the first failing Bermond–Thomassen integer, a minimum-order counterexample is oriented and arc-dominated by the digon reduction and the classical one-arc contraction. Take any nonempty subcollection of a maximum packing and let $`X`$ be its union. Suppose every cyclic strongly connected component of $`D[X]`$ is a sink induced cycle, and no omitted packed vertex has an arc into $`X`$. If $`X`$ is proper, strong connectivity gives a nonempty exterior predecessor boundary. The theorem yields a cycle there, disjoint from all the packed cycles, a contradiction. If the whole packing spans and its cycles are mutually anticomplete, strong connectivity already fails whenever it has more than one cycle. Thus, for example, a maximum packing of induced cycles has no cycle receiving no arcs from the other packed cycles, provided there are at least two packed cycles. The characterization describes exactly when this particular local positivity argument works for an arbitrary induced patch; it does not guarantee the requested number of cycles.

Audit: checked vacuity for an empty exterior boundary, reachability from a shortest induced cycle in $`H[M]`$, and all extension arc types. The example violates positive in-degree at one specified exterior predecessor even when the extension is strong and has arbitrarily large minimum in-degree and out-degree. No independent review.

Research provenance: [exact research receipt](https://github.com/1337isnot1337/solved-conjectures/blob/fb6f45a3f7bb1a5a19d0941e07db062685f8287f/research/bermond-thomassen-arc-dominated-boundaries.md), blob `83e51373f3ea9f3233af89c460b0204c5877bc0e`.
