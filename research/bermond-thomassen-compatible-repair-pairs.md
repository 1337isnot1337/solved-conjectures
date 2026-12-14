# Testing whether two repairs can occur in the same cycle packing

**Status:** completed exact matching test for a fixed-path suppression certificate. This concerns arbitrary cycle packings as witnesses, not the size of a maximum packing. Direct self-audit; no independent review, formalization, priority claim, or resolution of the named conjecture.

In a candidate reduced graph $`J`$ let $`F`$ be a set of prescribed arcs with distinct tails and distinct heads. Real loops, when present, count as cycles. In addition put an *idle loop* at every vertex, meaning that the vertex is omitted from the packing; an idle loop is not a prescribed arc. For a set $`A`$ of tails write $`\partial^+(A)=N_J^+(A)\setminus A`$ for its exterior out-neighbors. Let $`R,T`$ respectively be the prescribed tails and heads, with $`q=|R|=|T|`$.

**Exact criterion.** There is a directed cycle packing containing all arcs of $`F`$ if and only if for every nonempty set $`A`$ disjoint from $`R`$,
```math
|T\cap(A\cup\partial^+(A))|\le|\partial^+(A)|.
```
In fact a packing containing $`F`$ can be extended by idle loops to a perfect matching of the tail and head copies. Conversely a perfect matching that includes $`F`$ becomes a packing when its idle loops are dropped. If a diagonal is both a real and an idle loop, preserve the real label whenever it is prescribed; either choice on an unprescribed diagonal is admissible. The remaining matching after pinning $`F`$ is a balanced graph with rows $`R`$ and columns $`T`$ deleted. The original neighborhood of $`A`$ under idle loops is exactly $`A\cup\partial^+(A)`$; substituting in Hall's inequality proves the formula. When that neighborhood is all vertices, Hall holds since $`|A|\le |V(J)|-q`$.

If $`J`$ is strongly $`q`$-connected, every $`q`$ arcs with distinct tails and heads can occur together in some packing. For any relevant $`A`$ with proper original neighborhood, removing $`\partial^+(A)`$ leaves $`A`$ and the nonempty complement of $`A\cup\partial^+(A)`$ without any arc from the former to the latter, so the boundary size is at least $`q`$. The exact criterion follows. Here strong $`q`$-connectivity means remaining strong after deleting fewer than $`q`$ vertices, for a graph of order at least $`q+1`$.

In a strong graph, two distinct-tail/distinct-head arcs cannot occur together **exactly** when there is a nonempty $`A`$ avoiding their tails, with a proper neighborhood after idle loops, such that $`|\partial^+(A)|=1`$ and both prescribed heads lie in $`A\cup\partial^+(A)`$. The boundary cannot be empty for a nonempty proper $`A`$; a failure with two deleted columns therefore uses all the specified heads and a boundary of size one. As a sharp example, join two bidirected cliques at a single vertex $`g`$. The arcs $`a\to g`$ and $`g\to b`$ with $`a,b`$ in different cliques cannot occur together: any cycle containing both would require a path from $`b`$ to $`a`$ avoiding $`g`$. Each arc occurs separately in a digon.

## Use for overlapping lifted paths

In the [fixed-path suppression rule](https://github.com/1337isnot1337/solved-conjectures/blob/060cde1ffd8d2eb537a253336e5c9c67c4878813/research/bermond-thomassen-shared-head-suppression.md), choose for each artificial arc a lift whose interior is in the deleted set. For any two lifts with intersecting interiors, it suffices to verify that their artificial arcs cannot occur together in any reduced packing. Equal tails or equal heads cause this automatically. Otherwise apply the exact Hall test to that pair. If all intersecting pairs are forbidden, the lifts used by any packing are internally disjoint, so the earlier suppression conclusion follows. One can certify this in polynomial time given the paths, by one bipartite matching per intersecting pair with distinct ports. It does not find the paths in the first place.

The connectivity result also gives a precise boundary to this improvement: when the reduced graph is 2-strong, no intersecting pair with distinct ports can be certified safe merely by checking that it never occurs in any packing. One must instead distinguish the reduced cycles, change the assigned paths, or use information about packings of the particular desired size. No claim is made that lifting is impossible by some other route.

## Overlap inside one reduced cycle is harmless

The fixed-path certificate can be weakened further. For each pair of artificial arcs with overlapping chosen interiors, it suffices that the arcs **cannot lie on different vertex-disjoint cycles** of the reduced graph. They may lie on the same reduced cycle. After substitution each reduced cycle expands to a nonempty closed directed walk in the original graph. Distinct expanded walks are vertex-disjoint: retained vertices are disjoint, and an interior overlap would violate the new pair test. Extract one simple directed cycle from each walk. A repeated interior within a single expanded walk therefore does not cost a cycle. The claim is about preserving the number of cycles, not about preserving the chosen original arc set in the extracted cycle.

For two artificial arcs # Testing whether two repairs can occur in the same cycle packing

**Status:** completed exact matching test for a fixed-path suppression certificate. This concerns arbitrary cycle packings as witnesses, not the size of a maximum packing. Direct self-audit; no independent review, formalization, priority claim, or resolution of the named conjecture.

In a candidate reduced graph $`J`$ let $`F`$ be a set of prescribed arcs with distinct tails and distinct heads. Real loops, when present, count as cycles. In addition put an *idle loop* at every vertex, meaning that the vertex is omitted from the packing; an idle loop is not a prescribed arc. For a set $`A`$ of tails write $`\partial^+(A)=N_J^+(A)\setminus A`$ for its exterior out-neighbors. Let $`R,T`$ respectively be the prescribed tails and heads, with $`q=|R|=|T|`$.

**Exact criterion.** There is a directed cycle packing containing all arcs of $`F`$ if and only if for every nonempty set $`A`$ disjoint from $`R`$,
```math
|T\cap(A\cup\partial^+(A))|\le|\partial^+(A)|.
```
In fact a packing containing $`F`$ can be extended by idle loops to a perfect matching of the tail and head copies. Conversely a perfect matching that includes $`F`$ becomes a packing when its idle loops are dropped. If a diagonal is both a real and an idle loop, preserve the real label whenever it is prescribed; either choice on an unprescribed diagonal is admissible. The remaining matching after pinning $`F`$ is a balanced graph with rows $`R`$ and columns $`T`$ deleted. The original neighborhood of $`A`$ under idle loops is exactly $`A\cup\partial^+(A)`$; substituting in Hall's inequality proves the formula. When that neighborhood is all vertices, Hall holds since $`|A|\le |V(J)|-q`$.

If $`J`$ is strongly $`q`$-connected, every $`q`$ arcs with distinct tails and heads can occur together in some packing. For any relevant $`A`$ with proper original neighborhood, removing $`\partial^+(A)`$ leaves $`A`$ and the nonempty complement of $`A\cup\partial^+(A)`$ without any arc from the former to the latter, so the boundary size is at least $`q`$. The exact criterion follows. Here strong $`q`$-connectivity means remaining strong after deleting fewer than $`q`$ vertices, for a graph of order at least $`q+1`$.

In a strong graph, two distinct-tail/distinct-head arcs cannot occur together **exactly** when there is a nonempty $`A`$ avoiding their tails, with a proper neighborhood after idle loops, such that $`|\partial^+(A)|=1`$ and both prescribed heads lie in $`A\cup\partial^+(A)`$. The boundary cannot be empty for a nonempty proper $`A`$; a failure with two deleted columns therefore uses all the specified heads and a boundary of size one. As a sharp example, join two bidirected cliques at a single vertex $`g`$. The arcs $`a\to g`$ and $`g\to b`$ with $`a,b`$ in different cliques cannot occur together: any cycle containing both would require a path from $`b`$ to $`a`$ avoiding $`g`$. Each arc occurs separately in a digon.

## Use for overlapping lifted paths

In the [fixed-path suppression rule](https://github.com/1337isnot1337/solved-conjectures/blob/060cde1ffd8d2eb537a253336e5c9c67c4878813/research/bermond-thomassen-shared-head-suppression.md), choose for each artificial arc a lift whose interior is in the deleted set. For any two lifts with intersecting interiors, it suffices to verify that their artificial arcs cannot occur together in any reduced packing. Equal tails or equal heads cause this automatically. Otherwise apply the exact Hall test to that pair. If all intersecting pairs are forbidden, the lifts used by any packing are internally disjoint, so the earlier suppression conclusion follows. One can certify this in polynomial time given the paths, by one bipartite matching per intersecting pair with distinct ports. It does not find the paths in the first place.

The connectivity result also gives a precise boundary to this improvement: when the reduced graph is 2-strong, no intersecting pair with distinct ports can be certified safe merely by checking that it never occurs in any packing. One must change the assigned paths or use information about packings of the particular desired size. No claim is made that lifting is impossible by some other route.

e:u\to v`$ and # Testing whether two repairs can occur in the same cycle packing

**Status:** completed exact matching test for a fixed-path suppression certificate. This concerns arbitrary cycle packings as witnesses, not the size of a maximum packing. Direct self-audit; no independent review, formalization, priority claim, or resolution of the named conjecture.

In a candidate reduced graph $`J`$ let $`F`$ be a set of prescribed arcs with distinct tails and distinct heads. Real loops, when present, count as cycles. In addition put an *idle loop* at every vertex, meaning that the vertex is omitted from the packing; an idle loop is not a prescribed arc. For a set $`A`$ of tails write $`\partial^+(A)=N_J^+(A)\setminus A`$ for its exterior out-neighbors. Let $`R,T`$ respectively be the prescribed tails and heads, with $`q=|R|=|T|`$.

**Exact criterion.** There is a directed cycle packing containing all arcs of $`F`$ if and only if for every nonempty set $`A`$ disjoint from $`R`$,
```math
|T\cap(A\cup\partial^+(A))|\le|\partial^+(A)|.
```
In fact a packing containing $`F`$ can be extended by idle loops to a perfect matching of the tail and head copies. Conversely a perfect matching that includes $`F`$ becomes a packing when its idle loops are dropped. If a diagonal is both a real and an idle loop, preserve the real label whenever it is prescribed; either choice on an unprescribed diagonal is admissible. The remaining matching after pinning $`F`$ is a balanced graph with rows $`R`$ and columns $`T`$ deleted. The original neighborhood of $`A`$ under idle loops is exactly $`A\cup\partial^+(A)`$; substituting in Hall's inequality proves the formula. When that neighborhood is all vertices, Hall holds since $`|A|\le |V(J)|-q`$.

If $`J`$ is strongly $`q`$-connected, every $`q`$ arcs with distinct tails and heads can occur together in some packing. For any relevant $`A`$ with proper original neighborhood, removing $`\partial^+(A)`$ leaves $`A`$ and the nonempty complement of $`A\cup\partial^+(A)`$ without any arc from the former to the latter, so the boundary size is at least $`q`$. The exact criterion follows. Here strong $`q`$-connectivity means remaining strong after deleting fewer than $`q`$ vertices, for a graph of order at least $`q+1`$.

In a strong graph, two distinct-tail/distinct-head arcs cannot occur together **exactly** when there is a nonempty $`A`$ avoiding their tails, with a proper neighborhood after idle loops, such that $`|\partial^+(A)|=1`$ and both prescribed heads lie in $`A\cup\partial^+(A)`$. The boundary cannot be empty for a nonempty proper $`A`$; a failure with two deleted columns therefore uses all the specified heads and a boundary of size one. As a sharp example, join two bidirected cliques at a single vertex $`g`$. The arcs $`a\to g`$ and $`g\to b`$ with $`a,b`$ in different cliques cannot occur together: any cycle containing both would require a path from $`b`$ to $`a`$ avoiding $`g`$. Each arc occurs separately in a digon.

## Use for overlapping lifted paths

In the [fixed-path suppression rule](https://github.com/1337isnot1337/solved-conjectures/blob/060cde1ffd8d2eb537a253336e5c9c67c4878813/research/bermond-thomassen-shared-head-suppression.md), choose for each artificial arc a lift whose interior is in the deleted set. For any two lifts with intersecting interiors, it suffices to verify that their artificial arcs cannot occur together in any reduced packing. Equal tails or equal heads cause this automatically. Otherwise apply the exact Hall test to that pair. If all intersecting pairs are forbidden, the lifts used by any packing are internally disjoint, so the earlier suppression conclusion follows. One can certify this in polynomial time given the paths, by one bipartite matching per intersecting pair with distinct ports. It does not find the paths in the first place.

The connectivity result also gives a precise boundary to this improvement: when the reduced graph is 2-strong, no intersecting pair with distinct ports can be certified safe merely by checking that it never occurs in any packing. One must change the assigned paths or use information about packings of the particular desired size. No claim is made that lifting is impossible by some other route.

f:x\to z`$ on disjoint endpoint sets, occurrence on two disjoint cycles is exactly the existence of disjoint return paths # Testing whether two repairs can occur in the same cycle packing

**Status:** completed exact matching test for a fixed-path suppression certificate. This concerns arbitrary cycle packings as witnesses, not the size of a maximum packing. Direct self-audit; no independent review, formalization, priority claim, or resolution of the named conjecture.

In a candidate reduced graph $`J`$ let $`F`$ be a set of prescribed arcs with distinct tails and distinct heads. Real loops, when present, count as cycles. In addition put an *idle loop* at every vertex, meaning that the vertex is omitted from the packing; an idle loop is not a prescribed arc. For a set $`A`$ of tails write $`\partial^+(A)=N_J^+(A)\setminus A`$ for its exterior out-neighbors. Let $`R,T`$ respectively be the prescribed tails and heads, with $`q=|R|=|T|`$.

**Exact criterion.** There is a directed cycle packing containing all arcs of $`F`$ if and only if for every nonempty set $`A`$ disjoint from $`R`$,
```math
|T\cap(A\cup\partial^+(A))|\le|\partial^+(A)|.
```
In fact a packing containing $`F`$ can be extended by idle loops to a perfect matching of the tail and head copies. Conversely a perfect matching that includes $`F`$ becomes a packing when its idle loops are dropped. If a diagonal is both a real and an idle loop, preserve the real label whenever it is prescribed; either choice on an unprescribed diagonal is admissible. The remaining matching after pinning $`F`$ is a balanced graph with rows $`R`$ and columns $`T`$ deleted. The original neighborhood of $`A`$ under idle loops is exactly $`A\cup\partial^+(A)`$; substituting in Hall's inequality proves the formula. When that neighborhood is all vertices, Hall holds since $`|A|\le |V(J)|-q`$.

If $`J`$ is strongly $`q`$-connected, every $`q`$ arcs with distinct tails and heads can occur together in some packing. For any relevant $`A`$ with proper original neighborhood, removing $`\partial^+(A)`$ leaves $`A`$ and the nonempty complement of $`A\cup\partial^+(A)`$ without any arc from the former to the latter, so the boundary size is at least $`q`$. The exact criterion follows. Here strong $`q`$-connectivity means remaining strong after deleting fewer than $`q`$ vertices, for a graph of order at least $`q+1`$.

In a strong graph, two distinct-tail/distinct-head arcs cannot occur together **exactly** when there is a nonempty $`A`$ avoiding their tails, with a proper neighborhood after idle loops, such that $`|\partial^+(A)|=1`$ and both prescribed heads lie in $`A\cup\partial^+(A)`$. The boundary cannot be empty for a nonempty proper $`A`$; a failure with two deleted columns therefore uses all the specified heads and a boundary of size one. As a sharp example, join two bidirected cliques at a single vertex $`g`$. The arcs $`a\to g`$ and $`g\to b`$ with $`a,b`$ in different cliques cannot occur together: any cycle containing both would require a path from $`b`$ to $`a`$ avoiding $`g`$. Each arc occurs separately in a digon.

## Use for overlapping lifted paths

In the [fixed-path suppression rule](https://github.com/1337isnot1337/solved-conjectures/blob/060cde1ffd8d2eb537a253336e5c9c67c4878813/research/bermond-thomassen-shared-head-suppression.md), choose for each artificial arc a lift whose interior is in the deleted set. For any two lifts with intersecting interiors, it suffices to verify that their artificial arcs cannot occur together in any reduced packing. Equal tails or equal heads cause this automatically. Otherwise apply the exact Hall test to that pair. If all intersecting pairs are forbidden, the lifts used by any packing are internally disjoint, so the earlier suppression conclusion follows. One can certify this in polynomial time given the paths, by one bipartite matching per intersecting pair with distinct ports. It does not find the paths in the first place.

The connectivity result also gives a precise boundary to this improvement: when the reduced graph is 2-strong, no intersecting pair with distinct ports can be certified safe merely by checking that it never occurs in any packing. One must change the assigned paths or use information about packings of the particular desired size. No claim is made that lifting is impossible by some other route.

v\to u`$ and # Testing whether two repairs can occur in the same cycle packing

**Status:** completed exact matching test for a fixed-path suppression certificate. This concerns arbitrary cycle packings as witnesses, not the size of a maximum packing. Direct self-audit; no independent review, formalization, priority claim, or resolution of the named conjecture.

In a candidate reduced graph $`J`$ let $`F`$ be a set of prescribed arcs with distinct tails and distinct heads. Real loops, when present, count as cycles. In addition put an *idle loop* at every vertex, meaning that the vertex is omitted from the packing; an idle loop is not a prescribed arc. For a set $`A`$ of tails write $`\partial^+(A)=N_J^+(A)\setminus A`$ for its exterior out-neighbors. Let $`R,T`$ respectively be the prescribed tails and heads, with $`q=|R|=|T|`$.

**Exact criterion.** There is a directed cycle packing containing all arcs of $`F`$ if and only if for every nonempty set $`A`$ disjoint from $`R`$,
```math
|T\cap(A\cup\partial^+(A))|\le|\partial^+(A)|.
```
In fact a packing containing $`F`$ can be extended by idle loops to a perfect matching of the tail and head copies. Conversely a perfect matching that includes $`F`$ becomes a packing when its idle loops are dropped. If a diagonal is both a real and an idle loop, preserve the real label whenever it is prescribed; either choice on an unprescribed diagonal is admissible. The remaining matching after pinning $`F`$ is a balanced graph with rows $`R`$ and columns $`T`$ deleted. The original neighborhood of $`A`$ under idle loops is exactly $`A\cup\partial^+(A)`$; substituting in Hall's inequality proves the formula. When that neighborhood is all vertices, Hall holds since $`|A|\le |V(J)|-q`$.

If $`J`$ is strongly $`q`$-connected, every $`q`$ arcs with distinct tails and heads can occur together in some packing. For any relevant $`A`$ with proper original neighborhood, removing $`\partial^+(A)`$ leaves $`A`$ and the nonempty complement of $`A\cup\partial^+(A)`$ without any arc from the former to the latter, so the boundary size is at least $`q`$. The exact criterion follows. Here strong $`q`$-connectivity means remaining strong after deleting fewer than $`q`$ vertices, for a graph of order at least $`q+1`$.

In a strong graph, two distinct-tail/distinct-head arcs cannot occur together **exactly** when there is a nonempty $`A`$ avoiding their tails, with a proper neighborhood after idle loops, such that $`|\partial^+(A)|=1`$ and both prescribed heads lie in $`A\cup\partial^+(A)`$. The boundary cannot be empty for a nonempty proper $`A`$; a failure with two deleted columns therefore uses all the specified heads and a boundary of size one. As a sharp example, join two bidirected cliques at a single vertex $`g`$. The arcs $`a\to g`$ and $`g\to b`$ with $`a,b`$ in different cliques cannot occur together: any cycle containing both would require a path from $`b`$ to $`a`$ avoiding $`g`$. Each arc occurs separately in a digon.

## Use for overlapping lifted paths

In the [fixed-path suppression rule](https://github.com/1337isnot1337/solved-conjectures/blob/060cde1ffd8d2eb537a253336e5c9c67c4878813/research/bermond-thomassen-shared-head-suppression.md), choose for each artificial arc a lift whose interior is in the deleted set. For any two lifts with intersecting interiors, it suffices to verify that their artificial arcs cannot occur together in any reduced packing. Equal tails or equal heads cause this automatically. Otherwise apply the exact Hall test to that pair. If all intersecting pairs are forbidden, the lifts used by any packing are internally disjoint, so the earlier suppression conclusion follows. One can certify this in polynomial time given the paths, by one bipartite matching per intersecting pair with distinct ports. It does not find the paths in the first place.

The connectivity result also gives a precise boundary to this improvement: when the reduced graph is 2-strong, no intersecting pair with distinct ports can be certified safe merely by checking that it never occurs in any packing. One must change the assigned paths or use information about packings of the particular desired size. No claim is made that lifting is impossible by some other route.

z\to x`$ in the reduced graph. For loops use the one-vertex return path. This is a prescribed-pair linkage test, unlike the ordinary matching test for appearance in a packing without separating the cycles. See [Fortune, Hopcroft and Wyllie](https://doi.org/10.1016/0304-3975(80)90009-2) for the classical directed linkage context.

There is a useful sufficient certificate. Assign nonnegative weights # Testing whether two repairs can occur in the same cycle packing

**Status:** completed exact matching test for a fixed-path suppression certificate. This concerns arbitrary cycle packings as witnesses, not the size of a maximum packing. Direct self-audit; no independent review, formalization, priority claim, or resolution of the named conjecture.

In a candidate reduced graph $`J`$ let $`F`$ be a set of prescribed arcs with distinct tails and distinct heads. Real loops, when present, count as cycles. In addition put an *idle loop* at every vertex, meaning that the vertex is omitted from the packing; an idle loop is not a prescribed arc. For a set $`A`$ of tails write $`\partial^+(A)=N_J^+(A)\setminus A`$ for its exterior out-neighbors. Let $`R,T`$ respectively be the prescribed tails and heads, with $`q=|R|=|T|`$.

**Exact criterion.** There is a directed cycle packing containing all arcs of $`F`$ if and only if for every nonempty set $`A`$ disjoint from $`R`$,
```math
|T\cap(A\cup\partial^+(A))|\le|\partial^+(A)|.
```
In fact a packing containing $`F`$ can be extended by idle loops to a perfect matching of the tail and head copies. Conversely a perfect matching that includes $`F`$ becomes a packing when its idle loops are dropped. If a diagonal is both a real and an idle loop, preserve the real label whenever it is prescribed; either choice on an unprescribed diagonal is admissible. The remaining matching after pinning $`F`$ is a balanced graph with rows $`R`$ and columns $`T`$ deleted. The original neighborhood of $`A`$ under idle loops is exactly $`A\cup\partial^+(A)`$; substituting in Hall's inequality proves the formula. When that neighborhood is all vertices, Hall holds since $`|A|\le |V(J)|-q`$.

If $`J`$ is strongly $`q`$-connected, every $`q`$ arcs with distinct tails and heads can occur together in some packing. For any relevant $`A`$ with proper original neighborhood, removing $`\partial^+(A)`$ leaves $`A`$ and the nonempty complement of $`A\cup\partial^+(A)`$ without any arc from the former to the latter, so the boundary size is at least $`q`$. The exact criterion follows. Here strong $`q`$-connectivity means remaining strong after deleting fewer than $`q`$ vertices, for a graph of order at least $`q+1`$.

In a strong graph, two distinct-tail/distinct-head arcs cannot occur together **exactly** when there is a nonempty $`A`$ avoiding their tails, with a proper neighborhood after idle loops, such that $`|\partial^+(A)|=1`$ and both prescribed heads lie in $`A\cup\partial^+(A)`$. The boundary cannot be empty for a nonempty proper $`A`$; a failure with two deleted columns therefore uses all the specified heads and a boundary of size one. As a sharp example, join two bidirected cliques at a single vertex $`g`$. The arcs $`a\to g`$ and $`g\to b`$ with $`a,b`$ in different cliques cannot occur together: any cycle containing both would require a path from $`b`$ to $`a`$ avoiding $`g`$. Each arc occurs separately in a digon.

## Use for overlapping lifted paths

In the [fixed-path suppression rule](https://github.com/1337isnot1337/solved-conjectures/blob/060cde1ffd8d2eb537a253336e5c9c67c4878813/research/bermond-thomassen-shared-head-suppression.md), choose for each artificial arc a lift whose interior is in the deleted set. For any two lifts with intersecting interiors, it suffices to verify that their artificial arcs cannot occur together in any reduced packing. Equal tails or equal heads cause this automatically. Otherwise apply the exact Hall test to that pair. If all intersecting pairs are forbidden, the lifts used by any packing are internally disjoint, so the earlier suppression conclusion follows. One can certify this in polynomial time given the paths, by one bipartite matching per intersecting pair with distinct ports. It does not find the paths in the first place.

The connectivity result also gives a precise boundary to this improvement: when the reduced graph is 2-strong, no intersecting pair with distinct ports can be certified safe merely by checking that it never occurs in any packing. One must change the assigned paths or use information about packings of the particular desired size. No claim is made that lifting is impossible by some other route.

w`$ to reduced vertices. Let # Testing whether two repairs can occur in the same cycle packing

**Status:** completed exact matching test for a fixed-path suppression certificate. This concerns arbitrary cycle packings as witnesses, not the size of a maximum packing. Direct self-audit; no independent review, formalization, priority claim, or resolution of the named conjecture.

In a candidate reduced graph $`J`$ let $`F`$ be a set of prescribed arcs with distinct tails and distinct heads. Real loops, when present, count as cycles. In addition put an *idle loop* at every vertex, meaning that the vertex is omitted from the packing; an idle loop is not a prescribed arc. For a set $`A`$ of tails write $`\partial^+(A)=N_J^+(A)\setminus A`$ for its exterior out-neighbors. Let $`R,T`$ respectively be the prescribed tails and heads, with $`q=|R|=|T|`$.

**Exact criterion.** There is a directed cycle packing containing all arcs of $`F`$ if and only if for every nonempty set $`A`$ disjoint from $`R`$,
```math
|T\cap(A\cup\partial^+(A))|\le|\partial^+(A)|.
```
In fact a packing containing $`F`$ can be extended by idle loops to a perfect matching of the tail and head copies. Conversely a perfect matching that includes $`F`$ becomes a packing when its idle loops are dropped. If a diagonal is both a real and an idle loop, preserve the real label whenever it is prescribed; either choice on an unprescribed diagonal is admissible. The remaining matching after pinning $`F`$ is a balanced graph with rows $`R`$ and columns $`T`$ deleted. The original neighborhood of $`A`$ under idle loops is exactly $`A\cup\partial^+(A)`$; substituting in Hall's inequality proves the formula. When that neighborhood is all vertices, Hall holds since $`|A|\le |V(J)|-q`$.

If $`J`$ is strongly $`q`$-connected, every $`q`$ arcs with distinct tails and heads can occur together in some packing. For any relevant $`A`$ with proper original neighborhood, removing $`\partial^+(A)`$ leaves $`A`$ and the nonempty complement of $`A\cup\partial^+(A)`$ without any arc from the former to the latter, so the boundary size is at least $`q`$. The exact criterion follows. Here strong $`q`$-connectivity means remaining strong after deleting fewer than $`q`$ vertices, for a graph of order at least $`q+1`$.

In a strong graph, two distinct-tail/distinct-head arcs cannot occur together **exactly** when there is a nonempty $`A`$ avoiding their tails, with a proper neighborhood after idle loops, such that $`|\partial^+(A)|=1`$ and both prescribed heads lie in $`A\cup\partial^+(A)`$. The boundary cannot be empty for a nonempty proper $`A`$; a failure with two deleted columns therefore uses all the specified heads and a boundary of size one. As a sharp example, join two bidirected cliques at a single vertex $`g`$. The arcs $`a\to g`$ and $`g\to b`$ with $`a,b`$ in different cliques cannot occur together: any cycle containing both would require a path from $`b`$ to $`a`$ avoiding $`g`$. Each arc occurs separately in a digon.

## Use for overlapping lifted paths

In the [fixed-path suppression rule](https://github.com/1337isnot1337/solved-conjectures/blob/060cde1ffd8d2eb537a253336e5c9c67c4878813/research/bermond-thomassen-shared-head-suppression.md), choose for each artificial arc a lift whose interior is in the deleted set. For any two lifts with intersecting interiors, it suffices to verify that their artificial arcs cannot occur together in any reduced packing. Equal tails or equal heads cause this automatically. Otherwise apply the exact Hall test to that pair. If all intersecting pairs are forbidden, the lifts used by any packing are internally disjoint, so the earlier suppression conclusion follows. One can certify this in polynomial time given the paths, by one bipartite matching per intersecting pair with distinct ports. It does not find the paths in the first place.

The connectivity result also gives a precise boundary to this improvement: when the reduced graph is 2-strong, no intersecting pair with distinct ports can be certified safe merely by checking that it never occurs in any packing. One must change the assigned paths or use information about packings of the particular desired size. No claim is made that lifting is impossible by some other route.

c_e`$ and # Testing whether two repairs can occur in the same cycle packing

**Status:** completed exact matching test for a fixed-path suppression certificate. This concerns arbitrary cycle packings as witnesses, not the size of a maximum packing. Direct self-audit; no independent review, formalization, priority claim, or resolution of the named conjecture.

In a candidate reduced graph $`J`$ let $`F`$ be a set of prescribed arcs with distinct tails and distinct heads. Real loops, when present, count as cycles. In addition put an *idle loop* at every vertex, meaning that the vertex is omitted from the packing; an idle loop is not a prescribed arc. For a set $`A`$ of tails write $`\partial^+(A)=N_J^+(A)\setminus A`$ for its exterior out-neighbors. Let $`R,T`$ respectively be the prescribed tails and heads, with $`q=|R|=|T|`$.

**Exact criterion.** There is a directed cycle packing containing all arcs of $`F`$ if and only if for every nonempty set $`A`$ disjoint from $`R`$,
```math
|T\cap(A\cup\partial^+(A))|\le|\partial^+(A)|.
```
In fact a packing containing $`F`$ can be extended by idle loops to a perfect matching of the tail and head copies. Conversely a perfect matching that includes $`F`$ becomes a packing when its idle loops are dropped. If a diagonal is both a real and an idle loop, preserve the real label whenever it is prescribed; either choice on an unprescribed diagonal is admissible. The remaining matching after pinning $`F`$ is a balanced graph with rows $`R`$ and columns $`T`$ deleted. The original neighborhood of $`A`$ under idle loops is exactly $`A\cup\partial^+(A)`$; substituting in Hall's inequality proves the formula. When that neighborhood is all vertices, Hall holds since $`|A|\le |V(J)|-q`$.

If $`J`$ is strongly $`q`$-connected, every $`q`$ arcs with distinct tails and heads can occur together in some packing. For any relevant $`A`$ with proper original neighborhood, removing $`\partial^+(A)`$ leaves $`A`$ and the nonempty complement of $`A\cup\partial^+(A)`$ without any arc from the former to the latter, so the boundary size is at least $`q`$. The exact criterion follows. Here strong $`q`$-connectivity means remaining strong after deleting fewer than $`q`$ vertices, for a graph of order at least $`q+1`$.

In a strong graph, two distinct-tail/distinct-head arcs cannot occur together **exactly** when there is a nonempty $`A`$ avoiding their tails, with a proper neighborhood after idle loops, such that $`|\partial^+(A)|=1`$ and both prescribed heads lie in $`A\cup\partial^+(A)`$. The boundary cannot be empty for a nonempty proper $`A`$; a failure with two deleted columns therefore uses all the specified heads and a boundary of size one. As a sharp example, join two bidirected cliques at a single vertex $`g`$. The arcs $`a\to g`$ and $`g\to b`$ with $`a,b`$ in different cliques cannot occur together: any cycle containing both would require a path from $`b`$ to $`a`$ avoiding $`g`$. Each arc occurs separately in a digon.

## Use for overlapping lifted paths

In the [fixed-path suppression rule](https://github.com/1337isnot1337/solved-conjectures/blob/060cde1ffd8d2eb537a253336e5c9c67c4878813/research/bermond-thomassen-shared-head-suppression.md), choose for each artificial arc a lift whose interior is in the deleted set. For any two lifts with intersecting interiors, it suffices to verify that their artificial arcs cannot occur together in any reduced packing. Equal tails or equal heads cause this automatically. Otherwise apply the exact Hall test to that pair. If all intersecting pairs are forbidden, the lifts used by any packing are internally disjoint, so the earlier suppression conclusion follows. One can certify this in polynomial time given the paths, by one bipartite matching per intersecting pair with distinct ports. It does not find the paths in the first place.

The connectivity result also gives a precise boundary to this improvement: when the reduced graph is 2-strong, no intersecting pair with distinct ports can be certified safe merely by checking that it never occurs in any packing. One must change the assigned paths or use information about packings of the particular desired size. No claim is made that lifting is impossible by some other route.

c_f`$ be the minimum respective return-path weights, counting endpoints. If one path does not exist, the arcs cannot be on disjoint cycles. Otherwise, when
```math
c_e+c_f\gt\sum_v w_v,
```
the two paths cannot be vertex-disjoint. The minima are ordinary vertex-weighted shortest-path distances, with endpoints counted once. This includes a common mandatory bottleneck vertex (put weight one there), and shared separator sets that both paths would consume in total beyond their capacity.

The weighted certificate is also exact for ruling out a *fractional* linkage of one unit of each return class with vertex capacity one. For each class form the convex hull of vertex-incidence vectors of its simple paths. A fractional linkage exists exactly when some point of the Minkowski sum of the two hulls is coordinatewise at most one. If not, the compact sum and the closed lower orthant are strictly separated. A separating normal can be chosen nonnegative, because otherwise its supremum on the lower orthant is infinite; its minimum on the sum is # Testing whether two repairs can occur in the same cycle packing

**Status:** completed exact matching test for a fixed-path suppression certificate. This concerns arbitrary cycle packings as witnesses, not the size of a maximum packing. Direct self-audit; no independent review, formalization, priority claim, or resolution of the named conjecture.

In a candidate reduced graph $`J`$ let $`F`$ be a set of prescribed arcs with distinct tails and distinct heads. Real loops, when present, count as cycles. In addition put an *idle loop* at every vertex, meaning that the vertex is omitted from the packing; an idle loop is not a prescribed arc. For a set $`A`$ of tails write $`\partial^+(A)=N_J^+(A)\setminus A`$ for its exterior out-neighbors. Let $`R,T`$ respectively be the prescribed tails and heads, with $`q=|R|=|T|`$.

**Exact criterion.** There is a directed cycle packing containing all arcs of $`F`$ if and only if for every nonempty set $`A`$ disjoint from $`R`$,
```math
|T\cap(A\cup\partial^+(A))|\le|\partial^+(A)|.
```
In fact a packing containing $`F`$ can be extended by idle loops to a perfect matching of the tail and head copies. Conversely a perfect matching that includes $`F`$ becomes a packing when its idle loops are dropped. If a diagonal is both a real and an idle loop, preserve the real label whenever it is prescribed; either choice on an unprescribed diagonal is admissible. The remaining matching after pinning $`F`$ is a balanced graph with rows $`R`$ and columns $`T`$ deleted. The original neighborhood of $`A`$ under idle loops is exactly $`A\cup\partial^+(A)`$; substituting in Hall's inequality proves the formula. When that neighborhood is all vertices, Hall holds since $`|A|\le |V(J)|-q`$.

If $`J`$ is strongly $`q`$-connected, every $`q`$ arcs with distinct tails and heads can occur together in some packing. For any relevant $`A`$ with proper original neighborhood, removing $`\partial^+(A)`$ leaves $`A`$ and the nonempty complement of $`A\cup\partial^+(A)`$ without any arc from the former to the latter, so the boundary size is at least $`q`$. The exact criterion follows. Here strong $`q`$-connectivity means remaining strong after deleting fewer than $`q`$ vertices, for a graph of order at least $`q+1`$.

In a strong graph, two distinct-tail/distinct-head arcs cannot occur together **exactly** when there is a nonempty $`A`$ avoiding their tails, with a proper neighborhood after idle loops, such that $`|\partial^+(A)|=1`$ and both prescribed heads lie in $`A\cup\partial^+(A)`$. The boundary cannot be empty for a nonempty proper $`A`$; a failure with two deleted columns therefore uses all the specified heads and a boundary of size one. As a sharp example, join two bidirected cliques at a single vertex $`g`$. The arcs $`a\to g`$ and $`g\to b`$ with $`a,b`$ in different cliques cannot occur together: any cycle containing both would require a path from $`b`$ to $`a`$ avoiding $`g`$. Each arc occurs separately in a digon.

## Use for overlapping lifted paths

In the [fixed-path suppression rule](https://github.com/1337isnot1337/solved-conjectures/blob/060cde1ffd8d2eb537a253336e5c9c67c4878813/research/bermond-thomassen-shared-head-suppression.md), choose for each artificial arc a lift whose interior is in the deleted set. For any two lifts with intersecting interiors, it suffices to verify that their artificial arcs cannot occur together in any reduced packing. Equal tails or equal heads cause this automatically. Otherwise apply the exact Hall test to that pair. If all intersecting pairs are forbidden, the lifts used by any packing are internally disjoint, so the earlier suppression conclusion follows. One can certify this in polynomial time given the paths, by one bipartite matching per intersecting pair with distinct ports. It does not find the paths in the first place.

The connectivity result also gives a precise boundary to this improvement: when the reduced graph is 2-strong, no intersecting pair with distinct ports can be certified safe merely by checking that it never occurs in any packing. One must change the assigned paths or use information about packings of the particular desired size. No claim is made that lifting is impossible by some other route.

c_e+c_f`$ and its supremum on the orthant is # Testing whether two repairs can occur in the same cycle packing

**Status:** completed exact matching test for a fixed-path suppression certificate. This concerns arbitrary cycle packings as witnesses, not the size of a maximum packing. Direct self-audit; no independent review, formalization, priority claim, or resolution of the named conjecture.

In a candidate reduced graph $`J`$ let $`F`$ be a set of prescribed arcs with distinct tails and distinct heads. Real loops, when present, count as cycles. In addition put an *idle loop* at every vertex, meaning that the vertex is omitted from the packing; an idle loop is not a prescribed arc. For a set $`A`$ of tails write $`\partial^+(A)=N_J^+(A)\setminus A`$ for its exterior out-neighbors. Let $`R,T`$ respectively be the prescribed tails and heads, with $`q=|R|=|T|`$.

**Exact criterion.** There is a directed cycle packing containing all arcs of $`F`$ if and only if for every nonempty set $`A`$ disjoint from $`R`$,
```math
|T\cap(A\cup\partial^+(A))|\le|\partial^+(A)|.
```
In fact a packing containing $`F`$ can be extended by idle loops to a perfect matching of the tail and head copies. Conversely a perfect matching that includes $`F`$ becomes a packing when its idle loops are dropped. If a diagonal is both a real and an idle loop, preserve the real label whenever it is prescribed; either choice on an unprescribed diagonal is admissible. The remaining matching after pinning $`F`$ is a balanced graph with rows $`R`$ and columns $`T`$ deleted. The original neighborhood of $`A`$ under idle loops is exactly $`A\cup\partial^+(A)`$; substituting in Hall's inequality proves the formula. When that neighborhood is all vertices, Hall holds since $`|A|\le |V(J)|-q`$.

If $`J`$ is strongly $`q`$-connected, every $`q`$ arcs with distinct tails and heads can occur together in some packing. For any relevant $`A`$ with proper original neighborhood, removing $`\partial^+(A)`$ leaves $`A`$ and the nonempty complement of $`A\cup\partial^+(A)`$ without any arc from the former to the latter, so the boundary size is at least $`q`$. The exact criterion follows. Here strong $`q`$-connectivity means remaining strong after deleting fewer than $`q`$ vertices, for a graph of order at least $`q+1`$.

In a strong graph, two distinct-tail/distinct-head arcs cannot occur together **exactly** when there is a nonempty $`A`$ avoiding their tails, with a proper neighborhood after idle loops, such that $`|\partial^+(A)|=1`$ and both prescribed heads lie in $`A\cup\partial^+(A)`$. The boundary cannot be empty for a nonempty proper $`A`$; a failure with two deleted columns therefore uses all the specified heads and a boundary of size one. As a sharp example, join two bidirected cliques at a single vertex $`g`$. The arcs $`a\to g`$ and $`g\to b`$ with $`a,b`$ in different cliques cannot occur together: any cycle containing both would require a path from $`b`$ to $`a`$ avoiding $`g`$. Each arc occurs separately in a digon.

## Use for overlapping lifted paths

In the [fixed-path suppression rule](https://github.com/1337isnot1337/solved-conjectures/blob/060cde1ffd8d2eb537a253336e5c9c67c4878813/research/bermond-thomassen-shared-head-suppression.md), choose for each artificial arc a lift whose interior is in the deleted set. For any two lifts with intersecting interiors, it suffices to verify that their artificial arcs cannot occur together in any reduced packing. Equal tails or equal heads cause this automatically. Otherwise apply the exact Hall test to that pair. If all intersecting pairs are forbidden, the lifts used by any packing are internally disjoint, so the earlier suppression conclusion follows. One can certify this in polynomial time given the paths, by one bipartite matching per intersecting pair with distinct ports. It does not find the paths in the first place.

The connectivity result also gives a precise boundary to this improvement: when the reduced graph is 2-strong, no intersecting pair with distinct ports can be certified safe merely by checking that it never occurs in any packing. One must change the assigned paths or use information about packings of the particular desired size. No claim is made that lifting is impossible by some other route.

\sum_v w_v`$. This proves the exact fractional alternative. Failure of this weighted test does not establish an integral linkage.

This gives a genuine improvement even when the reduced graph is 2-strong. Take the cyclic tournament on residues modulo five with steps 1 and 2. It is 2-strong: deleting 0 leaves the directed cycle # Testing whether two repairs can occur in the same cycle packing

**Status:** completed exact matching test for a fixed-path suppression certificate. This concerns arbitrary cycle packings as witnesses, not the size of a maximum packing. Direct self-audit; no independent review, formalization, priority claim, or resolution of the named conjecture.

In a candidate reduced graph $`J`$ let $`F`$ be a set of prescribed arcs with distinct tails and distinct heads. Real loops, when present, count as cycles. In addition put an *idle loop* at every vertex, meaning that the vertex is omitted from the packing; an idle loop is not a prescribed arc. For a set $`A`$ of tails write $`\partial^+(A)=N_J^+(A)\setminus A`$ for its exterior out-neighbors. Let $`R,T`$ respectively be the prescribed tails and heads, with $`q=|R|=|T|`$.

**Exact criterion.** There is a directed cycle packing containing all arcs of $`F`$ if and only if for every nonempty set $`A`$ disjoint from $`R`$,
```math
|T\cap(A\cup\partial^+(A))|\le|\partial^+(A)|.
```
In fact a packing containing $`F`$ can be extended by idle loops to a perfect matching of the tail and head copies. Conversely a perfect matching that includes $`F`$ becomes a packing when its idle loops are dropped. If a diagonal is both a real and an idle loop, preserve the real label whenever it is prescribed; either choice on an unprescribed diagonal is admissible. The remaining matching after pinning $`F`$ is a balanced graph with rows $`R`$ and columns $`T`$ deleted. The original neighborhood of $`A`$ under idle loops is exactly $`A\cup\partial^+(A)`$; substituting in Hall's inequality proves the formula. When that neighborhood is all vertices, Hall holds since $`|A|\le |V(J)|-q`$.

If $`J`$ is strongly $`q`$-connected, every $`q`$ arcs with distinct tails and heads can occur together in some packing. For any relevant $`A`$ with proper original neighborhood, removing $`\partial^+(A)`$ leaves $`A`$ and the nonempty complement of $`A\cup\partial^+(A)`$ without any arc from the former to the latter, so the boundary size is at least $`q`$. The exact criterion follows. Here strong $`q`$-connectivity means remaining strong after deleting fewer than $`q`$ vertices, for a graph of order at least $`q+1`$.

In a strong graph, two distinct-tail/distinct-head arcs cannot occur together **exactly** when there is a nonempty $`A`$ avoiding their tails, with a proper neighborhood after idle loops, such that $`|\partial^+(A)|=1`$ and both prescribed heads lie in $`A\cup\partial^+(A)`$. The boundary cannot be empty for a nonempty proper $`A`$; a failure with two deleted columns therefore uses all the specified heads and a boundary of size one. As a sharp example, join two bidirected cliques at a single vertex $`g`$. The arcs $`a\to g`$ and $`g\to b`$ with $`a,b`$ in different cliques cannot occur together: any cycle containing both would require a path from $`b`$ to $`a`$ avoiding $`g`$. Each arc occurs separately in a digon.

## Use for overlapping lifted paths

In the [fixed-path suppression rule](https://github.com/1337isnot1337/solved-conjectures/blob/060cde1ffd8d2eb537a253336e5c9c67c4878813/research/bermond-thomassen-shared-head-suppression.md), choose for each artificial arc a lift whose interior is in the deleted set. For any two lifts with intersecting interiors, it suffices to verify that their artificial arcs cannot occur together in any reduced packing. Equal tails or equal heads cause this automatically. Otherwise apply the exact Hall test to that pair. If all intersecting pairs are forbidden, the lifts used by any packing are internally disjoint, so the earlier suppression conclusion follows. One can certify this in polynomial time given the paths, by one bipartite matching per intersecting pair with distinct ports. It does not find the paths in the first place.

The connectivity result also gives a precise boundary to this improvement: when the reduced graph is 2-strong, no intersecting pair with distinct ports can be certified safe merely by checking that it never occurs in any packing. One must change the assigned paths or use information about packings of the particular desired size. No claim is made that lifting is impossible by some other route.

1,2,3,4,1`$, and rotation handles every other deletion. The arcs # Testing whether two repairs can occur in the same cycle packing

**Status:** completed exact matching test for a fixed-path suppression certificate. This concerns arbitrary cycle packings as witnesses, not the size of a maximum packing. Direct self-audit; no independent review, formalization, priority claim, or resolution of the named conjecture.

In a candidate reduced graph $`J`$ let $`F`$ be a set of prescribed arcs with distinct tails and distinct heads. Real loops, when present, count as cycles. In addition put an *idle loop* at every vertex, meaning that the vertex is omitted from the packing; an idle loop is not a prescribed arc. For a set $`A`$ of tails write $`\partial^+(A)=N_J^+(A)\setminus A`$ for its exterior out-neighbors. Let $`R,T`$ respectively be the prescribed tails and heads, with $`q=|R|=|T|`$.

**Exact criterion.** There is a directed cycle packing containing all arcs of $`F`$ if and only if for every nonempty set $`A`$ disjoint from $`R`$,
```math
|T\cap(A\cup\partial^+(A))|\le|\partial^+(A)|.
```
In fact a packing containing $`F`$ can be extended by idle loops to a perfect matching of the tail and head copies. Conversely a perfect matching that includes $`F`$ becomes a packing when its idle loops are dropped. If a diagonal is both a real and an idle loop, preserve the real label whenever it is prescribed; either choice on an unprescribed diagonal is admissible. The remaining matching after pinning $`F`$ is a balanced graph with rows $`R`$ and columns $`T`$ deleted. The original neighborhood of $`A`$ under idle loops is exactly $`A\cup\partial^+(A)`$; substituting in Hall's inequality proves the formula. When that neighborhood is all vertices, Hall holds since $`|A|\le |V(J)|-q`$.

If $`J`$ is strongly $`q`$-connected, every $`q`$ arcs with distinct tails and heads can occur together in some packing. For any relevant $`A`$ with proper original neighborhood, removing $`\partial^+(A)`$ leaves $`A`$ and the nonempty complement of $`A\cup\partial^+(A)`$ without any arc from the former to the latter, so the boundary size is at least $`q`$. The exact criterion follows. Here strong $`q`$-connectivity means remaining strong after deleting fewer than $`q`$ vertices, for a graph of order at least $`q+1`$.

In a strong graph, two distinct-tail/distinct-head arcs cannot occur together **exactly** when there is a nonempty $`A`$ avoiding their tails, with a proper neighborhood after idle loops, such that $`|\partial^+(A)|=1`$ and both prescribed heads lie in $`A\cup\partial^+(A)`$. The boundary cannot be empty for a nonempty proper $`A`$; a failure with two deleted columns therefore uses all the specified heads and a boundary of size one. As a sharp example, join two bidirected cliques at a single vertex $`g`$. The arcs $`a\to g`$ and $`g\to b`$ with $`a,b`$ in different cliques cannot occur together: any cycle containing both would require a path from $`b`$ to $`a`$ avoiding $`g`$. Each arc occurs separately in a digon.

## Use for overlapping lifted paths

In the [fixed-path suppression rule](https://github.com/1337isnot1337/solved-conjectures/blob/060cde1ffd8d2eb537a253336e5c9c67c4878813/research/bermond-thomassen-shared-head-suppression.md), choose for each artificial arc a lift whose interior is in the deleted set. For any two lifts with intersecting interiors, it suffices to verify that their artificial arcs cannot occur together in any reduced packing. Equal tails or equal heads cause this automatically. Otherwise apply the exact Hall test to that pair. If all intersecting pairs are forbidden, the lifts used by any packing are internally disjoint, so the earlier suppression conclusion follows. One can certify this in polynomial time given the paths, by one bipartite matching per intersecting pair with distinct ports. It does not find the paths in the first place.

The connectivity result also gives a precise boundary to this improvement: when the reduced graph is 2-strong, no intersecting pair with distinct ports can be certified safe merely by checking that it never occurs in any packing. One must change the assigned paths or use information about packings of the particular desired size. No claim is made that lifting is impossible by some other route.

0\to1`$ and # Testing whether two repairs can occur in the same cycle packing

**Status:** completed exact matching test for a fixed-path suppression certificate. This concerns arbitrary cycle packings as witnesses, not the size of a maximum packing. Direct self-audit; no independent review, formalization, priority claim, or resolution of the named conjecture.

In a candidate reduced graph $`J`$ let $`F`$ be a set of prescribed arcs with distinct tails and distinct heads. Real loops, when present, count as cycles. In addition put an *idle loop* at every vertex, meaning that the vertex is omitted from the packing; an idle loop is not a prescribed arc. For a set $`A`$ of tails write $`\partial^+(A)=N_J^+(A)\setminus A`$ for its exterior out-neighbors. Let $`R,T`$ respectively be the prescribed tails and heads, with $`q=|R|=|T|`$.

**Exact criterion.** There is a directed cycle packing containing all arcs of $`F`$ if and only if for every nonempty set $`A`$ disjoint from $`R`$,
```math
|T\cap(A\cup\partial^+(A))|\le|\partial^+(A)|.
```
In fact a packing containing $`F`$ can be extended by idle loops to a perfect matching of the tail and head copies. Conversely a perfect matching that includes $`F`$ becomes a packing when its idle loops are dropped. If a diagonal is both a real and an idle loop, preserve the real label whenever it is prescribed; either choice on an unprescribed diagonal is admissible. The remaining matching after pinning $`F`$ is a balanced graph with rows $`R`$ and columns $`T`$ deleted. The original neighborhood of $`A`$ under idle loops is exactly $`A\cup\partial^+(A)`$; substituting in Hall's inequality proves the formula. When that neighborhood is all vertices, Hall holds since $`|A|\le |V(J)|-q`$.

If $`J`$ is strongly $`q`$-connected, every $`q`$ arcs with distinct tails and heads can occur together in some packing. For any relevant $`A`$ with proper original neighborhood, removing $`\partial^+(A)`$ leaves $`A`$ and the nonempty complement of $`A\cup\partial^+(A)`$ without any arc from the former to the latter, so the boundary size is at least $`q`$. The exact criterion follows. Here strong $`q`$-connectivity means remaining strong after deleting fewer than $`q`$ vertices, for a graph of order at least $`q+1`$.

In a strong graph, two distinct-tail/distinct-head arcs cannot occur together **exactly** when there is a nonempty $`A`$ avoiding their tails, with a proper neighborhood after idle loops, such that $`|\partial^+(A)|=1`$ and both prescribed heads lie in $`A\cup\partial^+(A)`$. The boundary cannot be empty for a nonempty proper $`A`$; a failure with two deleted columns therefore uses all the specified heads and a boundary of size one. As a sharp example, join two bidirected cliques at a single vertex $`g`$. The arcs $`a\to g`$ and $`g\to b`$ with $`a,b`$ in different cliques cannot occur together: any cycle containing both would require a path from $`b`$ to $`a`$ avoiding $`g`$. Each arc occurs separately in a digon.

## Use for overlapping lifted paths

In the [fixed-path suppression rule](https://github.com/1337isnot1337/solved-conjectures/blob/060cde1ffd8d2eb537a253336e5c9c67c4878813/research/bermond-thomassen-shared-head-suppression.md), choose for each artificial arc a lift whose interior is in the deleted set. For any two lifts with intersecting interiors, it suffices to verify that their artificial arcs cannot occur together in any reduced packing. Equal tails or equal heads cause this automatically. Otherwise apply the exact Hall test to that pair. If all intersecting pairs are forbidden, the lifts used by any packing are internally disjoint, so the earlier suppression conclusion follows. One can certify this in polynomial time given the paths, by one bipartite matching per intersecting pair with distinct ports. It does not find the paths in the first place.

The connectivity result also gives a precise boundary to this improvement: when the reduced graph is 2-strong, no intersecting pair with distinct ports can be certified safe merely by checking that it never occurs in any packing. One must change the assigned paths or use information about packings of the particular desired size. No claim is made that lifting is impossible by some other route.

2\to3`$ occur together on a Hamilton cycle and have distinct endpoints, so neither the split-port nor the idle matching test excludes co-occurrence. But two distinct cycles cannot fit because each uses at least three vertices. Their fixed lifts may therefore share an interior vertex. For instance subdivide exactly those two arcs through a single shared vertex. Minimum out-degree is still two and the lift test is valid. This example demonstrates the certificate difference, not a counterexample to Bermond–Thomassen.

Attribution: Hall's theorem and the use of diagonal slots in the split incidence graph are standard. The connection between matching extension and directed connectivity is treated by [Zhang and Lou](https://arxiv.org/abs/1011.4359); the earlier [pinning theorem](https://github.com/1337isnot1337/solved-conjectures/blob/58e296320060cb01b972252fbf86afa714f0cfe6/results/bermond-thomassen-digons/FACTOR-PINNING.md) concerns spanning factors *without* idle loops. The additional point here is the exact fixed-lift compatibility test and its 2-strong limitation. Direct audit checked the full-neighborhood case, both interpretations of diagonals, and that pairwise interior disjointness is enough for simultaneous lifting.
