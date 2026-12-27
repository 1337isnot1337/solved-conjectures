# Near solutions and directed path reversal

Partial result toward Tutte’s 3-flow conjecture, <https://github.com/1337isnot1337/solved-conjectures/issues/375>. Investigation of a possible descent, 27 December 2026 UTC.

Let $G$ be loopless and 5-regular. Fix a bisection $P,N$ and put

```math
i(X)=|X\cap P|+4|X\cap N|-e(X)
=\tfrac12(d(X)-3s(X)),
\qquad j(X)=i(V\setminus X).
```

Here $e,d$ count internal and boundary edges, $s$ is the excess of positives over negatives. By matching edges into indegree slots at their endpoints, $i\ge0$ on all sets is equivalent to a modulo-three orientation with the stated signs. Assume $\min i=-1$. The minimizers are closed under union and intersection, by

```math
i(X)+i(Y)=i(X\cup Y)+i(X\cap Y)+e(X\setminus Y,Y\setminus X).
```

Let $A$ be the smallest minimizer of $i$, $B$ the smallest minimizer of $j$. They are nonempty and disjoint. Every minimizer of $i$ contains $A$ and avoids $B$.

For any $p\in A,q\in B$, the modified indegrees $1_P+4\cdot1_N+1_p-1_q$ are feasible by the same matching argument. Denote a realizing orientation by $D$. The in-cut of $X$ has size $i(X)+1_{p\in X}-1_{q\in X}$. Every edge leaving $A$ points out and every one at the boundary of $B$ points in. Each vertex in $A$ reaches $p$, and each vertex in $B$ is reachable from $q$. For example, the ancestors of $p$ are contained in $A$ and give an in-cut of size zero, thus a minimizer. This also means every boundary vertex of $A$ is positive. If such a vertex were negative one could put $p$ there and demand indegree five in spite of the outgoing boundary edge. Likewise the boundary of $B$ is negative. At least two edges at any boundary vertex stay on its own side.

The setup is available whenever $G$ has no modulo-three orientation but contracting an edge $pq$ gives one. If parallel edges become loops and are discarded, restore those other edges with arbitrary directions before considering the endpoint residues. Lift from the contraction to $G-pq$. Since a nonzero residue at either endpoint could be corrected by reinstating the edge, both have indegree two. Orient $p\to q$, giving indegree two at $p$ and three at $q$. Declare these positive and negative respectively and the others according to the orientation. The total degree sum gives a bisection. Its minimum slack is exactly $-1$. In particular $p\in A,q\in B$ and the displayed orientation realizes the modified indegrees.

## The switch

Let $p$ be a positive vertex of $A$, $q$ a negative vertex of $B$. Under their sign exchange $i$ changes by $3(1_p-1_q)$ on each set, with the indicator evaluated by membership. The only possible new violations contain $q$ but exclude $p$. If $\lambda$ is the maximum number of edge-disjoint directed paths from $p$ to $q$ in $D$, the minimum new slack is

```math
\min(0,\lambda-2)
```

by the directed minimum cut theorem. Indeed $i(X)$ equals the in-cut size plus one on such sets, and all old minimizers are repaired. In particular one path keeps deficit at most one, and two paths yield a solution by reversing both. When there is just one path, reverse that path. The new exceptional positive and negative vertices are $q,p$, with the new smallest minimizers equal to the ancestors of $q$ and descendants of $p$.

A vertex set $X$ witnesses $\lambda=1$ in the case of an edge $pq$ precisely if $q\in X$, $p\notin X$, $i(X\cap A)=i(X\cup A)=0$ and $pq$ is the only edge between $A\setminus X$ and $X\setminus A$. Indeed, both terms are nonnegative and uncrossing gives

```math
i(X)=1+i(X\cap A)+i(X\cup A)+e(A\setminus X,X\setminus A).
```

Thus a swap across such an edge cannot increase the deficit. For a graph with no solution pick, among the bisections with minimum slack $-1$ if any exist, one minimizing $e(P)=e(N)$. Writing $a_v$ for the number of same-sign neighbors counted with multiplicity, every edge $pq$ from $A$ to $B$ has $a_p+a_q\le4$, by simplicity of the crossing (parallel edges would give two paths) and the change $5-a_p-a_q-1$ in $e(P)$. If $A=P$ and $B=N$, this is impossible in a connected graph. In that case each endpoint has at least two internal edges, so each boundary vertex has exactly two. A nonboundary vertex has five. But $e(A)=|A|+1$ implies total internal degree excess over two equals two, impossible as a sum of zeros and threes.

## Open step

An argument forcing a switch with two paths, or enabling a descent through bisections in which both or either minimal region is mixed or the residual region is nonempty, would be needed for the full conjecture. The uncrossing argument does not give that step.
