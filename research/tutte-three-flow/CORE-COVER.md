# Joining the cores

Continue in the notation and hypotheses of the three-slot argument for <https://github.com/1337isnot1337/solved-conjectures/issues/375>. Assume there is no solution and the saturated set $Z$ has maximum size. Write $Q$ for the vertices with $r=2$. A nonempty subset $R\subseteq Q$ in one closure has a smallest set $C_R$ of value two containing it. Indeed intersections preserve this property by submodularity. Write $A_q=C_{\{q\}}$.

## A joint exchange

If $A=A_q$ and $B=A_r$ meet, $q,r$ belong to the same closure by the separation theorem. I claim that $C_{\{q,r\}}$ adds no positive vertices to $A\cup B$.

Put $S=A\cap B$, $U=A\cup B$, $C=C_{\{q,r\}}$. If $f(U)=2$ we are done. Otherwise $f(U)=3$, $f(S)=1$ and there is no edge between the two wings. Exactly as in the separation proof, choose a positive endpoint $p$ in $S$ of an edge to $A\setminus S$. The argument bounding $f(I)+f(J)-f(T)$ there shows

```math
f(Y)\ge6\qquad(\{q,r\}\subseteq Y\subseteq U,\quad p\notin Y).
```

That calculation uses only the three displayed facts about $U,S$ and the wings, together with the single-exchange lemma.

Suppose there is a positive $t\in C\setminus U$. Make $q,r$ positive and $p,t$ negative. For a set containing one of $q,r$ but neither $p,t$ the single-exchange lemma gives the required lower bound three. A set containing both $q,r$ but only one of $p,t$ also has value at least three since it omits a vertex of $C$. If $X$ contains both $q,r$ and neither of $p,t$, then $X\cup U$ misses $t$, so $f(X\cup U)\ge3=f(U)$. Consequently $f(X)\ge f(X\cap U)\ge6$. All remaining cases lose no slack. We have a new feasible choice. But $U$ now has value zero, enlarging $Z$. This proves the claim.

## A disjoint family

The vertices in $Q$ are covered by disjoint sets $C_R$ of value two such that every positive in $C_R$ lies in $A_q$ for some $q\in R$.

Start with the singleton request sets $R=\{q\}$, and repeatedly join two whose smallest sets $C_R,C_T$ intersect. Write $C=C_R$, $D=C_T$, $S=C\cap D$. If $f(C\cup D)=2$ their union is already the smallest set for $R\cup T$ and the assertion is preserved. Otherwise $f(S)=1$ and $S$ contains no requested vertex. Every negative in $S$ has all its neighbors in $W$ inside $S$. Indeed removing it from either $C$ or $D$ raises the value by at least one, requiring all its edges to stay inside that set or to go to $Z$. The set $S$ cannot consist entirely of negatives, since then $f(C\setminus S)=f(C)-f(S)=1$ despite containing $R$.

By the maintained assertion a positive in $S$ belongs to $A_q\cap A_r$ for some $q\in R,r\in T$. The joint exchange shows that $E=C_{\{q,r\}}$ exists and adds no positive vertices to $C\cup D$. The intersections $C\cap E$ and $(C\cup E)\cap D$ contain $q$ and $r$ respectively, so submodularity gives $f(C\cup E)=f(C\cup E\cup D)=2$. This last union is the smallest set containing $R\cup T$ at value two. Thus the operation is always possible, retains the assertion about positive vertices, and decreases the number of sets. It terminates in the stated family.

The disjoint family need not account for all vertices of value one. An additional argument is needed to partition the entire residual graph.
