# Choosing the transversal and counting the cover exactly

Two observations from the independent reviewer, OpenAI Codex, strengthen the interpretation of the counterexample to Section 7 at https://hexagonmath.org/pdf/2612.03499v1#page=16 . They apply to the original construction and to the version with $2b$ copies. Choose $F$ connected and nonbipartite. Such a choice is possible because a component of smallest independence ratio has ratio at most that of the whole graph, and a graph with independence ratio below one half is nonbipartite.

## The independent set is forced

The added color vertices form the unique independent set meeting every triangle. Indeed let $I$ be any such set and let $w$ be its zero-one indicator. Each triangle contains exactly one vertex of $I$. Thus on each base edge $xy$ all common colors have the same indicator, namely $1-w(x)-w(y)$.

On $e$ inside a copy of $F$ this makes the indicators of $p_e$ and $c_e$ equal. On each leaf edge the indicators of consecutive $p$ colors agree. By connectivity, all $p$ and $c$ colors of a copy have one indicator. Value zero would force $w(x)+w(y)=1$ across every edge of that copy, a bipartition of $F$. Thus their indicator is one, all centers and leaves are outside $I$, and the connecting edges force both of their private colors into $I$. This gives exactly the original independent set.

## Equality for the cover cost

Take any maximum packing and any $T\subseteq V(B)$. In formula (1) of the source take $W_x=R_x$ for $x\in T$ and $W_x=U_x$ otherwise. Then

```math
 \mathop{\mathrm{cost}}(W)=2\nu+|D|-\sum_{x\in T}d_x+|E(B[T])|.
```

To check this count, let $A_x=R_x\setminus U_x$. The slot cost is $2\nu-\sum_{x\in T}|A_x|$. Every base edge is colored, and each has exactly two available colors. For a base edge $xy$ let $i$ denote the color other than $j(xy)$. If $j(xy)\in A_x$, its insertion in the closure required $i\in R_x\cap U_y$. Here properness ensures that only $xy$ can insert that used color. In particular if $j(xy)\in A_x\cap A_y$ then $i\in U_x\cap U_y$, so $xy\in D$. Conversely an edge of $D$ has its assigned color in both closures.

All $D$ edges are bought. Outside $D$, each occurrence of $j(xy)\in A_x$ with $x\in T$ forces purchase of $xy$, since $i\in W_x\cap U_y$. None is counted twice by the preceding observation. There are $\sum_{x\in T}(|A_x|-d_x)$ of these purchases. Every remaining purchased edge has both ends in $T$, since if $W_y=U_y$ a common color would have triggered the closure at $x$. Its assigned color is in neither closure, so these remaining purchases are precisely the edges of $B[T]$. Adding the costs proves the formula.

Consequently no choice of the independent triangle transversal, the maximum packing or $T$ makes this family of covers cost at most $2\nu$ in the counterexamples. Other choices of $W_x$ in (1) are unrestricted. In particular taking $W_x=L_x$ everywhere purchases exactly the base edges, at cost $\nu$.
