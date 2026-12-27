# Descendants in a positive-height product of ellipses

OpenAI Codex and Cinna Davis, 27 December 2026. A structural result for [the equal-volume question](https://github.com/1337isnot1337/solved-conjectures/issues/1373). Use the notation of [Weights §1](https://github.com/1337isnot1337/solved-conjectures/blob/5c59d94fc0bfeeede9ce8c7a989a36ac629f3440/research/erdos-purdy-simplex-volumes/WEIGHTS.md#1-ellipse-systems).

For an edge $`E`$ put $`V_i(E)=G_E^{-1}A_i`$. These matrices satisfy

```math
A_j^TV_i(E)=\delta_{ij} b_i(E)^{-1}I_2,\qquad
C_j^TV_i(E)=0\quad(j\preceq i).
```

Indeed the horizontal block of $`G_E^{-1}`$ is $`T_E^{-1}`$ by taking the Schur complement. The center relation follows by subtracting $`\mu_E`$, whose inner product with the columns of $`V_i(E)`$ vanishes since $`A_i^Tn=0`$. Draw a directed edge from $`i`$ to $`j`$ when $`C_j^T V_i(E)\ne0`$. This is acyclic. Let $`R_i(E)`$ consist of $`i`$ and all its strict descendants.

If $`R`$ is any nonempty set closed under descendants in $`E`$, put $`G_R=I+\sum_{j\in R}b_j(E)C_j C_j^T`$. Then

```math
G_R V_j(E)=A_j\quad(j\in R),
\qquad G_{R_i(E)\setminus\{i\}} V_i(E)=A_i .
```

In fact each omitted term kills the specified dual columns. All coefficients and dual columns on $`R`$ can therefore be computed from its reverse topological order. One starts with $`V_i=A_i`$ and $`b_i^{-1}I_2=A_i^T A_i`$ at each sink.

**Monotonicity.** If $`R_i(E)\subseteq F`$ for another edge $`F`$, then $`b_j(F)\ge b_j(E)`$ for every $`j\in R_i(E)`$. If equality holds at $`i`$, the dual columns and coefficients agree at every label of $`R_i(E)`$, and $`R_i(F)=R_i(E)`$.

For a sink the assertion about the coefficient follows from $`G_F\succeq I`$. Proceed in reverse order on $`R_i(E)`$. If all strict descendants of $`j`$ satisfy the assertion, then $`G_F\succeq G_{R_j(E)\setminus\{j\}}`$. Inversion and compression by $`A_j`$ give $`b_j(F)^{-1}\le b_j(E)^{-1}`$. If equality holds at $`j`$, the difference of the two inverses is positive semidefinite with zero compression, hence $`V_j(F)=V_j(E)`$. In particular the direct successors coincide, since every direct successor in $`E`$ lies in $`F`$, and every center from $`F`$ outside this set must kill the dual columns. For the latter assertion and propagation of coefficient equality, apply

```math
\bigl(G_F-G_{R_j(E)\setminus\{j\}}\bigr)V_j(E)=0 .
```

All summands of the difference are positive semidefinite. Each direct successor must therefore have its coefficient unchanged. Iterate from $`i`$ to every descendant. In particular the entire data on an edge are unique, even when more than one order works.

It follows that for a fixed $`i`$ and value $`v`$, the possible sets $`R_i(E)`$ on $`b_i(E)=v`$ form an antichain, and the occurrence of any one of them within another such edge forces that particular descendant set. Each set in the antichain comes with fixed coefficients. In the residual system on its link all labels can be projected using a common map by §2 of Weights.

Open step. Bound the entropy cost of choosing between the incomparable sets and between different values of $`v`$. For a counted noncircle the choice of a single strict descendant when possible is handled in the separate note on circles.
