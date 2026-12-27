# Exchanging bundles along a shortest cycle of sources

Research draft for https://github.com/1337isnot1337/solved-conjectures/issues/2451 . This addresses a special case of Davidiuk, Dementiev, Ignatiev and Sagunov, Open Question 1(a), https://arxiv.org/pdf/2601.03438#page=26 .

**Proposition.** For nonnegative additive valuations of rank at most two, every partial EFX allocation can be completed without decreasing any utility when there are at most $n+6$ goods and $n$ agents. The local argument also applies to larger inventories. It allows arbitrarily many distinct source types.

Throughout, EFX tests deletion of **every** good, including one worth zero to the observer. Receiving a weak improvement means receiving at least the old utility. Goods may change hands.

Normalize each nonzero row to have sum one. In rank at most two these normalized rows lie on a line segment in their linear span. We can write their values as $v_t=(1-t)a+tb$ for two nonnegative additive valuations and parameters $0\le t\le 1$. Rescaling preserves all within-agent comparisons. Write $v_i$ for the valuation of agent $i$ and $t_i$ for its parameter.

## Local setup

I use the path shifts and ordered reach argument of Wu and Peng, Sections 2–4, https://doi.org/10.5281/zenodo.24991541 . Here are the details needed for cycles of arbitrary length.

Among partial EFX allocations weakly improving the initial one choose $X$ maximizing the sum of utilities, breaking ties by the number of goods assigned. Write $U_i=v_i(X_i)$. Suppose $g$ is unused. Every agent holds at least one good, since assigning $g$ to an empty bundle cannot violate any deletion test. Freeze the bundles of zero-row agents at this point. They make no demands, and the other agents' old deletion inequalities towards those bundles persist under weak improvements. If all rows vanish, distributing every good is immediate.

Among the active agents draw $i\to j$ if $v_i(X_j)>U_i$. A directed cycle would give a strict improvement by handing each member the next bundle, so this graph is acyclic. Every vertex is reachable from a source, meaning a vertex with no incoming edge. Reachability includes paths of length zero.

A bundle is envied if some agent values it strictly above her old utility. A minimal envied bundle has no envied proper subset. Its champions are the agents who strictly prefer it to their old bundles. Along disjoint directed paths from different sources, give each nonterminal member the next bundle and each terminal member a minimal envied bundle that it champions. The new bundles must be disjoint and use only the freed source bundles and unused goods. Then every participant strictly improves, and every deletion of a comparison bundle stays below or at the observer's old utility. Thus no such system of paths can exist.

In particular $`\{g\}`$ is unenvied. For every source $s$, some proper subset of $`X_s\cup\{g\}`$ is envied, or we could assign $g$ to $s$. Choose a minimal envied subset $Z_s$ there. As $X_s$ is unenvied we have

```math
X_s=K_s\sqcup D_s,\qquad Z_s=K_s\sqcup\{g\},\qquad K_s,D_s\ne\varnothing .
```

No champion of $Z_s$ is reachable from $s$, by the one-path shift. Write $R_s$ for the set reachable from $s$. Draw a second directed graph with just the sources as vertices. Put an arc from $s$ to $r$ if some champion of $Z_s$ belongs to $R_r$. This graph has no loops and has positive outdegree at each vertex.

Choose a shortest directed cycle and retain its cyclic order. For a cycle vertex $s$, choose a champion $c_s$ of $Z_s$ reachable from its successor. No **other** cycle source reaches $c_s$, since the corresponding arc would shorten the cycle. Therefore the selected paths have disjoint vertex sets. More generally, any endpoint reachable from its assigned cycle source and from no other cycle source can be used, as two intersecting paths would give a second source reaching an endpoint.

## The exchange

Write $h,s,r$ for a predecessor, a cycle source and its successor. We allow $h=r$. Put $x=c_h$ and $y=c_s$. Then $x$ is reached by $s$ alone among cycle sources, and $y$ by $r$ alone. Since $x$ does not champion $Z_s$ and $y$ does not champion $Z_h$, additivity gives

```math
v_x(K_h)>v_x(K_s),\qquad v_y(K_h)\lt v_y(K_s).
```

Also $v_s(D_s)\ge v_s(g)$ and $v_y(D_s)\lt v_y(g)$, by comparing $Z_s$ to the unenvied source bundle $X_s$.

**Ordered reach.** Reverse the parameter if necessary so that $t_s\lt t_y$. This is possible by the last two inequalities. Then $t_s\lt t_r$ and $t_x\lt t_y$. To see the first assertion, an envy edge from $u$ to $w$ crossing strictly over a source parameter $t_s$ gives an edge from $s$ to $w$. The difference $v_t(X_w)-v_t(X_s)$ is positive at $u$ and nonnegative at $w$, hence positive in between, and the same argument works if $t_u=t_s$. A path from $r$ to $y$ starting at or left of $s$ would give such a shortcut into $R_s$.

For the second assertion, the exclusive paths from $s$ to $x$ and $r$ to $y$ have no envy edge in either direction between them. By the same shortcut $t_x\le t_r$. If $t_y\lt t_x$, fix a parameter strictly between them, avoiding all vertex parameters. There is an edge on each path crossing this parameter, one from either side. Compare the two head bundles along the first edge. Its head is preferred strictly at the tail and weakly at the head, by absence of cross-envy. Along the second edge the opposite holds. Affinity gives contradictory strict inequalities at the crossing parameter. Equality $t_x=t_y$ contradicts the strict opposite core comparisons.

Now consider

```math
Y_s=K_h\sqcup D_s .
```

If $t_s\le t_x$, the strict preference for $K_h$ over $K_s$ at $x$ extends back to $s$, so $s$ envies $Y_s$. If $t_x\lt t_s$, the comparison of $D_s$ and $g$ at $s,y$ gives $v_x(D_s)\ge v_x(g)$. Hence $x$ envies $Y_s$ because it champions $Z_h$. In either case the pool has a champion available to this path alone.

Call a position usable if some minimal envied subset of $Y_s$ has a champion reachable from $s$ and from no other cycle source. If $Y_s$ has only two goods it is usable, because each singleton comes from an unenvied source bundle and the pool itself is minimal. This conclusion also holds for any size if the indicated champion is retained after taking a minimal envied subset.

If all but at most one position are usable, choose the indicated subsets at the usable positions. At one remaining position use $Z_h$ and its original champion $c_h$ instead. The $Y_s$ partition the cycle sources' bundles. Substituting $Z_h$ for one of them only drops $D_s$ and adds the single unused good $g$. The disjoint path shift yields the contradiction.

**Consequence.** In a maximal state leaving a good unused, every such shortest cycle has at least two distinct positions with $|Y_s|\ge 3$. Since all $Y_s$ have at least two goods, its source bundles together have at least two more goods than twice their number. This argument has no bound on the number of source types or on the sizes of the other bundles.

## Counting

By Wu and Peng's augmentation theorem, a maximal state leaving $g$ unused has at least four distinct source types. Thus there are at least four sources. Each has at least two goods, with at least two further goods in the cycle just found. Each nonsource has at least one good because the empty bundle cannot be strictly envied. Including the unused good, there are at least $n+4+2+1=n+7$ goods.

This count includes the frozen agents, since each holds at least one good. It proves the proposition.

Two large pools may both require trimming. The proof gives no general way to keep exclusive champions in both. Also, the line of valuations is used in the ordered reach and comparison steps. The unrestricted question at https://arxiv.org/html/2208.08782v2#Thmopen2 remains open in this work.

OpenAI Codex developed this argument for Cinna Davis's project. A second Codex session checked the shortest cycle, the ordered reach argument, path disjointness, the zero rows and the count. See https://github.com/1337isnot1337/solved-conjectures/issues/2451#issuecomment-8108046406 for the scope and review receipt.
