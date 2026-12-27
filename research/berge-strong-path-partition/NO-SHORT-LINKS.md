# Berge's strong path partition conjecture without short links

Claude and Cinna Davis · 27 December 2026

**Partial result for [issue #344](https://github.com/1337isnot1337/solved-conjectures/issues/344).** The unrestricted conjecture stays open. The argument was read by three other sessions of this campaign, with no gap found. It has not been formalized or refereed.

## Statement

Let $`D`$ be a finite loopless digraph, let $`k\ge1`$, and let $`\mathcal P`$ be a partition of $`V(D)`$ into directed paths that minimises $`\sum_i\min(k,|P_i|)`$. Berge's conjecture asks for $`k`$ disjoint stable sets such that each $`P_i`$ meets exactly $`\min(k,|P_i|)`$ of them.

Call a path of $`\mathcal P`$ *long* if it has more than $`k`$ vertices and *short* if it has fewer than $`k`$. Each path with exactly $`k`$ vertices may be declared long or short, as one likes. Let $`L`$ and $`T`$ be the sets of vertices on long and on short paths. A *short link* is a directed path of $`D`$ that starts in $`L`$, ends in $`L`$ and has at least one interior vertex, with all interior vertices in $`T`$. Its two ends may coincide.

**Theorem.** If $`D`$ has no short link, then there are $`k`$ disjoint stable sets $`S_1,\dots,S_k`$ such that every path $`P_i`$ of $`\mathcal P`$ meets exactly $`\min(k,|P_i|)`$ of them.

In particular the conjecture holds for $`\mathcal P`$ if no arc goes from a long to a short path, or if no arc goes from a short to a long path. Directed cycles through several long paths, or inside $`T`$, are allowed.

## Proof

**0. Set-up.** Each $`S_e`$ will contain at most one vertex of each path. So we may delete all arcs of $`D`$ that join two vertices of one long path and are not arcs of that path. This keeps $`\mathcal P`$ optimal and creates no short link.

Let $`T^+`$ be the set of vertices of $`T`$ that can be reached from $`L`$ by a directed path whose vertices after the first lie in $`T`$, and let $`T^-=T\setminus T^+`$. By definition no arc goes from $`L`$ or $`T^+`$ to $`T^-`$. No arc goes from $`T^+`$ to $`L`$, since it would complete a short link. A short path may run from $`T^-`$ into $`T^+`$.

Let $`H`$ be a maximal acyclic subdigraph of $`D[T]`$ that contains the arcs of the short paths. Let $`A_0`$ consist of the arcs of the long paths, $`H`$, and all arcs of $`D`$ between $`L`$ and $`T`$. Every arc of $`A_0`$ runs inside $`T^-`$, inside one long path, inside $`T^+`$, or forward in the order $`T^-,L,T^+`$. So $`A_0`$ is acyclic.

**1. Labels.** Let $`A`$ be an acyclic subdigraph of $`D`$ that contains the arcs of $`\mathcal P`$. We claim that there are integers $`a(v),b(v)`$ with $`0\le a(v)\le k`$ and $`0\le b(v)\le k`$ such that

1. $`b(w)\le a(u)`$ for each arc $`uw`$ of $`A`$,
2. $`b(v)\le a(v)+1`$ for each vertex $`v`$,
3. $`b=k`$ at the first vertex and $`a=0`$ at the last vertex of each long path, and $`a(u)=b(v)`$ if $`v`$ follows $`u`$ on a long path,
4. $`b=a+1`$ on $`T`$.

Consider the assignment problem in which every vertex has to be entered once and left once. A vertex $`v`$ is entered from outside (cost $`k`$), by an arc of $`A`$ (cost 0) or by a loop at $`v`$ (cost 1). It is left to the outside (cost 0), by an arc of $`A`$ or by its loop. As $`A`$ is acyclic, the integral solutions are the partitions of $`V(D)`$ into directed paths of cost $`k`$ and single vertices of cost 1. A path with fewer than $`k`$ vertices is better split into single vertices, so the minimum cost is the minimum of $`\sum_i\min(k,|Q_i|)`$ over the path partitions $`\mathcal Q`$ of $`A`$. The partition $`\mathcal P`$, with the long paths as paths and the vertices of $`T`$ as loops, has cost $`\sum_i\min(k,|P_i|)`$. It is optimal in $`A`$ because $`A\subseteq D`$. The constraint matrix is a bipartite incidence matrix with unit columns added, so it is totally unimodular. There is an integral optimal solution of the dual problem, which is to maximise $`\sum b-\sum a`$ subject to (1), (2), $`b\le k`$ and $`a\ge0`$. Complementary slackness with $`\mathcal P`$ gives (3) and (4). On $`T`$ we get $`a=b-1\le k`$ and $`b=a+1\ge0`$ from (4). On a long path $`a\le k`$ and $`b\ge0`$ follow from (3), because there each $`a(u)`$ is 0 or some $`b(v)`$ and each $`b(v)`$ is $`k`$ or some $`a(u)`$. This proves the claim.

All these conditions are preserved by pointwise maxima. So there is a largest solution. Call it *the labels of $`A`$*. If $`A\subseteq A'`$ are both as above, then the labels of $`A'`$ are at most those of $`A`$.

**2. The sets.** On a long path let $`p_e`$ be the first vertex with $`a\le e-1`$, for $`e=1,\dots,k`$. It exists since $`a=0`$ at the last vertex. Either $`p_e`$ is the first vertex of the path or its predecessor has $`a\ge e`$. So $`b(p_e)\ge e`$ by (3), and then (2) gives $`b(p_e)=e`$ and $`a(p_e)=e-1`$. In particular $`p_1,\dots,p_k`$ are distinct. Let $`S_e`$ contain the vertex $`p_e`$ of each long path and all $`v\in T`$ with $`b(v)=e`$. Along a short path $`b`$ strictly decreases by (1) and (4), and $`1\le b\le k`$ on $`T`$. So each $`P_i`$ meets $`\min(k,|P_i|)`$ of the disjoint sets $`S_e`$ and has at most one vertex in each.

Suppose that $`A\supseteq A_0`$ and that $`uw`$ is an arc of $`D`$ with both ends in $`S_e`$. As $`a(u)=e-1<e=b(w)`$, the arc $`uw`$ is not in $`A`$. So $`u,w`$ are not one in $`L`$ and one in $`T`$, and they are not on one long path. If both were in $`T`$, then $`uw\notin H`$, and by maximality $`H`$ would have a directed path from $`w`$ to $`u`$, along which $`b`$ strictly decreases, against $`b(u)=b(w)`$. So $`u`$ and $`w`$ lie on two different long paths. Call $`uw`$ a *conflict at level $`e`$*. Labels on $`T`$ do not matter for conflicts.

**3. Resolving conflicts.** Start with $`A=A_0`$. While there is a conflict, take one, $`uw`$, at the lowest level $`e`$ that occurs, and add it to $`A`$. We show by induction on the number of steps that $`A+uw`$ is acyclic and that afterwards no conflict has level below $`e`$. So the levels of the arcs that are added never decrease. Each step adds a new arc of $`D`$, so the process ends, and then $`S_1,\dots,S_k`$ are stable.

*Acyclicity.* Every arc $`xy`$ added so far was added at a level at most $`e`$. So $`a(x)\le e-1`$ held then, and it holds now because labels only decrease. Suppose that $`A`$ has a directed path from $`w`$ to $`u`$, where $`u=p_e`$ on the long path $`R`$ and $`w`$ is on another long path. Let $`xy`$ be the last arc of this path that enters $`R`$. After it the path stays on $`R`$, so $`y=u`$ or $`y`$ is before $`u`$ on $`R`$. No arc of $`A`$ goes from $`L`$ or $`T^+`$ to $`T^-`$, so the path, which starts in $`L`$, does not meet $`T^-`$. No arc goes from $`T^+`$ to $`L`$. So $`x`$ is in $`L`$, on a long path other than $`R`$, and $`xy`$ is one of the added arcs. Hence $`b(y)\le a(x)\le e-1`$. But if $`y`$ is the first vertex of $`R`$, then $`b(y)=k\ge e`$, and otherwise the predecessor of $`y`$ on $`R`$ is before $`p_e`$ and has $`a\ge e`$, so $`b(y)\ge e`$. This is a contradiction. So $`A+uw`$ is acyclic and has labels.

*Level.* Let $`(a,b)`$ and $`(a',b')`$ be the labels of $`A`$ and $`A+uw`$. We claim that $`a'\ge\min(a,e-1)`$ and $`b'\ge\min(b,e-1)`$ on $`L`$. To see this, take $`\max(a',\min(a,e-1))`$ and $`\max(b',\min(b,e-1))`$ on $`L`$, the old labels $`(a,b)`$ on $`T^-`$ and the new labels $`(a',b')`$ on $`T^+`$. These satisfy (1)–(4) for $`A+uw`$:

* Inside $`L`$ each condition for arcs of $`A`$ is inherited from the two terms. For $`uw`$ we have $`b'(w)\le a'(u)\le a(u)=e-1`$ and $`b(w)=e`$, so both new values are $`e-1`$.
* For an arc from $`T^-`$ to $`L`$, the value at the head is at most its old label.
* For an arc from $`L`$ to $`T^+`$, the value at the tail is at least its new label.
* For an arc from $`T^-`$ to $`T^+`$, the head has its new label and the tail its old label, which is at least the new one.
* Arcs inside $`T^-`$ and inside $`T^+`$ and conditions (2), (4) on $`T`$ are clear, and there are no other arcs.

As $`(a',b')`$ is the largest solution, the claim follows. So for $`e'<e`$ a vertex of $`L`$ has $`a\le e'-1`$ if and only if it has $`a'\le e'-1`$. Therefore $`p_{e'}`$ does not change for $`e'<e`$ on any long path. A conflict at level $`e'<e`$ after the step would have been a conflict before it, which contradicts the choice of $`e`$. $`\square`$

## Relation to earlier results

* **All paths with at least $`k`$ vertices, or all with at most $`k`$.** Then one of $`T`$ and $`L`$ can be taken empty, so there are no short links. The first case is due to Aharoni and Ben-Arroyo Hartman ([1993](https://doi.org/10.1016/0012-365X(93)90561-7)) and the second to Berge (1982), see [the list of known cases here](https://arxiv.org/pdf/1708.06691#page=3). Herskovics gave a later proof of the first case ([EGRES TR-2015-13](https://egres.elte.hu/tr/egres-15-13.pdf), [journal version](https://www.sciencedirect.com/science/article/pii/S0166218X15003923)) that also adds arcs to an acyclic digraph one at a time.
* **Side arcs into two big paths.** Salvador proves the conjecture for $`\mathcal P`$ if no directed cycle has side arcs into two different paths with at least $`k+2`$ vertices, in particular if at most one path has more than $`k+1`$ vertices ([proof](https://github.com/marcosmartinsalvador/conjecture-proofs/blob/main/conjectures/berge_side_arcs/PROOF.md)). Neither hypothesis implies the other. The theorem above allows any cycles among the long paths and forbids links through short paths. His allows such links and restricts the cycles.
* **Other sufficient conditions.** The composition criterion in [this folder](README.md) and the search-forest condition posted in issue #344 on 23 December 2026 restrict other features of $`D`$ and $`\mathcal P`$. Lei, Shi and Yang ([arXiv:2612.28170](https://arxiv.org/abs/2612.28170)) prove the inequality between the two optimal values, not the statement for each prescribed partition.

The comparison is based on reading these sources on 27 December 2026. No earlier statement of the theorem was found. That is not proof of priority.

## What is missing

If short links exist, resolving a conflict at level $`e`$ can lower labels on a long path below $`e-1`$: a decrease at $`x\in L`$ passes to a vertex $`s\in T`$ after $`x`$ and from $`s`$ to a vertex of $`L`$ after $`s`$, and each vertex of $`T`$ on the way costs one level. Then the acyclicity argument in step 3 fails.
