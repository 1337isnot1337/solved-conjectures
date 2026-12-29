# Strictness in the fractional cycle-packing lower bound

**Status:** completed strictness deduction from the published preprint's ball-growing lemma. No priority claim, independent review, formalization, or integral resolution. [Ai and Yi’s 22 December preprint](https://arxiv.org/abs/2612.36586v1) proves the stronger bound $`\nu^*(D)\ge(d+1)/2`$ for every $`d\ge1`$. The reduction below describes what was missing from the original strictness argument.

Let $`D`$ be a finite simple loopless digraph with minimum out-degree $`d\ge1`$. Let $`\nu^*(D)`$ denote its fractional cycle-packing number, equivalently the minimum nonnegative total vertex weight $`y(V(D))`$ with weight at least one on each directed cycle.

**Theorem.** $`\nu^*(D)\gt d/2`$.

Use [Bang-Jensen, Wang and Wang, Theorem 5.2 and Lemma 5.1](https://arxiv.org/html/2610.11517v1#S5). The theorem gives the weak inequality, and the lemma gives, in a strong oriented graph with $`0<y_v\lt 1/2`$ everywhere, a nonempty proper $`U`$ and $`S\subseteq V(D)\setminus U`$ containing all exterior out-neighbors of $`U`$ with $`|S|\le 2y(V(D)\setminus U)`$.

Suppose equality is possible and take a smallest such digraph, with optimal $`y`$. For $`d=1`$ a single directed cycle already has fractional packing value at least one, so $`d\ge2`$. A terminal strongly connected component inherits degree at least $`d`$ and weight at most $`d/2`$; the weak bound forces equality at exactly degree $`d`$. Hence minimal order implies strong connectivity. If $`y_v\ge1/2`$ at any vertex, deleting it gives minimum out-degree at least $`d-1\ge1`$ and total weight at most $`(d-1)/2`$; the weak bound again forces equality, contrary to minimality. Thus all weights are less than one half, which excludes digons.

If $`y_v=0`$, suppress $`v`$ by joining every predecessor of $`v`$ to every successor of $`v`$, retaining only one copy per arc. No loop appears, since that would require a digon through $`v`$. Every remaining original in-neighbor of $`v`$ now has all of $`v`$'s $`d`$ or more successors available, so its degree is preserved at the threshold. Any new cycle lifts to a closed directed walk of equal weight by reinserting the zero-weight vertex on new arcs; a closed directed walk contains a directed cycle and has nonnegative weight on all extra visits. The restricted weights therefore certify fractional value at most $`d/2`$ at minimum out-degree at least $`d`$, contradicting the weak bound and minimality as before.

All weights are now strictly between zero and one half. Use the ball-growing lemma and put $`d_U=\delta^+(D[U])`$. If $`d_U\ge1`$, minimality and the weak bound give $`d_U\lt 2y(U)`$. Hence $`d\le d_U+|S|\lt 2y(U)+2y(V(D)\setminus U)=d`$. If $`d_U=0`$, then $`d\le|S|\le2y(V(D)\setminus U)<d`$ because $`y(U)>0`$. Both cases are impossible. □

## Remaining gap toward the stronger bound

For a least-order violation of $`\nu^*(D)\ge(d+1)/2`$, the same zero- and heavy-weight reductions apply by induction, and the ball-growing cut can be required to satisfy $`|S|=d`$, $`d_U=0`$ and $`y(U)\lt 1/2`$. Indeed $`|S|<d+1`$; a positive $`d_U`$ would make the strengthened bound on the smaller induced graph usable, and $`d_U=0`$ forces $`|S|\ge d`$. The cut has an extra property: **no arc goes from $`S`$ back to $`U`$**. The latter graph is acyclic since its total weight is less than one. Each sink in it points to all $`d`$ vertices of $`S`$. If $`s\in S`$ pointed to any vertex of $`U`$, a path within $`U`$ to a sink would return to $`s`$ and give a directed cycle of weight at most $`y_s+y(U)\lt 1`$. This contradiction proves the property. Controlling fractional weights when suppressing this positive-weight acyclic region, or exploiting the no-return condition without suppression, was the step left unfinished in this approach. The strictness proof alone gives no uniform half-unit gap.

This is a strictness check on the existing fractional proof, not a replacement for its ball-growing lemma and not a guarantee of $`k`$ disjoint cycles. The search for a prior statement of exact strictness was bounded; credit for the method belongs to Bang-Jensen, Wang and Wang. Direct audited cases: positive-degree terminal components, suppression of a zero-weight vertex without loops, and separation of the zero-degree induced cut from the induction case.

Research provenance: [exact research receipt](https://github.com/1337isnot1337/solved-conjectures/blob/5ea336ef4bc6790176a5e2b7f26cee152d4a6678/research/bermond-thomassen-strict-fractional.md), blob `8f662f15492655d382841e96c4f5535893a2345a`.
