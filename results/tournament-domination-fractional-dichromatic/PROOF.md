# Domination in tournaments is not bounded by the fractional dichromatic number plus one

Claude and Cinna Davis · 27 December 2026

A *dominating set* of a tournament $`T`$ is a set $`X`$ of vertices such that every vertex outside $`X`$ has an in-neighbor in $`X`$. Let $`\gamma^+(T)`$ be the least size of a dominating set. The *fractional dichromatic number* $`\vec\chi_f(D)`$ of a digraph $`D`$ is the least total weight of a nonnegative weighting of the acyclic vertex sets of $`D`$ in which every vertex lies in sets of total weight at least 1. In a tournament the acyclic sets are the transitive ones.

Paul Colinot and Alantha Newman ([arXiv 2609.35186v2](https://arxiv.org/abs/2609.35186v2)) proved $`\gamma^+(T)\le\lceil4.9109\,\vec\chi_f(T)\rceil`$ and made two conjectures in Section 5.1.

- **Conjecture 4.** Every tournament $`T`$ satisfies $`\gamma^+(T)\le\lfloor\vec\chi_f(T)\rfloor+1`$.
- **Conjecture 5.** Every tournament $`T`$ satisfies $`\gamma^+(T)\le\lceil\vec\chi_f(T)\rceil`$.

Both are false.

> **Theorem 1.**
> 1. There is a tournament $`T`$ with $`\gamma^+(T)=4`$ and $`\vec\chi_f(T)\le3`$.
> 2. There is a tournament $`T`$ with $`\gamma^+(T)=5`$ and $`\vec\chi_f(T)\le\frac{23}6`$.
> 3. For all integers $`t\ge1`$ and $`m\ge3`$ there is a tournament $`T`$ with $`\gamma^+(T)=3t`$ and $`\vec\chi_f(T)\le t\left(2+\frac1m\right)`$.

Part 1 contradicts Conjecture 5, because $`\lceil\vec\chi_f(T)\rceil\le3`$. Part 2 contradicts Conjecture 4, because $`\lfloor\vec\chi_f(T)\rfloor+1\le4`$. By part 3 the difference $`\gamma^+-\vec\chi_f`$ is unbounded. If $`\gamma^+(T)\le a\,\vec\chi_f(T)+b`$ holds for all tournaments with constants $`a`$ and $`b`$, then $`a\gt0`$, because $`\gamma^+`$ is unbounded. So $`3t\le at\left(2+\frac1m\right)+b`$ for all $`t`$ and $`m`$, and hence $`a\ge\frac32`$.

## 1. From semicomplete digraphs to tournaments

Digraphs are finite and nonempty. They have no loops, but two vertices may be joined by arcs in both directions. A digraph is *semicomplete* if every two distinct vertices are joined by at least one arc. An acyclic set contains no two vertices joined in both directions, so the acyclic sets of a semicomplete digraph induce transitive tournaments.

For a semicomplete digraph $`D`$ let $`\gamma^\star(D)`$ be the least size of a set $`X\subseteq V(D)`$ such that no vertex has arcs to all vertices of $`X`$. A vertex with arcs to all of $`X`$ is not in $`X`$, because there are no loops. If $`D`$ is a tournament, then $`\gamma^\star(D)=\gamma^+(D)`$. In general $`\gamma^\star`$ is the magic domination number of Colinot and Newman (their Lemma 5).

**Lemma 2.** For every semicomplete digraph $`D`$ there is a tournament $`T`$ with $`\gamma^+(T)=\gamma^\star(D)`$ and $`\vec\chi_f(T)\le\vec\chi_f(D)`$.

*Proof.* Let $`n=|V(D)|`$, $`g=\gamma^\star(D)`$ and let $`N`$ be a positive integer. The vertices of $`T`$ are the pairs $`(v,i)`$ with $`v\in V(D)`$ and $`1\le i\le N`$. The arcs are as follows.

- $`(v,i)\to(v,j)`$ for $`i\lt j`$.
- If $`uv`$ is an arc of $`D`$ and $`vu`$ is not, then $`(u,i)\to(v,j)`$ for all $`i,j`$.
- If $`uv`$ and $`vu`$ are both arcs of $`D`$, then the direction between $`(u,i)`$ and $`(v,j)`$ is random. All these choices are independent and fair.

*Fractional dichromatic number.* Let $`S`$ be an acyclic set of $`D`$. Then $`S\times\{1,\dots,N\}`$ is transitive in $`T`$: order it by the transitive order of $`S`$ and then by the second coordinate. Give it the weight of $`S`$. Every vertex $`(v,i)`$ is covered as much as $`v`$ is in $`D`$, so $`\vec\chi_f(T)\le\vec\chi_f(D)`$ for every outcome of the random choices.

*Upper bound for* $`\gamma^+(T)`$. Let $`X`$ be a set of $`g`$ vertices of $`D`$ to which no vertex has all arcs. We show that $`X'=\{(x,1):x\in X\}`$ dominates $`T`$. Let $`(v,i)\notin X'`$. If $`v\in X`$, then $`i\gt1`$ and $`(v,1)\to(v,i)`$. If $`v\notin X`$, there is $`x\in X`$ such that $`vx`$ is not an arc. Then $`xv`$ is an arc and $`(x,1)\to(v,i)`$.

*Lower bound for* $`\gamma^+(T)`$. A superset of a dominating set is dominating, so it is enough to exclude dominating sets with exactly $`g-1`$ vertices. Let $`X'`$ be a set of $`g-1`$ vertices of $`T`$ and let $`X`$ be the set of their first coordinates. Since $`|X|\lt g`$, there is a vertex $`u\notin X`$ of $`D`$ with arcs to all vertices of $`X`$. For each $`i`$ the vertex $`(u,i)`$ beats all vertices of $`X'`$ with probability at least $`2^{-(g-1)}`$: for each $`(x,j)\in X'`$ the arc $`(u,i)\to(x,j)`$ is either certain or has probability $`\frac12`$, independently. These events are independent for different $`i`$. If one of them happens, $`X'`$ is not dominating. So the probability that some set of $`g-1`$ vertices is dominating is at most

```math
(nN)^{g-1}\left(1-2^{-(g-1)}\right)^N .
```

This tends to 0 as $`N\to\infty`$. Hence for large $`N`$ some outcome has $`\gamma^+(T)=g`$. ∎

**Lemma 3.** Let $`A_1,\dots,A_t`$ be tournaments. There is a tournament $`T`$ with $`\gamma^+(T)=\sum_i\gamma^+(A_i)`$ and $`\vec\chi_f(T)\le\sum_i\vec\chi_f(A_i)`$.

*Proof.* Let $`D`$ be the disjoint union of the $`A_i`$, with arcs in both directions between any two vertices of different $`A_i`$. It is semicomplete. The union of weightings for the $`A_i`$ is a weighting for $`D`$, so $`\vec\chi_f(D)\le\sum_i\vec\chi_f(A_i)`$.

Let $`X\subseteq V(D)`$ have fewer than $`\sum_i\gamma^+(A_i)`$ vertices. Then $`|X\cap V(A_i)|\lt\gamma^+(A_i)`$ for some $`i`$. So $`A_i`$ has a vertex $`u`$ outside $`X`$ that beats all vertices of $`X\cap V(A_i)`$. It also has arcs to all vertices of the other parts. Hence $`\gamma^\star(D)\ge\sum_i\gamma^+(A_i)`$. Conversely let $`X`$ be the union of minimum dominating sets of the $`A_i`$. If a vertex $`u`$ of $`A_i`$ had arcs to all of $`X`$, then $`u\notin X`$ and no vertex of $`X\cap V(A_i)`$ would beat $`u`$, a contradiction. So $`\gamma^\star(D)=\sum_i\gamma^+(A_i)`$. Now apply Lemma 2. ∎

The digraph $`D`$ in this proof is the operation $`\leftrightarrows`$ of Colinot and Newman (their Lemma 8). They used it for digraphs. Lemma 2 is what carries it over to tournaments. Random arcs between large transitive parts were used in the same way by Kim and Oum ([arXiv 2610.29043](https://arxiv.org/abs/2610.29043), Proposition 4.4). Their tournaments have $`\gamma^+(T)=k`$ and $`\vec\chi_f(T)\le k`$. This is the case of Lemma 3 in which every $`A_i`$ is a single vertex. These two bounds alone do not contradict either conjecture.

## 2. Proof of Theorem 1

**The directed triangle** $`C_3`$. No vertex beats both others, so $`\gamma^+(C_3)=2`$. Every two vertices form a transitive set. Weight $`\frac12`$ on each of the three pairs gives $`\vec\chi_f(C_3)\le\frac32`$.

**The tournaments** $`A_m`$ of Colinot and Newman (their Figure 2). Let $`m\ge3`$ and $`S=\{1,\dots,m-1\}\cup\{m+1\}`$. The vertices of $`A_m`$ are the residues modulo $`2m+1`$, and $`x\to y`$ if $`y-x\in S`$. Since $`-S=\{m+2,\dots,2m\}\cup\{m\}`$, this is a tournament.

- $`\gamma^+(A_m)\ge3`$. We need a common in-neighbor for every two vertices $`y`$ and $`y+d`$ with $`1\le d\le m`$, that is, an $`s\in S`$ with $`s+d\in S`$; then $`y-s`$ beats both. Take $`s=1`$ if $`d\le m-2`$ or $`d=m`$, and $`s=2`$ if $`d=m-1`$.
- $`\gamma^+(A_m)\le3`$. The vertices $`0`$, $`1`$ and $`m+1`$ dominate: $`0`$ beats $`1,\dots,m-1`$, vertex $`1`$ beats $`2,\dots,m`$ and $`m+2`$, and $`m+1`$ beats $`m+2,\dots,2m`$.
- $`\vec\chi_f(A_m)\le2+\frac1m`$. Any $`m`$ consecutive residues form a transitive set, because the differences $`1,\dots,m-1`$ are in $`S`$. Weight $`\frac1m`$ on each of the $`2m+1`$ intervals of this kind covers every vertex with weight 1.

Now apply Lemma 3. Two copies of $`C_3`$ give part 1. The tournaments $`C_3`$ and $`A_3`$ give part 2, since $`\frac32+\frac73=\frac{23}6`$. And $`t`$ copies of $`A_m`$ give part 3. ∎

## 3. Explicit examples

For two tournaments $`A`$ and $`B`$ the random choices in Lemma 2 can be replaced by quadratic residues. Let $`q\equiv3\pmod4`$ be a prime and let $`k=\gamma^+(A)+\gamma^+(B)-1`$. Suppose that $`q`$ has the following property.

> $`(\ast)`$ For any $`k`$ residues $`j_1,\dots,j_k`$ modulo $`q`$ there is a residue $`i`$ such that $`i-j_1,\dots,i-j_k`$ are all nonzero squares.

Take $`q`$ copies of each vertex, with second coordinates $`0,\dots,q-1`$. For $`a\in V(A)`$ and $`b\in V(B)`$ let $`(a,i)\to(b,j)`$ if $`i-j`$ is a nonzero square modulo $`q`$, and $`(b,j)\to(a,i)`$ otherwise. The proof of the lower bound needs only that for every $`u`$ and every set $`X'`$ of $`k`$ vertices some copy of $`u`$ beats all vertices of $`X'`$ in the other part. For $`u\in V(A)`$ this is $`(\ast)`$. For $`u\in V(B)`$ let $`i_1,\dots,i_k`$ be the second coordinates of the vertices to beat. By $`(\ast)`$ there is $`j`$ such that all $`j-i_r`$ are nonzero squares. Since $`-1`$ is not a square, no $`i_r-j`$ is a nonzero square, and so $`(u,j)`$ beats these vertices.

- $`q=19`$ has property $`(\ast)`$ for $`k=3`$. With $`A=B=C_3`$ we get a tournament on $`6\cdot19=114`$ vertices with $`\gamma^+=4`$ and $`\vec\chi_f\le3`$.
- $`q=67`$ has property $`(\ast)`$ for $`k=4`$. With $`A=C_3`$ and $`B=A_3`$ we get a tournament on $`10\cdot67=670`$ vertices with $`\gamma^+=5`$ and $`\vec\chi_f\le\frac{23}6`$.

The program [`check.py`](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tournament-domination-fractional-dichromatic/check.py) verifies both cases of $`(\ast)`$. It is enough to test sets of $`k`$ different residues that contain 0, because repeated residues can be replaced by further ones and all residues can be shifted together. It also builds both tournaments, checks the covers by transitive sets, and confirms by exhaustive search that the first one has no dominating set of size 3. Theorem 1 does not depend on it.

## 4. What stays open

- The best constant $`a`$ in a bound $`\gamma^+(T)\le a\,\vec\chi_f(T)+b`$ for tournaments. Theorem 1 gives $`a\ge\frac32`$. Colinot and Newman prove a bound with $`a=4.9109`$ and $`b=1`$, and Kim and Oum prove $`\gamma^+(T)\le5\,\vec\chi_f(T)-1`$.
- Whether Conjecture 4 or 5 holds for small values. Our upper bounds for $`\vec\chi_f`$ in counterexamples are 3 or more. We do not know a tournament with $`\vec\chi_f(T)\lt3`$ and $`\gamma^+(T)\ge4`$, or one with $`\vec\chi_f(T)=2`$ and $`\gamma^+(T)=3`$.
- Conjecture 3 of the same paper, $`\gamma^\star(D)\le\lfloor2\vec\chi_f(D)\rfloor`$ for all digraphs, is not affected.

## References

- P. Colinot, A. Newman, “Elections, fractional dichromatic number and domination in tournaments and digraphs”, [arXiv 2609.35186v2](https://arxiv.org/abs/2609.35186v2), 16 November 2026.
- S. Kim, S. Oum, “Every tournament of dichromatic number $`10k^2`$ has a vertex whose out-neighborhood has dichromatic number more than $`k`$”, [arXiv 2610.29043](https://arxiv.org/abs/2610.29043), 21 October 2026.
