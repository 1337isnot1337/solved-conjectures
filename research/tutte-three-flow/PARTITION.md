# Partitioning the vertices outside a largest saturated set

This is a necessary condition on a counterexample to Tutte's 3-flow conjecture, <https://github.com/1337isnot1337/solved-conjectures/issues/375>. Use the choices of signs and the set $Z$ of <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/THREE-SLOTS.md>, and the lifting proposition of <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/CONTRACTION.md>.

Let $G$ be a loopless 5-regular graph with a feasible three-slot choice and no nowhere-zero 3-flow. Fix any such choice maximizing $|Z|$. Write $W=V\setminus Z$. A positive vertex has capacity one and a negative vertex has capacity four. For $X\subseteq W$ the slack $f(X)$ is the sum of capacities on $X$ less the number of its internal edges and its edges to $Z$. All nonempty sets have positive slack and $f(W)=3$.

**Theorem.** There is a partition of $W$ into $a$ sets of slack one and $b$ sets of slack two with these properties.

* No two sets of slack one are adjacent.
* Every union of parts including at least one part of slack two has slack at least two. In particular a part of slack one has at most one edge to any given part of slack two. Any $j\ge1$ parts of slack two have at most $2j-2$ edges between them.
* Each part of slack two individually satisfies the exposure hypothesis in the lifting proposition, allowing a different local choice for each boundary endpoint in $W$.

If $G$ is $\lambda$-edge-connected for $\lambda\ge4$, the cut of $Z$ therefore satisfies

```math
|\delta_G(Z)|\ \ge\ 6+(\lambda-2)a+(\lambda-4)b.
```

In particular $Z$ must be nonempty. For a 5-edge-connected graph its cut has size at least nine.

## Proof by successive contractions

Begin with the weighted graph on $W$ having ordinary vertices of weight $b(v)-e(v,Z)$, where $b(v)$ is the original capacity. Use the same slack formula, weight sum minus internal edges, throughout. We will also have fixed vertices of weight two representing parts already contracted. Only ordinary vertices may change sign. In the baseline choice used to construct the partition we never change any signs. Other choices will be used to prove that a contraction is allowed.

Keep the following properties after every contraction.

1. At total slack three any choice with nonnegative slacks has positive slacks on nonempty sets.
2. In the baseline choice every fixed vertex has minimum slack two over sets containing it.
3. Every fixed vertex represents a set satisfying the exposure hypothesis in the original graph on $W$.

The first holds initially by maximality of $|Z|$, and the others are vacuous. If any ordinary vertex ever has minimum three, lift in reverse order while preserving that minimum by the proposition. It is outside each expanded set. In the original graph it can take all three unused slots, a contradiction.

If an ordinary vertex $q$ has minimum two, let $C$ be the smallest set of slack two containing it in the current graph. We check exposure on $C$ with the current fixed vertices held fixed. The vertex $q$ is already exposed, as is any fixed vertex of $C$ by property 2. An ordinary negative $v\in C\setminus\{q\}$ has no edge to the rest of the current graph outside $C$. Indeed deletion of $v$ must raise the slack to at least three, so $v$ has at least $5-e(v,Z)$ incident edges within $C$. Contractions have kept its degree in the current graph equal to that number.

For a positive $p\in C$ exchange the signs at $q,p$. Every set containing $q$ and omitting $p$ originally had slack at least three. Thus the exchange preserves nonnegativity, and property 1 gives positivity. Every set through $p$ now has slack at least two, since sets containing both retain their slack and sets with only $p$ gain three. The total on $C$ is unchanged. This proves the required exposure using only ordinary vertices for the sign changes.

Contract $C$ to a new fixed vertex. This includes the case of a singleton, which is simply designated fixed. Property 1 descends by the last part of the lifting argument. This uses only the slack identity, exposure and property 1 itself, so earlier fixed vertices cause no change in the proof. The minimum at the new vertex is two because every set containing all of $C$ contains $q$. Each earlier fixed vertex still present retains minimum two, since contraction only restricts the sets tested and its singleton still has weight two.

To see property 3, let $B$ be the original set represented by the new fixed vertex, and choose any endpoint in $B$ of an edge to $W\setminus B$. Undo the contractions in reverse order, starting with the one just made. Keep the minimum at the current representative of the endpoint equal to two. When the expanded vertex is elsewhere, use the lifting proposition on the entire graph to preserve this minimum. Its proof works for a prescribed fixed vertex too. When the representative itself is expanded into a set $D$, expose the new representative inside $D$. This is possible by the exposure verified when $D$ was contracted, since the chosen edge still goes outside $D$. The lifted choice has positive slacks, and any set through the new representative has slack at least $2+2-2=2$ by applying the identity to that set and $D$. The set $D$ attains two. Every expansion preserves the total on the part expanded. Upon reaching the original graph, restrict the resulting signs to $B$. They exhibit the required local choice there, proving property 3.

Each operation reduces the number of ordinary vertices. At termination every remaining ordinary vertex has minimum one and every fixed vertex has minimum two. The inclusion-maximal sets of slack one are disjoint, since intersecting ones would have union of slack one. They have no edges between them, since such an edge would again allow a union of slack at most one. They contain no fixed vertices and cover all ordinary vertices. Use these sets and the parts represented by the fixed vertices. Slacks of unions agree with the ones before contraction, proving the partition assertions.

The number of edges between parts is $a+2b-3$. There must be at least two parts since $f(W)=3$. Thus every part is a nonempty proper vertex set of $G$. Summing the cut bounds for the parts gives
```math
\lambda(a+b)\le 2(a+2b-3)+|\delta_G(Z)|.
```
This proves the displayed inequality. Since $i(Z)=0$ implies $|\delta_G(Z)|=3(|Z\cap P|-|Z\cap N|)$ for the positive and negative classes $P,N$, the cut is divisible by three. At $\lambda=5$ the bound is strictly above six.

The conclusion leaves open how to route the edges from $Z$ to the partition. A large cut at $Z$ by itself is consistent with high edge-connectivity.
