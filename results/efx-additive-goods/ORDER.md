# A sufficient condition using only bundle comparisons

The [completion argument](README.md) also gives a result with no bound on matrix rank. It requires single crossing of preferences **over bundles**, which is stronger than checking individual goods.

Use a linear order of the agents. For each pair of disjoint bundles $P,Q$ require the following interpolation rule. If two agents weakly prefer $P$ to $Q$, so does every agent strictly between them. If at least one endpoint preference is strict, every interior preference must be strict. Testing disjoint bundles suffices by cancellation.

**Theorem.** Suppose the rule holds and each good is a least-valued good of some agent. Then every partial EFX allocation can be completed without reducing anyone's utility. More generally, for each good $g$ it suffices that an extra nonnegative additive valuation ranking $g$ last can be inserted into the order with the rule still valid. Each insertion is tested separately and the extra agent receives no goods. One can even use different orders for different goods.

## Proof

Choose a maximal allocation as in the [main proof](README.md), this time keeping all agents, including any zero rows, in the ordered list. Suppose $g$ is unused. Use its order and write $w$ for the position ranking $g$ last, inserting an auxiliary valuation only if necessary. All paths, sources and champions are taken among real agents.

The path shifts and source shortcut still work. In the shortcut the source lies between the tail and head of an edge, with a strict comparison at the tail and a weak one at the head, or is the tail itself. Thus the same extreme sources $L,R$ in this order are distinct. Choose the two minimal envied subsets as before, with nonempty discards $D_L,D_R$.

Let $x$ champion $Z_L$ and $y$ champion $Z_R$. We have $x>L$ and $y\lt R$. At $L$ and $w$ the discard $D_L$ is weakly preferred to $g$. At $x$ it is strictly worse. Hence $x>w$, even when $w$ lies outside the source interval. Similarly $y\lt w$. At $x$ the discard $D_R$ is weakly preferred to $g$. Indeed it is so at $w$, and the reverse strict preference at both $y$ and $x$ would contradict interpolation. By reflection $D_L$ is weakly preferred to $g$ at $y$. Consequently $x$ champions only $Z_L$ of the two sets, and $y$ only $Z_R$.

Cancelling $g$, agent $y$ strictly prefers $K_R$ to $K_L$ and $x$ strictly prefers $K_L$ to $K_R$. The first preference persists strictly at every position left of $y$, and the second strictly at every position right of $x$, by interpolation. If $L$ lies at or left of $y$, then $L$ envies the pool of $K_R$ and $D_L$. Otherwise $y$ envies that pool because $y$ weakly prefers $D_L$ to $g$.

Choose a minimal envied subset of this pool. If $L$ does not champion it, then $L$ weakly prefers her original bundle to it. At $x$ and further right this preference is strict even against the entire pool. Interpolation fills the interval between $L$ and $x$. Thus a champion can be reached on or left of $L$. Reflecting the proof gives a disjoint path on or right of $R$ for a subset of the complementary pool. Shifting both paths contradicts maximality.

## Full-rank instances

For every $n\ge 2$ choose distinct positive reals $x_1,\ldots,x_n$ in increasing order. Start with the square matrix

```math
v_i(j)=x_j+x_i^2/x_j.
```

Agent $i$ has good $i$ as unique minimum, by the strict arithmetic–geometric mean inequality for unequal operands. All comparisons are affine in the parameter $x_i^2$. Choose the coordinates so no agent ties two distinct subsets. This is possible because each forbidden equality is a nontrivial rational equation. After cancelling common items, any remaining term indexed by $j\ne i$ depends nontrivially on $x_j$ alone with the other coordinates fixed. If only $i$ remains, its value is positive. Finitely many proper polynomial zero sets cannot exhaust the open region of increasing positive coordinates.

Every sufficiently small perturbation now preserves the finite list of strict comparisons. In particular one may add a sufficiently small positive multiple of the identity and attain rank $n$, since the determinant is a monic polynomial in that multiple. The result is an open set of full-rank profiles with arbitrarily many distinct least goods. This example preserves the preference orders of the rank-two starting point. It does not address arbitrary full-rank preference orders.
