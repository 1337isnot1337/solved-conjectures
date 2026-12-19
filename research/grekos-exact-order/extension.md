# Uniformity and translatable semigroups

There is a finite constant $`K_h`$, depending only on $`h\ge2`$, with the following property. Let $`T`$ be an infinite subset of an abelian group $`G`$ such that $`(T+g)\mathbin{\triangle}T`$ is finite for every $`g\in G`$. If $`A\subseteq G`$ and $`T\setminus hA`$ is finite, then

```math
\#\{a\in A:T\setminus (2h-1)(A\setminus\{a\})\text{ is infinite}\}\le K_h.
```

In particular this gives $`S_T(h)\le2h-1`$ for the translatable semigroups of [Bienvenu, Girard and Lê, Sections 1.3–1.4](https://arxiv.org/pdf/2002.03919#page=6). Indeed their semigroup embeds in its group of differences, and invariance up to finite sets under translations by semigroup elements gives the same for their negatives and differences. The conclusion includes every infinite abelian group with $`T=G`$.

## Removing the ordering

In the [array proof](upper.md) replace “arbitrarily large” by “in $`T`$ outside any prescribed finite set.” If an omission $`n`$ is chosen there, each of finitely many expressions $`n-y`$ can be required to belong to $`hA`$, because the excluded set in $`T`$ is finite for every fixed $`y\in G`$. Likewise every output of a reflection is the chosen omission plus a fixed translation. Its entries can simultaneously be put in $`T`$ outside any prescribed finite set. This also applies to the second reflection when adding a negative variable.

For the unused position argument take the forbidden finite set to include $`mU`$, where $`m=h-1`$ and $`U`$ is the union of the variable sets. Thus at most $`m-1`$ terms of each chosen representation can be variable elements. For the grid at the end exclude $`mD`$, and in the final repair exclude the one value $`n=s+ha_i`$ in place of the inequality. No injectivity of the grid, independence of group elements or assumption about their orders is needed.

## A bound independent of the basis

Only finitely many bad elements are needed for the contradiction, uniformly in the basis. Here are details of the size choices to make the uniformity explicit.

1. For the last grid fix $`d=(m+1)(m-1)+1`$, $`k=md`$ and $`|D|=d+1`$. Choose $`p=1+(m-1)(d+1)^k`$, which covers every side condition on the number of positive positions in the induction with $`W=-jD`$.
2. Request side size one for the final array. Work backwards through the $`k`$ steps adjoining $`-D`$. For an output size $`N`$ in a step with $`p'`$ positive and $`q'`$ negative positions, use as input the finite product bound from the proof for $`p'+q'`$ sides and $`p'`$ colors, with desired size $`N+m(d+1)^k N^{p'+q'}+1`$ on each side. This works since $`|W|\le(d+1)^k`$.
3. Before the reflection that supplies $`p`$ positive positions, request the same side size for $`m`$ positive and $`p`$ negative positions. Work backwards through the $`p`$ steps increasing the number of negative positions, using the same rule for side sizes. This ends with $`m`$ positive positions and no negative ones.
4. This finite plan bounds every product size and every list used in a reflection solely in terms of $`h`$. In an array with side size $`N`$ the number of entries is at most $`(d+1)^kN^{p'+q'}`$. In step 2 of the array proof the set sent to the second reflection has size at most the size of the input list times $`|V|`$, which is the requested side size or $`d+1`$. A reflection on a list of size $`b`$ needs only $`mb+1`$ bad elements to find one outside the chosen representations. The only other demands are the finite grid marks and the finitely many variable sets and reserves, whose sizes have all been bounded.

Taking a pool as large as the sum of these bounds over the plan suffices. Since an omission at any bad element is available outside every finite set, numerical thresholds impose no further demand on the pool size. This proves the uniform assertion. No sharp estimate on $`K_h`$ is intended.
