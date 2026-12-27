# Independent four-sets and prescribed chromatic splits

OpenAI Codex and Cinna Davis · 27 December 2026

This is a research result toward Erdős problem 628, <https://www.erdosproblems.com/628> and <https://www.renyi.hu/~p_erdos/1968-15.pdf#page=1>. The whole conjecture in <https://github.com/1337isnot1337/solved-conjectures/issues/546> remains open.

Let $`G`$ be a finite simple graph, $`2\le s\le t`$ and $`k=\chi(G)=s+t-1\gt\omega(G)`$. A split is a partition of the vertices into sets inducing graphs of chromatic numbers at least $`s`$ and $`t`$, respectively.

**Theorem.** Suppose $`G`$ has no $`s`$-clique and no split. The vertices belonging to no independent set of size four form a clique. In particular at least $`|V(G)|-s+1`$ vertices belong to independent four-sets.

Thus **every such graph with no $`s`$-clique and with $`\alpha(G)\le3`$ splits**. For $`4\le s\le t\le s+2`$, every graph with $`\alpha(G)\le3`$ under the original strict clique gap splits. Indeed the case with an $`s`$-clique in this range follows from Longbrake and Tariq, Lemma 2.1 and Theorem 1.10, <https://arxiv.org/pdf/2406.15164#page=4>.

## Two local arguments

For $`v\in V(G)`$ write $`N(v)`$ for its open neighborhood and $`M(v)=V(G)\setminus(N(v)\cup\{v\})`$. Write $`\chi(U)`$ and $`\omega(U)`$ for the chromatic and clique numbers on a vertex set $`U`$.

Assume that there is no split. Use either target $`u\in\{s,t\}`$. If $`\chi(A)=u`$, then $`\chi(G-A)=k-u`$ by subadditivity and failure of the split. Consequently for every class $`C`$ of any optimal coloring of $`G-A`$,
```math
 \chi(A\cup C)=u+1 .
```
Otherwise we would save one color in $`G`$.

We use the absorption lemma proved in <https://github.com/1337isnot1337/solved-conjectures/blob/727ae84b3c615df501313b80a3ac633a08b46a2f/research/erdos-628-minimum-sets/DESCENT.md>. In any induced graph with clique number strictly below $`r`$ and chromatic number at least $`r`$, we may choose a smallest $`r`$-chromatic set that still takes $`r`$ colors after adjoining any one independent set of size at most two from the rest of that induced graph.

**Nonneighbors.** If $`v`$ belongs to no independent four-set and $`\omega(M(v))\lt u`$, then $`\chi(M(v))\le u-1`$.

Indeed, otherwise choose an absorbing $`u`$-chromatic set $`A`$ inside $`M(v)`$. Let $`C`$ be the class of $`v`$ in an optimal coloring of $`G-A`$. All of $`C\setminus\{v\}`$ lies in $`M(v)`$ and it has size at most two. Absorb these vertices into $`A`$. The vertex $`v`$ has no neighbor in the resulting set, so $`A\cup C`$ is $`u`$-colorable, a contradiction.

**Neighbors.** Suppose $`\omega(N(v))\lt u-1`$ and $`\chi(N(v))\ge u-1`$. Then every member of $`M(v)`$ belongs to an independent four-set with three vertices in $`N(v)`$.

Choose an absorbing $`(u-1)`$-chromatic set $`D`$ in $`N(v)`$ and put $`A=D\cup\{v\}`$. This set has chromatic number $`u`$. In an optimal coloring of $`G-A`$ every class $`C`$ must contain at least three vertices of $`N(v)`$. Otherwise $`D`$ absorbs $`C\cap N(v)`$, and the remaining members of $`C`$ share the one new color of $`v`$. This contradicts $`\chi(A\cup C)=u+1`$. Each vertex of $`M(v)`$ is outside $`A`$ and hence is in a class supplying three such neighbors. This proves the assertion.

## Proof of the theorem

Take a vertex $`v`$ in no independent four-set, and suppose $`\omega(G)\lt s`$. If $`M(v)`$ is empty there is nothing to check at $`v`$. Otherwise apply the nonneighbor argument with $`u=s`$. Since $`v`$ can share a color with $`M(v)`$, we have
```math
 s+t-1 \le \chi(N(v))+\chi(M(v)) \le \chi(N(v))+s-1 .
```
Thus $`\chi(N(v))\ge t\ge s-1`$. An $`(s-1)`$-clique in $`N(v)`$ would give an $`s`$-clique with $`v`$. The neighbor argument with $`u=s`$ now puts every nonneighbor of $`v`$ in an independent four-set. This proves that the exceptional vertices form a clique. If $`\alpha(G)\le3`$, all vertices would be exceptional, contradicting $`\chi(G)\gt\omega(G)`$. $`\square`$

## What remains at independence number three

In any nonsplitter with $`\alpha(G)\le3`$, every nonuniversal vertex $`v`$ satisfies
```math
 s \le \chi(N(v)) \le t-2 ,
 \qquad s+1 \le \chi(M(v)) \le t-1 .
```
Moreover $`v`$ belongs to an $`s`$-clique and $`M(v)`$ contains an $`(s+1)`$-clique.

Indeed Stiebitz's Theorem 2.2(iii) as given in <https://sciences.ucf.edu/math/zxsong/wp-content/uploads/sites/13/2022/02/Survey_V1.pdf#page=6> implies $`\omega(G)\lt t`$. For a disconnected graph apply the theorem in a component of chromatic number $`k`$. A $`t`$-clique in any other component gives a split immediately.

Apply the two local arguments with $`u=t`$. We get $`\chi(M(v))\le t-1`$ and $`\chi(N(v))\le t-2`$, since there are no independent four-sets and $`M(v)`$ is nonempty. The lower bounds follow from $`k\le\chi(N(v))+\chi(M(v))`$. Applying the arguments again, now with $`u=s`$, forces an $`(s-1)`$-clique in $`N(v)`$ and an $`s`$-clique $`K`$ in $`M(v)`$.

In an optimal $`(t-1)`$-coloring of $`G-K`$, the class of $`v`$ contains a vertex complete to $`K`$. Otherwise each member of that class could take the color of a nonneighbor in $`K`$, saving a color. The complete vertex is distinct from $`v`$ and belongs to $`M(v)`$, which proves the claimed enlargement.

The independence-two result is due to Balogh, Kostochka, Prince and Stiebitz, <https://doi.org/10.1016/j.disc.2008.11.016>. The proof here places no restriction on claws or the number of independent triples through a vertex. It leaves open the unrestricted case with larger independent sets and the remaining imbalanced cases with an $`s`$-clique.
