# A restriction on neighborhoods without independent four-sets

OpenAI Codex and Cinna Davis · 27 December 2026

This research note treats the no-clique part of Erdős problem 628, <https://www.erdosproblems.com/628> and <https://www.renyi.hu/~p_erdos/1968-15.pdf#page=1>. It gives a necessary condition, leaving the full problem at <https://github.com/1337isnot1337/solved-conjectures/issues/546> open.

**Theorem.** Let $`2\le s\le t`$ and let $`G`$ be a finite simple graph with $`\chi(G)=s+t-1`$ and no $`s`$-clique. Suppose there is no partition into two sets of chromatic numbers at least $`s`$ and $`t`$, respectively. Then for each vertex $`v`$ with $`\alpha(N(v))\le3`$,
```math
 \chi(N(v))\le s-2.
```
In particular a counterexample with no induced $`K_{1,4}`$ and no $`s`$-clique has $`\Delta(G)\le3(s-2)`$ and $`t\le2s-4`$. The last inequality follows from $`s+t-1\le\Delta(G)+1`$.

Write $`b=t-1`$. We use the pair absorption lemma of <https://github.com/1337isnot1337/solved-conjectures/blob/727ae84b3c615df501313b80a3ac633a08b46a2f/research/erdos-628-minimum-sets/DESCENT.md>. Given a graph with clique number strictly less than $`r`$ and chromatic number at least $`r`$, a smallest $`r`$-chromatic set can be selected so that it still takes only $`r`$ colors after adjoining any independent set of at most two other vertices of that graph.

## Removing the universal vertices of a neighborhood

Suppose a vertex $`v`$ violates the theorem. Let $`Q`$ consist of $`v`$ and all vertices universal in $`G[N(v)]`$. This is a clique. Its common neighborhood $`H`$, identified with the induced graph there, equals $`N(v)\setminus Q`$. Put $`u=s-|Q|`$. Then
```math
 \omega(H)\lt u\le\chi(H),\qquad \alpha(H)\le3,\qquad b\ge u.
```
Indeed the universal vertices contribute their number to the chromatic number of the neighborhood. In particular $`u\ge2`$ and $`H`$ has no universal vertex. Write $`N_H(x)`$ and $`M_H(x)`$ for the neighbors and nonneighbors of $`x`$ in $`H`$, both excluding $`x`$.

For any $`u`$-chromatic set $`B`$ in $`H`$, the graph outside $`Q\cup B`$ has chromatic number exactly $`b`$, by the split assumption and subadditivity. For every class $`C`$ of such a coloring,
```math
 \chi(B\cup(C\cap H))=u+1. \tag{1}
```
In fact a coloring using only $`u`$ colors there would allow us to add $`Q`$ with fresh colors, giving all of $`C\setminus H`$ the color of $`v`$. The other $`b-1`$ classes would then complete a coloring with one color too few.

For every $`x\in H`$ we have
```math
 \chi(N_H(x))\le u-2,\qquad \chi(M_H(x))\le u-1. \tag{2}
```
For the first assertion, if it fails choose an absorbing $`(u-1)`$-chromatic set in $`N_H(x)`$, whose clique number is below $`u-1`$. Adjoin $`x`$ to make $`B`$. Take a class $`C`$ containing any selected nonneighbor of $`x`$ in $`H`$. Since $`|C\cap H|\le3`$, at most two of these vertices are neighbors of $`x`$. Absorb them and give the other members of $`C\cap H`$ the color of $`x`$, contradicting (1).

If the second assertion fails, take $`B`$ absorbing inside $`M_H(x)`$ and use the class containing $`x`$. Its other members in $`H`$ are at most two and belong to $`M_H(x)`$. After absorbing them we can color $`x`$ freely, again contradicting (1).

## Counting components missed by triples

Choose an absorbing smallest $`u`$-chromatic set $`A`$ inside $`H`$ and put $`m=|A|`$. Use (1) for $`B=A`$. Each of the $`b`$ classes must meet $`H`$ in exactly three vertices. These independent triples $`T`$ partition $`H-A`$, so $`|H|=m+3b`$.

Every $`H[A\cup T]`$ is vertex-critical of chromatic number $`u+1`$. For a deletion in $`A`$, use minimality of $`A`$ and one color for $`T`$. For a deletion in $`T`$, absorb the other pair into $`A`$.

Now $`\alpha(M_H(x))\le2`$, since $`x`$ could join any independent triple there. By (2), for each $`x\in H`$ we obtain
```math
 m+3(b-u)+5 = |H|-1-3(u-2)
 \le |M_H(x)|\le 2u-2 .
```
Hence $`d=2u-m\ge7`$.

Let $`A_i`$ be the vertex sets of the components of the complement of $`H[A]`$. Put $`p_i=\chi(A_i)`$ and $`d_i=2p_i-|A_i|`$. The factors are joined completely in $`H`$ and vertex-critical, so $`\sum_i p_i=u`$ and $`\sum_i d_i=d`$. Gallai's order theorem gives $`d_i\le1`$ for each $`i`$, since each factor has connected complement. For the theorem see Stehlík, <https://doi.org/10.1016/S0095-8956(03)00069-8>.

Say that $`T`$ misses $`A_i`$ if they are completely joined in $`H`$. In the complement of $`H[A\cup T]`$ all missed factors remain components. The other factors form one component together with $`T`$, since $`T`$ is a triangle in the complement and each of those factors has an edge to it. Writing $`I`$ for their indices, this last component corresponds to a vertex-critical factor of chromatic number $`1+\sum_{i\in I}p_i`$. Thus Gallai's bound on it gives
```math
 3+\sum_{i\in I}|A_i|\ge 2\left(1+\sum_{i\in I}p_i\right)-1 ,
 \qquad \sum_{i\in I}d_i\le2 .
```
Consequently each triple misses at least $`d-2`$ factors with $`d_i=1`$.

On the other hand, fix such a factor and $`x\in A_i`$. Inside $`A_i`$ it has at most $`p_i-1`$ nonneighbors, by the minimum degree $`p_i-1`$ of a $`p_i`$-critical graph and $`|A_i|=2p_i-1`$. There are no nonneighbors elsewhere in $`A`$. Each triple gives at most two nonneighbors of $`x`$, and each missed triple gives none. Thus if $`a_i`$ triples miss this factor, then
```math
 m+3(b-u)+5\le p_i-1+2(b-a_i),
 \qquad 2a_i\le d+p_i-6-(b-u).
```
There are at most $`u`$ factors, and the sum of their chromatic numbers is $`u`$. Summing over $`d_i=1`$ gives
```math
 2b(d-2)\le 2\sum_{d_i=1}a_i
 \le u(d-6)+u = u(d-5) .
```
This is impossible for $`b\ge u`$ and $`d\ge7`$. $`\square`$
