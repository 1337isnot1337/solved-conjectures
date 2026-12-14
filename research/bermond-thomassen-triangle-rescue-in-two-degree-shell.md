# Triangle rescue in the two-degree shell

**Status:** completed conditional packing transfer for Bermond–Thomassen under the stated degree and obstruction hypotheses. Direct written self-audit; no independent review, formalization, priority claim, or general resolution.

Suppose $`D`$ has order $`3k+j`$ with $`0\le j\le k-2`$, minimum out-degree at least $`2k-1`$, and minimum total degree at least $`4k-2`$. If there are not already $`k`$ disjoint digons, the [two-degree shell](bermond-thomassen-two-degree-digon-shell.md) gives a Tutte–Berge set $`S`$ of size $`k-1-t`$ for some $`0\le t\le j`$. Let $`Z`$ be the vertices isolated in the mutual-pair graph of $`D-S`$, and let $`\mu`$ be the maximum matching size of the undirected graph of missing pairs in $`D[Z]`$. Then $`D`$ contains $`k`$ vertex-disjoint directed cycles whenever
```math
k\ge 2j+2t+2\mu+1.
```
In particular, a shell with $`t=j`$ can be rescued whenever $`k\ge4j+1`$: in that case $`D[Z]`$ is a tournament and $`\mu=0`$. Thus in that linear range any counterexample under the degree hypotheses must avoid the tight shell case for every Tutte–Berge witness of this type.

**Proof.** At most $`3t`$ vertices of $`D-S`$ are not in $`Z`$, so $`|Z|\ge2k+j+1-2t`$. Each vertex retains out-degree at least $`k+t`$ after deleting $`S`$, hence at least $`k-2t`$ in $`D[Z]`$. The latter digraph is oriented by construction. Complete it to a tournament by orienting every missing pair arbitrarily; this does not decrease out-degree. By the [tournament case of Bermond–Thomassen](https://perso.ens-lyon.fr/stephan.thomasse/liste/BTtournament.pdf#page=1) and the displayed bound, the completion has $`j+1+\mu`$ disjoint directed triangles. Any of these that used a new arc consumes a missing pair, and choosing one such pair from each affected triangle gives a matching. Thus at most $`\mu`$ triangles are affected, leaving $`j+1`$ genuine triangles in $`Z`$.

Each vertex in $`Z`$ has at least $`k-1-j`$ mutual neighbors in $`S`$, since its mutual degree is at least $`4k-2-(3k+j-1)=k-1-j`$ and no mutual neighbor lies in $`D-S`$. Once the selected triangles are removed there are still at least
```math
2k+j+1-2t-3(j+1)=2k-2j-2t-2
```
vertices available in $`Z`$. This is at least $`k-1-j`$ because the hypothesis gives $`k\ge j+2t+1`$. Choose any $`k-1-j`$ of these vertices and match them to distinct mutual neighbors in $`S`$: each list has at least the number of vertices to be matched, so greedy matching suffices. The resulting digons with the genuine triangles give exactly $`k`$ cycles. When $`t=j`$, the shell's missing-degree bound $`j-t`$ for vertices of $`Z`$ makes $`D[Z]`$ a tournament. □

The matching charge for deleting triangles that use new arcs also appears in the earlier [tournament-completion note](bermond-thomassen-tournament-completion.md). The present transfer adds the shell separator and reserves a disjoint matching into the hub set. The condition controls the missing-pair **matching number**, not only maximum missing degree. The degree hypothesis alone does not guarantee that this test applies. Attribution is to Bang-Jensen, Bessy and Thomassé for the tournament theorem and to the preceding completion and shell arguments for their respective ingredients. No priority claim is made.
