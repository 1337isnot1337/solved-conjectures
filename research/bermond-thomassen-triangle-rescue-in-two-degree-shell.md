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

## Keeping exceptional vertices by balanced orientation

One can also keep some of the nonisolated vertices in the triangle search. Write $`U=V(D)\setminus S`$, take any $`Z\subseteq X\subseteq U`$, and let $`r=|U\setminus X|`$, $`\Delta_X`$ be the maximum degree of the mutual graph on $`X`$, and $`\mu_X`$ the matching number of the missing-pair graph on $`X`$. The same conclusion holds under
```math
k+t-r-\lceil\Delta_X/2\rceil\ge2j+2\mu_X+1,\qquad k\ge j+2t+1.
```

To see this, the digraph on $`X`$ has minimum out-degree at least $`k+t-r`$. Keep one direction of each digon by orienting the mutual graph as evenly as possible: in each component join an auxiliary vertex to its odd-degree vertices, orient an Euler circuit, and delete the auxiliary arcs. Each vertex keeps at least the floor of half its original mutual degree in outgoing arcs. Thus at most $`\lceil\Delta_X/2\rceil`$ outgoing arcs per vertex are lost. Add a direction on each missing pair to complete a tournament. The first inequality gives $`j+1+\mu_X`$ disjoint triangles there, at most $`\mu_X`$ of which can use a new arc. A kept direction of an original digon does not count as new. Select $`j+1`$ genuine triangles; even if all their vertices lie in $`Z`$, the second inequality leaves enough of $`Z`$ to match $`k-1-j`$ vertices into $`S`$ exactly as above.

The shell gives $`\Delta_U\le2t`$. In particular $`X=U`$ reduces the first inequality to $`k\ge2j+2\mu_U+1`$. If there are no missing pairs in $`U`$, the sufficient threshold is $`k\ge\max(2j+1,j+2t+1)`$, which for $`t=j`$ improves $`4j+1`$ to $`3j+1`$. This is a different hypothesis from requiring just $`D[Z]`$ to be a tournament; when the exceptional vertices have many missing pairs the earlier test can be stronger.

The matching charge for deleting triangles that use new arcs also appears in the earlier [tournament-completion note](bermond-thomassen-tournament-completion.md). The present transfer adds the shell separator and reserves a disjoint matching into the hub set. The condition controls the missing-pair **matching number**, not only maximum missing degree. The degree hypothesis alone does not guarantee that this test applies. Attribution is to Bang-Jensen, Bessy and Thomassé for the tournament theorem and to the preceding completion and shell arguments for their respective ingredients. No priority claim is made.
