# The two-degree digon threshold and an almost-tournament shell

**Status:** completed degree/order results and a structural reduction for Bermond–Thomassen. Written self-audit; no independent review, formalization, priority claim, or general resolution.

All digraphs are finite, simple and loopless. Let $`J`$ be the undirected graph of opposite arc pairs in $`D`$. We call those pairs digons. Write $`n=|V(D)|`$, and write $`\tau=\min_v(d_D^+(v)+d_D^-(v))`$ for minimum total degree. For a vertex of $`J`$,
```math
d_J(v)=d_D^+(v)+d_D^-(v)-(n-1)+m_D(v),
```
where $`m_D(v)`$ is the number of vertices not joined to $`v`$ in either direction. In particular $`\delta(J)\ge\tau-n+1`$.

## Sharp total-degree threshold for digons

For $`n\ge2k`$, minimum total degree $`\tau\ge n+k-1`$ guarantees $`k`$ disjoint digons, and the threshold is sharp. In a simple graph of minimum degree at least $`r`$, a maximum matching has size at least $`\min(r,\lfloor n/2\rfloor)`$: otherwise two unmatched vertices $`x,y`$ have no edges to other unmatched vertices, and send at most two edges in total to each matched pair, because three such edges would give an augmenting path of length three. Thus $`2r\le d(x)+d(y)\le2|M|`$. Applying this with $`r=k`$ proves the guarantee.

For sharpness, make $`k-1`$ vertices universal in both directions, and put a tournament on all the others. Every vertex in the tournament has total degree $`n+k-2`$, and no digon avoids the universal set. In particular, minimum in- and out-degree both at least $`2k-1`$ guarantee $`k`$ digons through order $`3k-1`$. The guarantee of digons fails already at order $`3k`$: in the same construction use the regular cyclic tournament on $`2k+1`$ outside vertices, so each has both degrees $`k+(k-1)=2k-1`$. This is not an obstruction to using a longer cycle.

## A general transfer and the linear order range

Let $`f(t)`$ denote the least minimum out-degree forcing $`t`$ disjoint directed cycles, and suppose bounds $`f(t)\le 2t-1+h`$ are available for all $`1\le t\le s`$, with $`1\le s\le k`$ and $`h\ge0`$. If $`n\ge2k`$, $`\delta^+(D)\ge2k-1+h`$ and $`\tau\ge n+k-s-1`$, then $`D`$ has $`k`$ disjoint directed cycles.

Indeed, the mutual graph has minimum degree at least $`k-s`$. If a maximum matching has size at least $`k`$ there is nothing to prove. Otherwise let its size be $`a`$. Then $`k-s\le a\le k-1`$. Remove the $`a`$ digons. The complement has minimum out-degree at least $`2(k-a)-1+h`$ and is nonempty. Apply the given bound at $`t=k-a`$ and adjoin the removed digons.

In particular, using the known cases through three, a digraph with minimum in- and out-degree at least $`2k-1`$ has $`k`$ cycles whenever $`2k\le n\le3k+2`$. For $`k\le3`$ use the known general result directly. Otherwise set $`s=3,h=0`$, since $`4k-2\ge n+k-4`$ in this range. This applies even with the weaker combination of out-degree $`2k-1`$ and total degree $`4k-2`$. Beyond this range the transfer is a conditional reduction to smaller packing parameters, not a proof at the exact degree for every order.

## Structure when the digon packing fails near order three times the target

Suppose $`n=3k+j`$ with $`0\le j\le k-2`$, $`\delta^+(D)\ge2k-1`$, $`\tau\ge4k-2`$, and $`J`$ has no matching of size $`k`$. Then there is a set $`S`$ of size $`k-1-t`$ for some $`0\le t\le j`$ with these properties:
- All but at most $`3t`$ vertices of $`D-S`$ belong to no digon in $`D-S`$.
- Each such vertex is nonadjacent to at most $`j-t`$ others in $`D-S`$. The exceptional vertices are nonadjacent to at most $`j+t`$ others.

To prove this, the [Tutte–Berge formula](https://homepages.cwi.nl/~lex/files/tutteb.pdf) gives a set of size $`s\le k-1`$ with at least $`k+j+2+s`$ odd components in $`J-S`$. Put $`t=k-1-s`$. Each component has size at least $`\delta(J)-s+1\ge t+1-j`$. If $`t>j`$, set $`r=t-j`$. At least $`2k+1-r`$ odd components each have size at least $`r+1`$. This would require
```math
(2k+1-r)(r+1)\le n-s=2k+2j+1+r,
```
or $`r(2k-1-r)\le2j`$. But $`1\le r\le k-1-j`$ makes the left side at least $`2k-2\gt2j`$. Hence $`t\le j`$.

The remainder has $`2k+j+1+t`$ vertices and at least $`2k+j+1-t`$ odd components. Beyond one vertex per odd component there are at most $`2t`$ vertices. A nonsingleton odd component of size $`a`$ uses $`a-1`$ of this excess and has $`a\le3(a-1)/2`$. An even component uses all its vertices as excess. Thus at most $`3t`$ vertices are not isolated in $`J-S`$, and all components have size at most $`2t+1`$. Minimum total degree in $`D-S`$ is at least $`4k-2-2s=2k+2t`$. In the displayed degree identity on $`D-S`$, the mutual degree is zero at an isolated vertex and at most $`2t`$ otherwise. This gives the stated nonadjacency bounds.

At $`j=0`$ we get $`t=0`$, every outside vertex is mutually adjacent to every vertex of $`S`$ by its degree in $`J`$, and the outside vertices form a regular tournament on $`2k+1`$ vertices. For the last assertion, there are no outside digons or missing pairs, and the out-degree outside is at least $`k`$, hence exactly $`k`$ by averaging. Choose a directed triangle there, then pair each of the $`k-1`$ vertices of $`S`$ with a different leftover outside vertex. This realizes a packing with $`k-1`$ digons and one triangle in the precise equality structure. A regular tournament on at least three vertices has a triangle: it is not transitive, and any shortest directed cycle in a tournament is a triangle.

The maximum matching argument is standard, and the upper endpoint examples use the same universal-vertex construction as the [out-degree-only digon result](DIGON-DEGREE-ORDER.md). The [1981 conjecture](https://doi.org/10.1002/jgt.3190050102), [Bai et al. for three cycles](https://doi.org/10.1137/18M1186356), and the [2026 asymptotic bound](https://arxiv.org/abs/2610.11517v1) provide context. No earlier identical two-degree shell was found in a bounded search; no priority is claimed. The audit checked matching size exceptions, both ends of the order range, odd-component excess accounting, and the degree identity after deleting the barrier.

Research provenance: [exact research receipt](https://github.com/1337isnot1337/solved-conjectures/blob/4d1ab2a97e6c2607ad27c4bcd2410aa6cb1b66af/research/bermond-thomassen-two-degree-digon-shell.md), blob `61a3486c8644e15665120fc8cbabff419d8fe6d2`.

## Recovering triangles in the almost-tournament shell

Suppose $`D`$ has order $`3k+j`$ with $`0\le j\le k-2`$, minimum out-degree at least $`2k-1`$, and minimum total degree at least $`4k-2`$. If there are not already $`k`$ disjoint digons, the two-degree shell proved above gives a Tutte–Berge set $`S`$ of size $`k-1-t`$ for some $`0\le t\le j`$. Let $`Z`$ be the vertices isolated in the mutual-pair graph of $`D-S`$, and let $`\mu`$ be the maximum matching size of the undirected graph of missing pairs in $`D[Z]`$. Then $`D`$ contains $`k`$ vertex-disjoint directed cycles whenever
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

The matching charge for deleting triangles that use new arcs also appears in the earlier [tournament-completion note](TOURNAMENT-COMPLETION.md). The present transfer adds the shell separator and reserves a disjoint matching into the hub set. The condition controls the missing-pair **matching number**, not only maximum missing degree. The degree hypothesis alone does not guarantee that this test applies. Attribution is to Bang-Jensen, Bessy and Thomassé for the tournament theorem and to the preceding completion and shell arguments for their respective ingredients. No priority claim is made.

Research provenance for the rescue: [exact research receipt](https://github.com/1337isnot1337/solved-conjectures/blob/1c1f42b9db048948f38a406eb14650b61264745e/research/bermond-thomassen-triangle-rescue-in-two-degree-shell.md), blob `506eed6984efa1e79654ba58e3ee4c38d67a6ade`.
