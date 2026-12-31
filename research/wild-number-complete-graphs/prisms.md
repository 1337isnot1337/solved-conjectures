# A fixed repair on five triangular prisms

**Theorem.** On the following family of one-factorizations of order 34, one fixed partition into triples fails in exactly three colours. No single exchange wins. Two fixed exchanges on four distinct triples win in either order. Each intermediate partition has exactly one failure. The wild number is **22** both before and after deleting the specified root. With the vertex names fixed and the colour names ignored, the construction gives

```math
6^5(10!)^3 = 371574028130844672000000
```

factorizations. The same start and the same exchanges work throughout.

This gives a simultaneous version of the [distance-two result](two-isolated-triples.md) in a particular family. The 30 regular matchings follow the [three-team construction](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/three-teams) of Krystian Boruszewski. We change the remaining three matchings together. Compare the [fixed list of exchange pairs](switch-prices.md) and the [31-regular-colour result](three-teams-33.md). This is a partial result toward [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6), tracked as #155 in the [coordination note](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7655134056).

## The family

Use teams $`j=0,1,2`$, indexed cyclically. The point with coordinate $`r`$ on team $`j`$ has name $`11j+r`$, with coordinates taken modulo eleven. The root is 33. Name each colour by the mate of the root.

The matching $`M(j,i,k)`$ pairs the root with $`(j,i)`$. On team $`j`$ pair every other coordinate $`r`$ with $`2i-r`$. Pair $`(j+1,r)`$ with $`(j+2,r+k)`$.

On each team $`j`$, independently permute the ten nonzero residues by $`\pi_j`$. Use $`M(j,i,\pi_j(i))`$ for $`i\ne0`$. Together with the three matchings $`M(j,0,0)`$ this is a factorization. Every ordinary internal edge has a unique midpoint, and every cross edge has a unique shift.

The edges of the three zero-centred matchings form six components.

* The root and the three zeros span a complete graph on four points. Keep its three matchings, with the names determined by the root edges.
* For each $`h=1,\ldots,5`$ the six points with coordinates $`h,-h`$ form two triangles joined by three edges. On each such prism independently permute the three matchings. In a single colour one team supplies the edge joining the triangles. The other two teams are paired at equal coordinates.

These are **all** the ways to complete the thirty matchings. A perfect matching of a prism uses either one or three edges joining the triangles. Using all three leaves two odd cycles with no perfect matching. With one such edge the other two choices of edges are forced. Each permutation is read back from the factorization using the names at the root. The thirty nonzero shifts are also recoverable. This proves the count.

## Why two exchanges are necessary

Start with the following triples, keeping 33 on its own.

```text
 1  2  3       7  8  9       0 10 30       6 11 16
12 18 19      15 22 25       4  5 31      23 28 32
13 14 21      17 24 27      20 26 29
```

The first triple with the root is closed in colour 2, the second with the root in colour 8. Their six-point union **without the root** is closed in colour 5, whose reflection pairs $`1,9`$, $`2,8`$ and $`3,7`$. A single exchange either leaves one of the first two triples alone or acts between them and preserves the union. In every case a failure remains.

Swap **2 with 0** and **8 with 11**. The pairs of triples used are disjoint. Here are all the failures.

| Exchanges performed | Root mates of the failing colours |
| --- | --- |
| Neither | 2, 5, 8 |
| Only 2 with 0 | 8 |
| Only 8 with 11 | 2 |
| Both | None |

To verify the table we need only **1,029** individual partner maps. The first thirty colours use one of $`3\cdot10^2=300`$ maps. For a remaining colour there are $`3^6=729`$ maps, one choice for the component at the root and one for each prism. On each of the four partitions, check whether the edges of that map connect all twelve contracted blocks. Every factorization in the family uses only these maps. The table and the [graph transfer](WildExchangeSharp.lean) give the assertions at both orders.

## Beyond thirty-one regular colours

There are $`6^5-3\cdot 2^5+2=7682`$ choices on the prisms for which each of the three names changes direction on at least one prism. Indeed there are $`2^5`$ choices fixing a specified name throughout, and fixing two names forces the identity throughout.

For any of these 7,682 choices there is **no** division at **any** root with 31 regular colours. In such a division at least one home has all eleven of its colours regular. That team together with the proposed root would be a set of twelve points closed under every colour used on an internal edge. To see this, the eleven matchings at that home already account for all its edges on the twelve points.

Suppose such a set exists. Among its points, at least four belong to the same original team. Take the three edges from one of the four to the others. At least two have distinct nonzero midpoints. Closure under the corresponding colours makes the coordinates present in the team closed under both reflections, since a reflection fixes its own centre. Composing them gives a nonzero translation modulo eleven. Hence all eleven points of this team occur, and the colours with nonzero midpoints give the original root too. But the colour pairing the original root with this team's zero sends some point of the team outside, by the choice on the prisms. This is a contradiction.

## Verification

From [lean/](../../lean/) run

```sh
lake env bash ../research/wild-number-complete-graphs/verify_prisms.sh
python3 -IB ../research/wild-number-complete-graphs/prisms.py
```

The [Lean definitions](WildPrismLayout.lean) give the two sets of maps, the partition and the two exchanges. The [finite checks](WildPrismChecks.lean) use the [cut test](WildExchangeCuts.lean) and kernel reduction. The [proof](WildPrismRepairs.lean) assumes a factorization and that each of its maps is allowed. It proves the entire failure table, impossibility of a single repair, commutation on four different triples and both sharp values. In particular there is no input hypothesis about the outcome of an enumeration.

The [Python check](prisms.py) uses connectivity by union and find, inspects all 495 exchanges, and checks all 7,776 completions when the three permutations of shifts are the identity. The general construction, count of factorizations and comparison with the 31-colour condition are written arguments.

Clear1nsight used OpenAI Codex for this construction and verification.
