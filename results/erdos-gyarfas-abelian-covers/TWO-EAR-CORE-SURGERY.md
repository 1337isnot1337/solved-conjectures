# Exact two-ear surgery for conformal odd subdivisions

**Erdős–Gyárfás conjecture, issue #296.** A structural partial result for arbitrary odd arm lengths. Self-audited only; no independent review, priority claim, or conjecture resolution.

Let $`H`$ be a minimum-order conformal odd subdivision of $`K_{3,3}`$ in a simple bipartite graph $`G`$. Conformal means $`G-V(H)`$ has a perfect matching $`M`$. An exterior ear has two distinct internal-arm vertices of $`H`$ as endpoints and no other vertex in $`H`$, and alternates off/on $`M`$ starting and ending off it. Choose one or two pairwise vertex-disjoint such ears, with distinct ports. The arm lengths can be arbitrary positive odd integers.

## Exact finite-topology test

Split the nine arms of $`H`$ at the chosen endpoints. Keep the six original branch vertices and the two or four marked endpoints as special vertices. The segment graph records their positive integer lengths, and each chosen ear is a further weighted edge between its endpoints. A candidate surgery must keep the chosen ears, give another odd subdivision of $`K_{3,3}`$, and certify matching of the vertices removed from $`H`$ using only edges of $`H`$. The last is a sufficient local certification for conformality; we do not claim it describes all conformal surgeries that use outside matching edges.

The test is exact for this class of surgeries:
- For one ear, remove one old segment of odd length; keep all special vertices.
- For two ears, either remove two old segments of odd length with disjoint endpoints, or discard one original branch vertex by removing all three old segments incident with it. In the latter case the three removed segments must have **one even and two odd** lengths.
- In every case require that suppressing the remaining degree-two vertices gives a simple $`K_{3,3}`$, and that each of its nine subdivided paths has odd length. A disconnected residual circuit, loop or parallel edge does not pass this test.

**Proof of exhaustiveness.** Before removal all special vertices have degree three in the augmented segment graph. Every ordinary vertex along a segment or ear has degree two in the union; if used at all by a subdivision contained in the union it must use both incident edges there. Thus each segment is kept whole or discarded. The chosen ears keep their endpoints, so only original branch vertices can be discarded. Let $`k`$ be the number of kept ears and $`r`$ the number of discarded original branches. The original augmented graph has $`6+2k`$ special vertices and $`9+3k`$ edges. The retained graph has six cubic vertices and $`2k-r`$ vertices of degree two, so has $`9+2k-r`$ edges. Exactly $`k+r`$ old segments have been discarded.

The old edges between $`r`$ discarded branches form a simple bipartite graph with at most $`\lfloor r^2/4\rfloor`$ edges. Their incident old segments therefore number at least $`3r-\lfloor r^2/4\rfloor`$. Also $`r\le2k`$ because all six cubic vertices must be retained. For $`k=1`$ the inequality $`k+r\ge3r-\lfloor r^2/4\rfloor`$ excludes $`r=1,2`$. For $`k=2`$ it excludes $`r=2,3,4`$. If $`r=0`$, any removed segments must have disjoint endpoints, or a retained vertex would have degree at most one; the discarded interiors are independent intervals, perfectly matchable exactly when each length is odd. If $`k=2,r=1`$, the budget of three deletions is exactly the original branch's segment star. Each of the three other endpoints is retained, so the discarded branch must be matched down exactly one arm, covering it and the interior of that arm, and the other two interior intervals must match on their own. This is precisely one even segment and two odd ones.

Every reported matching combines with $`M`$ on the remaining exterior: each used alternating ear removes whole exterior matching pairs, and the ears are disjoint. Since every subdivision of $`K_{3,3}`$ has three more edges than vertices, minimum order then gives the universal inequality

$`\sum_{\text{chosen ears}}\ell\ \ge\ \sum_{\text{discarded old segments}} w.`$

No equality between arithmetic minimum and realization of an ear is assumed.

### Parity rule for any number of ears

The same encoding gives a finite exact certification test for any number $`k`$ of pairwise disjoint chosen ears. A retained special vertex never uses an edge in the complement matching. For each deleted old segment, choose which of its discarded endpoints, if any, it matches along with its interior vertices. An odd-length segment must choose both or neither; an even-length segment must choose exactly one. Each discarded special vertex must be chosen by exactly one incident segment. These conditions are necessary and sufficient: each such interval with its chosen endpoints has an even number of vertices, which can be matched consecutively, and conversely the edges of any old-core matching cut up according to those segment intervals. A deleted even segment with no discarded endpoint is impossible. The count $`k+r`$ and incident-edge bound above remain valid. This is an exact certificate relative to the old-core matching supply, with no testing up to a graph order.

## Two explicit replacements, with different topologies

Write $`w_{ij}`$ for the length of $`L_iR_j`$.

**Disjoint deleted segments.** Put a right port $`b`$ on $`L_2R_0`$, and a left port $`c`$ on $`L_0R_1`$. Put ports $`d,a`$ in that order from $`L_2`$ on $`L_2R_1`$, with $`d`$ right and $`a`$ left. Use the disjoint ears $`a`$–$`b`$ and $`c`$–$`d`$. Delete the two whole arms $`L_0R_2`$ and $`L_1R_0`$. The new cubic vertices have left side $`L_2,a,c`$ and right side $`R_1,b,d`$. Their nine paths are:

- From $`L_2`$: to $`R_1`$ through $`R_2,L_1`$; to $`b`$ and $`d`$ on the old prefixes.
- From $`a`$: to $`R_1`$ on the old suffix, to $`b`$ on its ear, and to $`d`$ on the old subpath.
- From $`c`$: to $`R_1`$ on the old suffix, to $`b`$ through $`L_0,R_0`$, and to $`d`$ on its ear.

These paths are internally disjoint and odd by the displayed bipartition. Thus the pair of ears has total length at least $`w_{02}+w_{10}`$ in a minimum conformal core, even though neither endpoint sits on either of those whole deleted arms.

**A deleted branch.** Put $`a`$ (left) on $`L_2R_0`$; put $`b,c`$ (right, left) in that order on $`L_0R_1`$; and put $`d`$ (right) on $`L_1R_1`$. Use $`a`$–$`b`$ and $`c`$–$`d`$. Delete the star at $`R_1`$, with boundary vertices $`c,d,L_2`$. The segment to $`d`$ is even and the other two odd. The new cubic sides are $`L_0,L_1,a`$ and $`R_0,R_2,b`$. From $`L_0`$ use the two uncut whole arms and the prefix to $`b`$; from $`L_1`$ use the two uncut arms and the path through $`d,c`$ to $`b`$; from $`a`$ use its suffix to $`R_0`$, the path through $`L_2`$ to $`R_2`$, and its ear to $`b`$. Hence the sum of the lengths of the two ears is at least the total length of the three deleted segments. This branch-deletion move would be missed by a test limited to retaining every distinguished vertex.

## Single-ear optimality does not imply the two-ear bound

There is a parametric obstruction, not just a small fixture. In the first topology, choose all arm lengths to be odd multiples of three. Set $`w_{01}=w_{20}=w_{21}=9`$ and the unmentioned lengths to three, except that $`w_{02}=3(2m+1)`$ and $`w_{10}=3(2n+1)`$ for positive integers $`m,n`$. Put $`a,d`$ at positions six and three on $`L_2R_1`$, $`b`$ at position three on $`L_2R_0`$, and $`c`$ at position six on $`L_0R_1`$, all measured from the left branch. Give both abstract ears length three, with their sole interior pair matched.

Every cycle in the union of the core and the two ears has length divisible by three, since every weighted segment has that property; therefore none is dyadic. For the first ear considered alone, the exact one-segment test allows only the prefix $`L_2`$–$`b`$; for the second alone it allows only the suffix $`c`$–$`R_1`$. Both have length three, so no single surgery shortens the core. These topology checks are unchanged by $`m,n`$ because the endpoints' order and every segment parity are unchanged. The joint witness instead deletes length $`3(2m+1)+3(2n+1)`$ and inserts length six; the gap is unbounded. In these single-ear unions, all exterior vertices are either removed by using that ear or pairable internally along an unused ear. Hence the single-ear check is not relying on an unverified complement choice. This family does not give a cubic counterexample: the abstract union has degree-two vertices. It shows exactly why absence of dyadic cycles and single-ear minimality in the abstract union cannot replace the joint constraint.

For the second topology one can take the row-major arm lengths $`(3,9,3,3,9,3,9,3(2m+1),3)`$, positions $`(6,3,6,3)`$ for $`(a,b,c,d)`$ on the indicated arms, and ear lengths $`3(2m+1)`$ and three. Again every segment length is divisible by three. The exact one-ear deletions are $`L_2R_1`$ (first ear) and $`c`$–$`R_1`$ (second), with equality in both separate comparisons. The deleted star is longer than their combined lengths by six. This latter family isolates the need for the star branch of the topology test.

## Audit and remaining step

The [independent replay](verify_two_ear_core_surgery.py) enumerates exact one- and two-ear segment deletions including the dropped-branch case, checks that suppression really is an odd $`K_{3,3}`$, verifies complement parity and length comparisons, and checks the example's actual weighted cycles. The written argument accounts for both topological forms and does not rely on numerical search. This extends the [single-ear core route argument](https://github.com/1337isnot1337/solved-conjectures/blob/f3a411857de438d318b0ed8da8e17a3b62e9b42a/research/erdos-gyarfas-conjecture/ODD-SUBDIVISION-ROUTES.md) and complements the [setwise exterior routing test](https://github.com/1337isnot1337/solved-conjectures/blob/f3a411857de438d318b0ed8da8e17a3b62e9b42a/research/erdos-gyarfas-conjecture/SIMULTANEOUS-EXTERIOR-EARS.md). Related primary work includes [Giannopoulou–Wiederrecht on conformal crosses](https://doi.org/10.1007/s00493-026-00211-4), [Thomas–Whalen on odd subdivisions and augmenting sequences](https://doi.org/10.1016/j.jctb.2016.01.005), and [Ducoffe–Dumitru](https://arxiv.org/abs/2609.28594) on the conjecture. No first-appearance claim. The remaining problem is to force these particular disjoint pairings with a total below their threshold in an actual counterexample, or to combine many such inequalities to contradict cubic exterior capacity. This note does neither.
