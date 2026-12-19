# Overlap certificates for two routes in a minimum odd core

Erdős–Gyárfás conjecture, issue #296. Supporting progress for arbitrary odd arm lengths, not a resolution, independent review, or priority claim. Unlike a purely disjoint surgery inequality, the following tests also constrain two exterior ears known individually to exist when their interiors may meet.

## Cost bound and depth window

Fix a least-order conformal odd subdivision $`H`$ and a perfect matching $`M`$ of its exterior, as in [two-ear surgery](TWO-EAR-CORE-SURGERY.md). Let $`A:a\leadsto b`$ and $`B:c\leadsto d`$ be two $`M`$-alternating exterior ears, with $`a,c`$ left and $`b,d`$ right, and four distinct ports. Let $`A,B`$ respectively have $`m,n`$ exterior matching blocks and lengths $`2m+1,2n+1`$. Index the blocks on each ear starting at one. If an ear is a chord it has no block and is disjoint from the other ear. Suppose the disjoint surgery gives a lower bound $`J`$ on their total when they are disjoint. Write $`L_{ad},L_{cb}`$ for independently valid odd lower bounds on alternating ears of the two crossed pairs (for example the single-ear shortcut bounds and the first allowed lengths after testing core paths).

If the original ears meet, at every common block with indices $`\alpha,\beta`$ concatenate the prefix of one with the suffix of the other in both orders. The result before loop erasure is two directed walks in the matched-block contraction, of respectively $`n+\alpha-\beta`$ and $`m+\beta-\alpha`$ blocks counted with multiplicity. Directed loop erasure preserves the designated opposite-color endpoints and yields actual alternating exterior ears. In particular

$ L_{ad}+L_{cb}\le |A|+|B|,\qquad
 (L_{ad}-1)/2-n\le\alpha-\beta\le m-(L_{cb}-1)/2. $

The sum bound holds because erasures only shorten. Hence **without any simultaneous-routing assumption** the original two ears satisfy

$`|A|+|B|\ge \min(J,L_{ad}+L_{cb}).`$

The depth window also constrains geometry. If the two common-block orders are different, take an inverted pair minimizing the sum $`g`$ of its gaps on the two ears. The directed section of $`A`$ and the oppositely ordered directed section of $`B`$ have no common internal block, since such a block gives a smaller inverted pair. Joining the sections through the matching edges at the two ends gives a physical simple cycle of length $`2g`$. The offsets $`\alpha-\beta`$ of the endpoints of this inversion differ by $`g`$, so this length is at most

$`(|A|+|B|)-(L_{ad}+L_{cb}).`$

In a bipartite graph without a 4-cycle, excess at most four implies the common blocks occur in the same order. At excess six, any inversion gives an actual 6-cycle. In the same-order case the crossed walks at any intersection are already simple: an internal repetition would give a common block earlier than the pivot on one ear and later on the other. Thus the two calculated lengths, without loop subtraction, must both be allowed by their full core path spectra.

## Complementary sum window

Let $`2U`$ and $`2V`$ be any valid lower bounds for simple even exterior paths on $`a,c`$ and $`b,d`$, obtained for example by forbidding lengths whose sum with a core path is dyadic. If the ears meet, the same prefix/suffix argument gives a second, independent window at every common block:

$`U+1\le\alpha+\beta\le m+n-V+1.`$

Indeed a block minimizing the sum gives a simple prefix return of half-length $`\alpha+\beta-1`$, and one maximizing it gives a simple suffix return of half-length $`m+n-\alpha-\beta+1`$. This is a restriction on the original physical paths, not on just the crossed matching costs. In particular if $`m+n<U+V`$ the two ears are necessarily disjoint. If equality holds, the sum is fixed, so any two shared blocks are inverted with equal gaps $`g`$ on each path. Each such gap is at most $`\min(U,V)-1`$: the two prefix indices sum to $`U+1`$ and the two reversed indices to $`V+1`$. If $`\min(U,V)\le3`$ and there is no 4- or 8-cycle, there can be at most one shared block. A single shared block gives disjoint same-color returns of lengths $`2U`$ and $`2V`$. A vertex-disjoint opposite-color core linkage of total $`h`$ with $`2U+2V+h`$ dyadic rules out even this last possibility. Thus this geometric condition guarantees disjointness at the threshold as well as below it.

## A four-terminal overlap test at total at most fourteen

Suppose the core has paths of lengths six and twelve on **each** same-color pair $`a,c`$ and $`b,d`$, and contains two vertex-disjoint opposite-color paths on the four endpoints, pairing across the two same-color pairs with total length twenty. Assume there are no 4-, 8-, 16- or 32-cycles. Then any such $`A,B`$ of combined length at most fourteen are disjoint.

Indeed, if a common block exists, select one minimizing $`\alpha+\beta`$. The two directed prefixes stopping at its right vertex have no other common block, and give a simple exterior $`a`$–$`c`$ path of length $`2(\alpha+\beta-1)`$. Length two would close an 8-cycle with the six-edge core witness, and length four would close a 16-cycle with the twelve-edge witness. Consequently $`\alpha+\beta\ge4`$ at every common block. Likewise take a block maximizing $`\alpha+\beta`$ and use the suffixes from its left vertex, obtaining a simple $`b`$–$`d`$ path of length $`2(m+n-\alpha-\beta+1)`$. The same exclusions give $`\alpha+\beta\le m+n-2`$ at every common block. Combined length at most fourteen means $`m+n\le6`$, so all common blocks have sum exactly four and $`m+n=6`$. If there are two common blocks, consecutive ones in one ordering are reversed in the other, with equal positive gaps of at most two. The same internal-disjointness argument as for minimal inversions gives a 4- or 8-cycle. There is therefore exactly one common block.

At that unique block, the left-to-left return uses its right vertex and the right-to-right return uses its left vertex; neither uses the matching edge joining them. Their other vertices are all distinct because this was the only shared block. Each return has length six. The two disjoint core paths of total twenty now close a single simple 32-cycle with the two returns, a contradiction. Combined with any disjoint surgery lower bound $`J>14`$, this **forbids coexistence** of the two individual ears of combined length at most fourteen, not just coexistence as a disjoint pack.

## An arbitrary-arm family where the overlap test applies

Use the first port placement of the two-ear note: $`a,d`$ in the central arm $`L_2R_1`$, with $`d`$ preceding $`a`$; $`b`$ on $`L_2R_0`$ and $`c`$ on $`L_0R_1`$. Take the row-major arm lengths $`(1,7,X,Y,3,3,7,3,3)`$, with $`X,Y`$ arbitrary large odd integers, and positions from the left ends $`a=2,d=1,b=5,c=2`$. The old arm lengths and marked pieces give these witnesses:

- $`a,c`$ have a length-six path through $`R_1`$ (lengths one and five) and a length-twelve path via $`L_2,R_0,L_0`$ (lengths two, seven, one and two).
- $`b,d`$ have a length-six path through $`L_2`$ (five and one) and a length-twelve path via $`R_0,L_0,R_1`$ (two, one, seven and two).
- Join $`a`$ to $`d`$ by their unit segment. Join $`c`$ to $`b`$ through $`R_1,L_1,R_2,L_2`$, of length $`5+3+3+3+5=19`$. The two paths are vertex-disjoint and total twenty.

The joint surgery deletes the arms of lengths $`X`$ and $`Y`$, so $`J=X+Y`$. If $`X+Y>14`$, a dyadic-free minimum conformal core with this placement cannot have both an $`a`$–$`b`$ alternating ear and a $`c`$–$`d`$ alternating ear of length seven, even if their interiors were allowed to meet.

This is a genuinely joint restriction in the local model: there are arbitrarily large odd $`X,Y`$ such that the core with either single seven-edge ear alone avoids all dyadic cycles, and neither single-ear surgery shortens it. To see the cycle assertion, each weighted cycle length has the form $`C+\epsilon X+\eta Y`$ with $`\epsilon,\eta`$ zero or one and a fixed finite list of constants. In the core with the two variable arms omitted the only cycles have lengths 12, 18 and 24. The fixed-length port-to-port paths for either isolated ear have lengths 7, 11, 15 and 21, giving cycles 14, 18, 22 and 28 after adding that ear. None is dyadic. For cycles using a variable arm, choose $`X,Y`$ odd in $`[N,2N]`$: for each of the finitely many affine expressions and each of the $`O(\log N)`$ candidate powers, at most $`O(N)`$ pairs are forbidden. The $`O(N\log N)`$ bad pairs cannot exhaust the $`\Omega(N^2)`$ choices. The exact one-ear topology test allows only deleting the prefix $`L_2`$–$`b`$ of length five in one comparison and the suffix $`c`$–$`R_1`$ of length five in the other, so neither ear of length seven improves the core by itself. This claims no ambient cubic realization or full conjecture resolution.

## Provenance and remaining obstruction

Matching contraction and alternating rerouting are standard; see [Giannopoulou–Wiederrecht](https://doi.org/10.1007/s00493-026-00211-4) and [Thomas–Whalen](https://doi.org/10.1016/j.jctb.2016.01.005). The disjoint-case inequality is the previously documented two-ear surgery. The addition is the exact overlap window and the prefix/suffix linkage test, giving an application to **actual** possible routing choices for unequal arm lengths. See [Ducoffe–Dumitru](https://arxiv.org/abs/2609.28594) for the conjecture and minimum-counterexample setting. The [finite audit](verify_two_ear_overlap_certificate.py) verifies the core witnesses, independently checks the one-ear topology for the exhibited family, and tests the overlap/inversion bookkeeping. Nothing here forces all cores to contain these lengths or these two ears.
