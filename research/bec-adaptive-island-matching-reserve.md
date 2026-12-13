# Adaptive matching reserves for connected BEC islands

**Status:** A quantitative exact-product partial theorem for the Bollobás–Eldridge–Catlin conjecture. Connected oversized islands may have a sublinear nonedge matching reserve, and matching-tight islands can be split without a lower bound on their leftover order. Direct written self-audit. No independent mathematical review, Lean verification, refereeing or priority claim. Unrestricted BEC remains open.

Retain the full target upper-cut, core and interface assumptions of the [attached-island transfer](https://github.com/1337isnot1337/solved-conjectures/blob/0a7d8cbc7999dba0c6f3f4d65bffdf14cc2bc9ca/research/bec-upper-cut-attached-islands.md), except for the restrictions used there to obtain a prepacking. In particular the island union has order $`o(\gamma^2n)`$ and the external degree across the core–island cut is at most a sufficiently small fixed fraction of b on both sides. There are r original islands with $`64r\le a`$; each target vertex has at most k neighbors in any particular other island. The source H is arbitrary with its given cap a and the exact BEC product holds.

## Parameterized prepacking theorem

Choose an integer trim budget $`u`$ with $`1\le u\le(b+1)/32`$. Put

~~~math
D_*=\left\lceil\frac{8192r(b+1)}{u}\right\rceil,\qquad B=krD_*,
\qquad B=o(b).
~~~

Each original island is allowed to be one of the following:

1. Its order is at most $`b+1-u`$.
2. Its order is $`b+1+t`$ with $`0\le t\le\lfloor(b+1)/16\rfloor`$, and its internal complement has a matching of size at least $`\max\{t+u,4B\}`$.
3. Its order is $`b+1+t`$ in the same range, and the matching number of its internal complement is exactly t.

Then the target islands can be prepacked, and H and F pack at the exact degree product. There is no minimum size bound on shorter islands or on the tails in case 3.

For example, suppose $`kr^2=o(b)`$, all oversized surpluses t are fixed positive fractions of b in the stated range, and each internal complement either has its minimum matching number t or has excess larger than $`kr^2`$ by a factor tending to infinity. Choose a common u no larger than the smallest excess among the non-tight islands and with $`kr^2=o(u)`$, decreasing it if necessary to meet the upper cap. Then $`B=o(b)`$ and the condition $`4B`$ is automatic for those oversized islands. Short pieces must of course leave the chosen trim budget. This permits reserves that are $`o(b)`$, unlike a fixed-fraction reserve condition.

## Source classes and trimming

Augment H as in the transfer and take an equitable coloring with a+1 independent classes. At least a classes have b+1 specified vertices by the exact product. The [light-class selection](https://github.com/1337isnot1337/solved-conjectures/blob/8e7922c316cd759e0335c611d08b79d54f5c8388/research/bec-oversized-and-connected-islands.md#a-simultaneous-arbitrary-source-case-with-a-nonedge-matching-reserve) selects r disjoint pairs of such classes. For each pair the number of H-edges across its specified subsets is at most $`3(b+1)/2`$. Each selected class has at most $`128s(b+1)`$ edges into all sampled classes, where $`s=64r`$. Remove vertices of selected degree above $`D_*`$ from each of the selected classes. The sum bound removes at most u vertices per class. Thus every class retains at least $`b+1-u`$ vertices, all of selected degree at most $`D_*`$. The selection only used the degree bound: the class-pair average was at most $`a(b+1)/(a-1)`$, and deleting heavy sampled classes preserved enough good edges for a matching of class pairs.

For every island of type 3, first use the [tight matching classification](https://github.com/1337isnot1337/solved-conjectures/blob/8e7922c316cd759e0335c611d08b79d54f5c8388/research/bec-oversized-and-connected-islands.md#tight-complement-matchings-reveal-saturated-cliques). It gives a saturated clique of order b+1 with no edges to any vertex outside it, and a leftover tail of order t. Allocate one extra unused full color class to each such saturated clique; these placements cannot conflict with the other islands or the core. This is possible since the selected pairs reserve at most $`2r`$ classes and these cliques require at most r more. An empty tail requires no action. Nonempty tails are short pieces, and the original bound k on each inter-island neighbor count persists for all active pieces. The total island union I is unchanged.

## Packing active pieces

Prepack the active pieces sequentially. For each current source pairing and its current target island, the board of pairings forbidden by earlier active islands has row and column degrees at most B. For a row, each source vertex has at most $`D_*`$ neighbors among all selected labels, and each earlier target image has at most k neighbors in the current island. This even gives row cap $`kD_*\le B`$. For a column, there are at most kr target neighbors in all earlier islands, and each past paired source vertex has at most $`D_*`$ selected neighbors. This gives the column cap B. The saturated cliques do not contribute to either count.

For a short piece use the primary independent class. If its order h is at least $`2B`$, select any h members and use Hall on the h-by-h board, whose minimum degree is at least h/2. If instead h is below $`2B`$, choose source labels directly from the entire retained primary class: each successive target has at least $`b+1-u-B-(h-1)`$ legal unused source labels. This is positive for large n since $`B=o(b)`$ and $`u\le(b+1)/32`$. The flexibility of choosing source labels as the tail is packed is what removes the earlier macroscopic lower bound on leftover order.

For a type 2 island, let d be the number removed from its specified primary class X, so $`d\le u`$. At least $`(b+1)/4-u`$ retained secondary vertices have at most one H-neighbor in X, by the class-pair edge bound. Choose $`2(t+d)`$ of these; the inequality $`2t+3u\le(b+1)/4`$ guarantees enough. Drop primary centers with at least two chosen neighbors and then trim the secondary selection by first deleting matched leaves, as in the earlier matching-reserve proof. This gives an induced source matching on exactly $`b+1+t`$ vertices, with at most $`t+d\le t+u`$ edges, plus isolates.

Choose the guaranteed complement matching in the target. Match source edges to target nonedges on the auxiliary board, forbidding an edge pair when either orientation would use a forbidden entry. The disjoint matchings and the static row and column bounds give at most $`2B`$ forbidden auxiliary entries per row and column. Padding the source side with dummy edges gives a perfect matching by Hall because the target matching has order at least $`4B`$. Assign the real edge endpoints. Among the at least $`b+1-t-2u`$ remaining positions only isolates of the chosen source block remain, and their square placement board has minimum degree at least half its order since $`B=o(b)`$. This completes the packing of the island with all earlier inter-island constraints satisfied.

## A sublinear-reserve equality family

Take even $`a=b`$, $`n=b^2+2b`$, $`r=\lfloor b^{1/5}\rfloor`$, k=1, and oversized pieces of order $`b+1+t`$ for $`t=\lfloor b/20\rfloor`$. Join every pair of islands by a perfect matching, and give each island a regular internal circulant of even degree $`b-(r-1)-h`$, choosing $`h=\Theta(b^{3/4})`$ for parity. Give each island vertex h neighbors in the core by cyclically shifted injections, and give the core a strongly spectral regular graph of degree b-h rounded down to even. Every island vertex has total degree b and the core cap is respected. The complement of each island has minimum degree $`t+r-1+h`$. Brandt's forest theorem gives the required matching reserve with $`u=\lfloor h/2\rfloor`$; here $`kr^2=o(u)`$ and $`B=o(b)`$. To see that a fixed-fraction reserve was not forced in this family one can choose the internal complement instead as a split graph with a small cover of size $`t+r-1+h`$, then trim regularity in the target accordingly; this additional choice is not needed for the theorem. In the regular example these minimum-degree certificates have sublinear surplus and are enough for the argument. The island union has size $`O(b^{6/5})=o(\gamma^6 n)`$, so the same core norm and the $`O(bL)`$ incidences involving islands give the upper-cut hypothesis. An a-regular source realizes equality. No claim is made that such a regular internal complement has a sublinear *actual* maximum matching excess.

## Audit and remaining gap

The proof uses Brandt's forest theorem and the Tutte–Berge classification explicitly, and changes the light-class trimming to an absolute per-class budget. It checks forbidden rows and columns against all earlier pieces, allows short tails by injection, and never uses a claimed equitable frugal coloring of arbitrary sources. The unresolved interval for large oversized islands now involves positive reserves comparable to or smaller than $`kr^2`$ (or the general condition $`t+u\ge4B`$ when t is small), rather than every sublinear reserve. The core matrix and rotation arguments are inherited from the attached-island proof.
