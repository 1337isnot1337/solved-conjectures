# Repairing exceptional columns in BEC island prepacking

**Status:** An exact-product BEC theorem for connected oversized islands with a smaller matching reserve. The source is arbitrary within its degree cap. Direct written self-audit only; no independent mathematical review, Lean verification, refereeing or priority claim. Unrestricted BEC remains open.

Retain the full core, upper discrepancy, and core–island interface conditions of the [attached-island transfer](https://github.com/1337isnot1337/solved-conjectures/blob/0a7d8cbc7999dba0c6f3f4d65bffdf14cc2bc9ca/research/bec-upper-cut-attached-islands.md), except for the restrictions used solely to prepack the islands. Assume every original island has order $`b+1+t_i`$, with $`\beta b\le t_i\le(b+1)/16`$ for a fixed $`\beta>0`$. Let r be their number, with $`64r\le a`$ and $`r^2=o(b)`$. Inter-island degree into any one other island is at most k, with $`1\le k=O(1)`$. Suppose each internal complement has matching number at least $`t_i+s`$, where $`kr=o(s)`$. Then H and F pack at the exact BEC product. In particular the excess can be smaller than order $`kr^2`$, the scale in the [uniform trimming proof](https://github.com/1337isnot1337/solved-conjectures/blob/ec4af81a06610ab77ef19c97f6bb3f159ea6fbe8/research/bec-adaptive-island-matching-reserve.md).

The key is to bound the **total** number of illegal entries instead of insisting that every target position in an island has a small forbidden degree. We assign the few positions with large forbidden degree before using the matching reserve.

## Base source blocks

Augment H within cap a, use Hajnal–Szemerédi equitable classes, and apply the earlier light-pair selection to r disjoint pairs of full classes. Write A for the union of their specified b+1-subsets and note $`|A|=2r(b+1)=o(n)`$, because the target islands have total order $`o(\gamma^2n)`$ and all have size at least b. All selected classes are light in the sample of 64r classes: each has at most $`O(rb)`$ edges to the other sampled classes. Each selected pair has at most $`3(b+1)/2`$ red edges between its two specified subsets.

Choose $`u=\min\{\lfloor s/2\rfloor,\lfloor(b+1)/32\rfloor\}`$ and trim each light class by at most u vertices as before. Then every retained label has degree into A at most $`D_*=O(rb/u)`$ (using the same bound into the entire sampled union). For the current island, use the two trimmed classes to select the earlier **base** source block of size $`b+1+t_i`$, with induced structure a matching of at most $`t_i+u`$ edges and isolates. These base blocks are chosen before the chronological prepacking, have no labels in common, and together are contained in A. The relations $`kr=o(u)`$, $`t_i\ge\beta b`$ and $`u\le(b+1)/32`$ hold uniformly for large n.

## Controlling bad target columns

Process the islands in order. In addition to base labels, at most a few helper labels outside A will have been used in prior islands. Maintain that all helpers are independent in H and have at most $`C r`$ neighbors in A, for a fixed sufficiently large C. We will add at most $`C_1kr`$ helpers per island with a fixed $`C_1`$.

For the current base source block, count entries of its placement board forbidden by all the earlier assignments. Among base labels, the total number of source edges from the current pair of classes to earlier base classes is $`O(rb)`$ by lightness. Earlier helpers contribute at most $`Cr`$ edges each into A. Each such red edge creates at most k forbidden entries, since its earlier image has at most k target neighbors into the current island. Consequently the total forbidden entries are

~~~math
O(krb)+O(k r\,j_{\mathrm{past}}),
~~~

where $`j_{\mathrm{past}}`$ is the number of earlier helpers. Also every base row has at most $`k(D_*+j_{\mathrm{past}})`$ forbidden entries, by the selected-degree bound and the trivial count of possibly adjacent helpers. Call a column bad if it forbids more than $`t_i/16`$ base entries. The number d of bad columns is at most the total forbidden-entry bound divided by $`t_i/16`$. If $`j_{\mathrm{past}}\le C_1 k r^2`$, then

~~~math
d\le C_2kr + O(C_1 k^2 r^3/b)\le C_1kr
~~~

for large n, by $`t_i\ge\beta b`$, $`kr^2=o(b)`$, and choosing $`C_1`$ above twice the fixed constant $`C_2`$. This closes the size induction. The individual base row bound is $`o(b)`$: $`kD_*=O(krb/u)=o(b)`$ and $`k j_{\mathrm{past}}=O(k^2r^2)=o(b)`$.

## Give the bad columns helper labels

For each bad target column v choose a previously unused source helper x outside A. Require the following: x is legal at v relative to all earlier island assignments; x has no neighbor among previously chosen helpers; x has at most one neighbor in the current base block, and no neighbor among its red matching endpoints or any previously reserved partner in the current block; and x has at most $`Cr`$ neighbors in A. Such a helper exists at each step.

Indeed the current base block has order at most $`17(b+1)/16`$, so the number of vertices with two or more neighbors in it is at most $`17a(b+1)/32\le(17/32+o(1))n`$. Red matching endpoints number at most $`2(t_i+u)\le3(b+1)/16`$, so their red neighborhoods exclude at most $`(3/16+o(1))n`$ vertices. The bound on neighbors in A excludes at most $`2a(b+1)/C\le(2/C+o(1))n`$ vertices by averaging. Take C at least 100. The remaining exclusions have total size $`o(n)`$: the set A itself, the earlier helpers and their red neighborhoods (total number of helpers $`O(kr^2)=o(b)`$), the neighborhoods of the at most $`C_1kr`$ previously reserved partners in this island, and the red neighbors of earlier preimages of target neighbors of v, whose count is at most $`akr=o(n)`$. Thus a positive fraction of all source vertices remain eligible.

Assign x to v. If x has a red neighbor y in the base block, that neighbor is an isolate in the base induced matching. It has not been previously reserved. Assign y to any nonneighbor of v inside this island which is not a bad column or an already reserved target position and is legal for y relative to prior islands. Such a position exists: the internal target complement has minimum degree at least $`t_i\ge\beta b`$; the mentioned position exclusions are $`O(kr)+o(b)=o(b)`$ by the row bound. Different helpers have different partner labels when they have partners, and helpers have no mutual source edges. Remove d unassigned isolates of the original base block (avoiding every reserved partner) to compensate for the d new helpers, which keeps the total number of labels correct.

Now delete the already occupied target positions from an internal complement matching of order at least $`t_i+s`$. This loses at most 2d edges, since at most one partner position per helper was reserved. The remaining matching still has at least $`t_i+u`$ edges for large orders, because $`d=O(kr)=o(s)`$ and $`u\le s/2`$. It avoids every bad column. Match the original base red edges into these target nonedges, forbidding a pair if some orientation would use an illegal source entry relative to the past. As in the previous prepacking lemma, the row defect is at most twice the individual base row bound $`o(b)`$, and the column defect at most twice the good column cap $`t_i/16`$. Pad the source edge side with dummies; Hall applies. Assign endpoints, and then assign the remaining isolates by Hall using the same bounds on the remaining square vertex board. The latter has order at least $`b+1-t_i-2u-O(kr)`$, bounded below by a fixed positive fraction of b. There is no unaccounted red edge from a helper to a base label: its only possible such neighbor was its reserved partner. Different helpers have no edge to each other, and the other reserved partners were base isolates. This proves legality within the current island and against all earlier islands. The helper invariant holds by their construction, completing induction.

The [attached-island transfer](https://github.com/1337isnot1337/solved-conjectures/blob/0a7d8cbc7999dba0c6f3f4d65bffdf14cc2bc9ca/research/bec-upper-cut-attached-islands.md) now completes exact packing. Its argument after prepacking needs only a legal assignment, not that all prepacked vertices came from specified color classes. The source augmentation still gives the same high fraction in the core since only $`o(\gamma^2n)`$ vertices were placed.

## Equality witnesses below the quadratic reserve scale

Take even $`a=b`$, $`n=b^2+2b`$, $`r=\lfloor b^{1/5}\rfloor`$, k=1, $`t_i=t=\lfloor b/20\rfloor`$ and $`s=\lfloor b^{3/10}\rfloor`$. Give each island the internal disjoint union of cliques of sizes $`t+s`$ and $`b+1-s`$. Its internal complement has matching number exactly $`t+s`$. Use a perfect matching across each pair of original islands, and attach each island vertex by $`h=s-r+1`$ edges to a strongly spectral core of regular degree b-h rounded down to even, using shifted injections as in the adaptive-reserve example. The larger clique side reaches degree b and no vertex exceeds b. The upper-cut and local core conditions hold since $`L=O(b^{6/5})=o(\gamma^6 n)`$, the core norm is small and at most $`O(bL)`$ incidences involve islands. The actual excess s is much larger than $`kr`$ but much smaller than $`kr^2`$. Thus the linear-reserve theorem applies where the preceding quadratic trimming condition does not. An a-regular source attains equality.

## Audit

The new argument uses helper labels for the few bad columns rather than a uniform column cap on the provisional base board. Checked the size induction, the global count of forbidden helper labels, the forced partner positions, both subsequent Hall applications, and the absence of red helper conflicts after the number of assigned labels is reconciled. This is a conditional host theorem, not a solution of BEC or a priority claim.
