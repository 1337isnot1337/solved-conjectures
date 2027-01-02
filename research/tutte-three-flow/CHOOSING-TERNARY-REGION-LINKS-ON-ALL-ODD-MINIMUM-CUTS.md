# Choosing ternary region links on all odd minimum cuts

Let $`X`$ be the physical wire graph of connected regions with exactly two rooted ternary gain colorings. Each region has two or three occupied label sites, and individual sites outside the regions are allowed. A region permits one additional link between any two of its distinct labels. **If $`X`$ is five-edge-connected and each width-five cut splits two or more regions, the original graph realizes every balanced ternary vertex demand.** A cut splitting a two-label region already meets its fixed link and needs no second region. The construction works with arbitrarily many cuts and any number of regions. It uses published flow results.

For edge connectivity three, if each width-three cut splits at least two regions or splits a two-label region, the same link selection makes the augmented graph four-edge-connected. It supplies an actual three-flow in a globally vertex-minimum four-edge-connected counterexample whenever some region contains more vertices than occupied labels, giving a contradiction. One can also minimize edge count after vertex count when each region has three occupied labels: a connected three-vertex region uses at least two edges and is replaced by one.

## Rounding paths on a tree of minimum cuts

An odd minimum cut cannot cross another minimum cut. If cuts of odd size $`k`$ cross, uncross in both ways. The four nonempty corner shores each have width at least $`k`$. The two uncrossings force equality for all four corner widths and exclude edges between opposite corners. In cyclic order, opposite corner interfaces now have equal sizes, so each original cut has even width, a contradiction. The minimum-cut splits are therefore compatible. To display them by tree edges, fix a site and take the shore missing that site for each split. These shores are nested or disjoint. Order them by inclusion beneath the full site set and place each site at the smallest node containing it. Each tree edge displays its corresponding split, with several sites allowed at one node. If there are no cuts of the target width there is nothing to add for connectivity.

The subtree spanning a region's labels is a path or a tripod, allowing coincident tree positions. If it is a path, choose the two extreme labels. When all positions coincide, any distinct labels can be used. In a genuine tripod, root the display tree and permanently retain the arm whose first edge points toward the root. If none does, permanently retain any arm. The two other arms descend from the common median. The additional link retains the permanent arm and exactly one of the two descending arms.

At each tree edge let $`P`$ be its number of permanently retained paths or arms and let $`O`$ be its number of optional arms. There is a choice for all the regions simultaneously giving that tree edge a link load between

```math
                    P+\lfloor O/2\rfloor
                    \quad\text{and}\quad P+\lceil O/2\rceil.             \tag{1}
```

Start with weight one half on each option. In an outward orientation of the tree, the difference between the two optional-arm indicators of a region is the signed path from one optional endpoint to the other. Thus the vector of optional loads is an integral offset plus $`Az`$, where $`A`$ is the signed path matrix and the region variables satisfy $`0\le z\le1`$. For completeness, if $`B`$ is the reduced incidence matrix of the oriented tree and $`C`$ has the columns of directed links joining the two endpoints, then $`A=B^{-1}C`$ up to column signs. Every square minor of $`A`$ equals, up to sign, the determinant of the matrix obtained from $`B`$ by replacing the corresponding columns by link incidences, divided by $`\det B=\pm1`$. Incidence matrices are totally unimodular. The upper and lower integer bounds in (1), together with the unit box, therefore give an integral polytope containing the half vector. Take an integral vertex. Complementing all of its optional choices produces a second solution to (1).

Each split region contributes precisely one covering arm at a tree edge. Two such regions guarantee positive load under (1), as does any permanent covering arm. The augmentation thus raises every target minimum cut by at least one; all wider cuts already meet the new bound. This proves the claimed connectivity. The same rounding applies to any tree-displayed list of cuts with prescribed deficits whenever its lower bound in (1) covers each deficit.

For the all-demand conclusion use six-edge connectivity of the augmented graph. Every balanced physical demand compresses to the occupied sites preserving the total and label moment in every region. After solving the compressed demand, delete the additional links. Each leaves a nonzero residual moment at its own region because its ends have different labels. The [two-coloring character criterion](REDUCING-TERNARY-BOUNDARIES-BY-ROOTED-GAIN-COLORINGS.md#two-profiles-and-three-site-replacements) supplies the full native orientation. For the minimum-graph conclusion, use a three-flow on the smaller four-edge-connected augmentation and the same lift at zero demand. [Lovász, Thomassen, Wu and Zhang, six-edge-connected modulo orientations](https://doi.org/10.1016/j.jctb.2013.06.003).

## Allowing whole chains of uncovered five-cuts

Root the display tree as above and suppose all the width-five cuts split by no region lie on the union of $`a`$ paths from the root to selected nodes. Call an optional arm private if it contains an edge whose cut splits just its region. Let $`h`$ count these arms, counting an arm only once even if it contains many such cuts. If

```math
                              a+\lfloor h/2\rfloor\le6,                 \tag{2}
```

the original graph still realizes every balanced ternary demand. In particular, when all five-cuts split some region, up to thirteen private optional arms are harmless regardless of their lengths.

Indeed, the complementary integral choices in (1) together omit every private optional arm exactly once. Choose the one omitting at most $`\lfloor h/2\rfloor`$. An uncovered cut either had no carrier or lies on an omitted private arm, since cuts with at least two carriers are covered. Every omitted optional arm descends and lies on a single root-to-node path. Hence all remaining five-cuts occur among the edges of at most six such paths.

Contract all display-tree edges except those still representing five-cuts in the augmentation. The resulting tree has at most seven leaves: a rooted tree covered by six descending paths from its root has at most six bottom leaves and possibly one additional leaf at the root, and contracting tree edges cannot increase this bound. An inclusion-minimal shore of a remaining five-cut lies at a leaf of this contracted tree. Indeed, any further tree edge on that side cuts off a strictly smaller nonempty shore. Strictness follows because display edges represent distinct splits. Thus there are at most seven minimal five-cut shores. If there are no remaining five-cuts, use six-edge connectivity directly. Otherwise the augmented graph is still five-edge-connected, and Li's seven-critical-cut theorem gives all balanced demands there. The native lifting argument finishes the proof. [Li, *Flow extensions and group connectivity with applications*, Corollary 7](https://doi.org/10.1016/j.ejc.2020.103164).

[Exact checks of simultaneous rounding, private arms and native flows](verify_ternary_links_on_minimum_cut_trees.py).
