# Zero-slack repair for full BEC pieces

**Scope:** An exact-product host-class result under the attached-island transfer, for arbitrary capped source. Direct written self-audit only; no independent mathematical review, formal verification or priority claim. Unrestricted BEC remains open.

## Zero-slack prepacking

Let H,F have order n, maximum degrees at most a,b, with a≤b and (a+1)(b+1)≤n+1. Partition the exceptional target I into q initial banks and p ordered later pieces, each of order at most b+1. Banks are pairwise anticomplete but internally arbitrary. Later pieces are internally arbitrary and may have edges to the banks and one another. At piece Vᵢ let Tᵢ be the union of the banks and earlier pieces. Assume
- each target vertex in Tᵢ has at most one neighbor in Vᵢ;
- the interface has at most 9b/8 edges, and a vertex in Vᵢ has at most b/64 neighbors in Tᵢ;
- q+257p≤a/8.

For sufficiently large b these conditions allow a legal prepack even if every later piece has order b+1. The [previous bank edge-budget proof](bec-edge-budget-for-connector-banks.md) required positive piece slack once the incoming interface had order b edges.

## Find a source class with at most one hard row

Fix a disjoint equitable independent sets of size b+1. Prepack the q banks using q distinct sets. Process the later pieces in order, allowing a bounded number of helpers to be taken from outside the current class. To choose a class, disqualify any class already used as a bank or piece, and every class that contains an earlier helper. At most q+257(i−1) classes are thus disqualified because each piece will use at most 256 helpers. On the board of any class against current Vᵢ, call an entry forbidden if its placement conflicts with an earlier placement.

Over all a classes, the sum of forbidden entries is at most 9ab/8: each incoming target edge has a fixed earlier preimage whose H-degree is at most a, and each such source neighbor is in at most one of the classes. Thus the number of rows across all classes with defect greater than 3b/4 is at most 3a/2. At most 3a/4 classes contain two or more such rows. At most 9a/128 classes have more than 16b forbidden entries. Including the disqualified classes, fewer than (3/4+9/128+1/8)a<a classes are excluded. Choose a remaining class C with at most one hard row and at most 16b forbidden entries. All its labels are currently unused.

Each row, including any hard row, has defect at most a: for each earlier source neighbor, its image has at most one neighbor in the current target piece. If the piece is full and C has a hard row, assign that row to any legal column before any other repair. At least one legal column exists since |Vᵢ|=b+1>a. If the piece is not full and there is a hard row, simply discard it, a loss already paid for by the one unused slot.

## Repair the hard columns without using any extra slots

Call a remaining column bad if it had defect above b/16 on the original board for C. There are at most 256 bad columns. Give each an unused helper outside C which is legal there against earlier assignments, nonadjacent to current helpers, nonadjacent to the special hard row if one was assigned, and has at most one H-neighbor in C.

These requirements always leave a helper for large b. Used source labels, including current placements, number at most (q+p)(b+1)+256p≤n/8+o(n). Excluding C costs at most b+1≤n/a, and in a nontrivial run p≥1 implies a≥2056. At most n/2 labels have two or more neighbors in C. Legality at the fixed column excludes at most ab/64≤n/64 labels. The nonadjacency requirements to the current helpers and any special row exclude at most 257a=o(n) further labels. The combined count is below n. The use of a helper from a new equitable class disqualifies just that class at subsequent stages, so the bound for the next class choice holds as stated.

After assigning d helpers, delete their at most d neighbors in C. Where a hard row was assigned, remove its already assigned label from the pool. Where it was discarded, the pool had one surplus label. Thus the remaining pool has size at least the number of remaining columns. Rows have original defect at most 3b/4 and columns have original defect at most b/16; restricting the board can only lower these defects. If the number of remaining columns is at most the pool size minus b/16, fill greedily. Otherwise it exceeds b+1−257−b/16, and so exceeds 13b/16 for large b. On an equal-size subboard the sum of the row and column defect bounds is 13b/16; Hall holds by the two-range argument. The assigned labels are independent within this piece, including the helpers and special label, and all edges to earlier pieces were respected. This proves the prepacking theorem without any piece-size slack.

Apply the lemma to the augmented source in the [attached-island transfer](https://github.com/1337isnot1337/solved-conjectures/blob/08adbaf56cba3cd8a2dd39be1e813eb679cfc16e/results/bec-matched-triangle-factors/ATTACHED-DENSE-ISLANDS.md), retaining its full cut, core and interface conditions.

## Balanced equality family with every later piece full

Let even a=b, n=b²+2b, and r=floor(sqrt(b)). For each i take a bank clique Bᵢ of size b and a full later piece Lᵢ of order b+1. For each Lᵢ start from a complete graph and delete a 4-regular circulant on those b+1 vertices, for example the edges of mod b+1 differences ±1 and ±2 for large b. Join Bᵢ by a matching to b of the Lᵢ vertices. Each bank vertex is then saturated. Designate one bank-matched vertex in every Lᵢ, and join the designated vertices of successive pieces along a cycle of pieces. Thus each pair of linked pieces has one edge, with two such edges incident at the designated vertex of each piece. The incoming interface of any Lᵢ in any order has b to b+2 edges, each earlier vertex sends at most one, and the maximum incoming degree at a current vertex is at most three. Also q+257p=258r≤a/8 for all sufficiently large b. Every Lᵢ is full size, so even one slot of required slack would exclude the given decomposition.

Attach each Lᵢ vertex to one distinct core vertex and attach no bank vertices. The designated vertex of each Lᵢ has total degree (b−4)+1+2+1=b; its other vertices and all core vertices respect cap b. Use a regular core circulant of degree b−2 with nontrivial eigenvalue magnitudes O(sqrt(b log n)), as in the [earlier balanced witness](bec-balanced-clique-piece-slack.md#transfer-and-an-exact-degree-witness). The core has high degree and sparse neighborhoods, and the core–island interface degree is one. The exceptional union has order L=r(2b+1)=O(b^(3/2)), so the same spectral centered-cut bound is o(log⁻² n) after normalization on eligible cuts. A b-regular source attains exact product n+1. Every capped source packs against these targets.

## Audit

The hard-row assignment is made before any helper takes a column, since that row may have only one legal position. The special preimage is protected during helper selection. Each helper costs at most one class label and fills one slot. The source-color choice excludes all classes touched by previous helpers; it never assumes unused classes remain pristine by chance. The zero-slack mechanism uses the per-earlier-vertex degree-one orientation and a linear total incoming edge bound, and the full host claim retains all transfer hypotheses. It is not an unrestricted solution or a priority claim.
