# Many odd leaf ports by tight-cut comparison

**Scope.** A sufficient theorem in the balanced complete-interface separator slot model, for Chvátal’s toughness conjecture. It does not establish the requisite separator or common attachment in general graphs. No independent review or priority claim. Retained on research under the consolidated publication policy.

Let t≥1 be an integer Hall reserve and L=q−1, with q the number of labels and L≤2t. Take dedicated spanning trees on disjoint parts C_0,C_1,…,C_k, covering all labels. A dedicated tree edge uses a physical slot eligible for exactly its two endpoints. For each i>0 there is a distinct physical connector eligible exactly for {h,x_i,y_i}, where h is the same label in C_0 and x_i,y_i lie in C_i at **odd** distance in its dedicated tree. All other slots can be arbitrary. Choose one of x_i,y_i as the endpoint paired with h on connector i. At full width L=2t, a safe simultaneous choice exists whenever
```text
k ≤ ceil(t/2).
```
More generally put delta=2t−L≥0. It suffices that k≤delta+max(0,ceil((L−t)/2)). Each choice once fixed defines a tree on all labels, with one physical slot per edge. “Safe” means its incidences can be extended to a balanced connected assignment.

## Proof

Write s(I)=|N(I)|−p(I) and sigma(I)=s(I)−t for proper nonempty families. Only families excluding h can have a foreign selected connector, since all connector pairs contain h and the remaining selected edges are dedicated. For I excluding h, put m(I) equal to the number of noncrossing dedicated tree edges, and r(I) equal to the number of connectors whose two leaf ports both lie outside I (so the connector is not seen). A connector is foreign precisely when its ports are split by I and the chosen port lies outside. If b(I) connectors are foreign, the exact doubled-Hall debit is L−m(I)−r(I)+b(I): the seen connectors incur debit one per connector plus one for each foreign connector, and dedicated edges give their crossing count. The required inequality is
```text
b(I) ≤ delta + m(I) + r(I) + 2 sigma(I).
```

Among all nonempty families excluding h, choose I_0 minimizing g(I)=m(I)+r(I)+sigma(I). For a connector whose ports are split by I_0 choose the port inside I_0; choose arbitrarily when its two ports have equal membership. There is nothing to prove if there are no outside families.

**I meets I_0.** A connector can be foreign to I only if its leaf ports have equal membership in I_0, or they are split oppositely in the two families. For every equal-membership connector its odd dedicated path has a noncrossing edge in I_0. These paths are in distinct parts, so the first type counts at most m(I_0). For every opposite split the connector slot is visible to both families but invisible to their intersection (h is excluded from both, and the two leaf ports have opposite memberships). The exact coverage identity
```text
s(I_0)+s(I)−s(I_0∪I)−s(I_0∩I)
 = number of slots visible on both sides but not to their intersection
```
bounds the number of these opposite splits by sigma(I_0)+sigma(I), since the intersection is nonempty and the union excludes h. Therefore
```text
b(I) ≤ m(I_0)+sigma(I_0)+sigma(I)
     ≤ g(I_0)+sigma(I) ≤ g(I)+sigma(I).
```
This is strong enough even with delta omitted.

**I disjoint from I_0.** Each dedicated edge crossing both families supplies a common visible slot; there are at least L−k−m(I_0)−m(I) of them. At least k−r(I_0)−r(I) connector slots also see both. Hence at least L−m(I_0)−m(I)−r(I_0)−r(I) slots are common visible. Disjointness, the identity above and the proper union imply that the common-visible count is at most t+sigma(I_0)+sigma(I). Thus g(I_0)+g(I)≥L−t, and by minimality g(I)≥max(0,ceil((L−t)/2)). Now b(I)≤k≤delta+g(I)≤delta+g(I)+sigma(I), as required. Families containing h incur at most L already. Therefore doubled Hall fills the remaining seats with the fixed tree preserved, and Euler orientation gives the two quota assignments.

Attribution: the coverage identity and odd-leaf switching appear in the repository’s [rank-three connector proof](https://github.com/1337isnot1337/solved-conjectures/blob/0241d20af6277e6f5f089649d3f0d0a4b7267503/results/chvatal-toughness/SEPARATOR-RANK-THREE-CONNECTORS.md), including two-leaf regimes and more general center ports there. Here the new step is a single minimum-potential family choosing all leaf ports, with a separate disjoint-family estimate that allows a growing number of odd ports at full width. No claim is made that the minimum potential can be found in polynomial time or that the numerical criterion is necessary.

### A strengthening when low-potential cuts intersect

One may choose I_0 only among the families avoiding h with m(I)+r(I)+2sigma(I)<k−delta, because every family outside this collection is safe for any choices. If that collection is empty, any choices work; if its minimum-potential member meets every other member, the intersecting-family proof works for any k. In particular pairwise intersection of the vulnerable families suffices. With a nonempty collection and g_0 the minimum there, the disjoint-family proof also gives g(I)≥max(g_0,L−t−g_0), sharper than the half-threshold when g_0 is far from its midpoint. Thus one can replace the half-threshold by this computed maximum without assuming all vulnerable cuts intersect.

At full width the improved test in particular covers **all** possible k if there is a tight h-avoiding family crossing every dedicated tree edge. Every odd port pair is then split, so this family has m=r=sigma=0. If vulnerable, it can be used as I_0; any disjoint family has g≥t by the earlier inequality. Since there are at least two labels in each leaf part and at least one central label, k≤t automatically at full width. This case can genuinely require choosing the ports: the planted tests include an alternating tight family, and changing any one of its selected inside ports makes that same family fail the doubled-Hall test.
