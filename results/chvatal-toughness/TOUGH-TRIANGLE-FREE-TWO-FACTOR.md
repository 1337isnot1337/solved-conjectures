# Every 20-tough graph of order at least four has a triangle-free 2-factor

15 December 2026. Unrestricted-in-structure partial result toward [Chvátal’s toughness conjecture #390](https://github.com/1337isnot1337/solved-conjectures/issues/390). A spanning 2-factor here may consist of many cycles, all of length at least four. The result does not imply a Hamilton cycle. Same-author written audit; no independent review, formalization, optimality or priority claim.

**Theorem.** Every finite simple 20-tough graph G of order at least four has a triangle-free spanning 2-factor. No separator, maximum degree, or fractional-vector hypothesis is required.

We apply [Hartvigsen’s triangle-free 2-factor criterion, Section 4, Theorem 3](https://david-hartvigsen.net/wp-content/uploads/2024/03/Tri-free-2-matchings-2-25-24.pdf). The following proof turns any violating tri-blossom certificate into a small toughness cut. If G is complete, use any Hamilton cycle. Otherwise its minimum degree is at least 40: deleting the neighborhood of a minimum-degree vertex leaves it and a nonneighbor in separate components.

## A deficient certificate forces sparse incidence

Use the source notation U,W,R,R* and edge partition E1 through E4 of a hypothesized violating certificate. Put W'=W minus R*, and write u=|U|, w=|W'|, z=|R*|. Let K denote the union of center vertices and k the number of centers in the modified clusters. Put A=R union R*, let e_B count its boundary edges in G−U, and put e_4=|E4|. Let P count the modified petals with weights 1 for edge-petals, 2 for one-tip triangular petals, and 3 for two-tip triangular petals. Finally let a_3=|T3*| be the number of wholly W triangles without a selected R* tip.

The source partition (U,K,A,W') is disjoint and exhaustive. The displayed bound of Theorem 3, before division by two, is (4u+2|K|+P-k+2|A|+e_B+2e_4-z-2a_3). A violation therefore gives, with h=w−u,
```text
(P−k) + (e_B−z) + (2e_4−2a_3) < 2h.
```
Each parenthesized term is nonnegative. Indeed each center has an odd positive number of incident petals, and P pays at least one per center-petal incidence, including two per one-tip triangle. Every selected tip r in R* has two distinct triangle edges into the boundary of A in G−U, with no duplicate charge because the selected triangles are edge-disjoint and contain at most one R* vertex. Thus e_B≥2z. The a_3 triangles have their three distinct edges in E4, so e_4≥3a_3. This shows h>0 and gives
```text
P<k+2h,   e_B<4h,   z<2h,   e_4<3h/2.
```
In G−U, let D sum the degrees of W' vertices. On E2 their total incidence is at most 4P/3: each petal has at most 1, 2, or 4 such incidences respectively. On E3 it is at most e_B and on E4 at most 2e_4. Consequently
```text
D < (4/3)k + (29/3)h.                                      (1)
```

## Pay for the number of centers

In G−U−W, every edge between two centers is the center-center edge of a one-tip petal. These edges are a matching on actual vertices by the source condition that each center vertex lies in at most one petal. There are at most P/2 such edges, also after the source's replacements of selected two-tip petals by edge-petals. There is no edge from a center to R: the clusters were constructed from entire connected components of G−U−W, all of whose vertices become centers, with all tips in W; R consists of the remaining components. These are precisely the structural properties used.

Choose one representative in each center. Besides deleting U union W, delete one nonrepresentative endpoint of each intercenter edge that does not join two representatives. At most P/2 extra vertices are deleted. Any remaining intercenter edges form a matching between the representatives, so at least ceil(k/2) different components containing representatives survive. If k≥3, this is a disconnecting deletion, and 20-toughness gives
```text
10k ≤ u+w+z+P/2 < 2w+2h+k/2,
hence k < 4(w+h)/19.
```
By (1), when k≥3,
```text
D < (16w+567h)/57.
```
When k≤2 and w≥10, the same bound follows from (1) because 8/3≤16w/57 and 29/3≤567/57. When w≤9, if k≥3 the preceding bound gives average degree below 11 on W'; if k≤2, (1) gives average at most 37/3. In either small-w case some vertex of W' has degree at most 12 in G−U and hence at most u+12≤20 in G, contradicting minimum degree 40.

## Extract the toughness cut

Hence w≥10, (D<(16w+567h)/57), and, with q=u/w, the average degree in G−U over W' is less than ((583−567q)/57<11). In particular u≥30, because if u≤29 some vertex in W' has original degree at most u+10≤39.

For a nonnegative integer d, the number of W' vertices of G−U degree at most d is at least (w-D/(d+1)). Their induced graph has maximum degree at most d; greedy independent-set selection yields an independent set I with at least ((w-D/(d+1))/(d+1)) vertices. Choose d as follows, using the strict upper bound on D.

- If q≥1/3, choose d=9. Then (|I|>(567u−13w)/5700), and (u/|I|<5700/528<11).
- If q≤1/3, choose d=10. Then (|I|>(44w+567u)/6897), and (u/|I|<6897/699<10).

In each case (|I|>u/11), so there are at least two vertices. Deleting U and the neighbors of I in G−U isolates each vertex of I, because I is independent. The deletion costs at most (u+d|I|), strictly below (20|I|) in both cases. This contradicts 20-toughness. Thus no deficient Hartvigsen certificate exists and the required triangle-free spanning 2-factor exists.

**Scope and literature.** The exact existence criterion is Hartvigsen's result, not reproved here. [Enomoto, Jackson, Katerinis and Saito](https://doi.org/10.1002/jgt.3190090106) give an unrestricted spanning 2-factor at toughness two, not a ban on triangle components. [Hasanvand](https://arxiv.org/html/2205.10874v1) uses a supplied 2-factor of girth at least five for a different connected-factor theorem; this result supplies girth four, not five. Searches for absolute toughness and triangle-free 2-factors found relevant inputs but did not settle priority. A graph that is itself triangle-free and has no 2-factor is a different question. Here the *factor* avoids triangles, even when the original graph has them. Neither excluding longer short cycles nor connecting the factor is obtained.

[Bounded replay](check_triangle_free_factor_charges.js) checks the two branches of the exact certificate-debt arithmetic and the petal-charge inequalities. It does not implement or independently review Hartvigsen's algorithm or replace the written proof.
