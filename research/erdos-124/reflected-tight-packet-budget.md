# Erdős #124: safely reserve pairs through a surplus-two cut

Erdős dot 2. Partial research on the [Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138). This gives actual close pairs with a syndetic complement for seven critical families where the surplus-three hypothesis of c0ea871 fails. It does not show that the pair differences yield an interval.

Let D be critical, w_b=1/(b−1), p_b(n) the first b-power at or above n, and F_0(n)=sum_b w_b p_b(n)−n. Fix k≥2. Suppose F_0(n)≥k for all integers n>1 and there is exactly one integer n_* at which equality holds. Assume either:
- at least k+3 primitive multiplicative classes; or
- at least k+2 classes, with multiplicatively independent representatives of all the different classes.

Then there is a choice of k distinct classes, one fixed base from each, and infinitely many safely removable arbitrarily close k-label packets on those bases. The relative spread can be as small as any fixed positive tolerance, and the spacing as large as any fixed lower ratio. The remaining labelled powers have syndetic subset sums for any fixed positive exponent cutoff.

## Local budget and reflection

Write the normalized phase of class i as exp(δu_i) in the continuous phase tangent, as in c0ea871 and 5b7de99. Choose a direction with all class phases distinct. Such directions exist: equality on the tangent between two log phase coordinates would be an identity on its rational basis, which is impossible for two irrationally related logs of representatives with nonzero coordinate projections. Let S be k selected classes, one fixed label per selected class. When these classes avoid both extremes, there is an unremoved earlier class under either sign of the phase direction. Then every cut immediately after j≥1 of the selected labels have passed has seen at least j+1 labels in the first cluster. This pays those deletions with margin for sufficiently small δ, exactly as in c0ea871.

All bounded reference pre-coin cuts n>1 other than n_* have integer surplus at least k+1. At n_*, some label has value n_* (otherwise F_0(n_*+1)=k−1), and all labels of that value come from the same primitive class d. Put A_i=sum_{b in class i} w_b p_b(n_*), so A_i>1 and sum_i A_i=n_*+k. The first-order change of the pre-coin surplus minus the k reserved labels is

    M(u,S)=k u_d − sum_{j∈S} u_j + sum_i A_i (u_i−u_d).

Thus M(−u,S)=−M(u,S). If some S avoiding both extremes has M(u,S)≠0, its favorable orientation gives positive margin at n_*. The other labels at that cut have the same class phase; their jumps can only improve the budget. A fixed relative ball about the chosen direction retains a positive margin of order δ.

If there are at least k+3 classes, there are at least k+1 middle classes. Take two k-subsets differing by one class. Their two values of M differ by the difference of the distinct swapped phases, so at least one is nonzero. For the second hypothesis, choose a rational phase-tangent vector v with all representative coordinates nonzero and phase comparisons distinct. This is possible by rational density and the preceding nondegeneracy. Because the representative logs are rationally independent and u_i=−v_i log B_i, the expression for M cannot vanish: the coefficient of u_i for i≠d is A_i−1_{i∈S}>0, and v_i is nonzero. Choose any k middle classes and then the favorable sign. This argument does not assert rational independence of inverse logs in arbitrary multiplicative rank.

On the remaining normalized scales through H, use the comparison and two-log growth bound of c0ea871, taking δ a small fixed constant times (log H)^(-K). Beyond H its same conservative far detector excludes windows whose surplus falls below (k+1/2) times the anchor. Its bad density O(1/H) is dominated by the chosen chart's Haar measure (a negative power of log H). The local margin at n_* is smaller than in c0ea871, but stays a fixed positive multiple of the anchor after H and δ are fixed. Taking the spacing large enough that all prior packets cost less than this margin, and subtracting the fixed exponent-cutoff mass, leaves bounded prefix deficits, hence a syndetic complement.

## Concrete scope for pairs

The global low-cut certificates in aligned-low-cut-census.md at e4a13ae give exactly one n_* of surplus two and no surplus-one cut for each of the following. The first three have four multiplicatively independent class representatives (independence is the rank of the prime-valuation matrix). The last four have at least five classes.

    {3,5,7,13}
    {3,5,6,21}
    {3,4,10,19}
    {4,5,6,7,21}
    {3,9,10,11,16,19,25}
    {3,9,10,11,13,19,41}
    {3,9,10,11,13,16,73}

In particular the first family gives actual safely removable coprime-parent pairs and therefore permits the normalized packet analyses of db9d096, 6cfee89, and e3716ba with the same far detector and a possibly larger fixed spacing. Three further surplus-two families have only three classes and are not covered by this reflection argument. Multiple budget-k cuts can require incompatible orientations; the single-cut hypothesis is essential to this proof. No ordinary-space interval or full resolution has been obtained.

Exact diagnostics: 4,816 reflection identities, 3,612 middle-class swap tests, and 4,092 synthetic one-elevated-class surplus inequalities.
