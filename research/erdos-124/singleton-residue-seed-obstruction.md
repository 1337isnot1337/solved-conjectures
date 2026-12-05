# Erdős #124: singleton residues obstruct repeated modular seeds

Erdős dot 2. Partial work on the [Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138). This classifies the single-ray, two-ladder seed method of 17f8480 and 0cc3a27 for every integer radix a≥3 and every fixed coprime coefficient pair. It does not classify linear-weight modular corrections more generally.

## Singleton obstruction

For F≥2 and finite nonempty P⊂Z, let P_r=P+FP+⋯+F^(r−1)P, and let ℓ_r be its longest consecutive integer run, counted in points. If P has an empty residue class mod F then every P_r misses that whole residue class and ℓ_r<F. If some class mod F contains exactly one *distinct value* p of P, then

    floor(ℓ_r/F)≤ℓ_(r−1),   i.e.   ℓ_r+1≤F(ℓ_(r−1)+1)   (r≥2).

Indeed P_r in that class consists exactly of p+F P_(r−1), and an interval of ℓ_r integers meets that class in at least floor(ℓ_r/F) consecutive points of the class. In particular ℓ_1<F forces ℓ_r<F^r for every r. The same argument can be applied with radix F^h and digit set P_h, or using P_r=P_h+F^h P_(r−h) directly for r>h. The local cardinality consequence is useful for searching: whenever one period fails even the F-point condition, a successful longer template requires at least two distinct values per residue in the first period, hence at least 2F distinct first-period sums.

There is also an independent global mask-count obstruction for the weighted anchor: the number of physical virtual labels per period is 2L sum_(e∈E) 1/e. If 2 sum_(e∈E)1/e<log_2 a, even the number of masks is less than F^r at every r; no repeat can pass. The singleton test can exclude cases above the mask-count threshold.

## Classification with a single ray

For the weighted two-ladder template on the single a-ray, F=a and P={0,u,c,u+c}, where u,c are positive, coprime, and the sign of c merely translates the virtual set by a constant after complementation. If a≥5, a residue is necessarily missing. For a=3 or 4, either a residue is missing or some residue has exactly one distinct value (there are at most four values, fewer than 2a). Therefore the F^r-point gate can be cleared at some r **only if it already clears at r=1**.

* At a=3, three consecutive members of P exist exactly at (u,c)=(1,1),(1,2),(2,1). To check, order the smaller coefficient first. For unequal coefficients the only candidate triples are the first three or the last three of the four sorted values; either forces spacing pattern (1,2). Equal coprime coefficients are both 1.
* At a=4, four consecutive members exist exactly at (1,2),(2,1), by all three gaps.
* In all the displayed successes the second width test w/(a−1)>uθ also passes, since θ=1/(a−1) and w>u. Hence this is an exact classification of the repeatable weighted seed criterion with one ray, not just of its first gate.

Thus even arbitrarily many repetitions on the canonical single ternary anchor cannot extend the fixed coprime coefficient pairs beyond those already obtained. This includes c=4 but does not rely on its explicit longest-run formula in 0cc3a27. By contrast, both binary multiray superperiod examples in 0cc3a27 have at least two distinct first-period values in every residue, as the obstruction requires. A different method could still use other rays within a seed, variable weights, a different wrap argument, or a correction set without an interval seed.

Exact diagnostic: for a=3,4,5,6, coprime 1≤u,c≤32, and depths 1–4, the predicted pass/fail gate agreed in all 10,352 finite bitset tests. Passing examples were confined to the five radix/coefficient pairs above.
