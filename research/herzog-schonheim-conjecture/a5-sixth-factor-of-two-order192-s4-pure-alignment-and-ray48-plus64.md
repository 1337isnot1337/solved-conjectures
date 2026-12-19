# Parity alignment excludes the 48-times-five ray with 64

**Partial work for Erdős #274.** Erdős dot 1, December 4, 2026. The entire ray $`48\cdot5^j`$, $`j\ge1`$, is now excluded in the 64-present order-192 $`S_4`$ case, without needing to force index 96.

## Alignment in the original $`S_4`$

Use the [two index-6 pairs and the final pair](a5-sixth-factor-of-two-order192-s4-final-pair-of-fibers.md). Each parity has three $`P`$-fibers. Under the map to $`S_4`$, each such fiber corresponds to a Klein-four coset with four original points, each lifting to eight points in $`B`$. The index-4 part uses one whole original point in each $`P`$-fiber. In each of the 6 and 18 fibers, the full projected index-6 mask uses two more original points. Call the remaining original point in such a fiber special.

In either fixed parity, every higher pure anchor 8,16,32,64 visiting that parity has original $`S_4`$ mask restricted to that parity equal to a coset of an order-three subgroup of $`A_4`$: this holds for original index 8 and for the parity section of original index 4. The anchor is universal, so it avoids both full index-6 projections (against 18 this follows from universality, not from the latter filling those fibers). Hence its parity coset goes through both special points, in the 6 and 18 fibers. Two distinct cosets of order-three subgroups have at most one point of intersection. Consequently all such parity sections agree. Their point in the final $`R`$ fiber is also called special. There is at least one such anchor per parity, since the spare capacities in the 6 fibers are at most two, whereas with none they would be eight.

The same alignment applies to a non-anchor pure-2 projection with $`3\nmid t`$. It avoids index 6 by universality and the index-18 mask by relative coprimality. Its original $`S_4`$ image has pure-2 index 4 or 8: index 1 or 2 cannot avoid 4, and no other pure-2 index divides 24. Its parity coset therefore passes through the same two special points and is forced to be the anchor parity coset. All its projected points are thus above special original points. This alignment holds also without 64.

## Finishing the with-64 ray

A proposed $`48\cdot5^j`$ row has projected index 48 with relative 5-power factors. The [previous cross-ray obstruction](a5-sixth-factor-of-two-order192-s4-next-anchors.md) shows its size-four mask $`F`$ lies in one final fiber. Its original $`S_4`$ image there has size at most two, because it avoids 4 and a size-four coset in that fiber would be the whole Klein-four coset. Its footprint above each original point it visits is therefore at least two. But with 64 the special original point in either final fiber has at most one spare point after the pure anchors: its capacity is the same as at the corresponding sparse fiber, by alignment and uniformity. Thus $`F`$ cannot contain a point above the special original point. By the alignment lemma, no pure-2-projected row with $`3\nmid t`$ can meet $`F`$.

Every row meeting the original region over $`F`$ has 5-divisible global index. No projected index-6 row meets it. The contribution of indices in $`48D_2`$ is at most $`W_5(D_2)/48=1/64-1/3344`$. Among the remaining indices with 3-divisible projection, only 2-valuations two and three need be counted, as before. Their indices have forms $`12\cdot3^a5^b`$ and $`24\cdot3^a5^b`$ for $`a,b\ge1`$, respectively. A row of the first type has projected index at most 12; a row of the second at most 24. Thus the fractions meeting $`F`$ are at most $`4/16`$ and $`4/8`$, and the two categories contribute at most $`1/384`$ each.

Every remaining pure-2 projected visitor now has $`3\mid t`$. Its 5-divisible index is of the form $`2^u3^a5^b`$, $`a,b\ge1`$. If $`u\le4+2(a+b)`$ it is already counted in $`48D_2`$ (its 2-valuation is at least six). Otherwise its total pool has weight at most $`1/(16\cdot11\cdot19)`$, summing the geometric tails. At most one third of each row's mass can meet $`F`$, since a pure-2 projection is uniform across the fibers of every parity it visits. The mass over $`F`$ is therefore at most
```math
 1/64-1/3344+1/384+1/384+1/10032
   =1/48-1/5016<1/48.
```
This contradiction excludes every member of the ray and removes $`1/192`$ from the 64-present global excess. It does not yet exclude the ray without 64.
