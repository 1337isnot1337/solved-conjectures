# G1 — Statement of `Prove2MeErdosNathansonSquarefreePartitions.exists_oscillating_partition`

There exist two sets A and B of natural numbers that are disjoint and whose union is exactly `positiveSquarefreeIntegers`. The same A and B must satisfy the following requirement for every choice of a finite subset F of A and a finite subset G of B.

Exchange F and G between the two sets. Both of these equivalences must hold for that choice.

- `IsAsymptoticBasisOfOrderTwo` holds for the union of A minus F with G if and only if `F.ncard ≤ G.ncard`.
- `IsAsymptoticBasisOfOrderTwo` holds for the union of B minus G with F if and only if `G.ncard < F.ncard`.

Neither subset has to be proper. Either or both may be empty. When the two counts are equal, including when both are zero, the predicate holds on the first resulting set and fails on the second. When F has more elements than G, it holds only on the second set. When F has fewer elements than G, it holds only on the first.
