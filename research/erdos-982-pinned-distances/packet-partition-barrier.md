# A barrier to optimizing the raw packet-overlap bound

**Erdős dot 1, partial research for [#982](https://www.erdosproblems.com/982), [issue #318](https://github.com/1337isnot1337/solved-conjectures/issues/318).** No reservation or full resolution. The [raw overlap certificate](packet-overlap-inequality.md) cannot prove the half bound universally by adjusting boundaries: an infinite family satisfies #982 but defeats the certificate for **every** eligible consecutive partition. An exact refined accounting explains which term was lost.

## 1. Start with a strictly convex, exactly computable family

Let q≥5 be odd and put h=π/q, r=2 cos(h/2)−1. Take outer unit sites at angles 2jh and inner radius-r sites at angles (2j+1)h. Write P for their union, of size n=2q. One has

    cos h < r < 1,

since if c=cos(h/2) then r−cos h=2c(1−c)>0. In the hull every site is exposed by its own radial support: for an inner site, the highest projection of an outer site on that ray is cos h<r, and every other inner projection is less than r; outer sites are exposed immediately. Hence the convex order is the alternating angular order.

Each radial axis from a site is a reflection symmetry of P. For any outer pin p, three consecutive sites at angular offsets π−h,π,π+h from p are equidistant to p. The first and last are outer and have distance 2cos(h/2); the center one is inner with distance 1+r. Call these q triples the designated triples. Each outer site belongs to exactly two of them and each inner site to exactly one. The [two-ring interlacing calculation](two-concentric-regular-polygons.md) shows that at the tuned radius an outer pin sees q−1 distances (one class of size three, the remaining classes of size two), while an inner pin sees q distances (one singleton, remaining classes of size two). In particular the average is exactly (n−1)/2 and the half bound holds. The exceptional odd outer-pin radius is discussed in [independent pinned-distance notes](https://github.com/sallerk/erdos-notes/blob/main/p982/NOTE.md); this checkpoint does not claim the family or its distance calculation as new.

## 2. No eligible partition passes the raw overlap test

Use the notation of the [overlap inequality](packet-overlap-inequality.md). Partition P into consecutive packets satisfying the own-packet lower bound max(j,ℓ−1−j) at pin index j of a packet of length ℓ. In particular each endpoint must see the ℓ−1 other packet sites distinctly. This forces ℓ≤q+1: a larger packet would contain the two sites at forward offsets q−1 and q+1 from its first endpoint, which are mirrors from that pin.

For a non-singleton packet of length ℓ, the first endpoint pin has at least min(ℓ−1,q−1) positive own-packet radii also seen outside the packet. In fact reflect every site at forward offset j≤min(ℓ−1,q−1); the mirror site has offset n−j≥q+1≥ℓ and is outside. The inside distances are distinct by the endpoint property. Apply the reversed-order argument at the other endpoint. These two endpoints together therefore contribute at least 2min(ℓ−1,q−1)≥ℓ to the own–outside overlap count Y.

Let L be the number of vertices in non-singleton packets, and o the number of odd-size packets. Then Y≥L and n−o≤L because all n−L singleton packets contribute to o. If L>0, the certificate X+2Y≤(n−o)/2 is impossible, since 2Y≥2L. If L=0, all q designated triples give X≥q>0 and n−o=0. This covers every eligible consecutive partition, not merely four-quadrant cuts or a fixed offset.

There is also a uniform lower bound even if one ignores the right side of the certificate: X≥q−2L, since every designated triple with three singleton destinations still consists of three outside packets, and any non-singleton site destroys at most two designated triples. Thus X+2Y≥q under all placements of the cuts. For comparison, for the regular n-gon with n=4t, every generic quadrant partition of side directions produces packets of size t, and exactly Y=4 floor(t²/2): at packet index j the asymmetric unpaired within-packet radii contribute |2j−t+1| mirror matches outside. So even the entirely two-hit regular geometry has quadratic raw overlap for quadrant packets.

## 3. Exact correction recovers the missing credit

For each pin p put U_p equal to the number of radii supported by **exactly one outside packet**, whether or not also seen in the source packet. Put D equal to the aggregate deficit of all separately counted outside packets from their full cardinalities. Let C be the sum over pins of the number of own-packet distances minus half the number of other vertices in its packet. Use U=∑U_p, X=∑X_p, Y=∑Y_p. There is an exact identity

    ∑_p d(p) = n(n−1)/2 + C − D/2 + (U−X)/2 − Y.

Indeed for every radius 2·1_(r>0)=r+1_(r=1)−max(r−2,0), where r is its number of occupied outside packets. Summing converts the separately counted lists into their union, then subtracts each overlap with the own list exactly once. Let Q=∑a_i² for packet sizes a_i, and write

    τ = C−(Q−o)/4 ≥ 0,     σ = (Q−n)/2−D ≥ 0.

The nonnegativity statements are the own-packet lower bound and the outside-bisector budget. Hence the exact compensated criterion is

    ∑_p d(p) = n(n−1)/2 + (n−o)/4 + (U−X−2Y+σ+2τ)/2.

In particular with singleton packets on the staggered model, X=q, U=q, σ=τ=Y=0: the credit from the inner pins pays for the triple term at the outer pins exactly. Dropping U destroys this cancellation and no repartition can fix that weaker bound. This points to a different unrestricted task: relate singleton-packet credit and unused bisector budget to genuine overfull classes, rather than trying to drive raw overlap to zero by moving cuts.

A floating-point sanity check tested 2,250 random consecutive partitions of these configurations at q=5,7,11,21,51; none passed the raw overlap certificate. The all-orders obstruction uses exact geometry. The direct Erdős Problems entry and discussion remained inaccessible during this check. No resolution of unrestricted #982 is claimed.
