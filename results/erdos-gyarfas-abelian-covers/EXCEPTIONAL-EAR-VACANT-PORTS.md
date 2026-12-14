# Vacant ports in the exceptional shared eleven-ear

**Erdős–Gyárfás, [#296](https://github.com/1337isnot1337/solved-conjectures/issues/296).** Research note, self-audited. This restricts a possible continuation of the exceptional scaffold; it does not prove an auxiliary path exists, rule out cubic completion, or resolve the conjecture. No independent review or priority claim.

In the [exceptional shared eleven-ear scaffold](ELEVEN-EAR-SHARED-BLOCK-CLASSIFICATION.md), write the large rim as a cycle of length $n=P-4$, with $P\ge16$ a power of two. The size-two run has short ears $0-a-b-3$ and $2-c-d-5$. The eleven-edge ear adds a three-edge path $U$ from $-2$ to $a$ and a seven-edge path $V$ from $b$ to $1$, through mutually disjoint new interiors. The two still-vacant rim sites of this macro are $-1$ and $4$.

**Claim.** In a graph without dyadic cycles, any path between $-1$ and $4$ internally disjoint from the entire scaffold and of odd length $s$ has $s\ge29$. If $n=28$, it has $s\ge33$. This applies to a conformal alternating exterior ear with these endpoints whose interior avoids the old short and long paths. In a bipartite completion, the endpoints have opposite colors, so the parity hypothesis is automatic.

**Proof.** The following simple paths are in the scaffold. The symbols $U,V$ expand to their entire indicated paths, and backwards traversal gives the same length. All unspecified transitions are single edges except the long rim return explicitly marked below. Each listed sequence has distinct vertices after expansion.

| Return length | Return path from $-1$ to $4$ |
| --- | --- |
| 5 | $-1,0,1,2,3,4$ |
| 7 | $-1,-2,U,a,b,3,4$ |
| 9 | $-1,-2,U,a,0,1,2,3,4$ |
| 11 | $-1,-2,U,a,0,1,2,c,d,5,4$ |
| 13 | $-1,0,a,b,V,1,2,3,4$ |
| 15 | $-1,-2,U,a,0,1,V,b,3,4$ |
| 17 | $-1,-2,U,a,b,V,1,2,c,d,5,4$ |
| 19 | $-1,-2,U,a,0,1,V,b,3,2,c,d,5,4$. |
| $n+5$ | $-1,0,1,2,c,d,5$, the long rim arc from $5$ forwards to $-2$ (length $n-7$), then $-2,U,a,b,3,4$. |
| $n+7$ | $-1,-2$, the long rim arc from $-2$ backwards to $5$ (length $n-7$), then $5,d,c,2,1,V,b,3,4$. |

The new path and any such return meet only at their endpoints, so their sum is an actual simple cycle length. The finite macro provides all odd returns from 5 to 19 inclusive. For odd $s$ from 1 to 11 inclusive select return $16-s$; for odd $s$ from 13 to 27 inclusive select $32-s$. When $n=28$, the two long returns of lengths 35 and 33 exclude $s=29$ and $31$, respectively, by 64-cycles. No enumeration of larger graphs is needed. The long-return bounds use disjointness from the full scaffold; the short-return bounds only need disjointness from the macro.

**Remaining gap.** Cubicity at the two vacant sites supplies two stubs, not a path joining them. The exterior routing may send them to other ports or reuse the existing long ear. The next step is to establish such a connection, or constrain both of those alternatives using the same return-path witnesses. See the linked classification for the original question and prior-art boundary.
