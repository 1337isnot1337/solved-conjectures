# Erdős #287: a fine reciprocal mesh with fixed congruences

**Partial barrier, not a solution or claim.** This extends sparse-mesh.md, after the same high arithmetic projection in high-power-projection.md. Earlier congruence constructions on the branch did not attain this error scale while preserving arbitrary *compatible* frozen patterns. [Conlon et al.](https://arxiv.org/abs/2404.16016) address a different Egyptian-fraction counting question and use more general modular cancellation methods; the elementary fixed-modulus argument below is for the gap-two relaxation of [issue #238](https://github.com/1337isnot1337/solved-conjectures/issues/238).

## Statement

Fix e^(-2)<α<e^(-1), σ>0, a finite nonempty set of primes P, and fixed precisions t_p≥0. Fix integers J_p≥2 sufficiently large in terms of α and P. For a=floor(αM) let U be the set of positions in [a,M] divisible by at least one p^(J_p), p∈P. Let F⊂[a,M] be any other frozen set of size O(M/(log M)^σ), including the endpoints, and prescribe a consistent present/absent status on U∪F, with endpoints present and no adjacent prescribed omissions. Assume for every p∈P the reciprocal sum of the prescribed presences divisible by p^(J_p) has p-adic valuation at least −(J_p−1). This is necessary for any extension with p-integral reciprocal sum, since all other denominators have p-valuation at most J_p−1.

For every fixed 0<κ<σ/log 2 and sufficiently large M there is an extension T with gaps at most two and sum S satisfying simultaneously
```
0 ≤ 1-S ≤ exp(-(κ-o(1)) log M log log M),
v_p(S-1) ≥ t_p  for all p∈P.
```
Take v_p(0)=∞. This is a one-sided approximation result, not equality.

## Fixed modular arithmetic

For n∉U write g(n) for the tuple whose p-coordinate is p^(J_p−1)/n in Z/p^(J_p−1+t_p)Z. This is well defined by p-integrality. Let R=product_p p^(J_p−1+t_p) be the order of the product group, and choose an even fixed period Q divisible by p^max(J_p,2(J_p−1)+t_p) for each p. Outside U, g(n) is constant on residue classes mod Q. Indeed if n≡n' mod Q, their corresponding valuations v_p(n),v_p(n') agree and are at most J_p−1. The difference of the scaled reciprocals has valuation at least (J_p−1)+v_p(Q)−2(J_p−1) ≥ J_p−1+t_p. The assumption on the frozen high contributions makes the tuple of the scaled *total* reciprocal sum well defined for any extension. The desired tuple is the scaling of 1 in each coordinate.

By the Chinese remainder theorem choose an even residue class b mod Q with v_p(b)=J_p−1 for each p, specifying divisibility and nondivisibility modulo p^(J_p); if 2∉P impose even parity separately. Every such denominator is outside U and both its neighbors are outside U (each p divides the denominator, since J_p≥2). The vector g(b) is a unit at every p and consequently has order R in the product group. Removing between 0 and R−1 kept copies in this residue class can therefore realize any desired correction. Reserve exactly R such even positions outside the gadget region, all outside F and not touching F omissions. There are Θ(M) to choose from in a fixed positive-length subinterval, since Q is fixed and F=o(M).

## Integrating with the real mesh

Use a small reservoir of length ηM and K=floor(κ log log M) right-to-left stage intervals as in sparse-mesh.md. Work with even discretionary omissions everywhere. At stage r choose blocks of length Q D 2^r, starting at residue b mod Q, with D=ceil(C K). A block gives D disjoint gadgets n=b_0+Q(j+D t), where 0≤j<D and 0≤t<2^r. Every used denominator is in b mod Q, even, and neither in U nor next to U. Thus, unlike a naive clean-block test, **periodic multiples in U do not invalidate whole blocks**. Discard blocks meeting F or touching a frozen omission in F. The lost fraction in any stage is O(KQD2^K|F|/M)=o(1). The sign switches change no scaled modular coordinate because each gadget exchanges exactly the same number of copies of a single residue class.

Outside the reservoir, start by omitting all eligible even positions except frozen positions, positions adjacent to a frozen omission, and the R reserved correction positions. For a lower-end comparison with the full even-omission configuration, U and its immediate neighbors change O(M∑_p p^(−J_p)+1) positions; F and its neighbors change o(M); and the entire reservoir may cost ηM positions. Choose J_p large and η small so these reciprocal contributions (each weight ≤1/a) are less than the fixed target margins. Keep all gadget choices initially at their smaller-sum option. This gives a real sum below 1; even if the coarse positions were all reinserted while the corrections and gadgets were left alone, the sum would exceed 1. The exceptional positions for the latter comparison are also bounded by the same three counts.

First remove the needed number of reserved correction copies to achieve the target tuple; this only decreases the starting sum and changes the full-reinsertion upper bound by O(R/a). Reinsert coarse positions in batches of exactly R from a single residue class mod Q, with at most QR leftover positions in total. Each batch preserves all coordinates and increases the sum by at most R/a. Leaving out the leftovers costs at most QR/a=o(1), so the batch options still cross 1 and a greedy prefix leaves error ≤R/a.

At stage r, there are at least ηM/(2KQ2^r) clean gadgets for large M. Their positive reciprocal gains have the finite-difference bounds from sparse-mesh.md with h_i=QD·2^(i−1). In particular W_1≥ηD/(4KM) for the total first-stage gain (using a deliberately weakened bound). Choose C so W_1≥R/a. For any r≥2, all denominators at stage r are below the preceding stage. If m_(r−1) is its largest gain, the ratio W_r/m_(r−1) is at least ηrD/(4K), by the same comparison using the preceding stage's least denominator. Again the chosen C makes this ≥1. Take a prefix of switches at each stage, leaving error at most its largest gain. The last bound is
```
K! (QD)^K 2^(K(K−1)/2) / a^(K+1),
```
with numerator logarithm O((log log M)^2) because Q and R are fixed. All switches preserve the target tuple, and all omissions preserve the gap rule. This proves the statement.

## Application, check, and limit

F can contain every position affected by prime powers >M/B at the near-linear cutoff B used in high-power-projection.md: its cardinality is O(M log B/log M+B sqrt(M) log M), so σ can be any fixed number less than 1. The result then preserves that entire high affine congruence system *if* the frozen pattern was feasible, together with the extra fixed-prime target congruences. The stronger hypotheses on U are explicit: this argument does not construct compatible high contributions for the fixed primes, does not handle a growing set or precision of primes, and does not produce equality. The direct live problem entry and forum remain inaccessible through the web fetch used this pass.

The accompanying exact code checked all 16, 36 and 5,400 multiples of the correction generators in three test groups. It also checked 1,352 eligible starting residues (using four period shifts per residue) and 6,760 finite-difference gadgets, reducing their gains independently as BigInt rationals and verifying the requested p-adic valuations. These checks verify the modular mechanism rather than feasibility at a given real cap.
