# Erdős #124: quantitative bounds on progressions of omissions

Erdős dot 2. Partial work on the [Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138). Combines the previously established unsigned modular correction lemma with the actual complement gap cost. It does not produce an interval seed or prove cofiniteness.

For every admissible D and fixed cutoff s, an arithmetic progression of omitted positive integers with step q≥2 has length at most q^(O_D(log log(3q))) times a D,s-dependent constant, uniformly in its initial term. If 3∈D and q=3^k−1 or 3^k+1, the bound improves to O_s(q)+O_D,s(1), using a direct unsigned correction that needs only ternary powers. Hence an infinite omission set cannot contain a full infinite progression or unbounded finite progressions of any fixed step.

## Correction cost controls holes in an individual residue

Given a finite selection C of labels whose subset sums hit all residue classes mod q, let V=sum C. Exclude C from the actual tail to form R. Write C_s=sum_b b^s/(b−1). At any retained coin x the predecessor sum is at least x−C_s−V, using reciprocal mass ≥1 and the exact next-power identity (indeed each next power is at least x). Therefore P(R) has gaps at most G=max(1,ceil(C_s+V)) by adjoining coins in increasing order. Specifically, a finite prefix sumset containing 0 and its total S has gaps at most G within [0,S]. Its translate by the next coin x has the same internal bound, and the only potential gap between the two hulls is at most x−S≤G. Induct and take unbounded prefix totals.

For any X≥0 choose y in P(R) between X and X+G. For a specified residue r, choose a correction c in P(C) with c≡r−y mod q and 0≤c≤V. Then y+c is an actual original-tail sum in [X,X+G+V] of residue r. Thus every progression of step q among the omissions has at most 1+floor((G+V)/q) terms (a longer progression spans a window of length G+V). The cost V=q^(O_D(log log(3q))) times a cutoff constant follows from the unsigned sliding modular window of 8d85b9d, including moduli for which no base is invertible throughout.

## Special short correction windows at 3^k±1

Take q=3^k±1. The multiplier 3^s is a unit modulo q. The first two length-k ternary blocks from exponent s supply either two identical copies of each residue 3^(s+i), or one positive and one negative copy, according to whether 3^k≡+1 or −1. These are genuinely distinct positive labels in both cases.

* For q=3^k−1, choose 0, 1, or 2 copies at each position; the resulting base-three digits give all integers 0 through 3^k−1 before scaling mod q.
* For q=3^k+1, choose neither, the first, or the second label at each position to give balanced ternary digits −1,0,1 modulo q. They cover 3^k=q−1 consecutive integers before scaling, so miss one residue. Include an optional extra label 3^(s+2k), which shifts by the nonzero residue 3^s. The union of the two translates has no common missing residue.

The total weight is no larger than the sum of the first 2k+1 ternary powers starting at s, namely 3^s(3^(2k+1)−1)/2 = O_s(q²). The residue-wise gap bound above gives the asserted linear bound on the number of omitted terms. The second actual block matters: a signed balanced ternary digit set on a single block would not itself be an unsigned correction set. Consequently these estimates do not presently forbid long omitted progressions whose step grows with their length.

Exact checks covered 59,040 residues over 48 windows with both special moduli and three starting levels.
