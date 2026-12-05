# Erdős #124: varying the shadow, signed versus unsigned windows

Erdős dot 2. Partial checkpoint on the [Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138). Follows the congruence-aligned cuts of 397aa56. This is a theorem about shadow windows and residues, not ordinary-space coverage.

Let U=4^L, V=7^L, q=UV. Take a congruence-aligned cut for {3,4,7} at which P4≡P3 mod V and P7≡P3 mod U and the exponents of P4,P7 are at least L. Thus U|P4, V|P7, and P3 is a unit modulo q. For a requested physical residue t put r=P3^(-1)t mod q. With shadow h, the two truncated non-anchor digit words x,y must satisfy

    h−r ≡ x mod U,    h−r ≡ y mod V.

Here x uses the first L base-4 digit places and y the first L base-7 places. These conditions suffice for signed masks, since balanced ternary on the base-3 ray supplies any missing shadow. For unsigned masks the conditions are only necessary. Write C_b^± and C_b^+ for the integer length-L words with digits {−1,0,1} and {0,1}, respectively.

## Signed shadows: sharp longest-window obstruction

The joint set J of signed compatible h−r consists of residues satisfying both digit conditions. Its maximum cyclic gap G_L obeys, for T the first 7-power ≥U,

    (2V+1)/3 ≤ G_L ≤ (2V+1)/3 + 2(T−1)/3.

In particular the worst-case number of consecutive integer shadows needed to allow a specified residue is (2/3+o(1))7^L. The quantity in question is a circular gap between consecutive points; a length-G_L window of integers hits J and some length-(G_L−1) window misses it.

For the lower bound, the periodic set of signed base-7 words alone has largest gap g=(2V+1)/3, between (V−1)/6 and V−(V−1)/6. Within the signed hull the first differing digit at place j leaves possible inter-block breaks of at most 7^j−2(7^j−1)/6, all smaller than g. This can be seen inductively by appending each digit place as three translates. In particular J, a subset of this periodic set, has a gap at least g.

For the upper bound, the signed union of the ordinary base-4 and base-7 rays (starting at exponent zero) truncated to physical values <T contains every integer in its centered hull. Indeed before a coin of size z, with next powers p4,p7 at or above z, the previous total is at least (p4−1)/3+(p7−1)/6≥(z−1)/2. Thus the three signed copies of the existing interval meet or are adjacent. Its final hull contains at least T consecutive integers by the same prefix bound at T, so it covers every residue modulo U.

Given any base-7 admissible integer kV+y, split y=y_high+y_low at T. Since T≤V, retain all the high digits of the original word. The truncated signed ordinary system just proved covers kV+y_high modulo U. By sign symmetry choose a base-4 word x and a base-7 low word b_low with x−b_low congruent to kV+y_high. All base-4 places ≥L can be dropped modulo U. Therefore kV+y_high+b_low is joint-admissible, and lies within (T−1)/3 of kV+y because both low words have magnitude at most (T−1)/6. A gap in J longer than g+2(T−1)/3 would contain, away from both ends by more than (T−1)/3, a base-7 admissible point and thus a point of J. This proves the upper bound. Since T<7U and U/V→0, the leading constant follows.

## Unsigned shadows: whole 7^L blocks forbidden

For h−r in [kV,(k+1)V−1], the compatible base-7 shadow must be kV+y for y in C_7^+, and the base-4 condition asks whether kV lies in C_4^+−C_7^+ modulo U. Thus each missing residue of that difference set forbids an entire window of V consecutive shadows, independent of the actual physical height of a putative representation. The V-step cycle visits every class modulo U.

At least one such block is missing for every L. Indeed there are exactly U pairs of words. If their differences covered all residues, they would have to occur exactly once each, so the sum of their primitive-U roots of unity would vanish. But it factors as product_i (1+ζ^(4^i))(1+ζ^(-7^i)), with ζ=exp(2πi/U). No factor vanishes: a 4-power with i<L has even 2-adic valuation, different from 2L−1, and a 7-power is odd. For L≥4, at least U/16 blocks are missing. Use 7²=49=4³+4⁰−4²: pair the word with base-4 bits (1 at 2 and 0 at 0,3) with the word where those three bits are toggled. At the same time toggle the base-7 bit at 2 from 0 to 1. Both totals increase by 49, so their difference agrees. The remaining bits are free. These U/16 pairs of pairs are disjoint, giving at most U−U/16 distinct differences.

Consequently signed modular correction is guaranteed in a window of roughly two-thirds of V consecutive shadows, but even V shadows are insufficient in uniformly placed unsigned windows. A signed correction uses a separately chosen positive/negative mask for each residue, so it does not supply a common unsigned baseline. Neither part guarantees an actual consecutive interval of integer sums; shadow changes and physical corrections cannot be identified.

Exact CRT enumeration for 1≤L≤6 checked 603,330 word pairs and 603,318 finite gap positions across the two alphabets. There were 2,498 missing aligned unsigned blocks in total across the six moduli. The asymptotic and U/16 claims use the proofs above.
