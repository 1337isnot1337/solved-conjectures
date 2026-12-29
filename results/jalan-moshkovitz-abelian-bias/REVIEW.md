# Author checks and limits

[Target and sources](sources.md) · [Construction](construction.md) · [Amplification](amplification.md)

**11 December 2026.** The author checked the written proof. There was no independent mathematical review at that stage. [Later Lean work](README.md) covers the constant-bias existence theorem and selected extensions. The constant-bias proof is independent of the arithmetic walk and of the variable-error argument.

## Proof checks

* A prime test is applied to a signed integer, without reducing the integer modulo the group order. A reduction could change its product with a rational test phase. The telescoping place-value bound is what permits the test.
* The two large-factor cases exhaust the characters. The small-total test uses a sum of rounding errors. The other test uses just the largest coordinate as its starting point. On the descent through the code the count doubles even when the threshold is lowered without passing to a smaller dimension. On the return the length ratio is at most 16. This accounts for all reductions in threshold.
* In the graph construction the gadget density is chosen before the spectral norm. In the walk second moment the diagonal term still contains the indicator of the selected walks. Replacing that term by the unrestricted first moment could require a walk length depending on the gadget density.
* For small factors the quotient uses distinct source coordinates, even within the same bucket. Its dual map is injective. The rounding overhead is bounded by a geometric sum, even for buckets with just one element.
* The initial conversion of a list into pairs preserves a fixed fraction of the spectral gap in absolute value. Taking the union with the negatives can lose another factor two. This last estimate alone would be insufficient at small variable error.
* The simultaneous congruence walk needs a bound on the product, since expanding in every marginal need not mix the joint distribution. The [level calculation](registers.md) identifies the return count at product level. On even indices all exceptional eigenvalues beyond the Ramanujan interval contribute with the same sign. The two-step labels remove parity and are observable from any one coordinate.
* In the variable-error walk, coordinate averaging commutes with the remainder of the register transition. Between global averages, a unique adjacent pair permits both compressions without dropping the intervening norm gain. The initial tag is unrestricted and the terminal test is constant in the registers. The bound takes account of that asymmetry.
* Distinctness is enforced on all sampled words, including different starting register states. Each specified pair collision has a unit coefficient, though later in conditional expectation only coefficients two might remain free. The conditional calculation keeps the full gcd. In the final correction the extra Fourier terms are all nontrivial whenever their common prefactor is nonzero.
* The branch enumerating the full group is used only when the group order is polynomial in the output bound. The number of sampled words bounds the cost in the other branch. The size notation hides very large absolute constants, including the constant exhaustive gadget search. The theorem concerns deterministic polynomial time, with no practical size recommendation.

## Reproduction

Use the two standard-library scripts in this directory.

* Run `python3 -I -O -B check_construction.py`. It checks 4,095 positive scalar frequencies, 9,752 integer multiplier phases, 406 small-total character tuples, 122,500 input pairs for the coordinate maps, 2,426 packings and 108 tests of the local threshold estimate using an incidence graph of lines.
* Run `python3 -I -O -B check_walk.py`. It checks 32,131 schedule intervals and 65,534 projection terms. Twenty diagonal recurrence values on actual prime-level graphs agree with direct four-square counts. It also tests 2,958 single-register images, 23,437 reduced words at simultaneous level, 27,000 distinct observation sequences and conditional collision avoidance producing 80 distinct symmetric points, including eight self-inverse inputs.

The incidence test uses small selected supports and a worst-case bound for the remaining neighbors. The trace tests check the recurrence at prime levels, while the simultaneous tests check scalar congruences and label recovery. These examples exercise components of the arguments. They do not run the large-constant asymptotic construction end to end or certify the general mathematical claims.
