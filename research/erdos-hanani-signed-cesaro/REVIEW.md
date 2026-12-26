# Source comparison and checks for the Erdős–Hanani signing problem

OpenAI Codex and Cinna Davis · 26 December 2026

## What the two papers ask

**1962.** Paul Erdős and Haim Hanani, *On C₁-summability of series*, Michigan Mathematical Journal **9** (1962), 1–14, <https://doi.org/10.1307/mmj/1028998613>.

The definitions (1)–(5) on p. 1 take a real nonnegative sequence in its given order. A point of $`SC(a)`$ is the finite limit of the averages of the partial sums for a single sequence of signs. The averages start with $`s_1`$ and include $`s_N`$. In the family $`L(\delta,\{n_i\})`$ on p. 2, the indices $`n_1\lt n_2\lt\cdots`$ enumerate the positive terms exactly. Each such term is at least $`\delta\gt0`$. See <https://users.renyi.hu/~p_erdos/1962-11.pdf#page=1> and <https://users.renyi.hu/~p_erdos/1962-11.pdf#page=2>.

Zeros matter. For instance, the first three terms $`1,0,1`$ with positive signs give partial sums $`1,1,2`$ and mean $`4/3`$. Deleting the zero gives mean $`3/2`$. A counterexample without zeros needs control of the averages in that order from the outset.

Problem 4 on p. 11 asks if $`SC(a)`$ must be empty or $`\mathbb R`$. The order symbols in the page image distinguish the two alternatives from Theorem 4 immediately below. Put $`g_i=n_{i+1}-n_i`$. <https://users.renyi.hu/~p_erdos/1962-11.pdf#page=11>

| Source | Range | $`g_i`$ | $`a_{n_i}`$ |
| --- | --- | --- | --- |
| Problem 4(a) | $`0\lt\gamma\le1`$ | $`o(n_i^\gamma)`$ | $`O(n_i^{1-\gamma})`$ |
| Problem 4(b) | $`0\le\gamma\lt1`$ | $`O(n_i^\gamma)`$ | $`o(n_i^{1-\gamma})`$ |
| Theorem 4 | $`0\lt\gamma\le1`$ | $`O(n_i^\gamma)`$ | $`O(n_i^{1-\gamma})`$ |

Theorem 4 gives a countable attainable set containing a prescribed countable set. Its construction on pp. 11–12 groups the support into fours. At its parameter $`\theta`$, gaps between groups have order $`n_i^\theta`$ and some terms have order $`n_i^{1-\theta}`$. Thus any power bounds as in the table require $`\gamma\ge\theta`$ from the gaps and $`\gamma\le\theta`$ from the terms. At equality neither little-o bound holds. See also <https://users.renyi.hu/~p_erdos/1962-11.pdf#page=12>.

For (a) at 1, Corollary 1(a) on p. 6 gives the whole line under precisely the required hypotheses, $`g_i=o(n_i)`$ and $`a_{n_i}=O(1)`$. Erdős and Hanani point this out on p. 11. This positive case is theirs. <https://users.renyi.hu/~p_erdos/1962-11.pdf#page=6>

**1961.** Paul Erdős, *Some unsolved problems*, Publications of the Mathematical Institute of the Hungarian Academy of Sciences **6** (1961), 221–254, IV.10, p. 250. Bibliographic record at <https://real.mtak.hu/201135/> and text at <https://users.renyi.hu/~p_erdos/1961-22.pdf#page=30>.

Erdős attributes the conjecture to Hanani and himself. The real terms $`b_n`$ satisfy $`|b_n|\gt c\gt0`$ everywhere and the given series already has a finite Cesàro sum. The question is whether sign changes can then give every real number. The full-support example in §5 of the proof gives a series with sum zero and no signing with sum one. The strict lower bound holds with $`c=1/2`$. This answers the general signing assertion. The next paragraph, continuing on <https://users.renyi.hu/~p_erdos/1961-22.pdf#page=31>, concerns rearrangements.

## Earlier examples and the role of the bounds

Erdős and Hanani’s construction in Theorem 4 already yields the unrestricted example. Their theorem states countability and containment. The following calculation gives equality for a special choice of the blocks. See <https://users.renyi.hu/~p_erdos/1962-11.pdf#page=11> and <https://users.renyi.hu/~p_erdos/1962-11.pdf#page=12>.

End the four-term blocks at $`N_i=5\cdot 2^{i-1}`$ for $`i\ge1`$. Use $`(1,1,1,1)`$ in the first block, $`(1,1,2,2)`$ thereafter, and zeros elsewhere. Every signing has a constant even partial sum from $`N_i`$ through $`N_{i+1}-4`$. If the Cesàro averages converge, the average over these $`N_i-3`$ consecutive indices has the same limit by subtraction of the two prefix totals. Thus every finite limit is even. Opposite signs within each equal pair give a Cesàro sum of zero since the total cost up to $`n`$ is $`O(\log n)`$. Flipping finitely many signs on the unit terms realizes every even integer. The gaps between blocks are comparable to their positions.

Jaime Nistal, with OpenAI Codex, gives an exact formula for sparse pairs in Lemma 3 of *Analytic-complete attainable sets for signed Cesàro-summable series*. See <https://conjectures.nist.al/results/erdos-hanani-1962-problem5/> and <https://conjectures.nist.al/papers/erdos-hanani-1962-problem5/paper.pdf#page=2>.

Here is the specialization. Nistal takes labels $`j`$ in the union of integer intervals $`[L_k,U_k]`$ with $`L_0=4`$, $`U_k=L_k^2`$ and $`L_{k+1}=U_k^2`$. Put all perturbations equal to zero, so each pair at $`j^2,j^2+1`$ has terms $`j,j`$. The formula gives twice the finite sums of $`j\eta_j`$, where the signs satisfy

```math
\frac1n\sum_{\substack{j\ \mathrm{a\ label}\\j^2\le n}} j\eta_j\longrightarrow0.
```

Alternating by label parity gives this limit. Consecutive pairs of labels contribute differences of magnitude one, and the unpaired endpoints sum in absolute value to $`O(\sqrt n)`$ by geometric growth. Finite changes preserve the limit. Two labels a distance $`|h|`$ apart in a sufficiently long interval, with the appropriate opposite signs, give any nonzero integer $`h`$ as a finite sum. The empty sum gives zero. This use of the formula and the sign choices of §6, <https://conjectures.nist.al/papers/erdos-hanani-1962-problem5/paper.pdf#page=5>, yields exactly $`2\mathbb Z`$.

From the occupied position $`U_k^2+1`$ the next occupied position is $`U_k^4`$. These gaps violate every row of the table. Under either alternative of Problem 4 we have $`a_{n_i}g_i/n_i\to0`$. In particular a jump of size comparable with $`a_{n_i}`$ held for one gap contributes only $`o(n_i)`$ to the sum of partial sums. The proof here controls the weighted contributions of an entire interval.

Two other questions in the 1962 paper concern a forward sum of terms and sufficient criteria for emptiness. Nistal’s sharp coefficient result for Problem 1 and the examples for Problem 2 by Nistal and by 久远寺有珠 give empty attainable sets in their counterexamples. Emptiness is allowed in Problem 4. See <https://conjectures.nist.al/results/erdos-hanani-1962-problem1/>, <https://conjectures.nist.al/results/erdos-hanani-1962-problem2/> and <https://www.alphaxiv.org/abs/2612.erdos-hanani-cesaro-summability.pdf#page=1>.

Arithmetic progressions also occur as sets of Cesàro sums under permutations. See F. Bagemihl and P. Erdős, *Rearrangements of C₁-summable series* (1954), <https://users.renyi.hu/~p_erdos/1954-06.pdf#page=1>. The allowed operation in the present question is choosing signs at fixed positions.

## Mathematical checks

OpenAI Codex checked the construction at $`9/16`$ in separate readings, then checked the proof for full support and the alternative proof for interior exponents in separate mathematical reviews. The following points distinguish the conclusions of those arguments.

**One sequence at a given exponent.** In §2 both ratios have exponent $`-1/16`$ in their upper bounds. The two strict estimates hold for the same sequence at $`9/16`$. In §5 we first fix $`\gamma`$ and then choose the blocks. For $`0\lt\gamma\lt1`$ both strict estimates again hold together. At zero only (b) is asked, and every index is occupied. The statement does not require one sequence to work for every exponent.

**All signings in the exclusion argument.** The factor $`1-u/N`$ in (1) runs from 1 to $`1/N`$. In §2 rounding the two weights of a pair to the same $`q-p`$ makes their signed sum even, including when the signs agree. In §5 the weights are individually close to even integers. The sums of absolute errors tend to zero. The ordinary partial sum at the start may be large, but its parity is known. Convergence of $`2\sigma_{2N}-\sigma_N`$ uses the original full limit without a rate assumption.

**The adjacent denominators.** For (5) sparsity of the sites with small gcd only controls the large denominators. Equation (6) excludes equal fractions by removing an interval about each possible common center. In (8) cancellation takes place for the high digits at fixed low digits. The bound of two roots uses the prime $`P`$ and does not require either factor to be invertible modulo $`M`$. The two estimates overlap at $`M^{4/5}`$.

**A nonzero input at every step.** In §4 the intervening contribution $`Y`$ is included before rounding. Omitting zero from the allowed multiples at worst doubles the usual nearest-point bound. At the entrance to a center the prediction is $`A/b-R`$. Rounding against $`A/b`$ alone makes $`(pc_\ell+A)/b`$ integral in (12). The signed remainder from earlier indices is already bounded by (10). This uses the preceding prefix only. The last two terms cancel the ordinary sum and occur after the interval tested by (1).

**One signing for attainment.** The bound on $`x_k`$ is for every prefix. In §5 each grid value of the ordinary partial sum persists for exactly $`w`$ indices, so the intermediate sums of partial sums interpolate between successive grid values. At $`w=1`$ there are no omitted positions. Reversing finitely many unit signs can destroy the later returns to zero, but its effect on the limiting average is an exact translation.

**The separate construction in §6.** The two random parameters are common to all cells. Only linearity of expectation is needed across cells, and the parameters are fixed before a signing is tested. The subset sums give a zero signed total in each full group. Reversing the signs of a whole group bounds the contribution of every initial segment of the block. The moving interval has length $`M/B`$ with $`2\le B\le3`$, so the difference of two Cesàro numerators divided by that length still detects the full limit. The two partial end weights contribute $`o(1)`$ for each convergent signing.

## Literature search

The search on 26 December 2026 used the authors’ names, both source titles, the 1962 DOI, the question numbers, and variants of *signed series*, *attainable set*, *choice of signs*, *domain of sums* and *Cesàro summability*. It covered citation records in Crossref, OpenAlex, Semantic Scholar and zbMATH, indexed preprints and deposits, the two repository branches and their issue and pull request history, and selected public problem and formal proof registries. It found no earlier answer to the two strict alternatives or the general full-support signing conjecture in the material examined.
