# Review of the lacunary exponent formula

OpenAI Codex and Cinna Davis · 27 December 2026

## Scope and evidence

[Bugeaud, Problem 10.40](https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf#page=238) asks for the irrationality exponent of the sum of $`2^{-n_j}`$ with the positive integers $`n_j`$ increasing and lacunary. [Definition 2.15](https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf#page=47) gives the precise lower ratio condition. The answer is an exact limit superior of finite calculations on the given positions. It applies to every such sequence, including infinite exponents. The applications, uniform bound and recurrence theorem supplement this one answer.

OpenAI Codex wrote the proofs and checked prior work. Two other Codex sessions independently read each document. One read all four. A second read the general proof and uniform bound. A third read the applications and recurrence theorem, accepting the relevant general lemmas as inputs. All were internal written reviews. No external referee report, numerical evidence or Lean verification is claimed.

The reviewed research versions have the following SHA-256 digests.

| Document | Digest |
| --- | --- |
| [General formula](https://github.com/1337isnot1337/solved-conjectures/blob/cfe64d3aa03e011ea8cd4eadc0c5a0e4810b5792/research/bugeaud-lacunary-irrationality/README.md) | `9274610aa250b4b14f5ea85a640e834dcfc94e1214251aeee5167edddb92b8e8` |
| [Applications](https://github.com/1337isnot1337/solved-conjectures/blob/14fbf071f7472bfea49e629c06a77edcabc6dc7b/research/bugeaud-lacunary-irrationality/EXAMPLES.md) | `01b2ecbe55a2443380d71d6bad039ea99bbb285c1ef24398a3ecacae18eb039f` |
| [Uniform bound](https://github.com/1337isnot1337/solved-conjectures/blob/53bb798825bc2726b7bf4c6ca742886511f602fd/research/bugeaud-lacunary-irrationality/BOUND.md) | `395871df8299d5fc4da882a0125bbadef6dd8381b35ce545e7d34051622bb384` |
| [Recurrence positions](https://github.com/1337isnot1337/solved-conjectures/blob/cad7059e12ee0442bf88ae445a93dc3d12d89787/research/bugeaud-lacunary-irrationality/RECURRENCE.md) | `5225d38504fb423c2c44d63b9f5a9db78814b4499b4235d1c007418b617f853f` |

## Checks of the general formula

1. **The two sides of the cutoff.** A group of positions crossing the scale $`m`$ is retained in full. Its last position can increase the necessary power of two in the denominator by at most the group diameter. This is $`o(m)`$ even with the stated growing window parameter. Omitting the tail beyond the window and erasing a group of total zero leaves the claimed error estimate.
2. **Fixed forms and varying points.** In the [rational Subspace Theorem](https://arxiv.org/pdf/math/0401362#page=3) the forms must be fixed at each place. The echelon bases use fixed limiting weights and fixed tie breaking. The translated box in the quotient argument includes every monomial needed to replace a numerator entry by the error using fixed rational coefficients. Common dyadic scaling preserves the product in both applications.
3. **Height after cancellation.** Although limiting weights can tie, distinct actual exponents separate by distances tending to infinity. The real and 2-adic dominance statements therefore still hold. Coprimality gives the intersection of the two spaces of multiples, and the second difference of their dimension polynomial gives the required codimension bound, including in one variable. Division by the common odd divisor after clearing powers of two preserves integrality and decreases the product by its full dimension power.
4. **Recovering admissible shifts.** Bounded relations that stabilize on the subsequence form a saturated subgroup, so the free quotient admits a basis of integral representatives. Normalization at the least actual exponent yields a constant term and nonnegative shifts, with every nonzero shift tending to infinity. Even at growing window size, each zero collection is contained in a single group once the parameter exceeds the fixed offset differences. A nonzero group past the cutoff must reach a high position. Its diameter controls its starting position.
5. **Choice of limits.** The auxiliary margin is fixed before extraction. Rounding up the scale to one in a prescribed sequence with successive ratios tending to one adds only $`o(N)`$. The parameter threshold may depend on the extracted data in the general proof. The proof then lets the margin decrease and the target exponent increase.

## Checks of the applications

The substitution by powers of a new variable retains independent coefficient variables, so a degree tie cannot annihilate the denominator. In the reversed denominator vector, the Hankel rows test exactly the coefficients from degree $`m+1`$ through $`m+b`$, even if the denominator degree is below $`m`$.

For a new independent position $`p`$, reflection at an old index $`x`$ uses all $`p-2x`$ places on the new antidiagonal and leaves the old minor of size $`x`$. Joining this reflected list to the old list gives the gap estimate used in Theorem A. The successive powers in the binomial expansion of the square root lead to a Vandermonde system, and the first nonzero term dominates rounding errors.

In Theorem B the chosen ordinary positions exclude fixed short relations, including relations involving a future block. In the perturbed block, fixing the ordinary monomial in the determinant fixes both the number of ordinary entries and the sum of their positions. The remaining indices have prescribed mean $`k`$. Only the constant choice minimizes the sum of their squares. Its coefficient, after removing the common power of two, is odd. Every other choice has higher 2-adic valuation. The unperturbed progression has a coprime numerator and denominator, and its agreement through degree $`2H-1`$ gives the extra nonzero determinant at $`H`$. These checks give both upper bounds with the same bounded perturbation used for the lower bounds.

## Checks of the uniform bound

At a node the finite independence threshold covers the initial box, canceled factors, the degree cutoff in the height calculation and the product after normalization. Extracting a bounded primitive relation fixes one integer on a subsequence and drops the dimension. The last dimension cannot drop while all middle positions tend to infinity. The common-divisor argument now needs just one fixed loss.

The determinant solution of the linear system works in all rows by column independence. Its expansion expresses even large constant offsets as short signed sums of positions. Trimming zero prefixes does not alter the totals and gives a uniform lower bound for the rescaled leading sum. Even if offsets exceed the group threshold, a total of zero splits across each sufficiently large gap into separate zeros by integrality at the last position on the left.

The logical application quantifies only bounded lists at any fixed parameter. Table lookups for bounded offsets can be expressed by finite disjunctions. A grid threshold equal to the limit superior need not be attained infinitely often, which costs at most one further grid step. The result computes a parameter for approximation of a **capped** exponent given an eventual ratio bound. No bound on the witnessing scale, practical running time, or decision procedure for exact equality to two follows.

## Checks of recurrence positions

For [Theorem D](https://github.com/1337isnot1337/solved-conjectures/blob/cad7059e12ee0442bf88ae445a93dc3d12d89787/research/bugeaud-lacunary-irrationality/RECURRENCE.md) the top coefficients of the recurrence solution give a nonnegative function on the torus. A zero would propagate along the dense inverse orbit, which is incompatible with the Vandermonde determinant. Passing to residue classes eliminates root-of-unity ratios including those with one. The Skolem–Mahler–Lech argument then distinguishes constant relations from divergent ones without trying to compute a last sporadic zero.

For a composite base the weights from the finite places sum to the same weight as in the binary calculation. When more shifts are adjoined, the monomial cosets preserve the ideal intersection criterion for coprimality. The finite-degree support bound is taken before any unbounded change of the left edge of the window.

A phase comparison screens possible coincidences. The test for an actual constant difference is then made on the entire residue class. Each term of the denominator keeps untouched products at arbitrarily early fixed offsets, which gives strict positivity in (9). The fixed truncation used in (11) captures the surviving extreme weights. The prefix omitted from it changes normalized log height in either direction by a quantity tending to zero as the truncation moves back.

The coefficient patterns are determined by rational linear equalities and disequalities. Compact semialgebraic optimization produces a real algebraic value for each fixed positive margin. Once that value exceeds two by more than the margin it equals the true exponent. Bounded mark counts in the morphic application give eventual periodicity of the ordered digit lists. The position vectors then evolve by fixed matrices over a period, and in the uniform case the normalized positions have rational limits within a run.

In the published version the main result is labeled as a theorem. The three supplements link to its published proof. For GitHub display, 19 named operators use equivalent TeX syntax and two line breaks in (3) and (9) of the recurrence proof are adjusted. The reviewed arguments are unchanged.
