# Scope and proof checks

11 December 2026 · [Overview](README.md) · [Prior work](sources.md) · [Arithmetic check](check.py)

## What is settled

[Quanyu Tang’s question on 16 January](https://www.erdosproblems.com/forum/thread/423#post-3250) asks whether one can prove an excess at least a positive power of the logarithm. [The omission theorem](omissions.md) gives every fixed power below one, since $`(\log n)^{1-c}/\log\log n\to\infty`$ for $`c<1`$. The theorem applies without the least-choice rule. It leaves Tang’s suggested polynomial behavior undecided.

The [growth theorem](growth.md) uses the reverse property of closure under all consecutive sums. For the particular greedy sequence both properties hold. The growth bound permits a superlinear power and the omission bound grows more slowly than every positive power of the index. Neither determines the density.

## Checks on the omission argument

- **First hole.** The exponent of the first test power of two must be odd. This makes eight times the power a square. If an interval avoids holes the odd factor obstruction applies, and if it crosses one the error is positive and strictly less than the gap to the next square.
- **Location and count.** We include an artificial endpoint only after the first hole. Every candidate left endpoint of a ratio is therefore an actual hole. The first one is at most $`X^{1/4}`$ for all sufficiently large $`X`$. The gap exponent 100 is strictly below $`2000/12`$. Also $`dq/2=O(X^{2/3}(\log X)^{80})=o(X)`$, so both the test values and the holes used in any representation are covered by the same count.
- **Genuine blocks.** The endpoints $`u,v`$ are present. All omitted values between them enter the same sum $`D`$. Nonempty blocks number at most $`k(k+1)/2`$, even when different blocks have the same sum or the same largest hole.
- **Zero factor.** The difference-of-squares count would fail for $`dt=2D`$. For example, deleting just $`d`$ can translate an ordinary interval of length $`d`$ by one and preserve the represented sum. The small-hole case enforces $`0<2D<d`$. The other case never divides by $`dt-2D`$.
- **Short progression.** Removing the power of two in each trial divisor only enlarges the count. Its odd part is at most $`h^{4/5}`$, eventually below $`T=h^2/d`$ since $`h\ge X^{1/20}`$. Thus neither the progression endpoints nor a large common power of two invalidates the average estimate.
- **Distant holes.** For a fixed block the center for $`\ell`$ includes $`D`$, even when the block also contains small holes. Fixing the power of two dividing $`\ell`$ preserves the relative width of the interval for its odd part. The small-odd-part count uses the length of the interval for $`q`$, where a congruence alone could be vacuous.

## Checks on the growth argument

- The initial polynomial estimate and the sublinear upper bound for individual steps are separate. It is the latter that ensures a power lower bound for the local count before optimizing exponents. The bound $`S_j\ll j^4`$ gives $`j^{-1/3}\ll S_j^{-1/12}`$ in the needed direction.
- The high endpoints are consecutive because both their location and their step lengths are interval conditions on increasing sequences. A fixed positive lag therefore gives distinct differences by strict convexity. The low differences need no multiplicity cap.
- The identity for ordered collisions has diagonal $`JM`$ and counts positive and negative shifts equally. The high second moment discards only shifts where the low multiplicity is zero. For $`K=0`$ every cross difference is distinct.
- The logarithmic factor is harmless when taking the infimum. No bound at the exact endpoint is asserted. The root $`(5+\sqrt{517})/20`$ satisfies $`100p^2-50p-123=0`$.

## Reproduction

Run `python3 -I -B check.py` in this directory. On the tested run the script found 7,894 terms up to 8,192 and compared 45,889 repeated pairs over 3,703 choices of high and low windows. It checked 49 ordinary test intervals. Synthetic omissions exercised the small-hole, distant-hole and exactly aligned identities, including lengths with power-of-two part 128. Counts of these cases may overlap.

These finite tests check algebra and counting, without establishing any asymptotic estimate. The written proofs have been checked by their author. There has been no independent mathematical review or refereeing of the new results. A [partial Lean formalization](FORMALIZATION.md) proves the omission theorem from a short-interval prime count.
