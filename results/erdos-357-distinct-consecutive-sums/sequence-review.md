# Infinite sequences and the least-choice rule

11 December 2026 · [Results](README.md) · [Finite problem and prior-art review](lower-review.md) · [Issue 1349](https://github.com/1337isnot1337/solved-conjectures/issues/1349)

## Source and scope

[Erdős, *Problems and results on combinatorial number theory, III*, 1977, pp. 70–71](https://static.renyi.hu/~p_erdos/1977-27.pdf#page=28) considers infinite increasing sequences with all consecutive sums different. He discusses density and the reciprocal sum on p. 70. On p. 71 he introduces the sequence starting at 1 with the smallest possible choice at each step, gives a cubic bound and expresses confidence in existence with subcubic growth. The distinction between free choices and the smallest possible choices matters here.

- With free choices the [quadratic-term theorem](quadratic.md) gives an infinite example starting with 1 and even permits any valid finite prefix. The independent [2-adic method](infinite.md) allows approximation of target marks to within a polylogarithmic factor of their index. Neither argument uses the least-choice rule.
- For the least-choice sequence itself, the [greedy theorem](greedy.md) proves a logarithmic average estimate and a necessary mechanism for any failure of subcubic growth. It leaves pointwise convergence open.
- No assertion here gives a density bound or a reciprocal-sum bound for every valid sequence. See also the [formal problem variants](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/357.lean).

The [search record](https://github.com/1337isnot1337/solved-conjectures/blob/d597664fb1ca97869da1522c2628266781afbea6/research/erdos-357-distinct-consecutive-sums/sources.md) includes the earlier results of Hegyvári and Ruzsa and the November 2026 discussion of convex Sidon sequences by Hegyvári, Pach and Tang. I found no matching uniform quadratic rate for the gaps of an infinite convex Sidon sequence or matching logarithmic estimate for this greedy rule. The search is bounded. A theorem about increasing marks without convexity, arbitrary sets of summands, avoiding only singleton coincidences, or finite reverse greedy constructions would not by itself yield these conclusions.

## Self-check of the quadratic-term proof

The argument is probabilistic. It uses absolute constants throughout the bounds for hits, including the fixed-first-position bound.

1. **Scale of the small endpoint.** The newest gap costs order $`m^2`$. A hit forces $`j\gg m^{2/3}`$, so even when $`j`$ is small its gap grows faster than the tolerance $`16m`$. For short intervals the advance of the first sum is at least $`250aj`$ because the second differences are bounded below and the average index in the interval is at least $`j/2`$.
2. **Counting solutions in two short ranges.** The index $`i`$ need not be in either short range. Its small values are treated separately. For the other values, $`F_i`$ varies by at most order $`m^{5/2}`$ at fixed $`j`$, so the *span* of its indices is at most order $`m^{5/6}`$. This is why the two cutoffs for forward steps differ by a factor $`m^{1/3}`$. The exceptional exponent is $`1-1/24`$. The other exponent is $`1/2+1/3+2/24`$.
3. **Conditioning.** When $`j\lt m/4`$ and $`k\ge m/2`$, the supports at $`i,j`$ are disjoint from the variables revealed at and above $`m/2`$ for all sufficiently large $`m`$. The necessary test in that part thus leaves a deterministic list conditional on the revealed values. The final moment estimate uses an unconditional list and bounds a joint event. It requires no independence from the short-range success event.
4. **Multiple old marks.** Replacing old marks by a single index loses a factor depending on prefix length only in hits through that index. The decreasing pairs estimate bounds these by $`O(m^{2/3})`$. Consequently the same leading constant works for every fixed prefix. The initial index is chosen after the prefix and may depend on it.

## Self-check of the other two proofs

In the 2-adic method the initial congruence fixes the valuation of every candidate. Exclusions at a given scale impose small *nonzero* distances on the steps between candidates. The dyadic count of these steps bounds the total excess simultaneously throughout a band. When counting the scales themselves, overlapping intervals of bits are never multiplied as though independent. The disjoint subcollection has total length at least the original number of scales because their rightmost bits are distinct. This gives the summable bound even after the union over all indices in a band.

For the greedy proof, every rejected integer gives a triple whose value belongs to a unique open interval between successive partial sums. Once the prefix sum crosses $`2N^3`$ the spacing estimate gives $`d_t\le (N^3-N^2+2N)/(N+1)\le N^2`$. The argument with two forward neighbors counts exceptions on the original sets of triples in both directions. Each center list retains its coordinate, so a pair of list entries leaves at most $`N`$ possibilities for the remaining index. In the final dyadic grouping the two boundary contributions sum geometrically from opposite ends. The groups need not cover the dyadic indices with low values, whose entire contribution is already bounded.

## Reproducing the finite checks

Run the following from the result directory with Python 3.12 or later, with assertions enabled. The scripts use only the standard library.

| Command | What was checked |
| --- | --- |
| `python3 -I -B check_quadratic.py` | A 506-term extension with rational bump weights had 128,271 distinct sums. A 513-term test with all weights zero had 131,841 distinct sums and exercised 231 rejections. The unperturbed case includes the equality of the sums of cubes at 1 and 12 versus 9 and 10 before offsets. |
| `python3 -I -B check.py` | 4,032 conditional bit permutations, 4,095 nonempty selections of late scales, and 523,776 distinct consecutive sums for 1,023 terms. |
| `python3 -I -B check_greedy.py` | All 2,412 rejections through the first 150 terms, ending at 2,562. An additional 18-term seed followed by two least choices tests both forward-neighbor estimates on a single triple. |

The finite checks exercise the constructions and the combinatorial reductions. The estimates with unbounded quantifiers rest on the written proofs. The author performed these checks under the [temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264). There has been no independent mathematical review, refereeing or Lean verification.
