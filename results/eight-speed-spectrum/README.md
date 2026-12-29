# Eight-speed loneliness spectrum

**Related earlier work.** The one-very-fast-runner regime of the spectrum conjecture (Kravitz, Conjecture 8.3) for eight speeds was established earlier in Lee Marshall's [ai-math-results](https://github.com/LeeMarshall1113/ai-math-results/tree/a43cb0b9e0b6f762118b2acb8ee62cd31bdcbc89/results/lonely-runner-tight-6-7), released 29 October 2026. Cite that work for that regime. [Details](PROOF.md)

**Earlier finite search.** [Xavier Callens, 1 November 2026](https://zenodo.org/records/23859744/files/p5_near_tight_speed_tuples.pdf#page=1) found 65 primitive octuples of maximum speed at most 130 with loneliness below $`1/8`$. There are 16 choices of $s$ for each of the three product families and 17 sporadic cases in that range. Every tuple and value agrees with [the two archived lists](https://zenodo.org/records/23859744#files) in the search and audit directories. We checked each value at the possible peaks, where two speeds of opposite slope have equal distance to an integer. The earlier search stops at the stated cutoff.

Kravitz’s spectrum prediction holds for eight speeds. The values below $1/8$ are exactly $s/(8s+1)$ for positive integers $s$. Three infinite families and 17 sporadic tuples give all primitive speed sets with these values.

**Dependence on the number of speeds.** [Bonfioli, Corollary 1.2](https://github.com/ElVec1o/lonely-runner-one-entry-values/blob/78f223b4853ae31856ecb1f497fd952275dc2aae/README.md#L8-L9) gives a thirteen-speed example with loneliness $`3/41<1/13`$, which cannot be written as $`s/(13s+1)`$ with $`s`$ a positive integer. This concerns the original prediction. Bonfioli also credits Fan and Sun for an earlier four-speed counterexample and an amended conjecture.

[Proof](PROOF.md) · [Sporadic tuples and exact values](sporadic.txt) · [Verifier](verify.py) · [Catalogue](../../CONTENTS.md)

Run from the repository root with Python 3.10 or later and a C++20 compiler.

```sh
python3 results/eight-speed-spectrum/verify.py
```
