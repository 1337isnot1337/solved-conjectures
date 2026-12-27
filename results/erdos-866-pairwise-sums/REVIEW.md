# Proof checks and scope for Erdős #866

[The two conventions](README.md) · [Integer stability proof](rigidity.md) · [Source comparison](sources.md) · [Finite verifier](verify.py)

The [logarithmic saving](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-866-pairwise-sums/spectral.md) has its own [independent review and finite checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-866-pairwise-sums/spectral-review.md). The checks below concern the earlier reduction and stability statements.

## What the statement covers

The growth question at seven remains open. The [earlier work of Koch](https://doi.org/10.5281/zenodo.24543678) bounds the integer threshold using twice a five-average extremum at half the argument. The new bound has coefficient one and bounded additive error. A second conclusion concerns all avoiding sets within $N^\theta$ of maximum size for any fixed $0\lt\theta\lt 1/48$. For all sufficiently large $N$, their even elements occupy just one class modulo four. For positive summands we prove a comparison with additive logarithmic error.

## Mathematical checks

These are author checks on the written argument. No independent review of these results has taken place. A [partial Lean formalization](FORMALIZATION.md) of the reduction was added later.

* **Integer range.** The two added summands are centered on the average of the second and penultimate summands. Their indices differ even in the four-summand base case. To reflect an arbitrary witness in the stability proof we use the invariant sum interval $[2,2N]$. Reflecting the whole interval $[1,2N]$ by that rule would put 1 outside the range.
* **Parity.** The sum of three labels modulo two gives the parity of every summand in the triple construction. The triple with one exceptional label and two majority labels has parity opposite to the quartet. In the single-class construction, the substitution $2x-1$ works for both even and odd $N$, including the final label when $N$ is odd.
* **Uniformity in the holes.** All discarded endpoint terms have total size at most a constant times $(m+1)^{31/32}$, where $m$ counts absent odds. The deduction $m=O(1)$ requires the single-class result and extremality. For the near-extremal argument $m=O(N^\theta)$ suffices. A quartet can avoid the prescribed values because $N^{1/3}/(\log N)^2$ dominates $N^\theta$.
* **Scale and sampling.** The compressed core has size at least a constant times $N^{2/3}$, and its interval has length $D\gg N^{16/21}$. Thus $t^2/D\ll N^2/D^3=o(1)$ for the spacing argument. In the other case a sample of size $R$ has expected bad-triple count at most a constant times $R^3N^{-1/24}(\log N)^{9/16}$. We need this to be $o(R)$, which explains the strict exponent $1/48$.
* **Colliding summands.** The translate used to move four star averages back into the core can identify the last summand with an earlier one. This is exactly the extra case addressed by excluding alternating triples in the sample.

## Reproducible finite checks

From the repository root run

```sh
python3 -I -O -B results/erdos-866-pairwise-sums/verify.py
```

For a set of possible sum labels whose maximum is $L$, the identity $2x=(x+y)+(x+z)-(y+z)$ bounds every possible summand between $(2-L)/2$ and $L$. The verifier enumerates ordered-by-size choices in a range containing these endpoints and keeps the masks of sums that they require. It propagates each successful mask to all supersets. Repeated pair sums occupy one bit.

The verifier checks the all-odd construction for every input on $3\le N\le9$ under both conventions. It also tests the two enlargement criteria against direct five-summand enumeration for all cores in $[1,D]$, $2\le D\le9$, and Sidon tails drawn from $[2D,2D+7]$. The translated test considers every possible translation into the core. The checks overlap.

The replay on Python 3.12.3 gave 176 lower-construction instances, 81,946 spaced cases and 31,996 translated cases, including 48 translates of size at least four. These tests check finite consequences of the argument. The asymptotic conclusions use the proofs.
