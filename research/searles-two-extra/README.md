# Searles’ flippable-pair bound for a binary block plus two weights

Fix a positive integer m and the binary weights 1, 2, …, 2^(m−1). Add two arbitrary positive real weights, assuming all subset sums are distinct. Order the subsets by their sums. A disjoint pair of subsets is flippable when the pair stays consecutive after adjoining every common subset of the unused coordinates.

The exact maximum number of flippable pairs in this family is the (m+3)rd Fibonacci number, with the first two Fibonacci numbers both equal to one. The proof is uniform in m. It combines a four-grid count, a Fibonacci bound on leading-bit cells, and a finite integer certificate for the cells that recur when the prefixes are refined.

The proof is complete for the binary-block family above. The unrestricted Fibonacci equalities fail at eight atoms, as shown in [PR #1312](https://github.com/1337isnot1337/solved-conjectures/pull/1312). The certificate uses exact Python integers. Independent mathematical review is pending.

- [Proof and certificate derivation](PROOF.md)
- [Executable certificate](verify_two_extra_bound.py)
- [Primary source](https://arxiv.org/abs/1103.3938) — Chevyrev, Searles and Slinko, *On the Number of Facets of Polytopes Representing Comparative Probability Orders*, Order 30 (2013), 749–761

## Replay

From this directory, run:

```sh
PYTHONDONTWRITEBYTECODE=1 python3 verify_two_extra_bound.py
```

The check covers the eight-bit base, the two parities of the recursive step, and the final completions with two bits left on each axis. The optional exact finite search uses the same score formula:

```sh
PYTHONDONTWRITEBYTECODE=1 python3 binary_grid_flips.py --start 12 --through 20
```

## Prior work checked

Section 3 of the primary paper states the two global maxima in Searles’ conjecture. Its Theorem 3 supplies orders attaining the conjectured lower bound. The question here is the upper bound uniformly over both additional weights. Searches by problem name, primary identifier, and the terms “flippable pairs” and “comparative probability” found the primary paper and related earlier work. Searches of the current upstream catalogue and issue/PR history, DataCite, True Turing and the Justin Sun Prize submissions did not identify the exact two-extra upper bound. This is a bounded search and the result is submitted for review.
