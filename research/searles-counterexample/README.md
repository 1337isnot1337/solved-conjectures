# A counterexample to Searles’ Fibonacci conjecture

The positive integer weights

```
35, 73, 96, 143, 192, 402, 420, 804
```

give a strict representable comparative probability order on eight atoms with exactly **35 flippable pairs**. Each of the 35 flips is representable. The corresponding hyperplane-arrangement chamber has **35 facets**. Since the ninth Fibonacci number is 34, this refutes both asserted Fibonacci equalities in Searles’ conjecture.

## Statement and scope

In Section 3 of [Chevyrev, Searles and Slinko, *On the Number of Facets of Polytopes Representing Comparative Probability Orders*](https://arxiv.org/abs/1103.3938), Searles’ conjecture asserts $`M(n)=m(n)=F_{n+1}`$. The paper defines $`m(n)`$ as the maximum number of flippable pairs in a representable order and $`M(n)`$ as the maximum chamber facet count. The certificate gives $`m(8)\ge 35`$ and $`M(8)\ge 35`$. It does not determine the maxima or settle whether the two functions are equal.

## Exact certificate

Sort the 256 subsets by their integer weight sums. The sums are all distinct. A flippable pair is an adjacent disjoint pair whose entire orbit under common disjoint translation is adjacent in the same direction. The checker enumerates each adjacent disjoint pair and tests every permitted translate. Exactly 35 pass.

The [witness table](witnesses.csv) gives positive integer weights for each flipped order. The mask columns use bit zero for the first weight. For each row, the checker swaps the adjacent endpoints of every translated pair and independently sorts all subset sums for the proposed new weight vector. The lists agree exactly, there are no ties, and the 35 flipped orders are distinct. The certificate uses only integer arithmetic and the Python standard library. No numerical solver is needed to replay it.

For each flip, the original and new weight vectors lie strictly on the same side of every comparison hyperplane except the one defined by that pair. All swapped comparisons produce that same hyperplane because common weights cancel. In the positive simplex, the segment between the normalized vectors crosses this hyperplane with every other comparison still strict. It therefore crosses a facet. These facets are distinct, since the ordered disjoint pairs have distinct primitive signed vectors. Proposition 1 of the paper gives the chamber's exact facet count from the friendly flip count. Its possible extra boundary facet would require the pair consisting of the empty set and the first atom to be flippable, and the checker rules out that pair.

```sh
PYTHONDONTWRITEBYTECODE=1 python3 verify.py
```

## Smallest possible largest integer weight

The weights **6, 12, 24, 33, 48, 96, 98, 100** give another chamber with 35 flippable pairs and 35 facets. The same Python verifier checks its [35 representable flips](minimum-witnesses.csv).

Among all positive integer eight-weight vectors with largest entry at most 100, this is the only counterexample up to permutation. The [exhaustive C++ checker](verify_minimum.cpp) keeps sorted weight prefixes with distinct subset sums. Appending a weight translates the set of existing sums by that weight. Any intersection with the original set gives a tie that persists in every extension. The checker also drops prefixes whose highest feasible total is below 255, since 256 distinct integer subset sums require at least that total. For each of the 56,911 completed vectors, it counts every translated adjacency by cancelling the common atoms and tests whether each disjoint pair has as many adjacencies as possible common translates. Only the displayed vector has more than 34 flippable pairs. Proposition 1 of the original paper bounds each chamber's facet count by its flippable-pair count, so the same exclusion applies to facets.

```sh
c++ -O3 -std=c++20 verify_minimum.cpp -o /tmp/searles-minimum
/tmp/searles-minimum 100
```

The replay takes several minutes. It establishes minimality in the largest integer weight. The accompanying [Lean certificate in MathProofs](https://github.com/farilyaz/MathProofs/blob/8e7524bb73f5db54c72600bf26d83030939206ca/conjectures/searles-counterexample/SearlesCertificate.lean) checks the weight-100 witness and its walls.

## Minimum total integer weight

The smallest total of the eight positive integer weights in a counterexample is **355**. Up to relabelling, **6, 12, 16, 24, 32, 64, 67, 134** is the only vector with total at most 355 violating either bound. It also has 35 flippable pairs and 35 facets, with each flip checked by the [integer certificates](minimum-total-witnesses.csv).

The total-cap mode uses the same subset-sum and adjacency checks. Starting a suffix of length $r$ with $w$ costs at least $rw+r(r-1)/2$, so the search skips suffixes whose minimum feasible sum exceeds the remaining budget. The program checks 1,148,957 complete vectors under the cap and reports this single counterexample.

```sh
/tmp/searles-minimum --total 355
```

## Cardinality-separated follow-up

A [separate exact enumeration](https://github.com/farilyaz/MathProofs/blob/4170457a277a6840653f5210318811a53233c94e/conjectures/searles-counterexample/CARDINALITY.md) determines the sharp maxima when the strict order of positive real weights is grouped by subset cardinality. For seven weights these are 13 flippable pairs and 13 facets. For eight weights they differ: 21 flippable pairs and 20 facets. The report also proves sharp disjoint adjacency counts of 30 and 49, respectively, which transfer to sufficiently large primes within any fixed multiplicative interval. These results apply to cardinality-separated orders.

## Exact unrestricted seven-atom maxima

The [unrestricted seven-atom census](https://github.com/farilyaz/MathProofs/blob/9a4d1fcdfa51bc3c5cc036fa39fa3ac3fc692b43/conjectures/searles-counterexample/SEVEN.md) exhausts 214,580,603 strict orders up to relabelling, agreeing with the independent published chamber count. Its maximum is 21 flippable pairs. Lean checks all 21 walls for the witness `2 4 8 16 21 32 64`. Both unrestricted maxima at seven atoms therefore equal 21. The original paper gives the Fibonacci values for three through six atoms, so this submission's eight-atom witness is the first failure among dimensions three and higher.

## Discovery and review status

The example arose from a search over six-weight circular residue orders, followed by lifting a residue pattern to an ordinary subset-sum order with two binary weights. The exact certificate is independent of the search. This is a research submission pending independent review. Searches of the upstream catalogue, the primary-source identifier, and the conjecture name did not identify an earlier match for this counterexample.

## Even dimensions

The [uniform construction](EVEN.md) gives both strict inequalities in every even dimension from eight onward. [Replay the finite examples](verify_even.py).

## Restricted binary-block bounds

The [three-extra theorem](residue-blocks/SEARLES-THREE-EXTRA.md) determines the maximum in a restricted offset range. The [four-, five-, and six-extra analysis](residue-blocks/SEARLES-MORE-EXTRAS.md) uses exact fractional chamber checks in the stated half-span range. The [circular residue argument](residue-blocks/SEARLES-CIRCLE.md) gives related lower bounds and a six-weight witness. The previously merged [two-extra proof](../searles-two-extra/PROOF.md) supplies the adjacent case.
