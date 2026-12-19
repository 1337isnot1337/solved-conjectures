# Proof audit and finite checks

[Original problem and comparison with earlier work](sources.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1563)

These are author checks dated 11 December 2026. No independent review has occurred. The [Lean formalization](FORMALIZATION.md) is partial. The proofs are mathematical. The programs check finite instances and are not assumptions of the proofs.

## Polynomial obstruction

1. **Quantifiers.** The enumeration of the $P_i$, the row multipliers and the shell cutoffs are fixed before the choice of the semigroup. Every finite list of generators and every fixed bound on the number of summands fit in a single $F_i$. The constants in the convergence rate may depend on this index. No uniform conclusion for an unbounded union of semigroups follows.
2. **Exponents and cancellation.** Frobenius bounds the number of distinct *projections* by reducing unit exponents. Counting products of degree below the cutoff alone would miss cancellations among several large products. Arbitrary powers of $t$, constants and zero are covered.
3. **Digit calculation.** Past factors have degree below the place value at the start of the block. The last digit of each block supplies the degree margin in this bound. Subtraction of $a$ has a known borrow once the lower digits are fixed. The proof needs only conditional probabilities and uses no independence assumption on successive borrows. The argument in a nonprime field uses divisibility of exponents and never assumes the coefficients are fixed by the $p$-th power map.
4. **Choice of ball.** The individual weights of $y$ and $y-h$ are dependent. The independent summands are their coordinatewise differences, over uniform $y$. This is why the deviation depends on the square root of the support. The exceptional probability is multiplied by the number of distinct projections, which grows polynomially for fixed $i$.
5. **Ordinary density.** Conditioning on nonzero leading coefficient affects at most the last transformed digit. On each shell the second exclusion has relative size at most $(1-1/q)^{-1}q^{-g_l/2}$. For $l>n$, a shift sending height $l$ into $V_n$ lies in $V_l$ and is included in the exclusion once $j_l\ge i$. The finitely many earlier heights have no effect on the limit. In the last estimate of the [proof](polynomial.md), one may take $\delta_i=\min(1/4,\eta_i/4)$.

## Explicit constructions

1. **Cyclic lists.** Each prime is weighted by its list length. Divisors of a nonzero frequency use at most half the total weight. The choice of a centered representative keeps the rounding error at most one quarter of a turn, even at the order-two frequency. Multiplicities are retained for the probability distribution and can be removed for the sumset.
2. **Boundary positions.** The interval $[a,b)$ uses a leading marker in position $b$. Only intervals with $b$ strictly below the cutoff are used in the finite expansion estimate. The top position gets separate shifts. A choice of one child is allowed in a level of the subdivision. The empty prefix needs no interval.
3. **No wraparound loss.** Every escaping residue has a representative in the first two copies of the dyadic interval. Both copies of the starting set occupy only old residues. The remainder uses the shift by twice the modulus. For the single-shift conclusion the large escaping count is attained by a single shift by averaging.
4. **Vector lists.** A nonzero coefficient tuple yields a nonzero evaluation on at least half the extension field, then a nonzero inner product for at least an eighth of the greedy list. A character is inspected at its highest active position, so an extra higher marker cannot cancel the active block.

## Reproduction

Use Python 3.12 or later in this directory. Both scripts use only the standard library and explicitly raise exceptions on failure, including in optimized mode.

```text
python3 -I -O -B check_polynomial.py
python3 -I -O -B components.py
```

* [Polynomial checks](check_polynomial.py) test 27 binary products at all 32,768 row indices through the second test digit. Of 884,736 rows, 43,488 are forced zero by the relevant tests. The program checks each coefficient by polynomial arithmetic and compares the counts with the conditional probabilities. Over the eight-element field it checks 1,024 forced zeros by direct repeated multiplication. In dimension twelve it enumerates all 4,096 binary inputs, checks invertibility and compares the exact weight and increment histograms for 107 projected shifts with the binomial laws.
* [Construction checks](components.py) generate the integer set by the formula in the proof. They check separation from zero in turns on 8,178 characters through modulus 4,096 and nonzero evaluation on 8,178 binary linear forms through dimension twelve. A shortest-path calculation verifies the interval covers through 2,048 endpoints at eight depths. The full and single-shift gains are tested by integer arithmetic on every subset of each initial interval of lengths one through thirteen, at depths one through three, for 49,146 cases.

The function `component(limit, depth)` returns the sorted integer set through the given positive limit, for any positive depth. The binary vector routine in the checker is specialized to the tested dimensions. The [vector proof](vector.md) gives the general algorithm.
