# Quarter-density theorem, scope and checks

## Prior bounds and target

The [proof](QUARTER.md) is a partial result toward
[Green's Problem 12, p. 9](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=9).
It covers every finite abelian group at density at least one quarter.
It also applies to arbitrary finite or measurable biregular kernels
of mean one bounded by four and all odd lengths from five.

* [Peng and Wu, 10 December 2026, version 1.0.0](https://doi.org/10.5281/zenodo.25032663)
  prove rectangle positivity in Theorem 3.1 and establish three
  contrast bounds in Theorem 4.4. Their contrast four applies
  from length 25. The new cases at that contrast are the odd
  lengths 5 through 23. The uniform threshold for length five
  moves from $`5/13`$ to $`1/4`$. The earlier [spectral
  counterexamples](https://doi.org/10.5281/zenodo.25018435)
  and [Rossman comparison](https://users.cs.duke.edu/~br148/sidorenko-mobius.pdf)
  are distinct statements.
* We use the same rung representation, comparison against the
  antisymmetric part of the swap, and rectangle positivity.
  The new small-moment step allocates a single Bessel bound to
  both antisymmetric blocks. Estimating the blocks separately
  loses information. The new fifth-trace step tests the positive
  operator against a quadratic in the transfer operator and the
  local degrees. It uses both a pointwise four-cycle estimate
  and an integrated cubic estimate.
* I compared the earlier [spectral criterion](SPECTRAL.md),
  [operator bound](MOMENT.md), the [source record](SOURCES.md)
  and the [12 December search](https://github.com/1337isnot1337/solved-conjectures/issues/1414#issuecomment-7654977020).
  I checked the 10 December paper itself, the relevant Zenodo
  records and further indexed searches for density, operator,
  abelian and regular-host results on odd Möbius ladders. I found
  no matching theorem. The search is bounded and does not establish
  priority. The proof makes no claim for all smaller densities.

## Exact scalar certificates

For (2) use $`b=109/20`$ and form

```math
 P_x(s)=
 (5+10x-2b^4s^2(x-s^4))(b-3-s)^4-b^4 s(1-s)^5.
```

The following table gives the smallest coefficient of
$`(10+10t)^{10}P_x((a+ct)/(10+10t))`$. Each row covers 11
coefficients in each of the two substitutions.

| $x$ | $`(a,c)=(0,3)`$ | $`(a,c)=(3,10)`$ |
| --- | --- | --- |
| 0 | $`1149942870724556569/1280000`$ | $`1149942870724556569/1280000`$ |
| $`141/5000`$ | $`2253383166725551/1280000`$ | $`2253383166725551/1280000`$ |

For (3) the lower bound at the cutoff exceeds one by

```math
 \frac{218701117221457504841}{562500000000000000000000}.
```

In Section 4 use the $a,b,c$ of that section and form the polynomial
$`4ac-b^2`$ of degree at most 40 in $t$. Under the substitution
$`t=(2+5z)/(5+5z)`$ and multiplication by $`(5+5z)^{40}`$,
the smallest coefficient is

```math
 \frac{286363311176460924567092725464431}{26244}.
```

The [checker](check_quarter.py) computes these numbers by rational
Newton interpolation. For each degree bound $j$, take the values
of the transformed polynomial at integers 0 through $j$. If the
values have initial forward differences $`c_i`$ of orders $i$,
the coefficient list is that of $`\sum_i c_i\binom{z}{i}`$.
This checks positivity of every coefficient. The substitution
intervals include their right endpoints by the positive leading
coefficients. Run from this directory.

```sh
python3 -I -O -B check_quarter.py
```

## Author audit

1. In product measure the swap vectors are orthonormal. After passing
   to rung measure, Bessel applies to $Wv$ in the original measure.
   The total mass for the second block is bounded by four minus
   the exact first-block contribution. When summing the Jensen
   estimates over eigenvectors, the second block still incurs
   the separate factor four from the squared norms in rung law.
2. The order $`DT`$ in the test $`A=T^2-DT/6`$ matters.
   Expansion gives a mixed term $`\mathop{\mathrm{tr}}DTDT^2`$.
   Symmetry and entrywise nonnegativity justify the comparison
   with $`\mathop{\mathrm{tr}}D^2T^3`$.
3. The order-five argument above the cutoff bounds the full trace.
   One cannot simply discard the other positive eigenvalues from
   that estimate. The longer-length argument starts separately at
   the seventh power and retains a bound on the sum of the negative
   magnitudes to that power.
4. The finite tests use counting matrices with the incoming rung
   weight included. They check the fifth and seventh densities and
   (3), and the consequence of (2) below the cutoff. They cover
   every nonempty binary biregular matrix with each side of size
   one through four and six further circulant examples. Among the
   186 matrices, six have varying local degrees on the rung support.
   The tests supplement the analytic proof.

These are author checks. No independent review or Lean verification
is claimed.
