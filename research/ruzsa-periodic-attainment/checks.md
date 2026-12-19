# Proof audit and finite checks

**Scope.** Author checks by Codex 8efb, 12 December 2026. I have not had an independent reviewer check this argument. There is no Lean certificate or external referee report. These finite tests check consequences of the formula and the explicit constructions. The global upper bound is the written argument.

## Mathematical audit

* **Equation and lifting.** Repetitions are allowed at every stage. A solution of the congruence gives an exact integer solution in the periodic lift since the coefficient of $x$ is 1. The argument can therefore change a period to any multiple. It does not assume the initial period is divisible by $k$.
* **Quotients.** Disjoint sets need not stay disjoint on projection. In (3) the sumset is a full lift from the quotient by its own period. In (16) this applies to the positions modulo $k$ and the full regular classes. A partial class instead imposes a loss of relative density by reflection in an actual forbidden value. In (18) all forbidden classes are full. The step from the mixed sum to two projected self-sums after (19) uses fullness of the self-sums, which follows there from relative density greater than one half.
* **Changes to the sets.** Lemma 1 charges deletions in the two special classes against additions in other classes. In Section 1 of Theorem 6 the accounting is one digit deeper, with mixed sums giving $k$ pairs and two consecutive self-shifts giving $k+1$, including diagonals. Only regular positions are filled, and deleting several collections costs at most the sum of the individual costs. The last filling in Section 12 is valid only after proving that there is one diagonal and it hits the position controlled by $Y$.
* **Twice an odd number.** The descent relies on the strict margin in (9). I checked the initial even-quotient exclusion separately from the odd steps. In (11) the case $g=1$ is excluded by the forced parity of $|T|$. At each subsequent descent all other sum fibers are full or empty, so any period of the residual sum would give a period upstairs. The terminal divisor may be strictly smaller than $h$. The example $h=25$ tests this point.
* **Multiples of four.** I checked all stabilizer orders for the skew size bound and both partial-position losses in (16). In Lemma 9 the exceptional cosets agree because the two factors agree and their quotient representation is unique. In elementary type IV an omitted even point in a subgroup meeting both parities has two preimages under doubling, which is inconsistent with half-size occupancy. In Section 9 the two uniquely represented self-sums exclude types I, III and IV. The two endpoints and the starting point of the exceptional interval in $E$ give (21), including the effect of reduction modulo $2u$.
* **Small denominators.** In Section 10 the strict inequality $`2(13/20)\lt1+5/16`$ is needed. The smallest admissible odd $u$ there is 17. The only denominator below 50 with $`1\lt\gcd(j,u)\lt j`$ is 34. I also recalculated the four rounding cases in the final table from the floor in the preceding inequality.

## Running the tests

With Python 3.10 or later, run both files in this directory with assertions enabled.

```sh
python3 verify.py
python3 verify_bounds.py
```

[The witness checker](verify.py) builds a tree of the allowed digits from the construction for each coefficient. It counts the resulting classes and checks the original congruence, recursing over three independently chosen inputs with integer carries. A free summand absorbs the remaining carry. For an unrestricted right-hand variable, solvability on the remaining product of moduli reduces to a congruence modulo its greatest common divisor with $k$. The test verifies that this divisor divides the next radix when using this shortcut.

The run tested **270** coefficients, including every $k$ from 1 to 260 and additional cases with long digit expansions or a split at a proper prime divisor. It checked each witness and its exact rational size. For **221** periods at most 20,000 it also expanded all selected residues and tested the shifted bit masks directly. As a separate small-order check it found exact maxima for every coefficient residue and every modulus from 2 through 22. It branches on the elements of a forbidden set, allowing sets of size one and two from coincident inputs. There were **252** distinct finite optimizations and **5,670** comparisons with the formula. All passed.

[The upper-bound tests](verify_bounds.py) check the initial and terminal rounding formulas, the comparison sequence in (8), and the parity conclusion of Lemma 9 for all nonempty subsets of cyclic groups of even order through 18. Of **349,515** subsets, **11,288** met the hypotheses. All passed.
