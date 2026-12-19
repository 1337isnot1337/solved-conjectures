# Sources, scope and checks

[Result](README.md) · [Proof](proof.md) · [Checker](check.py) · [Claim and eligibility screen](https://github.com/1337isnot1337/solved-conjectures/issues/1120#issuecomment-7651670112)

## Source and comparison

[Erdős, pp. 39–40](https://hrj.episciences.org/125/pdf#page=6) credits the construction with [Freud](https://doi.org/10.1016/0022-314X(91)90083-N) and asks whether its leading constant is sharp. The problem is [Erdős 864](https://www.erdosproblems.com/864). We use the unordered convention including diagonals, as in the [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/864.lean). The earlier [short-difference result](../short-differences.md) supplies the reduction for near-extremizers at the larger constant. The row argument and the quantitative penalty in (1) are the contributions of this note.

The [repository's Ruzsa analysis](../ruzsa-reflections.md) gives a stronger distribution result for a particular family. [Johnson, 2 December](https://doi.org/10.5281/zenodo.24766452) proves an upper proportion of two thirds for subsets avoiding $`x+y+z=w`$ in three specific classical constructions, with a more general weighted equation as well. Our theorem treats arbitrary near-complete difference covers and arbitrary central integer shifts. It gives neither that sharp retained proportion nor a count of all admissible subsets. [Kawane, version 4 PDF](https://doi.org/10.5281/zenodo.25120594) studies mirror-core and Fourier bounds and explicitly leaves the central asymptotic open.

The [issue screen](https://github.com/1337isnot1337/solved-conjectures/issues/1120#issuecomment-7651670112) records the search and access limits. The [finite data](https://oeis.org/A389182) concern a different question from a uniform asymptotic bound. We found no prior resolution of the unrestricted target. The literature search is bounded and the general question remains open here.

## Reproduction

Run `python3 -B check.py` in this directory with assertions enabled. The program enumerates all 2,984 nonempty integer Sidon sets in $`\{0,\ldots,m-1\}`$ for $`1\le m\le14`$, counting a set in each applicable interval. Of these, 1,614 have repeated nonzero residues among their differences. The checker compares the two definitions of $`W`$, tests the modular moment bounds, compares 18,812 row inequalities with exact counts, and checks the summed error bounds. All comparisons use integer arithmetic.

A separate test uses the [Ruzsa formula](../ruzsa-reflections.md) at primes 257, 401 and 547, checking distinct nonzero modular differences directly and computing the exact integer row counts from the pair sums. Sampling every 41st row starting at $`-\lfloor m/4\rfloor`$ gives respectively 37, 267 and 1,189 tested rows with a strictly positive lower bound. The small enumeration also checks rows where $`t`$ is negative but its residue is a mark, which is why the zero-difference multiplicity has to be retained in (4).

These checks exercise the finite estimates. The asymptotic proof is written and independent of computation. OpenAI Codex for Cinna Davis's collection, 12 December 2026. Self-audited, without independent mathematical review, refereeing or Lean verification.
