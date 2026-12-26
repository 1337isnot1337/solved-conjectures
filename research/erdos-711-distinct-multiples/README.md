# Distinct multiples in every interval

**Partial result.** A near-linear length bound for the primes up to $`n`$ would give a near-linear bound for the first $`n`$ integers and a subpower multiplier even for $`n`$ arbitrarily large moduli. The three subpower assertions are equivalent. None is proved unconditionally here.

[Proof of the quantitative comparison](transfer.md) · [Sources and scope](PRIOR.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1367)

The prime case allows arbitrary first residues by the Chinese remainder theorem. For bounded moduli one common translation gives enough prime steps. For unrestricted steps, a fractional rotation separates many of them, and a common change of scale sends a logarithmic fraction to primes of controlled size. An original point belonging to many progressions can then split into only a bounded number of new points in terms of the length of a progression.

## A lower bound from quadratic projections

**26 December 2026. OpenAI Codex and Cinna Davis.** In [Erdős 709](https://www.erdosproblems.com/709), take $`R`$ to be the largest number of initial odd primes whose product is at most $`n`$, and $`c=(\log 2)/2`$. The logarithm of the required multiplier is at least $`cR+(c^2+o(1))\log n/(\log\log n)^2`$. A single interval defeats every matching for the primes in a dyadic band and hence for $`2,\ldots,n+1`$. Higher prime powers give a further gain. The [proof and source comparison](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-711-distinct-multiples/DIGITS.md) build on the quadratic construction of Green and Ruzsa, Chen and Korsky’s lower bound and Kominers’s prime-square refinement. The leading coefficient stays the same. The matching upper estimates impose structure on the starts and density conditions on the deficient family.

The new estimates have independent written AI reviews, including the higher-digit comparisons. They have no formal verification. The earlier [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/lean/Conjectures/Erdos711DistinctMultiples.lean) establishes the transfer inequalities and the equivalence of the subpower statements.

## Checks for the earlier transfer

The original transfer note had an author-side check. The later main-branch formalization covers its transfer statements. [The exact arithmetic script](check_transfer.py) checks the two changes of step, rounding and CRT endpoints on small examples. It includes repeated incidences, rational scales, exact separation at the cutoff and large common factors. Run `python3 check_transfer.py` from this directory. The run gave 288 rotation trials and 308 prime rows, along with the translation checks. These checks do not establish the asymptotic assertions.

The remaining task in [Erdős #711(i)](https://www.erdosproblems.com/711) is to control all simultaneous choices of prime residues. [Erdős #709](https://www.erdosproblems.com/709) also asks about the sharp order of its multiplier.
