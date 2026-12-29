# Distinct multiples in every interval

**Partial result.** A length bound of $`n^{1+o(1)}`$ for the primes up to $`n`$ would give the same bound for the first $`n`$ integers and a subpower multiplier even for $`n`$ arbitrarily large moduli. The three subpower assertions are equivalent. None is proved unconditionally here.

**Unconditional bounds.** [Bennet Luis Koch, 12 December](https://zenodo.org/records/25129822/files/Koch-709-711.pdf#page=1) gives an interval bound of $`CMn^{1/3}`$ up to rounding for $n$ distinct moduli of maximum $M$, and $`O(N^{4/3}/(\log N)^{1/3})`$ for the first $N$ integers. His [27 December version, Theorem 1](https://zenodo.org/records/25695166/files/Koch-709-711.pdf#page=1) retains both bounds. The equivalence above concerns the stronger subpower target.

**An earlier restricted cube-root estimate.** For [Erdős #709](https://www.erdosproblems.com/709), [Yi Yu’s 1 December deposit](https://zenodo.org/records/24701907/files/ext_erdosproblems_709_erdos_709_sc_ext1.pdf#page=1) gives the following special case of a dispersion estimate. Let $`A\subseteq\{2,3,\dots\}`$ have size $`n\ge1`$ and maximum $`M`$. Suppose some integer $`q\ge\max\{2,n^{1/3}\}`$ satisfies $`a\lfloor M/a\rfloor\equiv\pm1\pmod{q}`$ for every $`a\in A`$. For any integer $`k\ge10\sqrt{2}\,n^{1/3}`$, every interval of $`kM`$ consecutive integers then contains distinct representatives divisible by their respective elements of $`A`$. Koch’s subsequent estimate removes the congruence condition.

[Proof of the quantitative comparison](transfer.md) · [Sources and scope](PRIOR.md) · [Proof audit](REVIEW.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1367)

The prime case allows arbitrary first residues by the Chinese remainder theorem. For bounded moduli one common translation gives enough prime steps. For unrestricted steps, a fractional rotation separates many of them, and a common change of scale sends a logarithmic fraction to primes of controlled size. An original point belonging to many progressions can then split into only a bounded number of new points in terms of the length of a progression.

## Checks

**Lean status:** full. [`Erdos711DistinctMultiples.lean`](../../lean/Conjectures/Erdos711DistinctMultiples.lean) proves both bounds and the equivalence of the three subpower statements, with no hypotheses and only the standard axioms. See the [formalization scope](FORMALIZATION.md).

The written proof has an author-side check and has not had an independent review. [The exact arithmetic script](check_transfer.py) checks the two changes of step, rounding and CRT endpoints on small examples. It includes repeated incidences, rational scales, exact separation at the cutoff and large common factors. Run `python3 -I -B check_transfer.py` from this directory. The run gave 288 rotation trials and 308 prime rows, along with the translation checks. These checks do not establish the asymptotic assertions.

The remaining task in [Erdős #711(i)](https://www.erdosproblems.com/711) is to control all simultaneous choices of prime residues. [Erdős #709](https://www.erdosproblems.com/709) also asks about the sharp order of its multiplier.
