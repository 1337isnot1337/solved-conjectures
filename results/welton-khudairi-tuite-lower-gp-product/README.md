# Welton–Khudairi–Tuite lower general position product conjecture

**Prior work.** The conjecture was already refuted by River Zhang, Zenodo, created 15 October 2026, [doi:10.5281/zenodo.23383004](https://doi.org/10.5281/zenodo.23383004), with an unbounded gap. Cite that preprint for the disproof. This page records a different, later counterexample first posted on 26 November 2026. It is unranked and is not counted as a new resolution. [Details](PROOF.md)

**False.** For every integer $M\ge7$, two connected factors can each have lower general position number at least $M$ while their Cartesian product has a six-vertex maximal general position set. The conjectured inequality fails by an unbounded amount, even when one factor is complete and the other has diameter two.

- [Written disproof](PROOF.md)
- [Source and proof audit](AUDIT.md)
- [Exact graph checker](verify.py), run with the Python standard library using `python3 verify.py`
- [Discovery issue #854](https://github.com/1337isnot1337/solved-conjectures/issues/854)

This is Conjecture 3 of the journal article and Conjecture 2.10 of the preprint. The separate conjecture that every graph has a terminal set is not resolved. The proof does not depend on the checker or on Lean; no external review is claimed.
