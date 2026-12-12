# Dukes’s step-two inversion conjecture

**Proposed full affirmative answer to [Conjecture 4.1(ii)](https://arxiv.org/pdf/math/0412222#page=11).** Count involutions on $`n\ge4`$ letters, including the identity, by their ordinary inversion numbers. The even and odd subsequences are log-concave separately. The only ties in the step-two inequalities occur at sizes 4 and 6. This also answers [Hart–Rowley 6.1(a)](https://eprints.bbk.ac.uk/id/eprint/49281/1/1-s2.0-S0022404922001864-main.pdf#page=17).

Start with the [theorem and proof map](INVERSION.md). The key is to weight the involutions so the chosen index is the mean. A Fourier integral tests a second difference. How to control the movement of the conditional means depends on which inversion counts the weights favor.

- [Finite certificate and error analysis](FINITE.md) with [the certifier](check_determinants.cpp) and [an exact cross-check](check_inversions.py)
- [Matching representation and digit estimates](PATH.md)
- [Independent-sum estimate](FOURIER.md) and [rational checker](check_inversion_bounds.py)
- [Middle of the distribution](MIDDLE.md)
- [High inversion counts](RIGHT.md)
- [Low inversion counts](LEFT.md)
- [Verification, authorship and earlier work](AUDIT.md)
- [Tracking issue #1689](https://github.com/1337isnot1337/solved-conjectures/issues/1689)

This computer-assisted written proof has author checks. There is no independent mathematical review or Lean verification.
