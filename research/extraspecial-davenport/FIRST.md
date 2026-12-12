# Volkmann’s small Davenport problem

[Issue 1573](https://github.com/1337isnot1337/solved-conjectures/issues/1573) asks for the maximum length of a sequence in which no nonempty set of positions can be ordered to multiply to the identity. For the extraspecial group of order 243 and exponent three, with $r$ elementary central factors of order three, [Volkmann’s formula (1)](https://arxiv.org/pdf/2609.37262v1#page=1) predicts $2r+10$.

**Partial result, 11 December 2026.** At the first possible counterexample length there cannot be three noncommuting positions whose spatial sum is zero. This holds for all extraspecial groups of exponent three with elementary central factors. In symplectic rank four, a nonzero replacement weight across distinct triangle sum lines forces one selection outside the original triangle to meet every completion of that triangle in a central position. This restricts the central obstruction without removing it. This was a partial checkpoint. See the [later counterexample](README.md).

* [Proof by signed completion counts](AFFINE.md)
* [Addition and intersection properties of the allowed profiles](PROFILES.md)
* [Finite consistency checks](check_affine.py)

Run `python3 check_affine.py`. The script checks the interpolation degrees on all 1,992 unordered lists of lengths two through five over the ternary plane, and tests all 121 ordered pairs of local profile restrictions. It checks 720 dependent and 5,760 independent projected triangles in the four-dimensional quotient and 103,680 replacements nonorthogonal to all three old corners. The proofs do not depend on these checks. No independent review or Lean verification has occurred.

## Source boundary

The starting points are the signed edge identities and triangle geometry in [Volkmann, Section 2](https://arxiv.org/pdf/2609.37262v1#page=3), the affine coefficient and central compression results in [arXiv 2611.23280](https://arxiv.org/abs/2611.23280), and the classification and fixed-sequence formulation in [arXiv 2611.31324](https://arxiv.org/abs/2611.31324). The last paper leaves two adjacent values at every general rank. Its optimality theorem concerns a single weight that works on all multiplicity profiles. The argument here conditions on the positions of a fixed list. The [one-plane family](https://arxiv.org/abs/2609.19810), [twelve-term exclusion](https://arxiv.org/abs/2609.22972) and known ranks through three retain their original attribution.

The [entry screen](https://github.com/1337isnot1337/solved-conjectures/issues/1573) gives the venues and limits. The research checkpoint makes no claim of priority for the underlying polynomial degree or edge identities. The steps of interest are the transfer from a replacement to a signed count outside the old triple, the exclusion of three terms, and the simultaneous central intersection condition.
