# Hart–Rowley’s involution class conjecture in type B

**Proposed affirmative solution for all signed permutation classes of
involutions.** Fix a conjugacy class in the hyperoctahedral group
$`W(B_n)`$. Count its elements by ordinary Coxeter length in the parity
of that class. The sequence rises weakly to a mode and falls weakly
thereafter.

This gives the type B case of [Hart and Rowley, Conjecture 6.2(i), p. 18](https://eprints.bbk.ac.uk/id/eprint/49281/1/1-s2.0-S0022404922001864-main.pdf#page=18).
The other case, type A, follows from the [proposed proof of Kurşungöz’s
generalized q-Bessel conjecture](https://github.com/1337isnot1337/solved-conjectures/blob/cf249ff037cedc786a45d7a0e90f3eb0ade44dc9/research/kursungoz-generalized-q-bessel/PROOF.md).
The type B proof uses that result when all fixed points have one sign.
Part (ii), about the combined set of odd involutions, remains separate.

## Why three branches matter

In type B each fixed point has a sign. Removing the largest letter can
delete a positive fixed point, delete a negative one, or remove a
transposition. Even if the three contributions are unimodal they can have
different modes. The proof puts their modes in one interval and shows
that the sum is strictly concave there. The branch shapes then control
both tails.

* [Main proof](PROOF.md) gives the induction and the signed
  first-difference and second-difference tests.
* [Class calculation](CLASS.md) matches the source recurrence and
  supplies the moments, reversal and tiling formula.
* [Small parameters](SMALL.md) uses a rational generating function
  with a variable number of fixed points.
* [Low frequencies](MOMENTS.md) uses exact polynomials through moment
  order 78 to bound the error in a Gaussian approximation.
* [High frequencies](FREQUENCIES.md) separates the effects of
  transposition intervals and the choice of negative fixed points.
* [Verification guide and audit](VERIFICATION.md) describes the
  source match, earlier work, author checks and reproduction commands.

This is a computer-assisted written argument. It has no Lean
verification or independent mathematical review.
[Tracking issue #1641](https://github.com/1337isnot1337/solved-conjectures/issues/1641).
[Research version and checkers](https://github.com/1337isnot1337/solved-conjectures/tree/2ad745f6309b4cfd51b30693a5d84c44cb0557de/research/hart-rowley-type-b).
