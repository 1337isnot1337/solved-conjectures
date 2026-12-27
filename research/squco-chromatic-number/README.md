# The chromatic number of square-complementary graphs

A graph is squco (square-complementary) if its square is isomorphic to its complement. [Problem 30 of the 2024 Barbados Graph Theory Workshop](https://people.maths.ox.ac.uk/nguyent/2024bbd.pdf), posed by Vaidy Sivaraman, asks whether the chromatic number of squco graphs is bounded.

**Candidate answer, not yet independently reviewed.** No. For every prime power $`q\equiv3\pmod4`$ with $`q\ge43`$ there is a squco graph on $`q^3`$ vertices whose chromatic number and clique number both equal $`q`$. For $`q\ge191`$ the argument uses no computation. Tracked in [issue 3259](https://github.com/1337isnot1337/solved-conjectures/issues/3259).

**Prior work.** [idyllic47](https://github.com/idyllic47/squco-chromatic-lean4) proved in Lean in November 2026 that a squco graph on $`67^3`$ vertices has chromatic number 67. The same work states the criterion used here, which turns suitable point sets of a projective plane into squco graphs. The new step is that suitable halves of a conic satisfy the criterion for infinitely many $`q`$.

* [Proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/squco-chromatic-number/PROOF.md)
* [Checker for the 16 values below 191](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/squco-chromatic-number/check.py), Python standard library only

There is no Lean verification.
