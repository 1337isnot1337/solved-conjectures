# Shallit’s divisibility problem for finite automata

A machine reads two numbers digit by digit, padding the shorter one with leading zeros. Does it ever accept a pair in which one number divides the other? [Jeffrey Shallit’s Problem 14](https://cs.uwaterloo.ca/~shallit/Talks/bc4.pdf#page=40) asks for an algorithm that answers this for any given machine.

**Partial result.** We can decide exactly which regular restrictions on the divisor allow the following strategy for every machine. Record the divisor together with the last digits of a successful numerator, keeping as many digits as the divisor has. Build a finite automaton for all these records. Testing whether this automaton accepts any word answers the original question for that class.

For example, in binary this works for divisors $`2^m-1`$ and $`2^m+1`$ and their shifts by any number of zero digits. For $`2^m+3`$ with $`m\ge2`$ the strategy fails. The distinction is detected by a finite calculation on the automaton for the divisors.

The criterion is equivalent to a bound on how many digits the machine needs to read for a shortest witness at each divisor. If a quadratic bound always works, a linear bound always works. In the other case there is a machine with more than quadratically many successful endings along an arithmetic progression of lengths. Every automaton accepting only correct endings for this example can retain at most linearly many at each length, and that bound is sharp.

This leaves the unrestricted yes-or-no question open. A machine can have easy witnesses even when its full set of successful endings is too complicated for a finite automaton.

[Classification and algorithm](regular-divisors.md) · [Lower bounds](residue-obstruction.md) · [Short representatives](residue-length.md) · [Source audit and checks](source-and-checks.md) · [Exact arithmetic checker](check_regular_divisors.py)

The proof builds on the project’s [November residue lemma](https://github.com/1337isnot1337/solved-conjectures/commit/cedf57558e706c0b622759ec1def8a2b49368f45), using results of Corvaja and Zannier and of Petridis. [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/229)

**Lean status:** partial. The residue-length lemma for moduli coprime to the base has a [Lean proof](FORMALIZATION.md) using only the standard axioms. Written proof with author checks under the [owner’s temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264). No independent review or external refereeing is claimed.
