# Fernandes et al.’s two-token chromatic conjecture

**Disproved.** A non-complete graph on eleven vertices has
chromatic number six while its two-token graph has chromatic number five.
This refutes Conjecture A.1 of Fernandes et al. in full.
A complete-join construction gives arbitrarily large counterexamples
of both parities.

- [Proof and cycle factors](PROOF.md)
- [Source and prior-resolution audit](SOURCES.md)
- [Arbitrarily large counterexamples](JOINS.md)
- [Independent project review](REVIEW.md)
- [Cycle certificate](certificate.json)
- [Exact checker](verify.py)
- [Discovery and review issue #991](https://github.com/1337isnot1337/solved-conjectures/issues/991)

Lean status: complete for the refutation of Conjecture A.1.
[`FernandesTwoTokenChromatic.lean`](../../lean/Conjectures/FernandesTwoTokenChromatic.lean)
builds the graph from the five cycle factors and proves it is connected
and not complete, with chromatic number six, while its two-token graph has
chromatic number five. The theorem `not_conjectureA1` refutes the statement
for all finite graphs. The arbitrarily large join counterexamples are not
formalized. The proof has independent project review, not external refereeing.
