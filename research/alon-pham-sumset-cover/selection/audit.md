# Sources and checks for the witness bounds

[Theorems](README.md) · [Incidence lemma](incidence.md) · [Finite checks](check.py) · [Issue 1376](https://github.com/1337isnot1337/solved-conjectures/issues/1376)

## What this addresses

[Alon and Pham, arXiv v1, Conjecture 15](https://arxiv.org/pdf/2509.02561v1#page=17) and [the author version, Conjecture 17](https://web.math.princeton.edu/~nalon/PDFS/randomss6.pdf#page=19) ask for a universal collection of large sets **contained in** sumsets with small doubling. Our statements restrict two kinds of witness selections for a stronger intermediate question. They do not give a covering theorem for arbitrary inputs. In particular, a quadratic input function in its **domain** variable does not provide the hypothesis of the table theorem. It is the rule choosing a witness as the requested pattern changes that matters.

The earlier [partial-label reduction](../README.md) uses [Alon, Hanneke, Holzman and Moran, Theorem 12](https://arxiv.org/pdf/2107.08444v2#page=11). The [table reductions](../TABLES.md) and [Walsh estimate](../WALSH.md) supply the comparison problems and the affine case. The restricted results here make no new claim about the independence number in random Cayley graphs, tracked separately on [issue 1378](https://github.com/1337isnot1337/solved-conjectures/issues/1378).

The [12 December literature screen](https://github.com/1337isnot1337/solved-conjectures/issues/1376#issuecomment-7651189694) supplements the [earlier record](../PRIOR-ART.md). I additionally searched for quadratic and affine choices, Walsh spectra, sumset shattering, two-query locally decodable codes, asymmetric linear recovery and polynomial bounds for private information retrieval. I did not find these sumset conclusions. This is a bounded search.

The [weighted incidence argument](incidence.md) adapts the algebraic method of [Seyoon Ragavan, *Doubly-Efficient 2-Server PIR with Quasi-Polylogarithmic Communication*, version 2, 9 December 2026, Section 11](https://hexagonmath.org/pdf/2612.01006v2#page=117). The curve, polynomial and differentiation method are his. The local capacity form permits different color distributions at different vertices, and is used here for the graph of significant Walsh correlations and the graph of certificates. I checked the statements and the underlying coefficient argument in the cited version. The identifier here is on Hexagon.

## Checks

- In the polynomial argument the evaluation pair may depend on the edge. For a given vertex and differentiation step the coefficient field is fixed **before** substituting the binary endpoint vector. This lets algebraic independence charge distinct colors even when the representations vary. Multiple edges in one color are covered by one capacity.
- For the quadratic estimate a high-rank phase can occur on every slot. Rank becomes small only after taking a common phase out of a ball. The proof pays for all boundary edges of the deleted ball in the next larger ball. It never asserts a global choice of common phase.
- For the second theorem overlapping certificates are assigned by a deterministic rule so the capacities add to the input size. The forced coordinate argument uses the entire intersection of the certifying flats. The subset picked by the rule need not be affine.
- Run `python3 check.py` with assertions enabled from this directory. The check computes actual Walsh transforms for all binary quadratics on five bits up to constants and compares their supports and magnitudes with the radical rule. It tests forced coordinates on intersecting affine flats in dimension four. It also expands multilinear monomials on the moment curve with binary offsets in dimension six and compares their low coefficients to derivatives.

These are self-checks of steps of a written proof. There is no independent review or Lean verification.
