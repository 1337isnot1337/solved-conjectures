"""Counterexample to a quotient inequality used in a Conway 99 argument (#1352).

Source: 이상운, https://doi.org/10.5281/zenodo.20388456 (26 May 2026),
DOCX SHA-256 ed4454efad28dca889a277bb06295138f6da75dd5caaeac174dcac9a9e405c62.
See the appendix on the parameterized quotient by edge double counting,
then "Final Spectral Collapse via Trace and Squared Eigenvalue Bounds
of the Quotient Matrix", §2 and the subsequent universal minimum claim.

The source orders the classes P0, P2, P1, P3 and defines B[i,j] as the
mean number of neighbors in class j per vertex of class i. The asserted
lower bound tr(B^2) >= 162 for all nonnegative integer parameter triples
fails even with e23 >= 12. Use (e2,e23,e3) = (0,12,14), counting edges
within P2, from P2 to P1 and within P1, respectively.

The symmetric table below counts directed incidences. The fixed first
row is 4 times (2,2,4,0). The next two rows have 32 and 128 incidences,
leaving 12 and 72 to P3. This leaves 36*8 - 12 - 72 = 204 within P3.
Dividing each row by its class size gives the source's quotient.
Summing B[i,j] B[j,i] over ordered class pairs gives 11473/144.

This checks the algebraic inference from the stated quotient constraints
only. No realization of this table by an induced subgraph is claimed.
Existence of a strongly regular graph with parameters (99,14,1,2) is
undecided by this calculation. Run with Python 3, no dependencies.
"""

from fractions import Fraction

sizes = (4, 4, 16, 36)
incidences = (
    (8, 8, 16, 0),
    (8, 0, 12, 12),
    (16, 12, 28, 72),
    (0, 12, 72, 204),
)
classes = range(4)
for i, row in enumerate(incidences):
    assert sum(row) == 8 * sizes[i]
    assert row[i] % 2 == 0
    for j, count in enumerate(row):
        assert count == incidences[j][i]
        assert 0 <= count <= sizes[i] * (sizes[j] - (i == j))

B = [[Fraction(count, sizes[i]) for count in row]
     for i, row in enumerate(incidences)]
trace = sum(B[i][j] * B[j][i] for i in classes for j in classes)
assert trace == Fraction(11473, 144) < 162
print(f"tr(B^2) = {trace} < 162")
