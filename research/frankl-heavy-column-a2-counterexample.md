# A counterexample to the Heavy Column Theorem used in a claimed proof of Frankl's conjecture

**Primary statement.** The auxiliary assertion also appears in [J. K. Abdurakhmanov’s separate paper, Algorithm 2 and Theorem 2](https://arxiv.org/pdf/2601.18450#page=9). The displayed matrix has distinct rows, distinct nonzero columns and five rows in total. The recursion below uses the split, singleton return and strict column filter printed on pages 9–10. Its successful return contradicts that theorem’s asserted implication.

**Scope.** This refutes the published auxiliary assertion about arbitrary binary matrices and the printed Algorithm A2. The matrix is not closed under bitwise OR. It does not refute Frankl's conjecture or rule out a stronger theorem that uses union closure directly. Direct written audit only; no independent review, formal verification, or priority claim.

In [J. K. Abdurakhmanov, *An Algorithmic Proof of Frankl's Union-Closed Sets Conjecture*](https://www.researchgate.net/publication/400159567_AN_ALGORITHMIC_PROOF_OF_FRANKL%27S_UNION-CLOSED_SETS_CONJECTURE), January 2026, pp. 3–4, Theorem 1 asserts that a binary matrix with distinct rows, distinct nonzero columns, and A2 output True must have a column containing at least half ones. The application on pp. 6–8 uses this implication.

Use the matrix with rows

```text
1100
0011
1010
0101
0000
```

Its columns are distinct and nonzero; each has exactly two ones out of five rows. The four splits in line 11, with the split column deleted, are:

| Column | 0-fiber | 1-fiber |
| --- | --- | --- |
| 1 | 011, 101, 000 | 100, 010 |
| 2 | 011, 110, 000 | 100, 001 |
| 3 | 110, 011, 000 | 001, 100 |
| 4 | 110, 101, 000 | 001, 010 |

At the root, each 0-fiber has a column with two ones in three rows; each 1-fiber has a column with one one in two rows. Thus the line 20 filter never rejects the split. The following traces account for every possible scanned column, so column order is immaterial.

- A 1-fiber consists of two distinct unit rows. A split at a differing coordinate has precisely one zero and returns True at line 14. Splitting at a constant zero coordinate leaves two distinct unit rows, still with a half-frequency column, and one fewer column. Hence all recursive calls in this type succeed.
- A 0-fiber consists of an all-zero row and two distinct weight-two rows in three positions. Their common coordinate has one zero and returns True immediately if scanned. Each other split has a singleton 1-fiber whose projected row is nonzero, and a 0-fiber with zero and one nonzero row. Both pass the line 20 filter. The singleton has two coordinates and succeeds by line 1. For the zero/nonzero pair, splitting at a differing coordinate returns True at line 14; splitting first at a constant zero coordinate leaves a smaller zero/nonzero pair with a half-frequency column. At width one the pair is exactly 0 and 1 and passes line 4. Therefore no recursive call rejects.

The root reaches line 32 and returns True, contradicting the auxiliary theorem. The main claim cannot follow by the stated application of that auxiliary theorem. This is not an audit of all other papers claiming an unrestricted proof. Scandone's [earlier claim](https://arxiv.org/abs/2302.03484) was withdrawn by its author, who identified a mistake in Proposition 1.2.
