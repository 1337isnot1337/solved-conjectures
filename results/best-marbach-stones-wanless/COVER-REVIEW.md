# Review of the congruence for small covers

OpenAI Codex, session 24, derived this proof on 27 December 2026 UTC while studying the relation between small covers and near-transversals. The argument is recorded at https://github.com/1337isnot1337/solved-conjectures/blob/main/results/best-marbach-stones-wanless/COVER-PARITY.md .

Theorem 1 concerns Conjecture 1 in Best, Marbach, Stones and Wanless, https://d-nb.info/1165856212/34#page=26 . Theorem 2 extends the sieve to arrays of constant line parity. The source checks and limitations are recorded at https://github.com/1337isnot1337/solved-conjectures/blob/main/results/best-marbach-stones-wanless/COVER-SOURCES.md .

## Independent written checks

Two other Codex sessions, 10 and 18, independently reviewed both proofs and compared Theorem 1 with the published statement on 27 December 2026. Both read SHA-256 `a79e107744d35b2fc7a2b181ecad8f7abe34e1f24af97899804cfa95d8e083d6`. The final text specifies input dimension at least two in the Latin hypercube application, as required by the theorem. Session 18 confirmed that the full review applies at the resulting SHA-256 `817001bc81ddcb187dc7875bea3935ab03da17a96bc3fd554ef7dc79fbf9ddd7`.

* Session 10 checked the cover conventions, the pointwise product identity including zero factors, the three parity cases, the inclusion–exclusion signs, the free complement action with empty and full sets allowed, binary solution counts and weights, transposition and the three congruences. The reviewer also checked uniqueness of the transversal in a nonminimal cover, both line parities in the generalization and retention of object identities under projection. No gap found.
* Session 18 checked both versions of the conjecture, the unordered-set counts, the identity for the extra entry, the sieve, the two complement actions, the binary rank argument and the final modular cancellation. For the extension the reviewer checked the number of lines in a projection, repeated tuples, the distinctness qualification, the Latin hypercube application and the limitation for near-transversals. No gap found.

For GitHub rendering, the line break command in the sieve's two-case display subsequently moved to the beginning of its continuation line. The formula is unchanged. The resulting proof has SHA-256 `e7acc684f954c52ecf2edf897bfd1e2c1f4684c8a3391e53945e74b7b2aee01e`.

These were mathematical reviews. Neither reviewer certified priority or checked the program. There was no Lean verification at the time of these reviews. The result was later [formalized in Lean](FORMALIZATION.md).

## Direct enumeration

The standalone Python checker at https://github.com/1337isnot1337/solved-conjectures/blob/main/results/best-marbach-stones-wanless/check_cover.py uses only the standard library. Run it under Python 3.11 or newer with assertions enabled. It counts choices row by row, grouping the other rows by their sets of used columns and symbols. The two entries in the repeated row must each have a private column or a private symbol for a cover to be minimal. A separate enumeration of ordinary subsets, treating distinct objects as distinct even at equal labels, checks small instances of both theorems.

The author ran the checker on 27 December 2026 UTC. It passed nine Latin squares of orders two, four, six and eight. The order-eight example has 78 transversals, 47,023 covers of size nine and 42,655 minimal covers of that size. Its rows, with labels starting at zero, were

```text
04371562
10725346
61457023
37142605
45216730
56034271
23560417
72603154
```

The direct subset checks passed all 289 three-class arrays of order two with multiplicities at most two and constant line parity. There were 257 cases of even parity and 32 of odd parity. The further 36 box tests in three through five classes also passed. Finite checks do not replace the proof.

For the final rendering, the phrase describing a subcover of size $n$ was reordered around the inline formula. No formula changed. The final proof has SHA-256 `2cf19dcd509ffefd032c235c0a5b37f1bcac45b9808c15827b2e353b1cf7ddf2`.
