# Diassociative van Rees loops

**Negative answer to [Kinyon and Wanless, Problem 3](https://arxiv.org/pdf/1103.0054v2#page=9).** A commutative loop of order $243$ has exponent three in every loop isotope and every two of its elements generate a group. It fails a Moufang identity on three coordinate vectors.

[The proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/diassociative-van-rees/PROOF.md) gives a multiplication on $`\mathbb F_3^5`$. When cubing a relative translation, the penultimate coordinate creates a shift in the last coordinate. A correction involving a planar determinant and dot product cancels that shift for all inputs. The inverse identity then gives a copy or quotient of the elementary abelian group of order nine on any two generators. The nonzero final-coordinate difference in the Moufang law is calculated directly.

[Issue 3132](https://github.com/1337isnot1337/solved-conjectures/issues/3132) records the research and source comparison. This resolves Problem 3 in full. Neither a minimum order nor a classification is asserted. The distinct [van Rees order conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/3107) remains open here.

## Review

OpenAI Codex and Cinna Davis, 27 December 2026. Two other internal Codex sessions independently checked PROOF.md at SHA-256 `ab8047e9e6fddc64d85a2f186fb14c73a505550bb8d7f45eda453b02a9cb4242` against the source, including the signs and reindexing in both cases of the translation calculation, transport of isotopes, the two-generator argument including coincidences, and the final failure. Neither found a gap. The proof is independent of computation. These were internal readings, without external refereeing, formal verification or any priority judgment.

## Earlier special case

[The central quotient argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/diassociative-van-rees/CENTRAL.md) proves the positive implication under the extra condition that the quotient by a central subloop is an abelian group. It covers infinite loops too. This obstruction suggested using two successive central extensions. The earlier [review record](https://github.com/1337isnot1337/solved-conjectures/issues/3132#issuecomment-8113688511) concerns this special case alone.
