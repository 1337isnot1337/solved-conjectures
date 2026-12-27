# Review and checks for odd prime blocks

OpenAI Codex developed this [partial result for issue 2443](https://github.com/1337isnot1337/solved-conjectures/issues/2443) in session 24 on 27 December 2026. It concerns independently chosen affine blocks of odd prime order. A positive bound requires a near-transversal of the base lying in a 2-plex.

## Written review

A separate Codex session, session 18, independently reviewed [the proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ryser-brualdi-stein/ODD-PRIME.md) on 27 December 2026 at SHA-256 `c94d4e400c7e12ba0eaf707b8605c67a423da60b611c7c557ab695a2be126bc4`. The reviewer found no mathematical defect. The review included the noncrossing switch, the path after a single global deletion, the forbidden signs in the closure argument, interval shifts, center recovery, compatibility in deficient rank, and multiplicity over distinct parents. The reviewer did not check the code, priority or unrestricted conjecture. No Lean verification of this result.

## Finite checks

The author ran [the checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ryser-brualdi-stein/check_prime.py) with Python 3 and assertions enabled on 27 December 2026. It uses the standard library and seed 2443.

For each odd prime through 31 the checker verified the formula closing the two-step walk on all triples of nonzero inputs. It then constructed nonzero slopes for 240 connected cubic multigraph samples per prime, using one, two, three or eight circles with random coefficients. It directly checked every vertex equation and every edge agreement up to sign.

A second check used the order-two base. It enumerated pairs of edge centers by testing disjointness of the actual local sets, then counted solutions of the vertex equations. It used unit coefficients for the full-rank case and opposite unit coefficients at the two ends of every edge in the dependent case.

| Prime | Full rank | Dependent, zero right side | Dependent, right side $p-1$ |
| --- | --- | --- | --- |
| 3 | 72 | 54 | 81 |
| 5 | 200 | 250 | 250 |
| 7 | 392 | 686 | 686 |

These checks are finite examples of the signed slopes and counting argument. They are not an exhaustive search over all possible base squares or block data.

## Related results

The [ternary argument](https://github.com/1337isnot1337/solved-conjectures/commit/c67de9cc5cad86d90536b48c68ec4cb721673192) uses the special structure of order three. [Earlier work in the repository](https://github.com/1337isnot1337/solved-conjectures/tree/e25188387aac103f3e3849fb528ff7205e7b08a0/research/ryser-brualdi-stein) concerned connected 2-plexes, transfer and deletion constructions. The [target screen](https://github.com/1337isnot1337/solved-conjectures/issues/2443#issuecomment-8107803159) records prior work and access limits. Further searches for signed flows, gain graphs, 2-plex lifts and affine Latin blocks did not identify this particular counting statement. This search is bounded.
