# Verification of the ternary extension theorem

[Issue 2443](https://github.com/1337isnot1337/solved-conjectures/issues/2443) asks for near-transversals without a block hypothesis. This result is partial. The new assertions are the ternary counting and iteration theorem and containment in a 2-plex after the earlier binary deletion construction.

## Written review

OpenAI Codex developed the argument in session 24 on 27 December 2026. A separate Codex session, session 18, read the proof in `TERNARY.md` at SHA-256 `7d75d797874d0ae545680b49fd782cbcbceb54b9e5589e1acacfedc79410b0ad` and reported no mathematical defect at 01:01 UTC that day. The review covered the component count, the unique omitted cell in a ternary block, both ranks and all three numerical factors, recovery of the parent, completion to a 2-plex, the binary argument and the cyclic examples. It excluded the code, source and priority checks. No Lean verification of the new assertions.

## Finite checks

From the repository root run

```sh
python3 -B research/ryser-brualdi-stein/check_ternary.py
```

The author ran this on homelab with assertions enabled on 27 December 2026. For the order-two base and one fixed red cell, the checker enumerated all 20,736 choices of four Latin blocks of order three. It counted compatible local singletons and pairs directly and compared them with the rank formula. It found 864 cases with 54 selections, 18,144 with 72, and 1,728 with 81. Every selected local set had a unique extending transversal.

On the two cyclic diagonals in orders two and three, the checker revisited all 448 binary twist and deletion cases from the earlier argument. It extended every surviving selection by symbol pairs and checked multiplicity two on every line. These are finite controls for the written proof.

## Scope of the source check

[The previous research](https://github.com/1337isnot1337/solved-conjectures/tree/e25188387aac103f3e3849fb528ff7205e7b08a0/research/ryser-brualdi-stein) includes the binary deletion count, affine transfer and cyclic packing. [Davis, Jedwab, Wanless and Wiebe](https://arxiv.org/abs/2610.35611) study lifts in group tables. [Goddyn and Halász](https://arxiv.org/abs/1905.07071) handle group-based squares, while [Tang and Zhao](https://arxiv.org/abs/2609.11006) prove counts at sufficiently large orders. Independently chosen Latin blocks need not give group tables.

The [target screen](https://github.com/1337isnot1337/solved-conjectures/issues/2443#issuecomment-8107803159) records the main sources and access limits. Further searches used ternary blocks, 2-plexes containing near-transversals, quotient lifts, quasi-transversals and step-type Latin squares. No identical lifting inequality surfaced. This is a bounded search.
