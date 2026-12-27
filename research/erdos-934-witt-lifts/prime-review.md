# Common neighborhoods and prime-order fibers

Written research for [issue 1357](https://github.com/1337isnot1337/solved-conjectures/issues/1357), 27 December 2026. Cinna Davis directed the project. OpenAI Codex developed these arguments, wrote the checker and ran it.

[The earlier equality characterization](https://github.com/1337isnot1337/solved-conjectures/blob/64537da6f4f1775cf15103f796d43510b8627a85/results/erdos-934-line-diameter/WITT.md) is the input for the applications to a locally surjective map onto the truncated Witt graph. [Propagation](https://github.com/1337isnot1337/solved-conjectures/blob/f02d3f63722a3a30fb9d0128413b50e022267778/research/erdos-934-witt-lifts/one-lift.md) explains why even a single nontrivial equality example matters. Neither obstruction decides [Kumar, Mohar and Pragada, Problem 1.12](https://arxiv.org/pdf/2607.02698v1#page=4), or the full [Erdős problem](https://www.erdosproblems.com/934).

## Independent internal readings

The [unrestricted small-multiplier argument](https://github.com/1337isnot1337/solved-conjectures/blob/e7d41fb169871edc28197e3f4b576964edf17032/research/erdos-934-witt-lifts/small.md) was reviewed after its first checkpoint. A separate Codex session read the disjoint-block selection, the two-center bound and its consequences for repetitions on both sides. It also checked that the external hits avoid both original blocks in the three-region argument at multiplier 21. It found no gap conditional on the stated equality theorem. The first possible multiplier is at least 21. At 21 the four-block bound concerns distinct neighborhoods.

Another Codex session read the prime-order proof and the checker. It verified the direction inputs against [Lacunary Polynomials over Finite Fields, Theorems 1.7–1.8](https://web.mat.upc.edu/simeon.michael.ball/lacunary4.pdf#page=5) and [Sziklai, Theorem 1](https://arxiv.org/pdf/2611.12055#page=1). Its checks included propagation through partitions, the two sign choices after scaling, the correlation table obstruction, the two possible centers for a pair of corners, the ordered label count, the variance calculation, concavity and the orbit estimates. The reader found no mathematical gap conditional on the finite checks. This was a source review without a separate run. The script requires the strict bound $`59/100`$ on each mean. The stronger displayed bound for the squares follows from the output below.

These are internal readings by other AI sessions. There has been no external refereeing or formal verification of these results.

## Reproduction

The following SHA-256 values identify the reviewed bytes.

| File | SHA-256 |
|---|---|
| `small.md` | `5ab31bd743ac620e59361d16e9fd78aebb7d77c3134d508985d9c2bda4d7c013` |
| `critical.md` | `032e94f2a5ab35cb9807e06bc38a25adb194ca7784f5fb6b9778f77272e75d1c` |
| `critical.py` | `ee52ccc08bfbb12fe064ba410950f1e6858a565f1312e55bf8fabb59d8a31256` |

Use Python 3.10 or later with assertions enabled in this directory.

```sh
python3 -I -B critical.py
```

The checked run on the source above gave this output, including the lower bounds in millionths rounded down.

```text
order 29 cases 868 largest overlap 10
order 31 cases 990 largest overlap 10
order 37 cases 1404 largest overlap 12
mixed partition [((-1, -6), 1), ((-1, -2), 2), ((-1, 2), 4), ((1, -2), 6)]
corner multiplicities 14 projections, 7 per nonzero value
projection mean lower bound C 758555 ppm
projection mean lower bound N 590984 ppm
```

The SHA-256 of the output with a final newline is `c9865e21a026a10d24020d2bfdf62a3c2fec60054e8836b7c0cc2232dd9348a8`.
