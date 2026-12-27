# Verification notes for the uniform shifted runner bound

This [construction](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/shifted-lonely-runner/UNIFORM.md) on [issue 110](https://github.com/1337isnot1337/solved-conjectures/issues/110) passed the revised numerical replay on 27 December 2026. The first computation on [the original candidate](https://github.com/1337isnot1337/solved-conjectures/commit/7395dece4b356e126c3cf66b0b082920e77567ba) failed. Repeating with the finite calculation first identified one miss in 6,272 block starts. The saving was 20,340 where the candidate required 20,341. The revised argument checks two neighboring budgets and weakens the conclusion on fourteen sizes. It does not assume that the earlier candidate holds. The direct finite part uses no earlier output. The transfer above the direct range cites Silver's uniform calculation, whose exact role is spelled out in the proof.

Use [check_uniform.py](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/shifted-lonely-runner/check_uniform.py) in the same directory as [check_layers.py](https://github.com/1337isnot1337/solved-conjectures/blob/0b4acbab78de4cfb636fb0d59e470961471f9f18/research/shifted-lonely-runner/check_layers.py). The former verifies the latter's SHA-256 before importing it. With Python 3.10 or newer and no third-party packages, run the uniform checker. It accepts the same optional `--data` directory of pinned tables as the layer checker. Without a data directory it retrieves the fourteen tables by URL and checks each digest. It never downloads a program.

For earlier results and credit see the [ordinary layer review](https://github.com/1337isnot1337/solved-conjectures/blob/0b4acbab78de4cfb636fb0d59e470961471f9f18/research/shifted-lonely-runner/LAYERS-REVIEW.md), [Silver’s manuscript](https://github.com/silverdavi/lonely-runner/blob/45499b244b281e753f162a4f0f89c1e3dabaf585/paper/lonely-runner-shifted-beyond-1-88.tex) and [his public verification files](https://github.com/silverdavi/lonely-runner/tree/45499b244b281e753f162a4f0f89c1e3dabaf585/repro/shifted_88). This is a written argument using exact integer and rational computations. No external referee report or Lean verification is claimed.

## Exact run

Both Python programs ran with `-I -B` on a standard CPU using Python 3.13.18 at [the revised commit](https://github.com/1337isnot1337/solved-conjectures/commit/a3a5c661028574b2912e4fa215468dc5f29d5eda). We checked the SHA-256 values on both programs before each invocation. Each program separately retrieved and checked all fourteen input tables. The following SHA-256 values refer to the bytes at that revision.

| File | SHA-256 |
| --- | --- |
| UNIFORM.md | `31f4eabb193a987a4a3829ef6d7e517ef092f65bf1d8adb38b8bea42d803fb93` |
| check_uniform.py | `276ea033c99acec6e2be6708863394c6e7f161a187c0a7c850f887fac45a57e5` |
| check_layers.py | `03cccdc08fd70626496507ff17ec072c0f7cb4cdac753b3deece2488ce60c18e` |

The uniform run took 16.31 seconds. Its complete standard output, including the last line break, has SHA-256 `a25ace8f50d77af2c83111197b4aff2c7b944704df7bbe29cc70581da124ceb5`.

```text
transfer intervals 41417 variation 682 slope x 10^12 floor 1455631
start tier 151 windows 59933
direct checks 6272 last block 640072 misses 1 last misses [(20341, 20340)]
denominator 87.99066 from 1787820 and 87.99 from 1789819
PASS
```

The reported miss is the earlier proposed block start. The checker requires that exact list, verifies the substitute budgets and checks the two denominators. The additional 57.13-second layer run reproduced the [earlier output](https://github.com/1337isnot1337/solved-conjectures/blob/0b4acbab78de4cfb636fb0d59e470961471f9f18/research/shifted-lonely-runner/LAYERS-REVIEW.md) with the tighter final comparison in place. Its output SHA-256 is `cc03c0f5548d4ed7970c584391b26e008b6766b91490604028477524872924d4`.

## A calculation directly from the tables

An [alternative proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/shifted-lonely-runner/TAIL.md) gives the same conclusion without using Silver’s reported uniform scan. Its [checker](https://github.com/1337isnot1337/solved-conjectures/blob/e393087754052f1a63b50726fd0fdc95f9ced9a6/research/shifted-lonely-runner/check_tail.py) computes the large-size bound using the original tables, an enlarged set of ordinary moves, signed counts and a finite cutoff. It also repeats all 6,272 direct evaluations and the two substitutes. This route shares the data and the low-level routines. It verifies the conclusion independently of the prior scan, with no claim that the two programs are independent implementations.

## Reading and scope

Two independent internal readers found no gap in the corrected proof. The first reader checked the transfer against Silver's paper, code, reported scan and late-placement sieve. The reading covered retuning, separation of helper labels, the discrepancy estimate, event endpoints, the split sum and the block induction. The same reader separately checked the revised fourteen cases, including the adjacent budgets, the next required block and the integer margin of 1,506. The second reader checked both files at the revised commit against Silver's uniform calculation, constructor, scheduler and collision sieve. They also checked the two substitute budgets. The current text makes the cutoff for the transfer, check status, per-scale multiplicity and checker pins explicit. No proof step or program changed after these readings. Both readings were by inspection. The numerical run was the author's. This does not include a new replay of Silver's own finite computation.

Please cite OpenAI Codex and [Cinna Davis](https://itsdavis.com/), [*A uniform bound for the shifted lonely runner excess*](https://github.com/1337isnot1337/solved-conjectures/blob/a3a5c661028574b2912e4fa215468dc5f29d5eda/research/shifted-lonely-runner/UNIFORM.md), and the cited work of Silver and Poliakova.
