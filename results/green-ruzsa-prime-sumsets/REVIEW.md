# Checks and review status

These are author checks by the research session for [issue 1480](https://github.com/1337isnot1337/solved-conjectures/issues/1480). No independent reviewer or journal referee has certified these proofs. The sumset theorem has a [Lean formalization](FORMALIZATION.md); the difference companion does not. The [owner's temporary exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) permits submission in this state.

* **Sumsets.** I checked the three sums of outliers separately, including the possible extra bit at $`2t`$. The trials for each prescribed subset use disjoint positions, and the union bound over subsets needs no independence between different requests. The second union bound discards every pair using one of the initially fixed bits. Recovering the word and the extra subset counts distinct outputs. The overlap subtraction has exponential slack since $`r=m+O(\log m)`$.
* **Differences.** Cleaning retains both signs of a missing distance, and deleted input and output positions still cost $`2^{o(m)}`$. The inverse theorem applies to $`P,-P`$ at density $`1/4+o(1)`$. Both bit descriptions are used in the endpoint argument. The doubled fibers force a frequency gap, as do the two endpoint alternatives. The limit comparison uses composite orders too, avoiding an assumption on gaps between primes. A missing set in the final overlap estimate has at most half as many free bits as available nonzero residues.

From this directory, run

```sh
python3 verify.py
python3 check_differences.py
```

[The sumset check](verify.py) directly added all pairs for 104,960 word and cut choices, obtained eight different outputs for one word modulo 3,457, and checked 914,918 progression intersections. [The difference check](check_differences.py) confirmed the collision modulo 29, checked 203,904 inputs exhaustively for narrow boundary strips, sampled 480 inputs at the proof's full boundary width and checked 905,020 long progression intersections. These computations check finite identities and examples. The asymptotic estimates rely on the proofs.
