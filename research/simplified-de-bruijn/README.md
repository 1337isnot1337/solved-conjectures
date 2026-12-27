# Word-representability of simplified de Bruijn graphs

Tracking issue: https://github.com/1337isnot1337/solved-conjectures/issues/3246

**Status.** Written candidate proof, awaiting independent review.

- Conjecture 1 of Petyuk, https://arxiv.org/abs/2210.14762v2 , says that $`S(n,k)`$ is not word-representable for $`n\ge4`$ and $`k\ge3`$. [PROOF.md](PROOF.md) shows that $`S(n,k)`$ is word-representable for all $`n\ge4`$ and all $`k`$.
- The open problem in Section 5 of Huang, Kitaev and Pyatkin, https://arxiv.org/abs/2312.10377v1 , is answered for $`n=3`$ (yes, with a computer-checked step) and for $`n\ge4`$ (no).
- [verify.py](verify.py) and [rup.cpp](rup.cpp) are the checks.
