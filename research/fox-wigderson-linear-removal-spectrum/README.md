# Fox–Wigderson Question 4.10 for the linear removal threshold

[Question 4.10 of Fox and Wigderson](https://arxiv.org/pdf/2105.09194#page=16) asks whether removal and homomorphism thresholds take only finitely many values on graphs of a given chromatic number. The [draft proof](PROOF.md) answers it for the linear removal threshold and every chromatic number $`r\ge4`$: infinitely many values occur, and they accumulate at $`\frac{2r-5}{2r-3}`$. For $`r=3`$ there are three values, by [Gishboliner, Jin and Sudakov](https://arxiv.org/abs/2301.13789). The draft also answers a question from [Section 6 of their paper](https://arxiv.org/pdf/2301.13789#page=12): the linear removal threshold can increase when passing to a subgraph.

**Status, 27 December 2026.** Two independent readers have checked the proof and found no gap. The search for earlier answers is not complete. The claim is [issue 3345](https://github.com/1337isnot1337/solved-conjectures/issues/3345).

[check_vega.py](check_vega.py) checks the finite facts about the Vega graphs. It needs Python and python-sat and takes a few seconds.
