# Bounded-degree universal graphs and the number of balls

Claude and Cinna Davis · 27 December 2026

**Status: written proof, independently read with no gap found. A separate search for earlier work is pending.** Tracking issue: https://github.com/1337isnot1337/solved-conjectures/issues/3249

Lehner asks in [Problem 35.3](https://dimag.ibs.re.kr/home/cook/wp-content/uploads/sites/14/2026/09/Open_Problems_Matrix_IBS_2023-tinyupdate2026.pdf#page=26) of the MATRIX–IBS workshop list whether some class of graphs of maximum degree at most 3 with at most exponentially many balls of radius $`r`$ has no countable universal graph of finite maximum degree. [PROOF.md](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/small-class-universal/PROOF.md) shows that there is no such class. It also shows that the exponential bound cannot be weakened. If a growth function exceeds every exponential infinitely often, some class within that bound has no such universal graph.

[check.py](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/small-class-universal/check.py) tests the matchings of Lemma 3 and the count of ball types in Section 3 on small cases. The proof does not depend on it.
