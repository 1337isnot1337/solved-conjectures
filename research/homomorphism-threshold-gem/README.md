# The homomorphism threshold of the gem

The gem is a path on four vertices with one more vertex joined to all of them. [Gishboliner, Huang and Liu](https://arxiv.org/pdf/2608.24623#page=28) call it a basic test case and expect its homomorphism threshold to be $`1/3`$. The [draft proof](PROOF.md) shows that the threshold is $`2/5`$. The value stays the same if only graphs of bounded VC-dimension are considered, which is one case of [Problem 3.5 of Huang and Liu](https://arxiv.org/pdf/2610.39759#page=12).

**Status, 27 December 2026.** Unreviewed draft. It needs two independent readings and a complete search for earlier answers. The claim is [issue 3386](https://github.com/1337isnot1337/solved-conjectures/issues/3386).

[check_host.py](check_host.py) builds five small cases of the construction and tests them. It needs Python and python-sat and takes a few seconds.
