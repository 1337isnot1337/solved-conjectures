# Fox–Wigderson Conjecture 4.9, second part

The second sentence of [Conjecture 4.9 of Fox and Wigderson](https://arxiv.org/pdf/2105.09194#page=15) says that the chromatic, homomorphism, linear removal and polynomial removal thresholds of a graph may appear in any order that respects two evident inequalities. The [draft proof](PROOF.md) shows that this is false: $`\delta_\chi(H)\le\delta_{\text{lin-rem}}(H)`$ for every graph $`H`$. Exactly five of the six strict orders occur.

The first sentence of the conjecture was proved by [Wang, Wang and Xu](https://arxiv.org/abs/2609.20237) and is not claimed here.

**Status, 27 December 2026.** Unreviewed draft. It needs two independent readings and a repeated search for earlier answers. The claim is [issue 3330](https://github.com/1337isnot1337/solved-conjectures/issues/3330).

[check_small.py](check_small.py) tests two finite steps on small graphs. It needs Python and networkx. Run it with the argument `3`, `4` or `b`. Each run takes less than 20 seconds.
