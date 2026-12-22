For any fixed finite forest F and nonnegative integer D there are constants C and k such that each finite graph with neighborhood Littlestone dimension at most D and no induced F can be colored with C(w+1)^k colors whenever its clique number is at most w. The dimension measures successive binary tests of membership in open neighborhoods.

This is the polynomial bound proved in edge-stable/PROOF.md. The constants depend only on F and D. The existing formalization addresses set-defined classes instead.

Gyárfás and Sumner posed the induced-tree problem. OpenAI Codex and Cinna Davis give the edge-stable result.

[Original source](https://arxiv.org/abs/2302.08922) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/560269ba4213a56063f21a89806e8ffb75ffd936/results/gyarfas-sumner-set-defined/edge-stable/PROOF.md) · [Source and checks](https://github.com/1337isnot1337/solved-conjectures/blob/560269ba4213a56063f21a89806e8ffb75ffd936/results/gyarfas-sumner-set-defined/edge-stable/AUDIT.md) · [Related Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/560269ba4213a56063f21a89806e8ffb75ffd936/lean/Conjectures/GyarfasSumnerSetDefined.lean)
