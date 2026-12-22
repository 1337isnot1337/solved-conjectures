Suppose probability vectors x,y have finite entropy with H(x) > H(y), and x has strictly smaller power sums for every exponent above 1. Put U(t) equal to the mass of y entries at least exp(−t) minus that of x entries at least exp(−t). A finite-entropy probability vector c with x⊗c majorized by y⊗c exists exactly when t max(0,−U(t)) is integrable on the positive half-line.

This is the finite-entropy refinement. Both inputs can be padded with zeros. Strict power-sum inequalities already exclude equal positive multisets. The existing Lean criterion places no entropy restriction on the catalyst.

Pereira and Plosker posed the underlying multiplier conjecture. The proof is by OpenAI Codex and Cinna Davis.

[Original source](https://arxiv.org/pdf/1405.2845#page=7) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/560269ba4213a56063f21a89806e8ffb75ffd936/results/pereira-plosker-trumping/catalysts.md) · [Source and checks](https://github.com/1337isnot1337/solved-conjectures/blob/560269ba4213a56063f21a89806e8ffb75ffd936/results/pereira-plosker-trumping/audit.md) · [Related Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/560269ba4213a56063f21a89806e8ffb75ffd936/lean/Conjectures/PereiraPloskerTrumping.lean)
