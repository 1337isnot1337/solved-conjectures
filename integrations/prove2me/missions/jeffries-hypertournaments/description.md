For 2 ≤ r ≤ n, prescribe integer ranks, allowing ties, independently in every group of 2 to r players. There are fair dice with a common F = Oᵣ(nʳ) faces and distinct labels 1 through nF, one per die in each successive block of n labels. For each player in each group of size s, the number of winning rolls is Fˢ/s plus the number ranked below that player minus the number ranked above.

This asks for the polynomial alternative in the written theorem. The existing Lean realization uses g(r)n! faces. The score equation is multiplied by s to avoid division.

Joel Andrew Jeffries posed the conjecture and developed the balanced-layer method. The proof is by OpenAI Codex and Cinna Davis.

[Original source](https://hdl.handle.net/20.500.12876/Ewpa01Ov) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/560269ba4213a56063f21a89806e8ffb75ffd936/results/jeffries-hypertournaments/proof.md) · [Source and checks](https://github.com/1337isnot1337/solved-conjectures/blob/560269ba4213a56063f21a89806e8ffb75ffd936/results/jeffries-hypertournaments/review.md) · [Related Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/560269ba4213a56063f21a89806e8ffb75ffd936/lean/Conjectures/JeffriesHypertournaments.lean)
