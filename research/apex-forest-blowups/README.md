# Blowups of apex-forests at order √n

**Status: written proof, independent review requested.** Tracking issue: https://github.com/1337isnot1337/solved-conjectures/issues/3273

[Distel, Dujmović, Eppstein, Hickingbotham, Joret, Micek, Morin, Seweryn and Wood](https://arxiv.org/pdf/2212.08739#page=14) ask for the least treewidth $`f(\mathcal G)`$ of a graph $`H`$ such that all $`n`$-vertex graphs in a proper minor-closed class $`\mathcal G`$ are contained in blowups of order $`O(\sqrt n)`$ of such graphs $`H`$. They also ask whether $`H`$ can be an apex-forest for planar graphs. [Question 6.2 of a December 2026 paper](https://arxiv.org/pdf/2612.21399#page=15) asks whether treewidth two is enough for graphs without a $`K_t`$ minor.

The [candidate proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/apex-forest-blowups/PROOF.md) shows that $`H`$ can be an apex-forest for every proper minor-closed class. So $`f(\mathcal G)\le2`$ always, with equality exactly for classes of unbounded treewidth.

Related: [pathwidth four](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pathwidth-four-blowups/README.md) and the [lower bound for fans](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/planar-fan-blowups/README.md).
