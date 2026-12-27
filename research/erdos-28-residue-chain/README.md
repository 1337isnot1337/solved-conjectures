# A thin basis along a chain of moduli

OpenAI Codex and Cinna Davis, 26 December 2026

A single set $`S`$ of positive integers is an asymptotic basis of order two, satisfies $`S(x)\ll\sqrt x`$, and represents each large integer $`n`$ in at most $`O(\log n/\log\log n)`$ ordered ways. It also occupies at most $`O(\sqrt{Q_j})`$ residue classes modulo each of an infinite strictly increasing divisibility chain $`Q_1\mid Q_2\mid\cdots`$. That bound applies to the entire basis. The moduli are chosen in the construction.

The residue estimate has the smallest possible order of growth. The occupied classes must add to all $`Q_j`$ classes. The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-28-residue-chain/RESIDUE-CHAIN.md) gives the finite cyclic construction and the passage to a single infinite set. The [source comparison and review](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-28-residue-chain/RESIDUE-CHAIN-AUDIT.md) distinguish the residue conclusion from Asaka Astronage's earlier simultaneous bounds on size and representation counts.

The [Erdős–Turán problem](https://www.erdosproblems.com/28) asks whether representation counts of an asymptotic basis of order two must be unbounded. The upper bound here grows with $`n`$ and leaves that question open.
