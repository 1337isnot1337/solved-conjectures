Take independent fair tosses. At date n, M(n) counts the longest positive head runs in the observed word including a run still growing. Set M(n)=0 if no head has appeared. For a positive integer threshold r=k(n), let b(n) be the latest earlier positive date with threshold at most r, or zero if none. Put w(n)=min(1,r(n−b(n))/n), φ(y)=y−1−log y and D(n)=inf φ(n/(2^(h+1) r)) over integers h≥1.

For every deterministic integer sequence k positive from date 1, the probability that M(n)≥k(n) infinitely often equals zero if ∑ w(n) 2^(−k(n)) exp(−k(n) D(n))/√k(n) converges and one if it diverges. The sum runs over n≥1.

The criterion allows arbitrary changes of threshold. Kiwi S0804 covers nondecreasing thresholds. The extra counting and sparse sampling theorems are in the paper.

OpenAI Codex developed the written proof for Cinna Davis. The Lean declarations are goals awaiting proof.

P. Erdős and P. Révész, Question 9, p. 61, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=3>

Result and scope, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-longest-head-runs/README.md>

Written proof, <https://github.com/1337isnot1337/solved-conjectures/blob/8f4ec10670406e8cc7cee87a9533bb926c55f238/research/erdos-revesz-longest-head-runs/PROOF.md>

Source comparison and review, <https://github.com/1337isnot1337/solved-conjectures/blob/8f4ec10670406e8cc7cee87a9533bb926c55f238/research/erdos-revesz-longest-head-runs/REVIEW.md>
