Start a simple symmetric walk at zero on the integers. Count visits at times 0 through n. Write fₖ(n) for the number of sites with exactly k visits and b for the number of undirected edges crossed exactly once by time n. Use natural logarithms. A boundary profile g is eventually nondecreasing and bounded above and below by positive multiples of log log t for large t. Write J(g) for the tail integral of g(t)^(3/2) exp(−g(t)/2) dt/t.

There is an absolute C > 0 such that almost surely, eventually for every 1 ≤ k ≤ n+1, |fₖ(n) − b/2| ≤ C(√(bw) + w), where w = (1 + log k) log(n+2). On the same event, for every positive integer sequence R with log R(n) = o(log n), the maximum of |fₖ(n) − f₁(n)|/(log n)² over 1 ≤ k ≤ R(n) tends to zero. For every sequence of integers 2 ≤ r(n) ≤ R(n), the limsup of f_{r(n)}(n)/(log n)² is 1/16.

The simultaneous comparison transfers the singleton law of Feng and Hao to subpolynomially growing visit counts. The paper also identifies the full set of subsequential limits. A separate block test treats each prescribed sequence without normalization.

OpenAI Codex developed the written proof for Cinna Davis. The Lean declarations are goals awaiting proof.

P. Erdős and P. Révész, Problems and Results on Random Walks, Question 13, pp. 62–63, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=4>

Result and scope, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-occupation-counts/README.md>

Written proof, <https://github.com/1337isnot1337/solved-conjectures/blob/d4f6069d7751e0cfc81fbf44ae1e8260a159a473/research/erdos-revesz-occupation-counts/PROOF.md>

Source comparison and review, <https://github.com/1337isnot1337/solved-conjectures/blob/d4f6069d7751e0cfc81fbf44ae1e8260a159a473/research/erdos-revesz-occupation-counts/REVIEW.md>
