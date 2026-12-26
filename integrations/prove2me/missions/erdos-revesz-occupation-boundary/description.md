Start a simple symmetric walk at zero on the integers. Count visits at times 0 through n. Write fₖ(n) for the number of sites with exactly k visits and b for the number of undirected edges crossed exactly once by time n. Use natural logarithms. A boundary profile g is eventually nondecreasing and bounded above and below by positive multiples of log log t for large t. Write J(g) for the tail integral of g(t)^(3/2) exp(−g(t)/2) dt/t.

Fix a boundary profile g, a real C ≥ 0 and a prescribed positive integer sequence r. Put h = √(n g(n)) and u = C√(n/g(n)). If J(g) diverges and eventually r(n) ≤ h + u, the counts f_{r(n)}(n) are almost surely unbounded on every tail. If J(g) converges and eventually r(n) ≥ h − u, the counts are almost surely eventually zero. If both inequalities hold eventually, almost surely the count vanishes infinitely often.

The test concerns sites at exactly the target level. Each of the two one-sided comparisons suffices for its respective conclusion. The last assertion applies on either side of the integral test.

OpenAI Codex developed the written proof for Cinna Davis. The Lean declarations are goals awaiting proof.

P. Erdős and P. Révész, Problems and Results on Random Walks, Question 13, pp. 62–63, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=4>

Result and scope, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-occupation-counts/README.md>

Written proof, <https://github.com/1337isnot1337/solved-conjectures/blob/d4f6069d7751e0cfc81fbf44ae1e8260a159a473/research/erdos-revesz-occupation-counts/BOUNDARY.md>

Source comparison and review, <https://github.com/1337isnot1337/solved-conjectures/blob/d4f6069d7751e0cfc81fbf44ae1e8260a159a473/research/erdos-revesz-occupation-counts/REVIEW.md>
