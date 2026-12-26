A row X has n distinct nodes in [−1,1], in any order. Write L_X for the sum of absolute values of their Lagrange cardinal polynomials of degree at most n−1. Write D(X,u) for the ordinary Lebesgue length in [−1,1] where L_X is strictly greater than u. For |a| < 1, X(n,a) selects the unique root of Tₙ(x) = a in each of the n successive open angular cells of width π/n, where Tₙ(cos θ) = cos(nθ). All logarithms are natural.

For c ≥ 0 and 0 < b ≤ 2, the lower bound D(X,c log n) ≥ b holds for all positive integers n and all rows of size n if and only if c ≤ (2−b)/π.

For each fixed c ≥ 0, the infimum of D(X,c log n) over all n-node rows converges as n tends to infinity to max(0,2−πc).

For every d strictly between 0 and Euler’s constant minus 1/2 there exists an integer N ≥ 2 such that for every n ≥ N, every row X of size n and every u > 0, one has D(X,u) ≥ 2−πu/(log n+d).

For 0 < c < 2/π put t = πc/2, a = (1−t²)/(1+t²). For every positive n the rows X(n,0) and X(n,a) are admissible and D(X(n,0),c log n) ≥ (4/π) arccos t. The lengths for X(n,0) converge to this lower bound. Those for X(n,a) converge to (4/π) arcsin √a, which is strictly smaller.

Section 9 uses Theorem 4 and the small cases to give the guarantee at every row size, including equality of the coefficients. The remaining goals specify the sharp limiting curve on the full interval, a uniform quantitative estimate for all sufficiently large rows and an explicit improvement on Chebyshev roots. The paper also proves a limit on fixed positive-measure sets. The formal statements concern the full interval.

OpenAI Codex developed the written proof for Cinna Davis. The Lean declarations are goals awaiting proof.

P. Erdős, Problems and results on polynomials and interpolation (1983), p. 492 after the first (3), <https://users.renyi.hu/~p_erdos/1983-24.pdf#page=8>

Result and scope, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-interpolation-length/README.md>

Written proof, <https://github.com/1337isnot1337/solved-conjectures/blob/cbec922bd41274d4d47adab85589f4c37d61bd70/research/erdos-interpolation-length/PROOF.md>

Source comparison and review, <https://github.com/1337isnot1337/solved-conjectures/blob/cbec922bd41274d4d47adab85589f4c37d61bd70/research/erdos-interpolation-length/REVIEW.md>
