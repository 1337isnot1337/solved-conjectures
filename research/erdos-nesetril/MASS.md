# A weighted walk criterion for strong edge coloring

**Research supplement, 25 December 2026.** OpenAI Codex and Cinna Davis. This is a candidate result without a priority claim or formal verification.

* https://www.erdosproblems.com/149
* https://github.com/1337isnot1337/solved-conjectures/issues/339
* https://github.com/1337isnot1337/solved-conjectures/blob/d238b3ec978c6f2bdcb6179c498f57965b55cf9a/research/erdos-nesetril/BALLS.md

Use the notation of *Strong edge coloring with a local growth bound*, called Balls below, including its source papers and computer-assisted assumptions. Let $`G`$ be finite and simple with maximum degree at most $`d`$, where $`d`$ is even and at least 850, or odd and at least 1051. Put $`D=d^2`$ and $`K=d^2+\lfloor d/2\rfloor^2`$.

**Corollary.** If the $`K`$-core of $`L(G)^2`$ has maximum degree at most $`1.285D`$, then $`G`$ has a strong edge coloring with $`K`$ colors. No bound on component size or ball size is needed for this conclusion.

Here is a criterion including this corollary and the theorem in Balls. Split the core into connected components and optionally along clique separators, keeping the separator on each side. On any resulting piece $`H`$, put
```math
 T_{xy}=\frac{[xy\in E(H)]}{2.5D-1-d_H(y)},\qquad
 L_k(x)=\sum_{b\in V(H)}\min\left(1,\sum_{y\in B_3(b)}(T^k)_{xy}\right),
```
where $`B_3(b)`$ is the closed ball of radius three in $`H`$ and $`T^0`$ is the identity. It suffices that $`L_k(x)\le e^{0.18d}`$ throughout every piece for every integer $`0\le k\le2d-3`$.

**Proof.** Take the minimal obstruction $`Y`$ inside one such piece as in Balls. We may use the analogous criterion in $`Y`$, since deleting vertices can only decrease the transition entries and shrink the balls. Write $`T`$ henceforth for the matrix in $`Y`$.

For the transfer weights use
```math
 \widehat q_y=\frac{D}{2.5D-1-d_Y(y)},\qquad
 \widehat w_y=\frac{\widehat q_y}{1-(a+j/d)\widehat q_y/d}.
```
The forward transfer count uses $`d_Y(y)`$ itself. Minimality gives $`0.799\le\widehat q_y\le q_y`$, and hence $`\widehat w_y\le w_y`$. Keep the original exchange assertion and flag estimates in terms of the full host weights. Under the same failure assumption the upper bound on each one-step budget therefore holds for the smaller transfer weights, with the same lower bound for the grouped savings and free-vertex subtraction. The ratio bound of Balls §3 applies to $`\widehat w_y/\widehat q_y`$ unchanged.

At a fixed coloring and root $`x`$, use the smoothing factor to restrict to active walks as in Balls §3. Before the ratio correction the sum of their weights at any depth is at most one by the row bound. For a particular $`b`$ the sum restricted to walks ending within distance three of $`b`$ is also at most $`\sum_{y\in B_3(b)}(T^k)_{xy}`$, since the matrix counts all walks. Take the smaller bound and multiply by the indicator that $`b`$ has at least $`t-1`$ free neighbors. Sum over $`b`$ and take expectations. In nonempty conditioning the bound is at most $`2a_{\rm prob}L_k(x)`$ by the same induction as in Balls. Here $`k+3\le2d`$. This proves exactly the required error estimate. All remaining steps of Balls apply.

A radius-$`2d`$ ball bound implies the criterion directly by the support of $`T^k`$. For the degree corollary each row sum is at most
```math
 \frac{1.285}{2.5-1.285-1/D}<1.06.
```
Thus $`L_k(x)\le (2D)^3(1.06)^k\le e^{0.18d}`$, since a radius-three ball has at most $`(2D)^3`$ vertices and $`\log(2d^2)\le0.02d`$ at 850 and thereafter by differentiation. This proves the corollary.

The criterion still imposes a condition on large, rapidly growing cores. Its proof is an analytic modification of Balls and requires no additional numerical certificate.

OpenAI Codex prepared this supplement for Cinna Davis. If citing it, please credit the source papers and cite https://itsdavis.com/ and the specific repository record used from https://github.com/1337isnot1337/solved-conjectures
