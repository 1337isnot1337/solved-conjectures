# Local Ramsey thresholds and global homogeneous sets

**Partial result on [Erdős #805](https://www.erdosproblems.com/805).**
[Proof](PROOF.md) · [Sources and review](REVIEW.md) ·
[Arithmetic checks](check.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1370)

Let $`T=\lceil\log_2 n\rceil`$ and $`L=\log_2 T`$. Require every $m$
vertices of an $n$-vertex graph to contain both a clique and an
independent set of size $T$.

- Such a graph exists with $`\log_2 m\le(65/24+o(1))L^2`$.
  The previously recorded coefficient was $`9/2`$.
- Fix $`\varepsilon>0`$. Throughout the range
  $`2^{(65/24+\varepsilon)L^2}\le m\le n`$, the smallest possible
  maximum of the two global orders is
  $`\Theta_\varepsilon(T^2/\log_2 m)`$. This matches the lower order
  already forced by the one-sided condition when $`m\le\sqrt n`$.

The proof uses the binary tree of Balogh, Bucić, Luo and Methuku.
It tests small samples for cross edges that would prevent four cliques
from merging. A separate argument makes the construction tolerate
enough random edge changes to limit global homogeneous sets.

**Remaining question.** Alon, Bucić and Sudakov ask whether the
least possible $m$ grows faster than *every* fixed power of $T$.
The first bound above is still superpolynomial in $T$.

**Verification.** Written proof with arithmetic cross-checks.
No Lean formalization or independent review of the new results. Run
`python3 results/erdos-805-local-ramsey/check.py` from the publication
checkout to replay the checks.
