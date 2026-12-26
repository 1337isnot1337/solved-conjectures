# The unclosed cycle-repair argument

**November 29, 2026. No proof of the conjecture is obtained.** This records
the exact gap in an attempted existence argument, not a further conjecture
resolution. It is kept separate from the established tensor identities.

Fix edge directions and a flow $f$ over $\mathbb F_5$. To remove a zero
edge $e=uv$, one might add a nonzero constant $c$ around a cycle through
$e$, requiring that no previously nonzero edge become zero. For each
oriented edge $a=xy$ other than $e$, permit the residual arc $x\to y$
when $f(a)+c\ne0$, and permit $y\to x$ when $f(a)-c\ne0$.
A residual path from $u$ to $v$, closed with $e$ in the reverse direction,
would strictly reduce the number of zeros. The reverse path direction is
handled by replacing $c$ by $-c$.

There is a precise cut obstruction. If $v$ is not reachable from $u$,
let $S$ be the reachable set. Every edge of its boundary other than $e$
must have outward flow value $-c$; otherwise its outward residual arc
would reach another vertex. In particular, no other zero edge crosses
the boundary. Summing Kirchhoff's equations over $S$ gives

```math
0=-c\bigl(|\delta(S)|-1\bigr)\quad\text{in }\mathbb F_5.
```

Consequently $`|\delta(S)|\equiv1\pmod5`$. In a bridgeless graph its
size is at least six. This does not contradict the cyclic-six-connectivity
reduction: a six-edge cut is exactly an allowed case there.

The proposed strict improvement step is false. The deterministic
[checker](residual_repair.py) gives a bridgeless cubic graph on 12 vertices
and a flow with exactly one zero. For all four nonzero increments and
both path directions, no permitted residual path exists. Each of the
eight residual cuts has size six. The checker also returns a nowhere-zero
5-flow on the same graph, so the obstruction concerns this repair step,
not Tutte's conjecture.

```sh
python3 research/tutte-five-flow-conjecture/residual_repair.py
```

Allowing cycle changes that move the zero to another edge, before a final
strict improvement, is a possible stronger exchange argument. It remains
unproved here. In particular, the following sufficient statement has not
been discharged: every one-zero flow on a bridgeless cubic graph can be
changed to a nowhere-zero flow by cycle changes with at most one zero at
each intermediate stage. The residual-cut calculation does not establish
this statement, and no connectivity of these intermediate states is assumed.

Such an exchange statement would suffice with the standard reduction to
a smallest 3-edge-connected cubic counterexample. Delete an edge $e$ and
suppress its two degree-two endpoints. Deleting $e$ cannot leave a bridge:
such a bridge together with $e$ would be a cut of size at most two in the
original graph. Suppression preserves bridgelessness. The resulting smaller
cubic graph therefore has a nowhere-zero flow by minimality. Lifting it
across the suppressed paths and assigning zero to $e$ gives a one-zero flow
on the original graph. Thus the missing exchange step cannot be omitted
from this proposed minimal-counterexample argument.
