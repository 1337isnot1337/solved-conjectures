# Triangle thresholds under a chromatic constraint

**Research candidate, [issue #1344](https://github.com/1337isnot1337/solved-conjectures/issues/1344).** No independent review or Lean verification. This is an advance toward [Erdős #1011](https://www.erdosproblems.com/1011). An exact-algorithm existence observation is already in the literature.

[Written argument](PROOF.md) · [Sources and scope](PRIOR.md) · [Six-color reduction](SIX.md) · [Small checks](verify.py)

Let $`g(r)`$ be the smallest number of vertices one can delete to make a triangle-free graph of chromatic number at least $`r`$ bipartite, minimizing over all such graphs. Let $`h(k)`$ be the smallest order at chromatic number at least $`k`$ among triangle-free graphs.

- For $`r\ge3`$ the candidate bound is $`h(r-2)\le g(r)\le h(r-2)+1`$. In particular $`g(6)=12`$, fixing the linear term in the six-color threshold.
- For $`n\ge5k`$ the proposed sharp maximum edge count if at least $`k`$ vertex deletions are necessary is $`\lfloor(n-k)^2/4\rfloor+k^2`$. There is an additional improvement for a nonindependent minimum deletion.
- The proof gives a finite list independent of $`n`$ to evaluate all orders and an explicit transition to a single shifted quadratic. The numerical evaluation of the six-color constant remains open here.

The [classification proof](SIX.md) and [second check](classify.py) reduce the possible 12-vertex deletions at six colors to three graphs. Each is the Grötzsch graph with one more vertex.

The standard-library check `python3 research/erdos-1011/verify.py` from the repository root exhausts labelled triangle-free graphs through order six for the two deletion inequalities, checks the constrained product and pentagon counts on finite ranges, and checks the six-color construction and extension arithmetic. It does not establish the universal theorems.
