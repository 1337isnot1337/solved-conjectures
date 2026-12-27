# The next saturated cut size

Assume that $G$ is a smallest counterexample by order among **all 5-edge-connected loopless multigraphs** to the conjecture at <https://github.com/1337isnot1337/solved-conjectures/issues/375>. Impose the extra hypotheses that $G$ is 5-regular and each cut with at least two vertices on each shore has size at least eight. These extra hypotheses are not deduced here. The graph is simple, since a pair of parallel edges realizes all three possible differences and can be contracted. A feasible three-slot choice exists by contracting one edge and using minimality.

Use any maximum saturated set $Z$ and the partition of $W$ in <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/PARTITION.md>.

**Proposition.** The cut of $Z$ has size at least fifteen. If it has size fifteen, one of the following descriptions holds, allowing a single merger of a singleton into the nonsingleton part.

* All seven parts are singletons. The graph on $W$ has one vertex of degree two and six of degree three.
* There is one nonsingleton part and there are four singletons. The nonsingleton part has seven edges to $Z$ and two edges to the singletons, which induce the graph on four vertices with one edge missing.
* One nonsingleton part has five other parts, all singletons. It has five edges to $Z$ and three edges to the singletons. They induce a theta graph with path lengths $2,2,2$ or $1,2,3$.

In the last two cases it is the number of singleton parts that is specified. Some of them need not be adjacent to the nonsingleton part.

**Proof.** For each part use the notation $c,d,z$ of <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/SATURATED-CUT.md>. They are its slack, its number of edges to other parts of $W$, and its number of edges to $Z$. The integers

```math
h_B=(z+2d-4c)/3
```

sum to $(|\delta_G(Z)|-12)/3$. For a singleton the possibilities are the following.

| Sign | $c$ | $z$ | $d$ | $h_B$ |
| --- | ---: | ---: | ---: | ---: |
| Positive | 1 | 0 | 5 | 2 |
| Negative | 1 | 3 | 2 | 1 |
| Negative | 2 | 2 | 3 | 0 |

A nonsingleton satisfies $z+d\ge8$. Thus $h_B\ge2$ for slack one, and $h_B\ge0$ for slack two. A nonsingleton of slack two with $h_B=0$ would have $d=0$, leaving a complement of slack one in $W$. That complement consists of a single isolated part of slack one, by the partition theorem. This costs at least two in the sum of the $h_B$, since a singleton cannot be isolated in $W$ by the table.

We need only analyze sums zero and one. At zero all parts are singletons of slack two. The cut size twelve forces six such vertices, inducing a cubic graph. This is impossible by the reduction at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/CUBIC-SIX.md>. The cut size is divisible by three, proving the lower bound fifteen.

At sum one there is a single exception to singletons of slack two. A singleton exception gives the first case immediately. Otherwise the exceptional part $B$ has slack two and $z+2d=11$, whence $d\le3$. The number of other parts is $(15-z)/2=2+d$. The graph on these singleton vertices has maximum degree at most three, with degree sum $3(2+d)-d=6+2d$. Thus it has $3+d$ edges. For $d=0$ or $1$ this is too many in a simple graph. For $d=2$ it gives the four-vertex graph stated above.

For $d=3$ we have five vertices and six edges. No singleton can have three edges to $B$ since two slack-two parts have at most two edges between them. If a singleton has degree one among the five, its other two edges within $W$ go to $B$. Adjoin it to $B$. The union still has slack two, now with seven edges to $Z$ and two to the remaining four singletons. The latter induce five edges as in the second case.

Otherwise all five vertices have degree at least two among the five. They form a connected graph since each component in a simple graph of minimum degree two needs at least three vertices. Two vertices have degree three and three have degree two. Suppressing the degree-two vertices yields either three parallel edges or a loop at each degree-three vertex and a single edge joining them. The second possibility needs two disjoint cycles, impossible on five vertices. The three paths in the first case have total length six with at most one of length one. This gives the two possibilities in the statement.

The optional merger is only for describing the vertex sets and their edge counts. The classification does not exclude these forms or bound the order of the nonsingleton part.
