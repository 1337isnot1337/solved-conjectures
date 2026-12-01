# Maximum chord density in a random multipartite incidence model

The Pyber–Rödl–Szemerédi construction gives a natural test for a negative solution to Erdős #642: graphs of growing average degree may avoid every 3-regular subgraph. In the independent-neighbor model described by Janzer and Sudakov, a cycle typically attains the **maximum chord-to-vertex ratio allowed by the entire degree of one shore**. The original construction concerns regular subgraphs. The calculation below concerns chord counts. [Pyber–Rödl–Szemerédi](https://doi.org/10.1006/jctb.1995.1004) · [Janzer–Sudakov, Section 2](https://arxiv.org/abs/2204.12455)

## Projection onto two equal sets

Let $A_0,\ldots,A_k$ be disjoint nonempty finite classes. Each of $N$ label vertices independently chooses one uniform neighbor in each class, independently across classes. This gives a simple bipartite incidence graph, even when two labels choose identical tuples. Write
```math
a=|A_0|,\qquad R=A_1\cup\cdots\cup A_k,\qquad s=|R|.
```
Suppose $a\ge s$, $s\to\infty$ and $N/(a\log s)\to\infty$. The number of classes may vary. With probability tending to one there is a cycle on $4s$ vertices with exactly $2s(k-1)$ chords. Its chord-to-vertex ratio $(k-1)/2$ is optimal in this graph. In particular $k\ge3$ suffices for the target of #642.

Fix $L\subseteq A_0$ of size $s$. For each label choose an auxiliary mark $j$ independently with probability $|A_j|/s$ for $1\le j\le k$. Record only the pair consisting of its neighbor in $A_0$ and its neighbor in the marked class. The second endpoint is uniform on $R$: each vertex in $A_j$ has probability $(|A_j|/s)/|A_j|=1/s$. The two recorded endpoints are independent. Thus each label supplies one uniform pair of $A_0\times R$. Discard pairs missing $L$.

For completeness, couple the first $N$ independent labels to a Poisson number $M$ of labels of mean $N/2$, using one infinite sequence of independently marked labels. With probability tending to one, $M\le N$. Poisson splitting gives independent multiplicities of mean $N/(2as)$ for all pairs in $L\times R$ among the first $M$ labels. Their simple support is therefore the balanced binomial bipartite graph with edge probability
```math
p=1-\exp\big(-N/(2as)\big).
```
Here $ps/\log s\to\infty$. Indeed $1-e^{-x}$ is at least a positive constant times $\min(x,1)$ for $x\ge0$. Frieze's Hamiltonicity theorem implies that this support contains a Hamilton cycle with probability tending to one. Adding the remaining labels preserves its edges. The auxiliary marks only select a subgraph, so the same lower bound on success probability holds for the original incidence graph. [Frieze, *Limit distribution for the existence of Hamiltonian cycles in random bipartite graphs*](https://www.sciencedirect.com/science/article/pii/S0195669885800469)

## Lifting and counting

Choose one label witnessing each of the $2s$ pairs on the projected Hamilton cycle. The labels are distinct because a mark records exactly one pair per label. Replace each pair by its two-edge path through the chosen label. The lifted cycle visits all of $L\cup R$, together with those $2s$ labels.

Every chosen label has its neighbor from $A_0$ in $L$. All its other $k$ neighbors lie in $R$. Hence it has precisely $k-1$ unused edges to vertices on the cycle. Chords are counted once at their label ends. Conversely, in any cycle exactly half of its vertices are labels, and each has only $k-1$ non-cycle edges in the entire graph. This proves the ratio and its optimality.

## Applying the parameter test

Take the one-neighbor-per-level model in the overview of Janzer–Sudakov with $N=n$ and class sizes $n/2^{2^j}$, rounded down, for integer $j$ between one quarter and one half of $\log_2\log_2 n$. Use the largest class as $A_0$. If $t=2^{2^{j_{\min}}}$, the next unrounded sizes are $n/t^2,n/t^4,\ldots$. Their sum is at most $n/(t(t-1))$, which is smaller than $a=\lfloor n/t\rfloor$ for large $n$. The second class alone tends to infinity. Also $N/a\ge t\ge 2^{(\log_2 n)^{1/4}}$, so $N/(a\log s)\to\infty$.

The optimal ratio therefore grows on the order of $\log\log n$ in this model. This rules out a typical sample of this particular irregular family as a counterexample. A deterministic one-neighbor-per-level system may correlate all of its choices. The uniform independent pair support used in the Hamiltonicity step then needs another justification.

[Full conjecture and current claim](https://github.com/1337isnot1337/solved-conjectures/issues/1121)
