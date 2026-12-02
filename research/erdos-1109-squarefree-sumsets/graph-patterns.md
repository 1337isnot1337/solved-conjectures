# Induced graph patterns after sieving the small prime squares

Write $x\sim y$ for distinct odd squarefree integers whose sum is divisible by a prime square. A proposed Ramsey argument for #1109 would be simpler if sieving the small squares forced this graph to omit an induced pattern. The following construction shows how large such a pattern would have to be.

There are absolute constants $c,\delta>0$ such that for every sufficiently large $N$ there is a single set $V\subseteq[1,N]$ with these properties.

* All its elements are odd and squarefree. For every $a,b\in V$, including equal elements, $p^2\nmid a+b$ for every prime $p<y=\lfloor\delta\log N\log\log N\rfloor$.
* Every simple graph on $k=\lfloor c\log N\rfloor$ vertices occurs as an induced subgraph of $(V,\sim)$.

The order $\log N$ for containing every pattern is optimal up to constants. There are $2^{\binom{k}{2}}$ labeled graphs, while at most $N^k$ ordered choices of marks can represent them. The conclusion concerns the conflict graph on the whole set left by a small-prime sieve. Bounding the largest independent set requires further information.

## A single set for all graphs

Take $\delta=1/1000$. Konyagin's Lemma 12 and equations (6.6)–(6.7) give a set $S\subset[1,N]$ with all elements congruent to one modulo four and all pair sums avoiding squares of primes below $y$. Its cardinality is at least $N^{0.998}$ for large $N$. For every $d\le N^{1/5}$ with all prime factors at least $y$ and every residue $r$ modulo $d^2$ it satisfies

```math
\left|\#\{a\in S : a\equiv r\pmod{d^2}\}-\frac{|S|}{d^2}\right|
 \le N^{0.65}.
```

Indeed the loss in the cardinality exponent is $\delta\log 2+o(1)$, and the hypothesis of Lemma 12 reads $1+1/5-\delta\log 2-2(0.65)<0$. Fix such an $S$ once and take $V$ to be its squarefree elements. [Konyagin, §6 and Lemma 12](https://doi.org/10.1070/IM2004v068n03ABEH000486)

## Prescribing the edges

Partition the edges of the desired graph into complete bipartite graphs so that each vertex belongs to at most $Ck/\log k$ of them, using the Erdős–Pyber theorem. There are at most $\binom{k}{2}$ nonempty pieces. Choose a distinct prime $q$ in $(y,(\log N)^4)$ for each piece, possible by the prime number theorem. For vertices on its two sides prescribe the residues $1$ and $-1$, respectively, modulo $q^2$. At every vertex outside that piece forbid both residues. Thus every desired edge receives a square divisor of its sum. [Erdős and Pyber, Covering a graph by complete bipartite graphs](https://www.sciencedirect.com/science/article/pii/S0012365X96001240)

For a vertex about to be embedded, let $d$ be the product of its incident primes. If $c$ is sufficiently small, $\log d\le (Ck/\log k)4\log\log N\le(\log N)/50$ for all sufficiently large $N$. By the Chinese remainder theorem all its prescribed residues specify one class modulo $d^2$ (including $d=1$). Write $M=|S|/d^2\ge N^{0.958}$. The fibre in $S$ has $M+O(N^{0.65})$ elements.

Choose the marks one at a time. At primes dividing $d$, the diagonal is already safe. An earlier nonneighbor in the same piece has the same sign, since opposite sides give an edge. An earlier nonneighbor outside the piece has avoided both signs. Consequently no prime dividing $d$ can spoil any required squarefree sum.

At each other prime $p\ge y$, forbid zero for the diagonal and the negatives of the marks of the earlier nonneighbors. For a designated prime of a piece missing the current vertex, also forbid the two signs. There are at most $k+3$ forbidden residues modulo $p^2$. Set $Z=N^{1/20}$. For $p\le Z$, each such restriction singles out a class modulo $(dp)^2$ with $dp\le N^{1/5}$. The total loss is at most

```math
(k+3)M\sum_{p\ge y}\frac1{p^2}
   +O\big((k+3)ZN^{0.65}\big)=o(M).
```

The first estimate uses even the sum over all integers at least $y$, since $k/y\to0$. For $p>Z$ there are no designated primes and only $p\le\sqrt{2N}$ matter. Counting in the full integer fibre modulo $d^2$ now loses at most

```math
 O\!\left((k+3)\left(\frac{N}{d^2 Z}+\sqrt{2N}\right)\right)=o(M).
```

Here each forbidden class contributes at most $N/(dp)^2+1$, and $N/(Z|S|)\le N^{-0.048}$. Excluding previously selected marks costs at most $k$. Thus a new mark exists through every step. Its double and all its required nonedge sums are squarefree, while the designated primes certify every edge. The host $V$ was chosen independently of the graph.
