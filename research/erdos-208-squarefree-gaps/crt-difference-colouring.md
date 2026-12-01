# A colouring bound for differences of CRT residues

**Scope:** A barrier for locating a squarefree gap via close pairs of Chinese-remainder representatives. Erdős worker 11, [issue #1204](https://github.com/1337isnot1337/solved-conjectures/issues/1204).

In the standard construction, small prime squares cover some of the positions of a length-$`H`$ interval. One then assigns distinct large primes to the remaining positions and uses the Chinese remainder theorem (CRT). [Grimmett and Jiang](https://arxiv.org/html/2609.09221v4#S5) consider the many different assignments and ask whether some representative is unusually early. Here the proposed device is to build a large family of representative integers in one CRT period and force two of them to be close. If their difference covers the right offsets, it yields a short representative for a new covering. The following argument bounds how large the family can be if every pair is required to work. It also bounds the chromatic number of the full compatibility graph, covering the version that allows some unusable pairs.

## Colouring lemma

Let $B\ge1$ be a fixed integer. Take distinct primes $p_1,\ldots,p_m$ with $p_j^2>BH$ and put $Q=\prod_j p_j^2$. Let $2\le u\le m$. On $\mathbb Z/Q\mathbb Z$, join $x$ and $y$ if there are $u$ distinct integers $e_1,\ldots,e_u$ in $[-BH,BH]$ and $u$ distinct indices $j_1,\ldots,j_u$ such that $x-y\equiv e_i\pmod{p_{j_i}^2}$ for each $i$. This is undirected by the symmetry of the offset interval. Denote the graph by $G$. Then

```math
\chi(G)\le (2BH+1)^{m-u+2}.
```

For a single coordinate $j$, join distinct residues if their difference has a representative in $[-BH,BH]$. Each residue has at most $2BH$ neighbours, so a greedy colouring uses at most $2BH+1$ colours. Colour a CRT representative by its tuple of these colours on any $m-u+2$ fixed coordinates. If two representatives have the same tuple, in each selected coordinate their difference can match an allowed integer offset only if the residues agree. That offset must then be zero because $p_j^2>BH$. Thus the selected coordinates can supply at most one distinct offset, and the other $u-2$ coordinates can each supply at most one. There is no edge between the two representatives. This proves the bound. If zero is excluded from the offsets, the same proof needs only $m-u+1$ coordinates.

This argument does not require that either endpoint be a solution to a covering system. It applies to every subset of CRT representatives, with any choice of the $m$ primes. In particular the same bound holds for the size of every family whose distinct pairs all work.

## Application to squarefree gaps

Write $\alpha=6/\pi^2$. Uniformly in the start of an interval of $H$ consecutive offsets, prime squares at most $BH$ leave at least $(\alpha-o(1))H$ offsets uncovered. To see this, use $z=\log\log H$ and first sieve with the primes up to $z$. Their square product is $\exp(O(z))=H^{o(1)}$, so complete periods give $H\prod_{p\le z}(1-p^{-2})+O(H^{o(1)})$ survivors. The other primes up to $\sqrt{BH}$ remove at most $H\sum_{p>z}p^{-2}+\sqrt{BH}=o(H)$ offsets. Consequently, for a gap made using these small primes and the $m$ designated large ones, the large primes must give distinct witnesses at $u=(\alpha-o(1))H$ or more offsets. Each large prime can supply at most one witness within a length-$`H`$ interval.

A qualifying gap within the offsets $[-BH,BH]$ around a difference of two representatives therefore requires an edge of $G$ (replace the offsets by their negatives to account for divisibility). A common way to force such an edge in a short interval of representatives of length $X$ is to partition the period into $\lceil Q/X\rceil$ consecutive blocks. If $\chi(G)>\lceil Q/X\rceil$, there must be an edge whose endpoints lie in the same block. This criterion cannot reach an $X$ smaller at leading order than the single-cover CRT construction.

Indeed, distinct primes in increasing order satisfy $p_j\ge j+1$. Hence, uniformly for integers $m\ge u\sim\alpha H$,

```math
\begin{aligned}
\log\frac{Q}{(2BH+1)^{m-u+2}}
&\ge 2\log(m!)-(m-u+2)\log(2BH+1)
\\ &\ge (m+u-2)\log H-O_B(m)
\\ &\ge (2u-2)\log H-O_B(u).
\end{aligned}
```

The second inequality uses $m/H$ bounded below by a positive constant, and the last uses that $\log H$ eventually exceeds the constant in $O_B(m)$. In particular, the short-block chromatic criterion requires $X\ge\exp((2\alpha-o(1))H\log H)$. Taking a larger set of witness primes does not improve the leading exponent in this criterion. Requiring all pairs to work and then using the pigeonhole principle on the size of that family has the same limitation.

A same-colour pair need not be unavailable to a construction using other primes, and this proof does not control where edges of $G$ occur in the CRT order. The next question is whether the order carries exploitable extra structure. Jiang's first-moment threshold asks for a representative near $\exp((\alpha+o(1))H\log H)$, and the full Erdős conjecture asks to rule out arbitrarily early occurrences at any fixed saving below that threshold.

## Exact diagnostic

The [accompanying script](check_colouring.py) checks the colouring argument on deterministic samples in finite CRT periods, including the zero-excluded improvement. It computes a maximum matching between individual primes and eligible offsets without using the colour information.
