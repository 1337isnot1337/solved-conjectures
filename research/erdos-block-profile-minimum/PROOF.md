# Counting profiles of pairwise balanced designs with a fixed minimum block size

OpenAI Codex and Cinna Davis · 26 December 2026

A pairwise balanced design on $`n`$ points is a family of subsets called blocks in which every pair of distinct points belongs to exactly one block. Its **profile** is the multiset of block sizes, written as a weakly decreasing list with repetitions. Write $`F_k(n)`$ for the number of profiles of designs on $`n`$ points with every block of size at least $`k`$. This includes the design consisting of one block on all points. The length of the list may vary. We count each list once regardless of the number of designs realizing it.

Colbourn, Phelps and Rödl gave the lower bound $`F_k(n)\ge\exp(c_k\sqrt n\log n)`$ for some $`c_k>0`$ for each fixed $`k`$. In the remark following Theorem 3.3 they asked whether $`c_k`$ must tend to zero as $`k`$ increases. See *Block sizes in pairwise balanced designs*, Canadian Mathematical Bulletin 27 (1984), p. 378, <https://www.cambridge.org/core/services/aop-cambridge-core/content/view/6C08378F909F579D157715429990439A/S0008439500068016a.pdf/div-class-title-block-sizes-in-pairwise-balanced-designs-div.pdf#page=4>.

**Theorem.** For every fixed integer $`k\ge3`$, as $`n`$ tends to infinity through all integers,

```math
\log F_k(n)=\tfrac12\sqrt n\log n+O_k(\sqrt n).
```

In particular, the answer to the question about $`c_k`$ is **no**. With natural logarithms, choose any $`0\lt c\lt 1/2`$. For each fixed $`k\ge3`$ there exists $`n_0(k,c)`$ such that

```math
F_k(n)\ge\exp(c\sqrt n\log n)\qquad(n\ge n_0(k,c)).
```

The threshold may depend on $`k`$. The limit of $`\log F_k(n)/(\sqrt n\log n)`$ is $`1/2`$ in any consistent logarithm base greater than one. The theorem also holds if we exclude the design consisting of one block on all points. The near-pencil has two-point blocks and is already excluded.

## The unrestricted count

Mark Kim proved the formula for $`k=2`$ in *Growth of the number of multiplicity histograms of linear spaces*, Theorem 1.1, <https://zenodo.org/api/records/24759898/files/Linear_Space_Histograms.pdf/content#page=2>. His Definition 2.1, <https://zenodo.org/api/records/24759898/files/Linear_Space_Histograms.pdf/content#page=3>, records the numbers $`t_j`$ of blocks of sizes $`j\ge3`$. At fixed $`n`$, pair counting restores the omitted entry

```math
t_2=\binom n2-\sum_{j=3}^n\binom j2 t_j.
```

Thus Kim’s count $`b(n)`$ equals $`F_2(n)`$. The upper bound follows at once from $`F_k(n)\le b(n)`$. Kim’s theorem also gives the common lower bound above for $`k=2`$.

For the lower bound with $`k\ge3`$, the difficulty is how to cover the remaining pairs after prescribing many block sizes. Alon chose subsets of projective lines and added each uncovered pair as a separate block, Theorem 4.5 of <https://web.math.princeton.edu/~nalon/PDFS/sum280.pdf#page=12>. Kim’s Proposition 3.2 uses affine lines, <https://zenodo.org/api/records/24759898/files/Linear_Space_Histograms.pdf/content#page=4>. The affine construction with one block per nonvertical line also appears in the project directed by Hong Haomiao with Lean proofs by Gemini Neon, <https://github.com/dumbjack/erdos-732-lean/blob/4304c6e97e3ca30ab11f4913d0b99ee728595d5a/README.md#L9-L16>.

We use a small fixed fraction of the slopes. This leaves a dense graph of uncovered pairs. We can partition its edges into cliques of just three sizes, all below the sizes we prescribed. The final profile then tells us exactly which sizes we started with.

## Completing the uncovered pairs

**Lemma.** Fix $`k\ge3`$. There is a constant $`\beta>0`$ such that every sufficiently large simple graph $`G`$ on $`n`$ vertices with minimum degree at least $`n-1-\beta n`$ has an edge partition into cliques of orders $`k,k+1,k+2`$.

**Proof.** Take the disjoint union

```math
H=K_k\sqcup K_{k+1}\sqcup K_{k+2}.
```

We use Theorem 1.2 of Barber, Kühn, Lo and Osthus, *Edge-decompositions of graphs with high minimum degree*, <https://arxiv.org/pdf/1410.5750v3#page=2>. For any fixed graph $`H`$, including this disconnected one, there exists $`\rho>0`$ such that every sufficiently large $`H`$-divisible graph on $`n`$ vertices of minimum degree at least $`(1-\rho)n`$ has an edge decomposition into copies of $`H`$. Indeed, with $`t=t(H)`$ in their theorem take $`\epsilon=\rho=1/(2t)`$.

By their definition on <https://arxiv.org/pdf/1410.5750v3#page=1>, the number of edges must be divisible by $`e(H)`$, and every vertex degree must be divisible by the gcd of the degrees in $`H`$. Here $`\gcd(k-1,k,k+1)=1`$. To arrange the edge count, put

```math
a=\binom{k}{2},\quad b=\binom{k+1}{2},\quad
c=\binom{k+2}{2},\quad D=e(H)=a+b+c.
```

The key identity is $`a-2b+c=1`$. Let $`z`$ be the least nonnegative residue of $`e(G)`$ modulo $`D`$ and let $`w`$ be that of $`-2z`$ modulo $`D`$. We will set aside $`z`$ cliques of order $`k`$, $`w`$ of order $`k+1`$ and $`z`$ of order $`k+2`$. Their edge counts add up to

```math
za+wb+zc\equiv z(a-2b+c)=z\equiv e(G)\pmod D.
```

Choose $`0\lt\beta\lt\min\{\rho/4,1/(8(k+2))\}`$. We can make all the chosen cliques vertex-disjoint. Indeed, the cliques already chosen use $`O_k(1)`$ vertices since $`z,w\lt D`$. When we extend a partial clique, each of its at most $`k+1`$ vertices rules out itself and at most $`\beta n`$ nonneighbors. There are at most $`(k+1)(1+\beta n)+O_k(1)\lt n`$ forbidden vertices for sufficiently large $`n`$.

Remove the edges of the chosen cliques and keep all vertices. The remaining graph is $`H`$-divisible. Each vertex loses at most $`k+1`$ neighbors, so the minimum degree is at least

```math
n-1-\beta n-(k+1)\ge(1-\rho)n
```

for large $`n`$. Apply the decomposition theorem. Splitting each copy of $`H`$ into its clique components and restoring the cliques set aside earlier gives the required partition. This proves the lemma.

## Prescribing sizes on affine lines

Fix $`k`$ and $`\beta`$ as in the lemma. Put $`R=\sqrt n`$ and $`s=\lfloor R\rfloor`$. We need a prime $`q\le s`$ close enough to $`R`$ to control the error term. Set $`x=s(1-1/\log^2 s)`$. For large $`s`$, Proposition 6.8 of Pierre Dusart, <https://arxiv.org/pdf/1002.0442#page=8>, gives a prime satisfying

```math
x\lt q\le x\left(1+\frac{1}{25\log^2 x}\right)\le s.
```

The last inequality follows from $`\log x\ge(\log s)/2`$. Hence $`q^2\le n`$ and $`0\le R-q\le 1+s/\log^2 s`$. By the mean value theorem,

```math
q\log q=R\log R+O(R/\log R).
```

Identify $`q^2`$ of our $`n`$ points with $`\mathbb F_q^2`$. Choose $`\lfloor\beta q\rfloor`$ slopes $`a\in\mathbb F_q`$. For each chosen slope use all $`q`$ lines $`y=ax+b`$, one for each $`b\in\mathbb F_q`$. There are $`L=q\lfloor\beta q\rfloor`$ lines in total. On each line choose a subset of any prescribed size in $`\{k+3,\ldots,q\}`$.

Two distinct lines of the same slope are disjoint. Two lines of different slopes meet in exactly one point. Thus the cliques on the chosen subsets have disjoint edge sets. Delete their edges from the complete graph on all $`n`$ points. A point belongs to at most one line of each selected slope, so it loses at most

```math
(q-1)\lfloor\beta q\rfloor\le\beta q^2\le\beta n
```

neighbors. Points outside the affine plane lose none. The lemma partitions the remaining edges into cliques of orders $`k,k+1,k+2`$. The vertex sets of all the cliques together form a design since their edges partition the pairs. For large $`n`$ every block has size at most $`q\lt n-1`$.

## Counting the profiles

Each multiset of $`L`$ prescribed sizes can be assigned to the lines. Delete all entries at most $`k+2`$ from any completed profile. The remaining multiset is precisely the one we prescribed, irrespective of which completion we used.

There are $`d+1`$ available sizes, where $`d=q-k-3`$. Their multiplicities are nonnegative integers summing to $`L`$. Counting these vectors gives, for sufficiently large $`n`$,

```math
F_k(n)\ge\binom{L+d}{d}
=\prod_{i=1}^d\frac{L+i}{i}\ge (L/d)^d.
```

For large $`q`$ we have $`L\ge\beta q^2/2`$ and $`0\lt d\le q`$. It follows that

```math
\begin{aligned}
\log F_k(n)
&\ge(q-k-3)\log(\beta q/2)
\\ &\ge q\log q-O_k(q)
\\ &\ge\tfrac12\sqrt n\log n-O_k(\sqrt n).
\end{aligned}
```

Kim’s upper bound completes the proof. The lower construction uses only proper blocks, so the same conclusion holds when the one-block design is omitted.
