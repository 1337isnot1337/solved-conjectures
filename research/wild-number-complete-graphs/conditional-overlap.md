# Conditional overlap bounds for the last nine vertices

Research note for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155), 12 December 2026. This is a necessary condition on candidate counting data for $K_{15}$. The unrestricted order is open.

[Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6) predicts wild number ten here. The [five-triple reduction](README.md) completes the fifteen near-perfect colour classes to perfect matchings by adjoining a root $z$. A set is closed in a colour when that matching pairs its vertices internally. For five ordinary triples and the root, a successful partition has no closed union of two of these six blocks. Indeed, every component in a disconnected contraction has an even number of odd blocks, so some component consists of two blocks.

The [nine-point endgame of Krystian Boruszewski](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame) uses two starting triples and tests a score under restrictions on the seven starting points. Here we allow every pair of starting triples, including pairs which already fail. The extra information is a bound on the **joint** count for two disjoint outside triples conditional on the starting data. These classes matter when the same partition is viewed from different starting pairs.

## Statement

Write $g(U)$ for the number of colours closing $U$. Fix ordered disjoint ordinary triples $A,B$, let $W$ be the other nine ordinary vertices and abbreviate unions by juxtaposition. Put

```math
a=g(zA),\qquad b=g(zB),\qquad e=g(AB).
```

For a triple $C$ in $W$ define

```math
f(C)=g(zC)+g(AC)+g(BC)+g(W\setminus C),\qquad
m=\sum_{C\subset W,\ \# C=3} f(C).
```

If $a=b=e=0$, splitting $W$ into three triples with zero values of $f$ wins. Each of the twelve remaining cuts occurs in exactly one of these three scores. All counts retain multiplicities, even when the same colour contributes to several summands.

Define $L=36-a-b+2e$ and $R=\lfloor(135+e)/2\rfloor$. Then $L\le m\le R$. Choose any probability distribution of starting pairs with the same $(a,b,e)$, even mixing different colourings. Given the starting pair, choose $C,D$ uniformly among ordered disjoint triples in $W$. With $`\mu=84\,\mathbb E f(C)`$ we have

```math
\frac{84^2}{4}\left(5\mathbb E[f(C)f(D)]-\mathbb E[f(C)^2]\right)
\le \mathbb E[m^2]
\le (L+R)\mu-LR.
```

Both sides use only single-partition statistics. In particular, one can order a uniformly random five-triple partition uniformly, condition on the three counts of its first two triples and use the next two triples for $C,D$. The middle term averages a square over all ways of finishing the starting pair.

For example, in the class $(1,1,1)$ one has $36\le m\le68$. Subtracting $\mu^2$ gives an upper bound $(68-\mu)(\mu-36)\le256$ on the variance. Thus a proposed conditional distribution forcing a larger variance via the left side cannot arise from colourings. This test does not assert that the class has positive mass.

## Counting the seven-point contribution

For a single colour restrict its matching to $zAB$. Let $r,s$ count edges from $z$ to $A,B$, respectively, $i,j$ count edges inside $A,B$ and $k$ count edges from $A$ to $B$. There are $t=1+r+s+i+j+k$ pairs inside $W$, by counting the vertices matched across the boundary. Denote the three closure indicators in this colour by $a_0,b_0,e_0$. Put $\alpha=1$ if no edge of the restriction joins $A$ to its complement in $zAB$, and put $\alpha=0$ otherwise. Define $\beta$ similarly for $B$.

The colour contributes

```math
u=(1-r-s)t+\alpha\binom ti+\beta\binom tj+\binom t3
```

to $m$. For $zC$ one must use the outside mate of $z$ and one pair. For $AC$ the $3-2i$ vertices of $A$ with outside mates prescribe that many members of $C$ when $\alpha=1$. The rest come from $i$ pairs. The count for $BC$ is the same with $B,j,\beta$. The last term selects three pairs of $W$.

The two local inequalities are

```math
\begin{aligned}
u &\ge 2-r-s+2(i+j)-a_0-b_0+2e_0,
\\ 2u &\le 6-4(r+s)+7(i+j)+3k+e_0.
\end{aligned}
```

The [exact checker](conditional_overlap.py) verifies these on all 232 partial matchings of the seven labelled vertices, with 24 different edge-count vectors. Its recurrence takes the first vertex either unmatched or paired with each remaining vertex in turn. The unmatched vertices have distinct mates in $W$ and all other vertices in $W$ pair internally, so the outside completions differ only by a permutation of $W$. For each restriction the checker also compares $u$ with all 84 direct triple counts.

The sums over colours of $r+s$, $i+j$ and $k$ are $6,6,9$, since the colouring partitions the edges. Summing the inequalities and using integrality gives the stated interval.

## The disjointness bound

On functions of triples in $W$, let $P$ average over the twenty disjoint triples. It is self-adjoint in the uniform inner product. For $0\le j\le3$ let $V_j$ be spanned by the functions indicating containment of a specified $j$-set. These spaces are nested by summing over one-point extensions, and $V_3$ is the full space.

For a $j$-set $J$, the image under $P$ of its containment indicator is $\binom{6-j}{3-j}/20$ times the indicator of avoiding $J$. By inclusion-exclusion, modulo $V_{j-1}$ the latter indicator equals $(-1)^j$ times the containment indicator. Self-adjointness gives eigenvalues $-1/2,1/5,-1/20$ on the three successive orthogonal differences. The constants have eigenvalue one. Hence

```math
\langle f,Pf\rangle
\le \frac15\langle f,f\rangle+\frac45(m/84)^2.
```

Average this inequality over starting pairs. The upper bound for $\mathbb E[m^2]$ follows by averaging $(m-L)(R-m)\ge0$.

## Scope and replay

Run the standard-library check from the repository root.

```sh
python3 research/wild-number-complete-graphs/conditional_overlap.py
```

It checks the matching counts and the disjointness action on every containment indicator. The argument above supplies the projection and averaging steps. No Lean or independent review was performed.

The obstacle is to force at least one successful partition from the compatible conditional distributions. Testing a single class does not suffice. One can enforce the inequality simultaneously for every starting pair of blocks in the same five-triple partition, then require the distributions to agree after regrouping two or three blocks. A solution of that relaxed system alone would not construct a colouring.
