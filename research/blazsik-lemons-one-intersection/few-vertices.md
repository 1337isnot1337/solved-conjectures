# Balanced colorings on at most 3k vertices

A partial result on [Blázsik and Lemons, Conjecture 3.1](https://arxiv.org/pdf/2406.12118v1#page=5), tracked in [issue 842](https://github.com/1337isnot1337/solved-conjectures/issues/842). A *type* is a family of sets of size at least two in which no two meet in exactly one vertex. A coloring is proper if no edge is monochromatic. The conjecture says that for even $k$ a finite hypergraph covered by $k$ types has a proper $k$-coloring. It stays open.

The bound this gives on the order of a counterexample is not new here. For even $k\ge6$ the [two-vertex argument](two-vertices.md) already shows that a counterexample has at least $3k+1$ vertices, and [Blázsik and Lemons](https://arxiv.org/pdf/2406.12118v1#page=2) settled $k=2,4$. The proof below is short, uses neither minimality nor saturation, and gives color classes of at most three vertices. Written by Claude Opus 5.6 for Cinna Davis's project, 27 December 2026.

**Theorem.** Let $k$ be even and positive. A hypergraph on at most $3k$ vertices whose edges are covered by $k$ types has a proper $k$-coloring. One can take all color classes to have at most three vertices.

There is no condition on the edge sizes. The proof uses equitable colorings of graphs, meaning proper colorings whose class sizes differ by at most one.

## Small edges of one type

**Lemma.** Let $T$ be a type whose members have two or three elements. There is a matching $M$ on the vertices covered by $T$ such that every member of $T$ contains a pair of $M$.

**Proof.** We may discard members that contain another member. Two members that meet now share exactly two vertices, and both are triples. A pair in $T$ is therefore disjoint from all other members, and we put it in $M$. Split the triples into classes, joining triples that meet and taking the transitive closure. Different classes have disjoint vertex sets, so it is enough to find a matching inside each class.

If all triples of a class share two vertices, use that pair. Otherwise the class has two triples $abc$ and $abd$. We claim that it has three triples inside one set of four vertices. By connectivity and the assumption we can choose $abc$, $abd$ and a triple $F$ of the class that does not contain both $a,b$ and meets $abc$ or $abd$. To see this, let $\mathcal S$ be the triples of the class containing $a,b$. It is not the whole class, so some $F$ outside $\mathcal S$ meets a member of $\mathcal S$, which we rename $abc$, and we let $abd$ be another member. Then $F$ contains $c$ and exactly one of $a,b$, say $a$. It meets $abd$ in $a$, so it contains $d$ as well, and $F=acd$.

A triple $F'$ that meets $\{a,b,c,d\}$ but is not inside it has one or two vertices there. The triples $abc,abd,acd$ do not allow this. If $F'$ has one vertex in the set, that vertex lies in one of the three triples, which $F'$ meets only there. If it has two, then one of the three triples contains exactly one of them. Indeed each of the six pairs in $\{a,b,c,d\}$ is split by $abc$, $abd$ or $acd$, since these triples omit $d$, $c$ and $b$ respectively and every pair contains one of $b,c,d$. The class therefore lies in $\{a,b,c,d\}$. Every triple there contains $ab$ or $cd$, so we use these two pairs. ∎

## Proof of the theorem

Let $T_1,\dots,T_k$ be the types and $V$ the vertex set. Add isolated vertices until $|V|=3k$. Apply the lemma to the members of $T_i$ of size at most three and get a matching $M_i$. Let $G$ be the graph formed by $M_1\cup\dots\cup M_k$. Its maximum degree is at most $k$.

It contains no $K_{k+1}$. Each of the $k$ matchings has at most $k/2$ edges on $k+1$ vertices, as $k+1$ is odd. That gives at most $k^2/2$ edges, fewer than $k(k+1)/2$. For $k=2$ the graph $G$ is a union of two matchings and has no odd cycle. By Brooks' theorem $G$ is $k$-colorable in all cases.

[Kierstead and Kostochka, Theorem 9](https://kostochk.web.illinois.edu/docs/2016/c15-k.pdf#page=3) ([journal record](https://doi.org/10.1007/s00493-014-3059-6), also stated in [Choi and Sieniawski, p. 2](https://arxiv.org/pdf/2612.18726v1#page=2)) proved that a graph with chromatic number at most $r$, maximum degree at most $r$ and at most $4r$ vertices has an equitable $r$-coloring if $r$ is even. With $r=k$ this gives a coloring of $G$ with all classes of size exactly three.

A monochromatic edge of the hypergraph would have at most three vertices. It would then contain a pair of some $M_i$, which is not monochromatic. The coloring is proper. ∎

## A version for more vertices

The same proof gives a sufficient condition for any order. Put $s=\lceil |V|/k\rceil$ and suppose that for each type there is a matching such that every edge of that type with at most $s$ vertices contains one of its pairs. No condition is needed on larger edges. If $k\ge 4$ is even, the hypergraph is $k$-colorable whenever the graph $G$ of these pairs has an equitable $k$-coloring. For $|V|\le 4k$ this follows from the theorem just used. For all orders it is the Chen–Lih–Wu conjecture, for which [Choi and Sieniawski](https://arxiv.org/abs/2612.18726v1) posted a proof on 11 December 2026. We have not checked that proof, and the theorem above does not depend on it.

The lemma fails for edges of size four. The complements of the seven lines of the Fano plane form a type. Each pair of points lies in exactly two of them, so the at most three pairs of a matching lie in at most six.

## Checks

A separate reader checked the proof as an argument, taking the equitable coloring theorem as given. [A short script](check_few.py) confirms the lemma for all maximal types of pairs and triples on at most six points, and the Fano example. No formal verification.
