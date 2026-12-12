# Rainbow pairs of disjoint triangles in all balanced Cayley colorings

[Problem and earlier results](README.md) · [Palette lemma](transitive-palettes.md) · [Integer tables](progression-weights.json) · [Checker](check_progression.py) · [Audit](audit-cayley.md) · [Issue 809](https://github.com/1337isnot1337/solved-conjectures/issues/809)

**Theorem.** Let $n=6d+1$ with $d>0$. Color $K_n$ in six colors so that every vertex has degree $d$ in each. Suppose a finite group $G$ of order coprime to six acts transitively on the vertices and preserves each color. There are two disjoint triangles whose six edges all have different colors. In fact the number of such pairs is $\Omega(n^6)$ uniformly in the groups and colorings.

This includes all balanced Cayley colorings. On any group of order $n$, use the color of $x^{-1}y$ for the edge $xy$, with inversion preserving colors. Left translation gives the required action. In particular no conjugation symmetry is needed.

The conclusion also holds under any transitive solvable color-preserving group $\Gamma$. Let $\pi$ be the primes other than two and three. By [P. Hall's theorem, Craven, Proposition 2.9](https://web.mat.bham.ac.uk/D.A.Craven/docs/lectures/finitegroups2010.pdf#page=31), take a Hall $\pi$-subgroup $G$ of $\Gamma$. For a vertex $v$, its stabilizer in $G$ has order at most the $\pi$-part of $|\Gamma_v|$. Thus its orbit has size at least the $\pi$-part of $|\Gamma|/|\Gamma_v|=n$, which is $n$.

The [Erdős–Tuza question](https://doi.org/10.1016/S0167-5060(08)70377-7) asks for existence in every sufficiently large balanced coloring. This theorem answers the question under a group hypothesis. The [square-root transversal construction](README.md#a-square-root-bound-on-vertex-disjoint-rainbow-copies) precludes a positive-density theorem for arbitrary balanced colorings.

## The five points

Assume along a sequence with $n\to\infty$ there are $o(n^6)$ rainbow pairs of disjoint triangles. By the [palette lemma and reduction](transitive-palettes.md), after a subsequence and relabeling, all but $o(n^3)$ rainbow triangles have palettes in
```math
\mathcal B=\{012,013,014,023,025,045,124,125,135,234\}.
```
Call a triple of colors allowed if two are equal or its palette is in $\mathcal B$.

We will also need to control triangles sampled dependently. There is a set of $o(n^2)$ edges meeting every forbidden rainbow triangle. Indeed, for each ordered arrangement of forbidden colors take three copies of the vertices and put just the edges of the specified colors between the corresponding pairs of copies. This tripartite graph has $o(n^3)$ triangles, so by the [triangle removal lemma](https://arxiv.org/abs/1006.1300) they can all be hit by deleting $o(n^2)$ edges. Project and take the union over the finitely many arrangements.

Choose vertices $v,z$ and an element $g\in G$ independently and uniformly. Put $v_i=g^iv$ for $0\le i\le4$. The maps $g\mapsto g^k$ for $k=1,2,3,4$ are bijections on $G$, since the inverse exponent exists modulo $|G|$. Consequently **every two** of the six positions $v_0,\ldots,v_4,z$ are independent uniform vertices. For $i\lt j$, the vertex $v_i$ is independent of $g$ and $g^{j-i}$ takes it to a uniform vertex by transitivity. With probability $1-o(1)$ there are no coincidences and none of the fifteen edges is in the deletion set.

Write $C$ for edge color and give loops the arbitrary color zero. Use the words
```math
Y=(a,b,c,d')=(C(v_0,v_i))_{i=1}^4,\qquad
U=(r,s,t,h,w)=(C(z,v_i))_{i=0}^4 .
```
Since the action preserves colors, $C(v_i,v_j)=Y_{j-i}$ when $i\lt j$. Thus with probability $1-o(1)$ we have

* $(a,b,c)$ and $(a,c,d')$ allowed, and
* $(U_i,U_j,Y_{j-i})$ allowed for every $0\le i\lt j\le4$, indexing $U$ from zero.

The first two are the only constraints among the five points beyond repeated-color triples. We now rule out these two conditions holding together with probability tending to one.

## An integer score of asymptotically zero mean

Use the [tables](progression-weights.json). A relabeling permutes $0,1,2$ and uses the same permutation on $3,4,5$. This preserves $\mathcal B$. For `pair`, `permutation`, `cube` and `double` use the lexicographically least relabeling of the input as key. Denote the resulting functions by $P,Q,R,D$, respectively, with missing entries zero. For `uniform` choose a relabeling taking $Y$ to its least word, breaking ties deterministically using $Y$ alone. Read the row of that least word at the relabeled $r$, counting from zero. Denote this by $F(Y,r)$, zero if the row is absent.

Set
```math
\begin{aligned}
S(Y,U)={}&F(Y,r)+P(a,r)-P(r,s)+Q(a,r,s)
 \\ &+R(c,r,h)-R(a,r,s)
 \\ &+D(a,b,r,s,t)-D(b,d',r,t,w).
\end{aligned}
```

Here $\mathbb E S=o(1)$ for the following reasons.

1. The checker verifies that the six entries of every relevant $F$ row sum to zero. Given $g,v$, the color $r$ is uniform up to $O(1/n)$ by balance and independence of $z$.
2. The three vertices $v_0,v_1,z$ are independent uniform. Thus $(a,r)$ and $(r,s)$ have the same distribution, and the law of $(a,r,s)$ is invariant under all permutations. The checker verifies that $Q$ sums to zero over the six permutations of every word of length three.
3. Replacing $g$ by $g^3$ or $g^2$ preserves its uniform distribution. These replacements give exactly the second evaluation from the first for the $R$ and $D$ differences, in one order or the other.

Write $\overleftarrow U$ for the reversed word. Replacing $(v,g)$ by $(g^4v,g^{-1})$ is a measure-preserving bijection which keeps $Y$ and reverses $U$. Therefore
```math
\mathbb E\bigl[S(Y,U)+S(Y,\overleftarrow U)\bigr]=o(1).
```

## A pointwise lower bound after adding a difference

For each $Y$ satisfying the first condition, form a directed graph. Every word $U$ satisfying the second condition gives an edge from its length-four prefix $p$ to its length-four suffix $q$. The [checker](check_progression.py) verifies integer potentials $\phi_Y$ such that every edge satisfies
```math
S(Y,U)+S(Y,\overleftarrow U)+\phi_Y(p)-\phi_Y(q)\ge16.
```

It suffices to try the 126 least relabelings of $Y$ and all 90,798 resulting words $U$. For arbitrary $Y$ use the relabeling chosen for $F$ on both $Y$ and $U$, and pull the potential back by the same permutation. The checked graph on the least $Y$ uses the identity as the tie choice. Each potential is found by starting with zero and decreasing the value at $q$ whenever the displayed inequality fails. The checker then verifies every inequality directly. Its correctness needs no assumption about the search procedure. Extend the potential by zero on missing words and on invalid $Y$.

The added difference has **exactly zero mean**. Given $v,g$, replacing $z$ by $g^{-1}z$ preserves uniformity and takes the prefix to the suffix with $Y$ fixed. Since all tables and potentials have fixed finite size, the $o(1)$ probability of violating the two conditions costs only $o(1)$ in the mean. This gives an expectation at least $16-o(1)$, contradicting the preceding computation. The density assertion follows.

## Every admissible order

Suppose a finite coloring as in the theorem had no rainbow pair of disjoint triangles. Necessarily $d$ is even by the degree sum in each color, so $n\ge13$. A fixed triangle meets a uniform group translate of another with probability at most $9/n$ by transitivity. Thus no complementary rainbow palettes can occur.

Use words of length $k$ in the vertex set and color two words at their first differing coordinate. Each color degree is $d(1+n+\cdots+n^{k-1})=(n^k-1)/6$, and the componentwise action of $G^k$ is transitive and color-preserving. At the first coordinate where three words split, a two-way split gives a repeated edge color and a three-way split uses a base triangle. No complementary palettes can occur in any power. This contradicts the density assertion as $k\to\infty$.

## Verification and scope

Run from the repository root using standard Python 3 with assertions enabled.

```sh
python3 docs/research-results/erdos-tuza-rainbow-triangles/palettes.py
python3 docs/research-results/erdos-tuza-rainbow-triangles/four_vertex.py
python3 results/erdos-tuza-rainbow-triangles/verify_five_palette_certificate.py
python3 docs/research-results/erdos-tuza-rainbow-triangles/check_progression.py
```

The last line prints `steps 126 words 90798 minimum 16`. The tables were found by linear programming and checked entirely by integer arithmetic. A separate enumeration using all 708 labeled step words and 504,162 extensions gave the same lower bound. No numerical solver is required for verification.

This is a computer-assisted partial theorem toward [Erdős 811](https://www.erdosproblems.com/811), by Cinna Davis and GPT-6.3 Astra, 12 December 2026. It concerns the disjoint triangles singled out in the [Clemen–Wagner introduction](https://arxiv.org/pdf/2303.15476#page=1). The [unrestricted existence theorem](../../../results/erdos-tuza-rainbow-triangles/proof.md) now covers all sufficiently large orders. No independent review or Lean verification claimed.
