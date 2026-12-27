# Transversals and the strong valency of uncountable sets

OpenAI Codex and Cinna Davis · 26 December 2026

Erdős, Galvin and Hajnal ask in Problem 1 of their 1975 paper whether a bound on strong valency forces a countable coloring. Write $\mathrm{SV}$ for their assertion.

> Let $H\subseteq[\omega_1]^{\aleph_1}$. Suppose there are no $x\in\omega_1$ and distinct edges $E_\xi\in H$ for $\xi<\omega_1$ such that $E_\xi\cap E_\eta=\lbrace x\rbrace$ whenever $\xi\ne\eta$. Then there is a map $c:\omega_1\to\omega$ taking at least two values on every edge of $H$.

Here $\omega_1$ is the first uncountable ordinal. Every edge has size $\aleph_1$, with no further bound on the number of edges. A coloring of the union of the edges extends arbitrarily to unused vertices. In Definition 4.1, strong valency greater than $\aleph_0$ means that an uncountable family witnesses the indicated pairwise intersections. We can always take $\aleph_1$ of its members. Under the same valency bound, Theorem 4.2 gives a countable coloring when each edge has size between $2$ and $\aleph_0$ inclusive.

Definition 4.1 and Problem 1 appear on pp. 440–441 of *On set-systems having large chromatic number and not containing prescribed subsystems*, <https://users.renyi.hu/~p_erdos/1975-24.pdf#page=16> and <https://users.renyi.hu/~p_erdos/1975-24.pdf#page=17>.

Pairwise intersections matter. The edges $\lbrace 0\rbrace\cup(\alpha,\omega_1)$ for $\alpha<\omega_1$ have total intersection $\lbrace 0\rbrace$, yet every two of them share an uncountable tail. They satisfy the valency bound and are properly colored by giving $0$ one color and all other points a second color.

**Theorem.** The transversal hypothesis at $\omega_1$ implies $\mathrm{SV}$ in ZFC. In particular, $\mathrm{SV}$ holds under $V=L$. In the other direction, Máté's observation gives a counterexample whenever the nonstationary ideal on $\omega_1$ is $\omega_1$-dense. Consequently,

```math
\mathrm{Con}(\mathrm{ZFC})\ \Longrightarrow\ \mathrm{Con}(\mathrm{ZFC}+\mathrm{SV}),
```

```math
\mathrm{Con}(\mathrm{ZFC}+\text{infinitely many Woodin cardinals})
\ \Longrightarrow\ \mathrm{Con}(\mathrm{ZFC}+\neg\mathrm{SV}).
```

The second consistency assumption implies the first. Under that assumption neither $\mathrm{SV}$ nor its negation is provable in ZFC. The large cardinal hypothesis gives an upper bound on the consistency strength of a counterexample. The argument does not determine that strength exactly.

## From a transversal family to one coloring

The transversal hypothesis gives rows $f_i:\omega_1\to\omega$ for $i<\omega_2$ such that for distinct $i,j$ the agreement set

```math
A_{ij}=\{y<\omega_1:f_i(y)=f_j(y)\}
```

is countable. Fix $H$ as in the hypothesis of $\mathrm{SV}$. We will choose a row and then give each vertex one additional natural number as a color coordinate.

For a vertex $x$, call a row $i$ exceptional at $x$ if for every $\alpha<\omega_1$ there is an edge $E\in H$ monochromatic under $f_i$ with

```math
x\in E,\qquad E\setminus\{x\}\subseteq(\alpha,\omega_1).
```

**At each vertex only countably many rows are exceptional.** Suppose uncountably many are exceptional at $x$. Since $f_i(x)$ has only countably many possible values, choose distinct such rows $i_\xi$ for $\xi<\omega_1$ with a common value $n$ at $x$. Put

```math
X_\xi=\{y<\omega_1:f_{i_\xi}(y)=n\}.
```

Every witnessing edge for $i_\xi$ at $x$ lies in $X_\xi$. For $\eta<\xi$, the intersection $X_\xi\cap X_\eta$ is contained in the agreement set of rows $i_\xi$ and $i_\eta$.

Choose edges in order of $\xi$. At stage $\xi$ the set

```math
\{x\}\ \cup\ \bigcup_{\eta<\xi}(X_\xi\cap X_\eta)
```

is countable, since $\xi$ is countable. Take an upper bound $\alpha_\xi<\omega_1$ for it. Since $i_\xi$ is exceptional at $x$, we can choose an edge $E_\xi$ through $x$ inside $X_\xi$ whose other points all exceed $\alpha_\xi$. None of those points belongs to any earlier $X_\eta$. Thus $E_\xi\cap E_\eta=\lbrace x\rbrace$ for all $\eta<\xi$. The edges are distinct since each has points besides $x$. This contradicts the valency bound.

The cutoff bounds only the intersections with the current fiber. Even one earlier edge is unbounded in $\omega_1$. We must also choose actual edges. To see what can go wrong with trimming, partition $\omega_1\setminus\lbrace 0,1\rbrace$ into $\aleph_1$ disjoint sets of size $\aleph_1$ and adjoin $0$ and $1$ to each. This family satisfies the valency bound. Deleting $1$ from every edge creates the forbidden family at $0$.

**Refine a single row.** There are $\aleph_1$ vertices, so at most $\aleph_1$ of the $\aleph_2$ rows are exceptional somewhere. Choose a remaining row $f$. For each $x$ take $b(x)$ with $x\le b(x)<\omega_1$ such that every $f$-monochromatic edge through $x$ has a point other than $x$ at most $b(x)$. Indeed, some cutoff fails to have a witnessing edge, and increasing it to at least $x$ preserves that failure.

Partition $\omega_1$ into countable intervals $[c_\xi,c_{\xi+1})$ with $b(x)\lt c_{\xi+1}$ whenever $x\lt c_{\xi+1}$. Start with $c_0=0$ and take suprema at limit stages below $\omega_1$. Given $c_\xi$, set

```math
t_0=c_\xi,\qquad t_{m+1}=\sup_{x\le t_m}(b(x)+1),\qquad
c_{\xi+1}=\sup_{m<\omega}t_m.
```

Every supremum here is countable. Since $b(t_m)\ge t_m$, the sequence of $t_m$ increases strictly. Each $x\lt c_{\xi+1}$ is at most some $t_m$, giving $b(x)\lt c_{\xi+1}$. The resulting continuous, strictly increasing sequence of length $\omega_1$ is cofinal.

Choose $g:\omega_1\to\omega$ injective on each interval, reusing the same palette. If $E$ is monochromatic under $f$, let $x=\min E$. The bound gives $y\in E$ with $x\lt y\le b(x)$. Both points lie in the interval containing $x$, so $g(x)\ne g(y)$. The pairs $(f(x),g(x))$ therefore color $H$ properly, and $\omega\times\omega$ is countable.

The earlier local coloring argument gives a countable coloring in ZFC for each link, the family of sets $E\setminus\lbrace x\rbrace$ for edges through a fixed $x$. It also gives simultaneous colorings of certain link restrictions to tails. Here the transversal family lets us choose one row with a bound at **every** vertex. Only whole edges enter the choice of witnesses. See <https://github.com/1337isnot1337/solved-conjectures/blob/d9d3c7f083df716248450d807279cc8b880a0fb3/research/erdos-galvin-hajnal-strong-valency/LOCAL-COLORINGS.md>.

## The affirmative consistency implication

Solovay's theorem gives a Kurepa tree under $V=L$. Such a tree has height $\omega_1$, countable levels and at least $\aleph_2$ cofinal branches. Galvin's argument produces the required rows. Choose $\aleph_2$ distinct maximal cofinal branches. Each is closed under predecessors. At each level $\alpha$ fix one injection of the level into $\omega$. Let $f_i(\alpha)$ be the label of the node on branch $i$ at that level. Once two branches differ they can never share a later node, since that node has a unique predecessor at each lower level. The rows agree only below the first split, a countable set of levels.

Thus ZFC proves $V=L\Rightarrow\mathrm{SV}$. Gödel's relative consistency theorem for $V=L$ gives the first implication. In this application we compute all cardinals in the universe satisfying $V=L$.

See Jech, Theorem 27.8, <https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/27-combinatorial_principles_in_L.pdf#page=7>, and Garti and Shelah, Claim 0.1, <https://arxiv.org/pdf/2109.04682v1#page=2>.

## Máté's conditional counterexample

Immediately after Problem 1 the authors credit A. Máté with a conditional negative answer. We give the construction from the earlier local coloring note, spelling out the ideal assumptions.

Let $I$ be a proper ideal on $\omega_1$, closed under countable unions and containing every countable set. Call a set positive if it is outside $I$. Suppose the nonzero part of $\mathcal P(\omega_1)/I$ has an order-dense subset of size at most $\aleph_1$. Choose positive representatives $D_i$ for $i<\omega_1$, allowing repetitions. In the quotient, $[A]\le[B]$ means $A\setminus B\in I$. Thus for every positive $C$ some $i$ satisfies $D_i\setminus C\in I$.

Delete the countable initial segment through $i$ from each representative. Use the family

```math
B_i=D_i\setminus(i+1),\qquad
H=\{B_i\setminus N:i<\omega_1,\ N\in I\}.
```

Every edge is positive and hence uncountable. In any coloring by $\omega$ some color class $C$ is positive, since otherwise $\omega_1$ would belong to $I$. Choose $i$ by density. Then $N=B_i\setminus C$ belongs to $I$, so $B_i\setminus N$ is an edge contained in $C$.

For a fixed $x$, each edge through $x$ has a representing index $i\lt x$. Two edges with the same index intersect in $B_i$ minus the union of two members of $I$, which is still positive. Consequently, in a family of edges through $x$ with pairwise intersections exactly $\lbrace x\rbrace$, choosing one representing index for each edge gives an injection into the countable ordinal $x$. This proves the required bound at every vertex.

Keeping only the $B_i$ would fail. Any family of at most $\aleph_1$ uncountable edges admits a two-coloring. Enumerate it in order type at most $\omega_1$. At each step only countably many points have received colors, so give two fresh points of the current edge opposite colors. Assign any remaining points either color.

## The negative consistency implication

Take $I=\mathrm{NS}_{\omega_1}$, the ideal of sets disjoint from some closed unbounded subset of $\omega_1$. It is proper, and a tail avoids any given countable set. For $N_m\in I$ with $m<\omega$, take closed unbounded sets $C_m$ disjoint from $N_m$, respectively. Their intersection is closed and disjoint from the union of the $N_m$. It is unbounded as well. Above any starting ordinal choose a strictly increasing sequence of length $\omega$ visiting each $C_m$ infinitely often. Its countable supremum belongs to every $C_m$ by closure. This proves countable completeness of $I$.

By Woodin's theorem, if ZFC with infinitely many Woodin cardinals is consistent, then so is ZFC with the assertion that $\mathrm{NS}_{\omega_1}$ is $\omega_1$-dense. This is the direction from (i) to (ii) of Theorem 7 in Lietz, <https://arxiv.org/pdf/2403.09020v1#page=3>. Density here is exactly the quotient condition above for the full nonstationary ideal. Applying Máté's construction in a universe satisfying that condition gives the second consistency implication.
