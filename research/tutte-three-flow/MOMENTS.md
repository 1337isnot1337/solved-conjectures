# Two tests for nowhere-zero 3-flows

Work towards <https://github.com/1337isnot1337/solved-conjectures/issues/375>. Tutte's conjecture asks whether every 4-edge-connected loopless graph has a nowhere-zero 3-flow. Our tests apply even without the connectivity hypothesis. They do not establish that one of them succeeds on every graph in the conjecture.

## Signed counts

Give each edge of a finite loopless multigraph $G=(V,E)$ a reference direction. Work over the field of order three. An orientation is a vector $y$ of signs, each sign one if the edge follows the reference direction and minus one otherwise. Write $\partial y$ for its divergences, reduced modulo three. A nowhere-zero 3-flow exists if and only if some orientation has $\partial y=0$. For the integer lifting, take the incidence matrix $D$ of such an orientation. The system $Dz=D\mathbf 1/3$ in the unit cube admits the constant solution at one third and hence, by network flow integrality, a binary solution. Now $\mathbf1-3z$ is an integer circulation.

Put $r=|V|-1\ge 1$, single out one vertex $o$ and write

```math
R=\mathbb F_3[x_v:v\ne o]/(x_v^3:v\ne o),\qquad x_o=0,\qquad
t_v=1+x_v,\qquad \ell_e=x_u-x_v \quad(e=u\to v).
```

Write $\langle P\rangle$ for the coefficient of $\prod_{v\ne o}x_v^2$ and $P_S=\prod_{e\in S}\ell_e$ for $S\subseteq E$. The degree of $v$ in $(V,S)$ is $d_S(v)$. For each boundary vector $b\in\mathbb F_3^V$ of sum zero put

```math
g_S(b)=\sum_{\substack{y\in\{1,-1\}^S\\ \partial y=b}}\prod_{e\in S}y_e.
```

We will use the following coefficient identity for every even $|S|$.

```math
g_S(b)=\left\langle P_S \prod_v t_v^{d_S(v)-1-b_v}\right\rangle .
```

Indeed $t_v^3=1$, so the exponent can be taken modulo three. For an assignment $y$, the expression $\prod_v t_v^{(\partial y)_v-b_v-1}$ has top coefficient one exactly when the boundary equations hold off $o$, and hence also at $o$. It has top coefficient zero otherwise. Weight by $\prod_e y_e$ and sum. Each edge contributes

```math
t_u/t_v-t_v/t_u=-\ell_e t_u t_v.
```

The signs cancel because $|S|$ is even.

## Top degree and the next even degree

For $|S|=2r$ we get $g_S(b)=\langle P_S\rangle$ for every boundary. A nonzero coefficient suffices for every boundary on $G$, since one may orient all edges outside $S$ arbitrarily, then correct the residual boundary on $S$. Up to sign and nonzero factorials this is the permanent of the incidence matrix on $S$ with one row deleted and all others duplicated. See the Alon, Linial and Meshulam criterion in Crump, DeVos and Yeats, Theorem 27 of <https://ems.press/content/serial-article-files/39350#page=21>, and the additive basis discussion in <https://arxiv.org/pdf/2612.28575#page=2>.

Suppose $|S|=2r-2$. For linear forms $u,v$ define

```math
B(u,v)=\langle P_Suv\rangle,\qquad
a=\sum_v(d_S(v)-1)x_v,\qquad b^\ast=\sum_v b_vx_v .
```

**Quadratic formula.** For every such $S$,

```math
2g_S(b)=B(b^\ast,b^\ast)-B(a,a).
```

Only the degree two part of the product of powers matters. Put $a_v=d_S(v)-1$. The binomial expansion gives

```math
2g_S(b)=B(a-b^\ast,a-b^\ast)
        -\sum_v(a_v-b_v)B(x_v,x_v).
```

Reversing all signs shows $g_S(b)=g_S(-b)$. Thus the linear part vanishes. As $b^\ast$ runs over all linear forms, we obtain $B(x_v,x_v)=2B(a,x_v)$ at each vertex. The constant part reduces to $-B(a,a)$ as claimed.

Orient the edges in $F=E\setminus S$ by arbitrary signs $z_f$. If

```math
\sum_{f\in F}B(\ell_f,\ell_f) \ne B(a,a)
```

there is a nowhere-zero 3-flow on $G$. Indeed the left side minus the right side is the average over all sign choices of $2g_S(-\partial z)$ in the field. This average is defined since $2^{|F|}$ is a unit. The mixed terms cancel. Even if the average vanishes, a nonzero $B(\ell_f,\ell_h)$ for two different unused edges gives the top test on $S\cup\{f,h\}$. If none is nonzero, the average actually equals every term.

The entries $B(x_i-x_j,x_i-x_j)$ are contractions. Identifying $i$ and $j$ and retaining the factors of $P_S$ gives the top coefficient for the contracted graph on $S$, with a loop counting as zero. To check this directly, multiply by $(x_i-x_j)^2=x_i^2+x_ix_j+x_j^2$. If neither vertex is $o$, the contributing terms in $P_S$ have exponents summing to two at $i,j$, each counted once. At $o$ only the terms with exponent zero at the other vertex contribute.

## A five-edge obstruction to lifting the top test

Now let $w$ be a degree-five vertex of $G$ with distinct neighbours $1,\ldots,5$. Use the preceding notation for $H=G-w$ with any root in $H$. Fix $S\subseteq E(H)$ of size $2|V(H)|-4$. For each permutation $i,j,k,l,m$ of the neighbours let

```math
T(i,j,k,l,m)=B(x_i-x_j,x_k-x_l).
```

This is the top coefficient on $S$ after adding two edges, directed from $i$ to $j$ and from $k$ to $l$.

**Alternation.** If $G$ fails the top test for every edge subset, then $T(i,j,k,l,m)$ equals $T(1,2,3,4,5)$ times the sign of the permutation. Thus for this *same* set $S$ either all fifteen pairings give a nonzero top coefficient or all give zero. Finding two inconsistent values gives a nowhere-zero 3-flow on $G$ and indeed all boundaries are possible.

To prove this, take $S$ and four edges from $w$ to a four-element set $J$ of neighbours. Direct these four reference edges out of $w$, since changing a reference direction only multiplies the top coefficient by a sign. There are $2|V(G)|-2$ edges in all. The coefficient of $x_w^2$ from these four factors is the sum of all products $x_px_q$ over unordered pairs in $J$. The corresponding sum of $B(x_p,x_q)$ vanishes by assumption. Subtracting the equations for the two choices omitting $i$ and $j$ yields

```math
B(x_i-x_j,x_k+x_l+x_m)=0.
```

Since $2=-1$ in our field, this means $T$ changes sign upon interchanging the last two positions. The first two and the third and fourth positions can each be swapped with a sign change by definition. Exchanging the two ordered pairs keeps the value by symmetry of $B$. Conjugating the last transposition by the pair exchange gives the transposition of the second and fifth positions. The four transpositions connect all five positions and therefore generate all permutations.

Neither the equality of all fifteen signed values nor a zero quadratic average alone proves that an orientation is impossible. The tests can lose information when several orientations cancel.
