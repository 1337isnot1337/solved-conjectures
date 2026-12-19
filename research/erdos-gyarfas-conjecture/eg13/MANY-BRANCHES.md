# Polynomial degree bound with any number of exceptional branches

12 December 2026 UTC, eg13, [issue 296](https://github.com/1337isnot1337/solved-conjectures/issues/296). Partial argument, self-audit only. [Sources](SOURCES.md) and [two-branch argument](TIGHT-SIDE.md).

Assume $G$ is a counterexample to Erdős–Gyárfás of minimum order, then minimum edge count. Let $A$ be independent of size $m$ with neighborhood $X$ of size $m+1$. Let $r$ be the number of vertices of $X$ with more than three neighbors in $A$.

**Proposition.** If $r\ge3$, then for every $h\in A$,

```math
\deg_G(h)\le 22r^3+100r^2-286r+162.
```

The [previous argument](TIGHT-SIDE.md) gives four for $r\le2$. Thus, if deleting two vertices leaves a bipartition with unequal sides, every degree in the larger side is bounded in terms of the number of exceptions on the opposite side, including the deleted vertices. There is no order cutoff. The bound can exceed the order and imposes no absolute limit on $r$. It does not handle equal sides or prove the conjecture.

We will use a graph on the $r$ exceptions. An edge means that certain quadratic conditions on the other $r-2$ exceptions can always be met. Each such edge then gives a restriction on triples of incidences at $h$. The same graph controls a rank identity on those incidences.

## 1. Free the exceptions

Write $H$ for the $r$ exceptions and $B=X-H$. Suppose $h$ has degree $d\ge5$ and index its incident edges by $`I=\{1,\ldots,d\}`$. All lead into $B$, since $G$ has no adjacent vertices of degree at least four. Choose any three incident edges at each vertex of $`A-\{h\}`$. Work throughout over the binary field.

Use the [one-defect argument](TIGHT-SIDE.md). A midpoint other than $h$ carries three bits of even sum on its selected incidences. Impose equality of the bits at every branch of $B$, padding missing incidences by zeros to make three. There are $2(m+1-r)$ equations. For a branch of $H$, append a coordinate recording the parity of its active bits. Thus its augmented word $w$ has even weight and a defect is exactly weight two. Write

```math
b(w)=\sum_{i\lt j} w_i w_j=\frac{\mathop{\mathrm{wt}}(w)}{2}\pmod 2,
\qquad g(w)=1+b(w).
```

In particular $g(0)=1$ and $g$ vanishes on defects. The polar form of $b$ on even words is the ordinary dot product, since both coordinate sums vanish.

For any chosen triple at $h$, with even bits there too, the common solution space of the equations at $B$ has dimension exactly $2r-2$. The variable count gives the lower bound. On this space the product of the $g$ tests on all but one branch of $H$ is the zero-input indicator, since otherwise a nonempty projection would have at most one defect. Its degree is at most $2r-2$, proving the upper bound by multilinearization.

Now let $p$ be the full $d$-bit vector at $h$. The equations at $B$ have full row rank already on the variables away from $h$. Indeed, let the kernel dimension at $p=0$ be $\ell+l$, where $\ell=2r-4$ and $l\ge0$. Then $l\le2$ by the triple bound. Solvable even $p$ form a subspace of codimension at most $l$ inside the even space, since the equations away from $h$ have rank deficiency $l$. In each even triple space the solvable vectors have dimension $2-l$. For $l=1$, a single binary equation has three equal coefficients somewhere, giving a whole solvable even triple space. For $l=2$ two equations have a repeated column, giving a solvable pair. Both contradict the dimension on triples.

Consequently every $p$, even or odd, has solutions. Choose a linear right inverse for the equations on the other variables. We can write the augmented words at the exceptions as

```math
F_q p+P_q u,\qquad q\in H,\qquad u\in L,\qquad \dim L=\ell,
```

where $L$ is the kernel at $p=0$ and both maps are linear. A pair input at $h$ gives at least two defective exceptional branches for every $u$. A singleton or triple input gives at least one. Indeed, if none existed in the latter case, dropping one selected incidence at $h$ would leave only one defect, at a branch of $B$ with two remaining active incidences. All midpoints would then have zero or two selected incidences.

## 2. An auxiliary graph and a rank identity

For distinct $z,q\in H$, join $z$ to $q$ when

```math
c_{zq}=\sum_{u\in L}\prod_{a\in H-\{z,q\}}g(P_a u)=1 .
```

Write $N(z)$ for neighbors in this auxiliary graph only. The product has degree at most $\ell$. Summing over $L$ extracts its top multilinear coefficient, unchanged on replacing each $P_a u$ by $F_a p+P_a u$ for any fixed $p$. Every summand using a constant shift instead of a variable in a term of top degree has smaller degree in $u$.

In particular, at an edge $zq$, for every triple input there is some $u$ passing all the tests outside $z,q$. Thus at least one of $F_z p+P_z L$ and $F_q p+P_q L$ contains a word of weight two.

For any $z\in H$ define

```math
Q_z(p)=\sum_{u\in L}\prod_{a\in H-\{z\}}g(F_a p+P_a u).
```

This polynomial has degree at most two. Before summation the degree is at most $\ell+2$, and a surviving monomial needs every one of the $\ell$ variables in $u$. At $p=0$ its value is one and at every pair input it is zero. On the even space it therefore equals $1+b(p)$. Indeed, in the basis of pairs through a fixed position, zero, each basis vector and each sum of two distinct basis vectors already determine a quadratic.

Let $D$ be the subspace of even $p$ such that $F_qp$ is orthogonal to $P_q L$ for every $q\in H$. Its codimension in the full input space is at most $s=1+r\ell$. On $D$ the mixed terms disappear, giving

```math
g(F_q p+P_q u)=g(P_q u)+b(F_q p).
```

In the expansion of $Q_z$, terms with at least two factors of the second kind disappear on summation because the remaining degree in $u$ is below $\ell$. Thus $Q_z(p)=1+\sum_{q\in N(z)} b(F_q p)$ on $D$. Polarizing yields

```math
p\cdot p'=\sum_{q\in N(z)} F_q p\cdot F_q p'
\qquad (p,p'\in D).
```

For any subset $J$ of input positions, let $E_J$ denote the coordinate space supported there. The dot product on $E_J$ has rank $\lvert J\rvert$, and restriction to $D\cap E_J$ loses at most $2s$ in rank, at most $s$ rows and $s$ columns in an adapted basis. Hence for **every** $z$,

```math
\lvert J\rvert\le 2s+\sum_{q\in N(z)}\dim F_q(E_J). \qquad (1)
```

## 3. Low-weight representatives on a two-colored cube

For each $q\in H$, put $U_q=P_q L$. Let $R_q$ be the coordinate space on the union of the supports of all words of $U_q$ of weight at most eight. These words have a spanning subfamily of at most $\ell$ of them, so $\dim R_q\le 8\ell$. Put $W_q=U_q+R_q$, of dimension at most $9\ell$. Write $v_{i,q}=F_q e_i$ for the responses to the individual input positions.

Fix an auxiliary edge $zq$. A set of positions on which the $v_{i,z}$ are linearly independent modulo $W_z$ and also the $v_{i,q}$ are linearly independent modulo $W_q$ has at most 81 elements.

Suppose otherwise. Split 82 such indices into sets of sizes 3, 12, 67. Color each triple meeting all three sets by an endpoint where the sum of the three corresponding responses has a weight-two representative modulo $U$ at that endpoint. Section 2 guarantees such a color. There are two indices in each set for which all eight choices have the same color. To see this, for each pair from the last two sets choose a same-colored pair from the first set and record this pair and color as one of six labels. For a fixed index in the last set, the twelve labels have at least six pairs of equal entries. Over 67 indices there are more such coincidences than the $6\binom{12}{2}$ possibilities for the label and pair of positions. A repetition gives the required eight triples.

At their common color $a$, choose one weight-two representative for each of these eight triples. On each square face of this binary cube the four representatives sum to an element of $U_a$, because each input position occurs evenly on that face. This sum has weight at most eight and so belongs to $R_a$. After deleting the coordinates of $R_a$, the eight words form an affine image of the binary three-dimensional cube. Indeed, the face relations say that the difference on parallel edges is constant in each direction.

The affine image has dimension at most two. A three-dimensional image would project onto three independent coordinates, giving a word with all three bits one, whereas every word still has weight at most two. Passing further to the quotient by $W_a$ cannot increase the dimension. But in this quotient the three directions are the three pair sums of the original six vectors $v_{i,a}$, linearly independent by the choice of indices. This proves the bound of 81.

## 4. Combining the ranks

For each edge $zq$, take an inclusion-maximal set of indices independent at both endpoints in the preceding sense. Enlarge $W_z$ by the vectors $v_{i,z}$ on these selected indices, obtaining a space $V_{zq,z}$ of dimension at most $9\ell+81$. Define $V_{zq,q}$ in the same way. By maximality every index $i$ satisfies

```math
v_{i,z}\in V_{zq,z}\quad\text{or}\quad v_{i,q}\in V_{zq,q}.
```

Fix $z$ and enlarge $W_z$ by the selected vectors for all its incident edges. The resulting space $V_z$ has dimension at most $9\ell+81\lvert N(z)\rvert$. Let $J_z$ be the indices with $v_{i,z}\notin V_z$. For every $q\in N(z)$ all $v_{i,q}$ with $i\in J_z$ lie in $V_{zq,q}$. Applying (1) to $J_z$ gives

```math
\begin{aligned}
\lvert J_z\rvert &\le 2s+(9\ell+81)\lvert N(z)\rvert,
\\ \dim\mathop{\mathrm{im}} F_z
&\le 2s+9\ell+(9\ell+162)\lvert N(z)\rvert
\\ &\le 2+11r\ell+162(r-1).
\end{aligned}
```

Finally apply (1) on the whole input space. Substituting $\ell=2r-4$ gives

```math
d\le 2s+(r-1)\big(2+11r\ell+162(r-1)\big)
=22r^3+100r^2-286r+162,
```

as required. Neither the choice of triples at other midpoints nor the choice of linear right inverse requires a bound on the order of the graph.
