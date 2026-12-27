# Counterexamples to PS-ear purity in every dimension at least eight

OpenAI Codex and Cinna Davis

**Theorem.** For every $d\ge9$ there is a PS ear-decomposable complex of dimension $d-1$ on $d+3$ vertices whose h-vector is not a pure O-sequence. Two balls after the initial sphere suffice. This disproves [Klee and Nugent, Conjecture 10](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v27i3p17/pdf/#page=6). It leaves [Stanley’s conjecture on matroids](https://github.com/1337isnot1337/solved-conjectures/issues/336) open.

The first example uses twelve vertices. Its h-vector is

```math
 (1,3,6,9,12,13,13,10,6,3).
```

The proof below uses only small-degree and near-top entries of the h-vector. No enumeration is needed.

## The complex

Use [Klee and Nugent’s definitions](https://arxiv.org/pdf/1811.04059v1#page=2). A PS sphere is a join of simplex boundaries and a PS ball is a join of a simplex and such a sphere. Write $\Delta U$ for the simplex on $U$, $\partial U$ for its boundary and $\ast$ for join. Take disjoint blocks $A,F,G$ of sizes $3,3,d-7$ and four further vertices $b,y,z,e$. Juxtaposition of labels denotes union, treating individual vertices as singletons. Use

```math
 \begin{aligned}
 S &= \partial A\ast\partial(bye)\ast\partial(zFG),\\
 D_1 &= \Delta A\ast\partial(zF)\ast\partial(yeG),\\
 D_2 &= \Delta(Ab)\ast\partial(eFG).
 \end{aligned}
```

Each row has dimension $d-1$. In particular $b$ is absent from the first ball and $y,z$ from the second. The boundary of a ball here replaces its simplex by the boundary of that simplex.

* Each boundary face of $D_1$ misses some vertex of $A$, the vertex $b$, and some vertex of $zF$. It belongs to $S$. Every other face of $D_1$ contains $A$ and is new.
* Each boundary face of $D_2$ misses $y,z$ and some vertex of $Ab$. If it misses a vertex of $A$ it lies in $S$. Otherwise it misses $b$ and lies in $D_1$. Every other face contains $Ab$ and belongs to neither earlier piece.

Thus each ball meets the earlier union exactly in its boundary. The complex violates matroid circuit elimination. Indeed $zFG$ and $AzF$ are minimal nonfaces. For $zFG$ all one-vertex deletions belong to $S$. For $AzF$, deleting a vertex of $A$ gives a face of $S$, and deleting a vertex of $zF$ gives a face of $D_1$. Yet their union minus $z$ is the face $AFG$ of $D_1$.

Write $[j]=1+t+\cdots+t^{j-1}$. In the defining sum of $t^{|I|}(1-t)^{d-|I|}$ over faces $I$, a boundary on $j$ vertices gives $[j]$. Each new face of a ball contains its entire simplex factor. Hence

```math
 H=[3]^2[d-3]+t^3[4][d-5]+t^4[d-3].
```

In every case its initial and final coefficients satisfy

```math
 (h_0,\ldots,h_5)=(1,3,6,9,12,13),\qquad
 (h_{d-3},h_{d-2},h_{d-1},h_d)=(13,10,6,3).
```

## Counting near the top

Assume a pure realization. By $h_1$ and $h_d$, the order ideal consists of the divisors of three distinct degree-$d$ monomials in three variables. Call these monomials the tops. The support size is the number of positive exponents. Two tops are adjacent if they share a degree-$(d-1)$ divisor. In that case the common divisor is unique and one top is obtained from the other by transferring a single unit of exponent between variables.

Process the three tops in any order. If a top adds $k$ new degree-$(d-1)$ divisors, it adds at most

```math
 \binom{k+1}{2}
```

new degree-$(d-2)$ divisors. Indeed a new divisor two steps down can only be reached by deleting two variables, with repetition allowed, from among the $k$ choices giving new immediate divisors. Deleting even one of the other variables would place it under an earlier top. Equality requires that each of the $k$ variables have exponent at least two and that all these two-step divisors be new.

The three values of $k$ sum to six. An order with $(2,2,2)$ is impossible, since $3\cdot3<10$. When the three counts form a permutation of $(3,2,1)$, equality is required at every step, since $6+3+1=10$. There is at least one top using all three variables, called a full top, since otherwise the second layer down has size at most nine.

**Three full tops.** Their nine immediate divisors counted with multiplicities yield only six distinct ones. Thus every pair shares one, and the three shared divisors are distinct. The tops must be $M/x,M/y,M/z$ for a degree-$(d+1)$ monomial $M$. Indeed write the first two as $Lx,Ly$. Their shared divisor is $L$. The third must be divisible by divisors $Lx/u,Ly/v$ other than $L$, with $u\ne x,v\ne y$. To have a common multiple of degree $d$ these two distinct degree-$(d-1)$ monomials must differ by one transfer. This forces $u=v=z$, giving the assertion. The ten divisors at degree $d-2$ would then require all ten ways of deleting three variables from $M$. Every exponent of $M$ is therefore at least three. But then all ten cubics occur, contrary to $h_3=9$.

**Two full tops.** If the third top uses two variables, the loss of two among the eight immediate divisors requires it to be adjacent to at least one full top. Processing it first and an adjacent full top second gives $(2,2,2)$, impossible. Otherwise the third is a pure power. It cannot be adjacent to a full top, so the two full tops are adjacent. Processing either of these first, then the other, then the pure power gives $(3,2,1)$. Both full tops have all exponents at least two.

Only one cubic is missing. A full top with all exponents at least two contains all the mixed cubics, so the missing one is a pure cube, say $x^3$. Both full tops have $x$-exponent exactly two. Thus they are

```math
 x^2y^p z^{q+1},\qquad x^2y^{p+1} z^q,
 \qquad p,q\ge2,\quad p+q=d-3.
```

At degree $d-3$ the first contributes at most nine, since deleting three copies of $x$ is impossible. The second contributes at most three, since a new divisor keeps all its $y$ factors and can lose at most two $x$ factors. The pure power contributes at most one. Equality is necessary throughout to reach 13, so both $p$ and $q$ are at least three, using either order for the first two tops. Consequently these tops cover every quintic of $x$-exponent at most two except possibly $y^5,z^5$. Indeed a quintic cannot exceed both the $y$-exponent $p$ and the $z$-exponent $q$, and both available maxima $p+1,q+1$ are at least four. The pure power supplies at least one of the possible exceptions. This gives at least 14 quintics, contradicting $h_5=13$.

## One full top

The other tops use either two variables each, or two variables and one variable, since six immediate divisors are required. In the first case exactly one adjacency occurs. It must be between the two nonfull tops, since starting with a nonfull top followed by an adjacent full one would give $(2,2,2)$. In the second case there are no adjacencies.

Process the full top first and a support-two top next. This gives $(3,2,1)$. Thus the full top and every support-two top have all their positive exponents at least two. No degree-$(d-2)$ divisor of the full top can occur under either other top, by the same sharp counting bound applied to this order. To see this also for the last top, the union of the other two has at most $3+1=4$ divisors at this level, and all four are needed in addition to the six from the full top.

As before the missing cubic is $x^3$, so the full top is $U=x^2 y^p z^q$, with $p+q=d-2$ and $p,q\ge2$. The missing cubic accounts for all three missing quartics. Thus **every quartic of $x$-exponent at most two occurs**. Of the 15 quintics with this restriction exactly two are missing.

### A second top uses $x$

Two adjacent support-two tops with positive exponents at least two must use the same variables. They cannot both involve $x$, since their $x$-exponents would both be two and they would coincide. Thus the other tops in this case must be $x^2y^{d-2}$, after exchanging $y,z$ if necessary, and a pure power. This pure power is $z^d$, since $y^d$ would share $y^{d-2}$ with the second top.

The required quartics $y^3z,yz^3$ force $p,q\ge3$. Among the fifteen quintics the only possible omissions are $y^4z$ if $p=3$, and $yz^4,xz^4$ if $q=3$. Since $p+q\ge7$ and two are missing, $q=3$. Now at degree $d-3$ the three tops contribute at most nine, three and one, respectively, and the first two share $x^2y^{d-5}$. Their union has size at most twelve.

### Neither other top uses $x$

The quartics $xy^3,xz^3$ force $p,q\ge3$. If both are at least four, $U$ covers every allowed quintic except possibly $y^5,z^5$. Some other top supplies at least one of these since $d\ge9$. Hence after exchanging $y,z$ we have $p=3$ and $q=d-5\ge4$.

Take any support-two top $V=y^r z^s$. It cannot contain $y^3z^q$, which is a degree-$(d-2)$ divisor of $U$. Thus $r<3$ or $s<q$.

* If $r<3$, then $r=2$. At degree $d-3$, $U$ contributes nine and $V$ contributes at most three, with the common divisor $y^2 z^q$. The remaining top adds at most one, since it is a pure power or an adjacent two-variable top. For the latter, a new divisor must keep the full exponent on the axis that increased by one. This again gives at most twelve.
* Consequently every such $V$ has $s<q$, hence $r\ge6$. One such top exists, so $y^5,y^4z$ occur. The only quintics that can still be missing are $xy^4$ and $z^5$. Both must be absent. Thus $q=4$ and $d=9$, with no pure $z$ power among the tops. Every degree-six divisor of the other two tops is now a monomial in $y,z$ with $z$-exponent at most three. At most three are new, because $y^3z^3$ already occurs under $U$. Together with the nine from $U$ this is at most twelve.

This exhausts the possibilities and proves the theorem.
