# A PS ear-decomposable complex whose h-vector is not a pure O-sequence

OpenAI Codex and Cinna Davis

**Theorem.** A PS ear-decomposable complex with just two ears after its initial sphere can have an h-vector that is not a pure O-sequence. This disproves [Conjecture 10 of Klee and Nugent, page 6](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v27i3p17/pdf/#page=6). It leaves [Stanley's question about matroids](https://github.com/1337isnot1337/solved-conjectures/issues/336) open.

## The complex

Write $\Delta U$ for the simplex on $U$ and $\partial U$ for its boundary. Use seven disjoint blocks of vertices with sizes

```math
(a,b,y,z,f,e,g)=(|A|,|B_0|,|Y|,|Z|,|F|,|E|,|G|)
 =2(1,4,16,64,256,1024,4096).
```

Let $n$ be the total size and put $r=n-3$. In expressions for sets, juxtaposition denotes disjoint union. Define

```math
 B=B_0 Y E,\qquad C=Z F G,\qquad C_0=Z F,\qquad
 X=Y E G,\qquad T=E F G.
```

Use the following sphere and then two balls, taking joins on the displayed blocks.

```math
\begin{aligned}
 S &= \partial A \ast \partial B \ast \partial C,
 \\ D_1 &= \Delta A \ast \partial B_0 \ast \partial C_0 \ast \partial X,
 \\ D_2 &= \Delta (A B_0) \ast \partial Y \ast \partial Z \ast \partial T.
\end{aligned}
```

Each row partitions the ground set into blocks with precisely three boundary factors, so each has dimension $r-1$. The boundary of $D_1$ lies in $S$ since its faces miss a vertex each of $A,B_0,C_0$. Each other face contains $A$ and is new. Each face on the boundary of $D_2$ misses a vertex of $Y$ and one of $Z$. Thus it misses vertices of $B,X,C,C_0$. If it misses a vertex of $A$ it belongs to $S$. Otherwise it misses a vertex of $B_0$ and belongs to $D_1$. Every other face of $D_2$ contains both $A$ and $B_0$ and is new. These are exactly the PS ear attachment conditions.

This complex is not a matroid. The sets $C$ and $AC_0$ are minimal nonfaces. For $C$ every one-vertex deletion belongs to $S$. For $AC_0$ deleting any vertex of $A$ gives a face of $S$ and deleting any vertex of $C_0$ gives a face of $D_1$. Yet deleting a vertex of $Z$ from their union gives a face of $D_1$, violating circuit elimination.

Let $[j]=1+t+\cdots+t^{j-1}$. In the defining sum for the h-polynomial, each face $I$ contributes $t^{|I|}(1-t)^{r-|I|}$. A boundary factor on $j$ vertices therefore contributes $[j]$. Each new face in an ear must contain its full simplex factor. Consequently

```math
 H(t)=[a][|B|][|C|]+t^a[b][|C_0|][|X|]
                +t^{a+b}[y][z][|T|].
```

Its degree is $r$ and both $h_1$ and $h_r$ equal three. With $R(s)=(1-s)^3s^r H(1/s)$, reversing removes each shift, and multiplying replaces each bracket of size $j$ by $1-s^j$. Hence

```math
 R(s)=3-\sum_{U\in\mathcal L}s^{|U|}+\sum_{U\in\mathcal P}s^{|U|}-s^n
```

where

```math
\begin{aligned}
 \mathcal L&=(A,B,C,B_0,C_0,X,Y,Z,T),
 \\ \mathcal P&=(AB,AC,B_0 C_0,B_0 X,YZ,YT,ZT).
\end{aligned}
```

Indeed the terms indexed by $BC$ and $C_0 X$ cancel the negative terms of degrees $n-a$ and $n-a-b$. Every set in the two lists is nonempty, proper and distinct. Its size determines it by base four. In particular all nine negative terms indexed by $\mathcal L$ survive.

## A necessary condition for three variables

The condition below also follows by reversing the duration identity and using the coordinate chains in [Isometría de las masas, §§2–3, in Alan Daitch's project](https://github.com/alandaitch/stanley-corank3/blob/7180bc70d8f8d7de1ad67f078a8c2a49a1362b8e/avances-2026-12-07/dos-pesos-mixtos/ISOMETRIA_MASAS.md). Here is a direct proof by a sweep through the boxes.

A pure monomial order ideal with h-polynomial $H$ would have exactly three active variables and exactly three maximal monomials, each of degree $r$. A maximal monomial with exponents $(u-1,v-1,w-1)$ gives the integer box $[0,u)\times[0,v)\times[0,w)$ of its divisors in exponent coordinates. Call $(u,v,w)$ its corner. Each corner has positive coordinates of sum $n$.

We prove a condition for any $m$ distinct such corners of sum $n$, writing $H$ for the degree enumerator of their union of boxes. For each corner $P$ and axis $j$ one can choose either no parent or a parent corner $Q$ with

```math
 Q_j\lt P_j,\qquad Q_i\ge P_i\quad (i\ne j).
```

Write $d(P,j)=P_j-Q_j$ if a parent is chosen, or $P_j$ otherwise. Then

```math
 (1-s)^3s^{n-3}H(1/s)
 = m-\sum_{P,j}s^{d(P,j)} + W(s)-s^n
```

for a polynomial $W$ with nonnegative integer coefficients.

To see this, insert the corners in order of nonincreasing $w$, breaking ties arbitrarily. Keep the coordinatewise maximal projections $(u,v)$ of the earlier corners in a list with $u$ strictly increasing and $v$ strictly decreasing. The next projection $(u,v)$ cannot be weakly dominated by any earlier projection, by equality of the three-coordinate sums and distinctness of the corners. It removes a consecutive sublist $(u_i,v_i)$ for $1\le i\le k$, namely those weakly dominated by it. The surviving predecessor has first coordinate $u_0$, or put $u_0=0$ when absent. The surviving successor has second coordinate $v_{k+1}$, or put $v_{k+1}=0$ when absent. Set $u_{k+1}=u$.

Earlier boxes extend through height $w$. Thus the new cells have third coordinate in $[0,w)$ and first two coordinates in the disjoint strips

```math
 [u_i,u_{i+1})\times [v_{i+1},v),\qquad 0\le i\le k .
```

Equalities at endpoints can give empty strips. Reverse with respect to degree $u+v+w-3$ and multiply by $(1-s)^3$. The contribution is

```math
 (1-s^w)\sum_{i=0}^k
 (s^{u-u_{i+1}}-s^{u-u_i})(1-s^{v-v_{i+1}})
 =
 (1-s^w)\left(
 1-s^{u-u_0}-s^{v-v_{k+1}}
 -\sum_{i=1}^k s^{u+v-u_i-v_i}
 +\sum_{i=0}^k s^{u+v-u_i-v_{i+1}}\right).
```

The two single differences give the first two parents, the surviving predecessor and successor when present. They have the required inequalities, since the predecessor has second coordinate strictly larger than $v$ and the successor first coordinate strictly larger than $u$. Both were inserted at least as high as $w$. For each removed corner of height $w_i$ we have $u+v-u_i-v_i=w_i-w\gt 0$. Its two contributions $-s^{w_i-w}+s^{w_i}$ replace its earlier $-s^{w_i}$ by $-s^{w_i-w}$, giving that corner the current corner as third parent. Corners never removed retain their original $-s^{w_i}$.

For each gap between consecutive list entries assign $s^{n-u_{\rm left}-v_{\rm right}}$, using zero for a missing neighbor at either end. The empty list has a single gap $s^n$. The remaining terms with a factor $s^w$ in the expansion add the two new gaps and subtract all the old gaps from predecessor through successor. This telescopes to the final sum of gap terms minus $s^n$. The remaining sums $\sum_{i=0}^k s^{u+v-u_i-v_{i+1}}$ and the final gap terms supply $W$. This proves the condition, including coordinate ties.

## Contradiction

There are exactly nine available negative terms from the differences, so the nine surviving negative terms in the calculated numerator force a bijection from corner-axis pairs to $\mathcal L$. Call the assigned set the pair's own label. Each coordinate is the sum of its own label size and the sizes along its chain of parents on that axis. Each chain terminates by strict decrease. For any fixed corner the three chains involve distinct labels, since they run on distinct axes and the assignment is bijective.

The resulting subset of $\mathcal L$ has sizes summing to $n$. No basic block occurs in more than three labels, so after division by two there are no carries in base four. The subset must cover each block exactly once. There are just three such covers,

```math
 \{A,B,C\},\qquad \{A,B_0,C_0,X\},\qquad
 \{A,B_0,Y,Z,T\}.
```

Indeed $A$ is forced. If $B$ is used then $G$ forces $C$. Otherwise $B_0$ is forced, and $E$ requires $X$ or $T$. With $X$ the remaining $F$ forces $C_0$. With $T$ the remaining $Y,Z$ must be taken separately.

Each cover must occur, since each has a label unique to it and every label is owned. Denote the corresponding corners by $P_0,P_1,P_2$. The first owns $A,B,C$ and inherits nothing. Thus the second owns $B_0,C_0,X$ and inherits $A$. The third owns $Y,Z,T$ and inherits $A,B_0$.

Permute axes so that $P_0=(a,|B|,|C|)$. In $P_1$ the first parent is $P_0$, so the other coordinates are bounded by $|B|,|C|$. Now $|X|$ exceeds both since $g\gt b$ and $y+e\gt z+f$. Therefore $X$ is the first-axis label of $P_1$. The label $B_0$ is on another axis.

In $P_2$ the first parent must again be $P_0$ since going through $P_1$ on that axis would inherit $X$. Its second and third coordinates are thus bounded by $|B|,|C|$. On the axis of $B_0$ its parent is $P_1$, so its first coordinate is at most $a+|X|$. After removing the inherited $a$, every own label of $P_2$ has size at most $|X|$. But $|T|-|X|=f-y\gt0$. This contradiction excludes every pure realization.
