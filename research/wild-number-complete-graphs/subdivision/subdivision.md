# An upper bound from successive subdivisions

Use the [frame and closure conventions](README.md) at order $n$, with $k=(n-1)/2$, $W=nk$ and $t=(n-h)/3$. The certificate is a fixed positive combination of elementary inequalities and squared norms, with arbitrary multiples of identities. This page specifies those inequalities, the basis for the squared norms and the evaluation of the resulting unconditional expectations.

## Witnesses

For each nonempty proper $A\subset Y$ whose size and complementary size are each at least three and congruent to 0 or 1 modulo three, with at most one of them congruent to 1, let $U_A$ count pairs consisting of a colour and a subcollection of exterior triples for which $A$ together with that subcollection is closed. This includes the empty subcollection. Put $B_A=[U_A\gt0]$. Both functions are invariant under complement in $Y$ by complementing the subcollection. For arguments larger than $h/2$ use their complements. For example at $h=10$ the representative sizes are 3 and 4, while at $h=12$ they are 3 and 6. Separately let $C_j$ count closed unions of $j$ exterior triples with their colours, for $1\le j\le t$.

A frame passes precisely when all $C_j$ vanish. Write $E_h$ for its indicator and use the unnormalized expectation $[F]_h=\mathbb E(E_h F)$, so $[1]_h=P_h$. On a passing frame each colour contributes at most once to $U_A$. Two different witnesses in that colour would have nonempty symmetric difference on the exterior triples, closed because a symmetric difference of unions of matching edges is again such a union. Thus $0\le U_A\le n$ there.

The following are the linear relations in [the level calculation](levels.py). Individual arguments of a given size are uniform. Products with two arguments use uniform ordered sets of their specified sizes and intersection. All averages include the random frame.

### Within one level

For any $A$, the functions $B_A$, $1-B_A$ and $U_A-B_A$ are nonnegative. Use their passing expectations and those of products with the corresponding functions at $D$. We have $B_A^2=B_A$ and $U_A B_A=U_A$. The integer $U_A$ also gives

```math
[U_A^2-U_A]_h\le\mathbb E(U_A^2-U_A),\qquad
[U_A U_D]_h\le\mathbb E(U_A U_D).
```

Splitting a passing frame into two blocks $A,Y\setminus A$ fails precisely for $B_A=1$, since any new obstruction has to separate those blocks. Thus for a triple $A$ at the lowest level $h_0$ we have $`[B_A]_{h_0}=P_{h_0}-p`$. Here $h_0=6$ for $n=45$ and $h_0=7$ in the other cases.

For $n=45$ we use three further inequalities. At level 9 take a uniformly random partition of $Y$ into three triples. Write $b=[B_A]_9$ and $f=[B_A B_D]_9$ for two distinct parts. A passing frame gives a passing final partition precisely when none of the three parts has a witness. Indeed every nontrivial cut of the three parts isolates one part on some side. The mass of this event is $p$ by symmetry. Therefore

```math
3b-2f-P_9+p\ge0,\qquad P_9-3b+3f\ge0,\qquad 3f-6b+3P_9\ge0 .
```

For a passing frame with $s$ hits, the contributions to $b$ and $f$ after averaging the order are $s/3$ and $\binom{s}{2}/3$. Substitution for $s=0,1,2,3$ verifies all three inequalities.

### From a level to the next smaller one

Choose a uniform triple $T$ of $Y$ and make it exterior. The child frame with distinguished set $Y'=Y\setminus T$ is uniform. Its passing indicator is exactly $E_h(1-B_T)$, since merging blocks preserves passage. For every proper nonempty eligible $A\subset Y'$ the number of child witnesses is

```math
V_A=U_A+U_{A\cup T},
```

by splitting the subcollections according to whether they contain $T$. On this coupling we therefore have

```math
\begin{aligned}
P_{h-3}&=P_h-[B_T]_h,
\\ {}[U'_A]_{h-3}&=[V_A]_h-[B_T V_A]_h,
\\ {}[U'_A U'_D]_{h-3}&\le [V_A V_D]_h .
\end{aligned}
```

Primes denote child functions. In taking averages, arguments in $Y'$ are uniform with the given intersection. Each term on expansion in the parent is uniform at the resulting intersection by permutation symmetry. For example, adding $T$ to both arguments increases the intersection by three. Complementing an argument of size $a$ against one of size $d$ replaces their intersection $i$ by $d-i$.

The three bits $B_T,B_A,B_{A\cup T}$ have known first and pair moments on passing parents. We also know the mass of the atom $000$, namely $`P_{h-3}-[B'_A]_{h-3}`$. Thus all atom masses are linear in our variables. If $u,v,w$ are the three first moments, and $m_{12},m_{13},m_{23}$ their pair moments, the mass of $111$ is

```math
x=P_h-\Pr(E_h=1,000)-u-v-w+m_{12}+m_{13}+m_{23}.
```

Use $x\ge0$, the three inequalities of the form $m_{12}-x\ge0$, and the three of the form $u-m_{12}-m_{13}+x\ge0$.

## Squared norms

We give the projection formula explicitly. On functions of $a$-subsets of an $h$-set use the uniform inner product. For $j\le a$ let $L_{j,a}$ lift by averaging over the $j$-subsets inside the argument. Its adjoint $D_{a,j}$ averages over supersets of size $a$. Successive averages compose. Let $\mathcal H_j$ be the kernel of $D_{j,j-1}$ and take $\mathcal H_0$ to be the constants. For a function $F$ on $a$-subsets write $F_r$ for the orthogonal projection of $D_{a,r} F$ onto $\mathcal H_r$.

For $f\in\mathcal H_j$ and $s\gt j$,

```math
D_{s,s-1}L_{j,s}f
=\frac{(s-j)(h-s+1-j)}{s(h-s+1)} L_{j,s-1}f .
```

Indeed, extend a fixed $(s-1)$-set by one point. The old $j$-subsets retain their sum. For each old $(j-1)$-subset, the sum of $f$ over extensions outside equals minus its sum over extensions inside. The latter contributions count each old $j$-subset $j$ times. Dividing by the numbers of choices gives the displayed coefficient. For $j=0$ both sides preserve constants. Iteration gives

```math
D_{a,j}L_{j,a} f=\rho(h,a,j) f,\qquad
\rho(h,a,j)=\frac{\binom{h-a}j}{\binom aj\binom{h-j}j}.
```

Through $a\le h/2$ the spaces $L_{j,a}\mathcal H_j$ are orthogonal and span. This follows by induction since the adjoint of a one-step lift has kernel $\mathcal H_a$, and lowering a lifted harmonic function preserves its degree up to a scalar until it vanishes. For $a=h/2$ complementing the argument acts on degree $j$ by $(-1)^j$. Indeed, expand the indicator of disjointness from the argument by inclusion-exclusion over subsets of a $j$-set and sum against $f$. The sums for all smaller prescribed subsets vanish by successive lowering. Thus complement-invariant functions at the middle size have zero odd degrees.

Take functions $F,G$ on $a$- and $b$-subsets. Let $M_i$ be the average of $F(A)G(D)$ given intersection $i$, with any additional nonnegative frame weight. Planting a common uniform $r$-subset then choosing the two sets independently over it gives the averaged inner product of $D_{a,r}F,D_{b,r}G$. It is

```math
K_r=\sum_{i=r}^{\min(a,b)}
\frac{\binom{a-r}{i-r}\binom{h-a}{b-i}}{\binom{h-r}{b-r}} M_i.
```

Writing $H_r$ for the averaged inner product of $F_r,G_r$ gives the triangular rule

```math
H_r=K_r-\sum_{j=0}^{r-1}\frac{H_j}{\rho(h,r,j)} .
```

In fact the degree $j$ component of $D_{a,r}F$ is $L_{j,r}F_j/\rho(h,r,j)$ by adjointness and the norm formula. Its inner product with the corresponding component for $G$ is therefore the claimed contribution. This triangular rule and its inverse express the Gram entries and intersection moments in terms of each other. The first transformation from $M$ to $K$ has positive diagonal.

### Three Gram inequalities

For a fixed $r$ use functions at all eligible sizes at least $r$, omitting middle sizes for odd $r$. At degree zero also include the constant one.

1. **Inside.** On passing frames use the Gram matrix for the projections of all $B$ and $U$ functions. Its entries are the variables of the calculation. In particular the constant entry is $P_h$.
2. **Outside.** On failing frames use the Gram matrix for the $U$ functions. At degree zero append each scalar $C_j$. Compute the entries as unconditional moments minus passing moments. Each passing entry involving a $C_j$ is zero.
3. **Between levels.** Take $V_A$ on the child ground set $Y'$, weighted by $E_h$. Subtract the child's passing Gram matrix for $U'$ at the same degree. The difference is the Gram matrix on the event that the parent passes and the child fails, because $V_A=U'_A$. For its first term use the intersection moments of $V$ expanded in the parent, then project on the $(h-3)$-set. Include the constant in both matrices at degree zero.

Each matrix is positive semidefinite, being an average of Gram matrices with nonnegative weights. Every inside variable has absolute value at most $n^2$. Conditional averaging and orthogonal projection are contractions in the normalized norm, and the original functions on passing frames are bounded by $n$. Apply Cauchy–Schwarz.

## Evaluating the unconditional moments

The [pair calculation](pairs.py) uses only one matching at a time or the alternating cycles of two different matchings. For a fixed hub argument of size $a$, witnesses using exactly $j$ exterior triples have mean

```math
n\binom tj\frac{\binom{k}{\lfloor(a+3j)/2\rfloor}}{\binom{n}{a+3j}} .
```

Take $a=0$ and $j\ge1$ for $C_j$. For $U$ sum across $0\le j\le t$.

For two arguments of sizes $a,b$ with intersection $i$, classify points by membership in both, first only, second only or neither. The hub cells have sizes $r=(i,a-i,b-i,h-a-b+i)$. If the two witnesses use $j,l$ exterior triples, sharing $x$ of them, put

```math
w=(x,j-x,l-x,t-j-l+x),\qquad v=r+3w,\qquad
F(d)=\frac{(3d)!}{6^d d!}.
```

Use all nonnegative possibilities. For each ordered pair of ordinary closed sides with cell sizes $v$, its weight is

```math
\frac{\prod_{\nu=1}^4\binom{v_\nu}{r_\nu}F(w_\nu)}
{\binom{n}h F(t)\bigl(h!/\prod_{\nu=1}^4 r_\nu!\bigr)}.
```

The numerator selects the hub points within each cell and partitions the remainder into triples. This determines the two subcollections uniquely. The denominator counts frames with the ordered pair of arguments. Thus these weights count the required product including all choices of labels.

* **Same colour.** For a fixed matching exactly one ordinary cell must have odd size. It contains the root mate. The count is then $k!/\prod_\nu\lfloor v_\nu/2\rfloor!$, and zero otherwise.
* **Different colours.** Their union is a disjoint union of alternating even cycles. List the half-length of the cycle through $z$ first, then the remaining half-lengths in nondecreasing order. Each is at least two and the sum is $k+1$. On each cycle mark the edges of the first colour by bits selecting a union of its edges. Let $s$ count ones, $d$ count cyclic adjacencies of two ones, and $\alpha,\beta$ be the bits incident to $z$ and its second-colour mate, respectively. The ordinary first size is $2s-\alpha$. Among the $k$ ordinary edges of the second colour the counts of edges inside, crossing and outside the first side are

```math
d-[\alpha+\beta=2],\qquad 2(s-d)-[\alpha+\beta=1],\qquad
k+1-2s+d-[\alpha+\beta=0].
```

Indeed, each second edge corresponds to two consecutive bits. Subtract its root edge in the indicated class. For a second side of ordinary size $b'$ choose $\lfloor b'/2\rfloor$ ordinary edges. If $x'$ are inside and $y'$ cross, the ordinary intersection is $2x'+y'+(b'\bmod2)\beta$. Multiply the binomial counts in the three classes. The [pinned bit-string recurrence](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/joint_transfers.py) counts the choices for the first colour, retaining the first two bits on the root cycle. Closing a cycle adds the adjacency from its last bit to its first. Each type accounts for $2^{k+1}$ first selections.

## From the certificate to the bound

The [four data files](audit.md#certificates) store integer numerators with common denominator $10^{14}$. In [the implementation](levels.py), `eq` adds a signed multiple of an identity with right side zero, `ge` a nonnegative multiple of a nonnegative expression, and `gram` adds $v^\top Mv$ for each supplied vector $v$ and corresponding Gram matrix $M$. Both occurrences of a vector use the denominator. Lists are consumed in the order generated by the displayed constructions as implemented in `Level` and `connect`. The checker verifies signs, block names and dimensions and complete use of the lists.

Start with $P_{h_{\max}}$ for the top size $h_{\max}$ on the [theorem page](README.md) and add these terms. The result is at least $P_{h_{\max}}$. Its terms are a multiple of $p$, a linear form in the inside variables and a linear form in unconditional moments including a constant. Bound the inside terms by $n^2$ times the sum of absolute residual coefficients. Call this allowance $\epsilon$. No coefficient is discarded because it looks small.

Group the last linear form over the $n(n-1)$ ordered pairs of different colours. For a cycle type $c$ let $Q(c)$ include the constant, first moments, $n$ times the same-colour contribution and $n(n-1)$ times the contribution for type $c$. The desired value is the average of $Q$ over ordered pairs. Write $Q_1,Q_0$ for the maxima over types with and without a root four-cycle respectively.

A pair of colours has such a four-cycle precisely when both close a common triple. Their common triple is then unique. Consequently the fraction with a root four-cycle is at most

```math
\frac{\sum_{S\in H}\binom{g(S)}2}{W}
\le \frac{3(W-m)}{2W},
```

using $\binom g2\le3(g-1)/2$ for $1\le g\le3$. Therefore we may use

```math
U_m=Q_0+\frac{3(W-m)}{2W}\max(0,Q_1-Q_0)+\epsilon.
```

The [replay](audit.md) evaluates every type, the residual allowance and the coefficient of $p$ exactly for each order. This proves the upper bound used in the [comparison](README.md#comparison).
