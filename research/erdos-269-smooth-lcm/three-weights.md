# Three prime factors and three ordering weights

[Source and scope](2026-12-11-screen.md) · [Backward divisibility test](backwards.md) · [Erdős 269](https://www.erdosproblems.com/269)

## What the result proves

Fix three distinct primes $p_A,p_B,p_C$. Give their exponents **positive real weights** $A,B,C$, respectively. List the supported numbers $p_A^i p_B^j p_C^k$ by increasing $iA+jB+kC$ and let $S(A,B,C)$ sum the reciprocals of the successive running least common multiples, with repetitions. For rationally independent weights the ordering has no ties. The exact series Erdős asked about uses $A=\log p_A$, $B=\log p_B$, $C=\log p_C$.

**Theorem.** Suppose that both triples

```math
(A,B,C),\qquad (1/A,1/B,1/C)
```

are linearly independent over $\mathbb Q$ and that the subspace property below holds. Then $S(A,B,C)$ is irrational.

**Unconditional corollary.** This holds for every triple of positive real algebraic weights satisfying the two independence assumptions. For example $1,\sqrt 2,\sqrt 3$ work, as do the square roots of any three distinct primes. For the latter, a putative relation with three nonzero coefficients would make the square root of the product of two of the primes rational after isolating one term and squaring. Reciprocation just rescales each square root by a rational factor. The statement for the original logarithmic weights is **conditional**. In particular this does not solve the three-prime case of Erdős 269.

The idea is to take a difference of lattice counts along a shift that admits three different decompositions. Each decomposition leaves two strips near the coordinate axes. Three further differences remove the contribution from every strip except a single lattice point at one prescribed index. A last difference converts lower-dimensional counts to a divisibility obstruction for the original tails.

### The hypothesis and its consequences

Use the following subspace property only in dimensions $r\le6$. Let $r$ independent linear forms in $r$ variables have coefficients in the rational span of $1,A,B,C$. For each $\gamma>0$, the nonzero integer solutions of

```math
\prod_{i=1}^r |L_i(x)|\lt \|x\|_\infty^{-\gamma}
```

belong to a finite union of proper rational linear subspaces. For algebraic weights this is [Schmidt's Subspace Theorem](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf), or the elementary one-variable statement when $r=1$. We make no assertion of this property for arbitrary logarithms.

Write $N$ for a large integer parameter. Throughout, $N^{o(1)}$ in an upper bound allows a factor $O_\gamma(N^\gamma)$ for every fixed $\gamma>0$. All variables in the following estimates are integers of size $O(N)$, and fixed multiples in size bounds are harmless. Use the estimates also with permuted weights.

1. For $(x,y,z)\ne(0,0,0)$ we have

```math
|xA+yB+zC|\ge\frac{N^{-o(1)}}{(1+|x|)(1+|y|)}. \tag{1}
```

Indeed if $|xA+yB+zC|(1+|x|)(1+|y|)$ were smaller than a fixed negative power of $N$ along an infinite sequence, choose a rational subspace of least dimension containing infinitely many violations as $N\to\infty$. The form on the left is nonzero on that subspace by independence. Complete it to a basis of forms there with a subset of $x,y$. In an integer lattice basis the property applies, forcing a smaller subspace. Bounded vectors cannot give such violations. The same minimal-dimension argument will be used below.

2. If $aA,bB,cC$ are within $O(1)$ of each other and $|b|$ grows at least as a positive power of $N$, then

```math
|aA-bB|\,|cC-bB|\ge N^{-o(1)}/|b|. \tag{2}
```

Use the three forms $b,aA-bB,cC-bB$. A proper rational subspace cannot contain an infinite violating sequence since division by $b$ gives the limit $(B/A,1,B/C)$ with independent coordinates.

3. Set

```math
T=N^{0.84},\quad \lambda=N^{-0.001},\quad
\Delta=N^{-0.997},\quad J=N^{0.003}.
```

For any $N^{0.20}\le R\le O(T)$ put $\epsilon=N^{-0.02}/R$. Consider integers $a,b,c$ with $|b|\ge N^{0.99}$, $aA,bB,cC$ within $O(1)$ of one another, and either $|aA-bB|\le O(\Delta)$ or $|cC-bB|\le O(\Delta)$. Then there are **no** integers $k,y,z$ satisfying

```math
|k|\le O(J),\qquad |y|\le O(R),\qquad
|(a+k)A+yB-(c+z)C|\le O(\epsilon). \tag{3}
```

Indeed $D=kA+yB-zC$ is bounded and $z=O(R)$. Write $E$ for the selected small pair difference. Use the six forms

```math
b,\quad E,\quad aA-cC+D,\quad k,\quad y,\quad D .
```

They are independent. On an infinite sequence satisfying (3), any rational linear relation in the six variables $(a,b,c,k,y,z)$ must involve only $(k,y,z)$. This follows by dividing by $b$ since $J+R=o(|b|)$ and the first three limiting coordinates are independent. Thus a least-dimensional rational subspace supporting such a sequence has the form $\mathbb R^3\times V$. Keep the first three forms and complete the basis using a subset of $k,y,D$ on $V$. The product is bounded above by

```math
O(N\Delta\epsilon J R)=O(N^{-0.014}).
```

The subspace property in that dimension gives a contradiction. This argument covers $k,y,z$ equal to zero.

### From weighted order to an integer obstruction

For a weight $I$ write $p_I$ for its prime. At time $t$ the running LCM is $\prod_I p_I^{\lfloor t/I\rfloor}$. The [backward test](backwards.md) applies unchanged with these times, apart from its size bound. Here the count up to $t$ is $O((1+t)^3)$, and for $s>t$ the ratio of the running LCMs at $t,s$ is

```math
O\left(\exp\left(-(s-t)\sum_I(\log p_I)/I\right)\right).
```

Summing in unit shells gives $U(t)=O((1+t)^3)$ in the notation of that test. The jump equation and the denominator divisibility argument only use the primes attached to the jumps. The identity removing one coordinate holds with the new weights as well.

Use words of $m+1$ jumps where $m=\lceil5\log_2 N\rceil$. We will find a positive integer vector $w$ for the final difference and four integer shift vectors $X,U,V,Z$ for the earlier blocks. Here $U$ as a vector is unrelated to the tail function. Each vector is indexed by $A,B,C$. Define $D_s f(r)=f(r+s)-f(r)$ for an integer $s$, and put

```math
H_I(r)=\#\{(j,k)\in\mathbb Z_{\ge0}^2:jI'+kI''\lt rI\},
\qquad
P_I=D_{X_I}D_{U_I}D_{V_I}D_{Z_I}
```

where $I',I''$ are the other two weights. The target is to have $P_A H_A(n)=1$ or $-1$ and $P_I H_I(r)=0$ at all other indices with $|rI-nA|\le J$, for some $N\le n\le 3N$. We also need the jump words to agree after all the shifts. We prove both conditions below.

## The shifts

For an integer vector $s$ think of $s_A A,s_B B,s_C C$ as three nearly equal translations of time. Require their pairwise distances to be $O(\lambda)$. Every shift below has size $o(N)$.

**One simultaneous shift.** We first obtain $X$ with coordinates $O(T)$ and representations

```math
\begin{aligned}
X_A A&=u_A B+v_A C+e_A
\\ X_C C&=u_C B+v_C A+e_C
\\ X_B B&=u_B A+v_B C+e_B
\end{aligned}
```

with all coefficients $O(T)$ and all $|e_I|\le N^{-1.05}$. To see this, take four independent integers $a,u_A,u_C,u_B$ from $0$ to $\lfloor T\rfloor$. For now let $b=\lfloor aA/B\rfloor$ and $c=\lfloor aA/C\rfloor$. Sort the quadruples into boxes using the following five remainders

```math
aA\bmod B,\quad aA\bmod C,\quad
(aA-u_A B)\bmod C,\quad
(cC-u_C B)\bmod A,\quad
(bB-u_B A)\bmod C.
```

Use width $\lambda$ for the first two and $N^{-1.05}$ for the rest. There are $O(N^{3.152})$ boxes for at least $N^{3.36}$ quadruples. Subtract two from one box, taking the differences of $a,b,c$ as $X_A,X_B,X_C$. The last three remainders give exactly the required decompositions. If $X_A=0$ then $X_B=X_C=0$ and (1) applied to each two-term expression forces all coefficient differences to vanish. Thus $X_A\ne0$, and the closeness of the three times gives nonzero $X_B,X_C$. By (1), using $X_I$ and $u_I$ as the two displayed coefficients, each $|u_I|$ is at least $N^{0.21-o(1)}$.

Interchange $A,C$ if necessary so that $|u_A|\ge |u_C|$. The representation for $X_B$ can be reordered. Negate the entire vector and its representations if necessary so that $R=u_A>0$. In particular $R$ lies in the range used in (3).

**Three pair shifts.** By simultaneous pigeonholing, choose $U$ with $1\le U_B\ll (\Delta\lambda)^{-1}$, $|U_B B-U_A A|\le\Delta$ and $|U_B B-U_C C|\le\lambda$. Indeed, put the residues of consecutive multiples of $B$ modulo $A,C$ into boxes of the two indicated widths and subtract two in one box. Choose $V$ the same way with $A,C$ interchanged. By (1) the two $B$ indices are at least $N^{0.997-o(1)}$.

For $s=U,V,2U$ write $\eta_s=s_A A-s_C C$. By (3) no such $\eta_s$ can satisfy

```math
|\eta_s+kA+yB-zC|\le 2\epsilon,
\qquad |k|\le 2J/A+2,\qquad |y|\le 2R. \tag{4}
```

At most one of $U+V,2U+V$ can satisfy (4), since subtracting two such relations would contradict (3) for $U$ with larger constant factors. Double $U$ if needed so that (4) fails also for $U+V$. Its pairwise bounds may now have an extra factor of two.

Use the same pigeonhole construction for $Z$, approximating $A$ by $C$ within $\epsilon$ and by $B$ within $\lambda$. Negate $Z$ if necessary to get

```math
0\lt \rho=Z_A A-Z_C C\le\epsilon,\qquad
|Z_A|\ll(\epsilon\lambda)^{-1},\qquad
\rho\ge\epsilon N^{-0.002}.
```

The last inequality follows from (1) for two terms. Finally use boxes of both widths $\lambda$ to take a vector $w$ with all coordinates positive, $w_A\ll\lambda^{-2}$ and all three translations within $O(\lambda)$. Positivity follows for large $N$ by choosing a positive difference on the $A$ coordinate and approximating its positive time with the other two.

## Differences of lattice counts

For positive weights $D,E$ put

```math
F_{D,E}(x)=\#\{(j,k)\in\mathbb Z_{\ge0}^2:jD+kE\lt x\},
\qquad g_E(x)=\lceil x/E\rceil .
```

For a signed integer $u$ let $\sum_{h=1}^{u}{}^{\star}$ be the ordinary sum if $u>0$, zero if $u=0$, and the negative sum over $u+1\le h\le0$ if $u\lt0$. For $x\asymp N$, $u,v=O(T)$, a coordinate shift in the count gives the exact identity

```math
F_{D,E}(x+uD+vE)-F_{D,E}(x)
=\sum_{h=1}^{u}{}^{\star} g_E(x+hD)
 +\sum_{j=1}^{v}{}^{\star} g_D(x+uD+jE). \tag{5}
```

Indeed a step by $D$ adds just the row with first coordinate zero in the shifted count. The number in that row is $g_E(x+D)$, since the upper cutoff is strict and the argument is positive. Telescope and then step by $E$. The second sum counts the new rows in the other direction.

**Small errors in the simultaneous shift.** In computing $D_{X_I} H_I$ at $r$ we can apply (5) with $x=rI$, using the two other weights in the order of the representation for $X_I$. This ignores $e_I$. The error is zero unless the shifted endpoint lies within $N^{-1.05}$ of a lattice value. Thus for some integers $j,k=O(N)$,

```math
|(r+X_I)I-jI'-kI''|\le N^{-1.05}.
```

As $r$ varies with $rI\asymp N$, all the displayed signed differences are distinct by independence and separated by $N^{-2-o(1)}$ by (1). There are $O(1+N^{0.95+o(1)})$ exceptional indices $r$. Applying any of the remaining finite differences uses only a bounded number of translates of these exceptional sets.

**Pair differences on the strips.** If a shift $s$ satisfies $s_I I=s_E E+\delta$, then its action on a term $g_E(x+t)$ in a strip for label $I$ is

```math
s_E+g_E(x+t+\delta)-g_E(x+t).
```

Any further difference kills the constant. In particular, in the $A$ count use $U$ on the second strip in (5), whose denominator is $B$. In the $C$ count use $V$ on its second strip, also with denominator $B$. In the $B$ count the denominators are $A$ and $C$, so use $U$ or $V$ as appropriate. Each time $|\delta|\le2\Delta$. For any fixed term and any given further translation, a nonconstant contribution requires $rI$ in an interval of length $O(\Delta)$ modulo the denominator. The points for $O(N)$ possible $r$ are separated modulo that denominator by $N^{-1-o(1)}$ by (1). Summing over $O(T)$ terms gives at most

```math
O\left(T(1+\Delta N^{1+o(1)})\right)=O(N^{0.843+o(1)})
```

exceptional $r$ for these strips.

We work at all indices $|rI-nA|\le J$ for a future choice of $n\in[N,3N]$. Each exceptional index above invalidates $O(J)$ choices of $n$. All errors considered so far therefore cost at most $N^{0.953+o(1)}$ choices of $n$.

**The two remaining strips.** These are the first strip at label $A$ and the first strip at label $C$. Use $Z$ on both, then $U,V$ on the resulting functions. Up to signs, for each $`s\in\{0,U,V,U+V\}`$ the possible nonconstant terms are

```math
\begin{aligned}
&g_C((r+s_A)A+hB+\rho)-g_C((r+s_A)A+hB),
&&1\le h\le R,
\\ &g_A((r+s_C)C+jB-\rho)-g_A((r+s_C)C+jB),
&&j\text{ in the signed sum for }u_C .
\end{aligned} \tag{6}
```

All indices in the second line satisfy $|j|\le R$. The two signs of $\rho$ come from interchanging the two weights. A nonzero difference in (6) has magnitude one.

## Isolating a single term

We seek $h\in[1,R]$, $n\in[N,3N]$ and an integer $l$ with

```math
nA+hB=lC-\theta,\qquad \rho/4\lt\theta\lt 3\rho/4. \tag{7}
```

This makes the first line of (6) equal to one for $r=n$, $s=0$, at that $h$. No other term of the first line can occur in $|rA-nA|\le J$. Indeed subtract (7) from any other hit. For $s\ne0$ the result contradicts (4). For $s=0$ it gives a nonzero combination of $A,B,C$ with coefficients on $A,B$ of size $O(J),O(R)$ and absolute value at most $2\epsilon$. This contradicts (1) since $J R\epsilon=N^{-0.017}$. In particular each successful $n$ corresponds to only one $h$.

To rule out the second line of (6), write $d_h=\lfloor hB/C\rfloor$. If $|rC-nA|\le J$, (7) gives $r=l-d_h+e$ for an integer $e=O(J)$. Since $lC=nA+hB+\theta$, a hit in that line requires

```math
\mathrm{dist}((-d_h+e+s_C)C+(h+j)B,A\mathbb Z)\le 2\rho . \tag{8}
```

For each $e,s$, the residues indexed by the distinct pairs $(d_h,h+j)$ are separated modulo $A$ by at least $N^{-o(1)}/R^2$ by (1). Each pair has only $O(1)$ preimages since $d_h$ fixes $h$ to a bounded interval. Remove all $h$ for which (8) is possible. The number removed is at most

```math
O\left(J(1+R^2 \rho N^{o(1)})\right)=o(R).
```

### Matching the orders of the prime powers

We use blocks starting with the event at $(n-1)A$. All subset sums of $X,U,V,Z,w$ give time translations whose coordinates differ by at most $K\lambda$, for an absolute constant $K$ independent of $N$. During an interval of radius $L=K_1\log N$ about $nA$, exclude pairs of differently labelled events at distance at most $2K\lambda$. Take $K_1$ sufficiently large that even the jumps of label $A$ alone cover the required $m+1$ events with extra room at both ends. Translating each label by its own integer number of steps now gives the same word in every block. No outside event can enter the word since relative displacements are $O(\lambda)$ and all translated indices are positive.

For the $A,C$ pairs, by (7) we need only remove those $h$ with $kA-hB$ within $O(\lambda)$ of a multiple of $C$ for some $|k|\le O(L)$. The residues of $hB$ are separated by $N^{-o(1)}/R$ modulo $C$ by (1). This costs $O(L(1+\lambda R N^{o(1)}))=o(R)$ further values of $h$.

For each remaining $h$, first choose $n_0\in[N,2N]$ satisfying (7) with the narrower range $2\rho/5\lt\theta\lt3\rho/5$. There are at least $N^{1-o(1)}\rho$ such choices. Indeed, Dirichlet approximation gives a reduced fraction $p/q$ with $1\le q\le N$ and $|A/C-p/q|\le1/(qN)$. By (1) we have $q\ge N^{1-o(1)}$. In a block of length $q$ the residues of multiples of $A/C$ are within $1/N$ of a translated grid of mesh $1/q$, after matching terms with the rational progression. Since $N\rho\ge N^{0.138-o(1)}$ the claimed lower bound follows.

We can move each $n_0$ to meet the remaining order restrictions without losing (7). Put $M=\lceil(\log N)^4\rceil$. By pigeonholing take $1\le v\ll M/\rho$ with $\mathrm{dist}(vA,C\mathbb Z)\le \rho/(20M)$. Thus $Mv=o(N)$ and every $n=n_0+t v$ with $0\le t\le M$ satisfies (7). The residues of these $nA$ modulo $B$ are separated by at least $N^{-o(1)}$. To see this apply (2), with the central weight $A$, to the difference $t'vA$ for $1\le t'\le M$. Its distance to $C\mathbb Z$ is at most $\rho/20$, and $t'v\ll M^2/\rho$. This index grows at least as a positive power of $N$ by (1). The asserted separation follows.

For this fixed $h$ the $A$ events near $nA$ have offsets $kA$ and the $C$ events have offsets $hB+jC+O(\rho)$ by (7). Only $O(L)$ offsets of each kind can lie in the window. To avoid a collision with $B$ it therefore suffices to avoid $O(L)$ intervals for $nA\bmod B$ of lengths $O(\lambda+\rho)$. By the separation just proved, each eliminates at most one $t$. At least one $t$ works. Any selected $n$ has at most $M+1$ possible preimages $n_0$.

In total we have at least $RN^{1-o(1)}\rho\ge N^{0.978-o(1)}$ distinct choices of $n$. This exceeds the $N^{0.953+o(1)}$ excluded by the errors in (5) and the pair differences. For a remaining $n$ we have the required pattern of values of $P_I H_I$ and the same word in all blocks.

## The contradiction

Pair each block translated by a subset sum of $X,U,V,Z$ with the one translated further by $w$. Give the pairs the signs from expanding the four differences, positive for the full subset. The first label is $A$ with exponent $n-1$ in the base block. In the [coordinate removal identity](backwards.md) the occurrence numbered zero of this label uses the value $P_A H_A(n)$ exactly once. Every other term is zero, since all the indices used in the identity lie within $O(\log N+\lambda^{-2})=o(J)$ in time of $nA$. The weighted initial count is therefore a unit modulo $p_A$ and the remaining weighted counts vanish.

All initial times tend to infinity, the sum of absolute weights is at most $32$, the terminal times are $O(N)$, and $Q\ge2^m\ge N^5$. The backward divisibility test contradicts any fixed rational denominator. This proves the theorem.
