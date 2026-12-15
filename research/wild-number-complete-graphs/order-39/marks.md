# Pricing one and two marked triples

This gives the upper estimate in the [order-39 proof](README.md). It applies whether or not a winning partition exists. Fix a one-factorization and the root. Write $U^c$ for the part of $U$ contributed by colour $c$. For a nine-point frame let $X_{cd}$ be the bilinear energy of $U^c,U^d$, with the kernel $4(l-1)$ at intersection $l$. In particular $X=\sum_{c,d} X_{cd}$ is nonnegative, although an individual summand can be negative.

## A two-mark inequality

For each ordered pair of colours let $K_0$, $k_T$ and $K_{TD}$ be the means of $X_{cd}$ on a uniform frame with zero, one or two specified exterior triples. In the last case the triples $T,D$ are disjoint. These means do not include the pass indicator.

If the frame has $b$ distinct closed exterior triples then its pass indicator is at most $1-b+\binom b2$. For two positive multiplicities $i,j$, the mean of $i/j$ and $j/i$ is at least one. We can therefore upper bound $\binom b2$ by half the sum of $g(D)/g(T)$ over ordered distinct closed exterior triples. Multiply the resulting inequality by $X$ **before** expanding the colour sum. Each specified triple occurs with probability $10/N$ and each ordered disjoint pair with probability $90/(N\cdot7140)$, since $\binom{36}3=7140$.

Consequently $\mathcal E$ is at most the sum over ordered colour pairs of

```math
K_0+\frac{10}{N}\sum_{T:g(T)>0}
\left(-k_T+\frac{9}{2\cdot7140\,g(T)}
   \sum_{D\cap T=\varnothing} g(D)K_{TD}\right).
\tag{1}
```

Every coefficient on a two-mark mean is nonnegative. We may round these means and $K_0$ up and the one-mark means down, also for negative summands.

## Counting the three kernels

Write $s=0,1,2$ for the number of marks and $n=39-3s$ for the number of free ordinary vertices. For each of the two colour matchings choose independently the edges on the selected side of its cut. An edge carries one bit shared by its two ends. Each marked triple must have a constant bit for each colour, as it is a whole exterior block. The root bits are unrestricted. This exactly implements adjoining the root according to parity, since a union of matching edges always has even size.

Give a free vertex with bits $i,j$ the variable $Z_{ij}$. Let $P(Z)$ be the sum of the products of these variables over the allowed bit assignments. Evaluate $P$ by the following linear functional on monomials. Write $v$ for the vector of exponents in order $00,01,10,11$ and let

```math
r_l=(3+l,3-l,3-l,l),\quad
p_l=\frac{\binom3l\binom6{3-l}}{84},\quad
j_i=(v_i-(r_l)_i)/3 .
```

The functional is

```math
\Phi(Z^v)=\sum_{l=0}^3
 4(l-1)p_l\,
 \frac{(10-s)!\prod_i v_i!}{n!\prod_i j_i!},
\tag{2}
```

omitting summands unless all $j_i$ are nonnegative integers. Indeed the two hub triples at intersection $l$ prescribe exactly the four hub cell sizes $r_l$. In the remaining $10-s$ ordered exterior positions choose $j_i$ slots for cell $i$. A uniform ordering of the $n$ free vertices realizes the prescribed cells with probability $\prod_i v_i!/n!$. This counts all witness pairs once. Thus $\Phi(P)$ gives the required conditional mean, including its sign.

### Equal colours

For $c=d$, the two cuts still have independent bits. Contract the edges of that matching and the marked triples. A connected component with $a$ free vertices contributes $\sum_{i,j} Z_{ij}^a$, including a factor four if $a=0$. [diagonal.py](diagonal.py) multiplies these polynomials and applies (2).

For each fixed $T$, relative to a single matching there are four possible types, distinguished by an internal edge and the presence of the root mate. They are orbits since the ordinary matched pairs can be permuted and their ends interchanged. Use the four representatives in the code, with root 0 and mates related by toggling the last binary digit. With the two bits in the order just stated, the code uses $00,10,01,11$.

For each representative, the [price file](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/wild-number-complete-graphs/order-39/prices.json.gz) supplies rational prices $p_e$ on ordinary pairs, constant on the classes generated in the checker. All 9,139 triples $D$ are tested for

```math
\sum_{e\subset D}p_e \ge
\begin{cases}
K_{TD} & D\cap T=\varnothing,
\\ 0 & \text{otherwise}.
\end{cases}
```

Multiplying by $g(D)$ and summing bounds the inner sum of (1) by $3\sum_e p_e$. For fixed $T$ of multiplicity $g$, the four types occur over the colours with counts $33+g,3-g,3-g,g$. Use these counts, $Wh_g$ choices of $T$ and the 39 unmarked diagonal terms. The resulting upper bound is at most

```math
0.01527228+0.00571641\delta+0.00335532\rho .
```

### Distinct colours

For efficiency [angles.py](angles.py) and [marked.cpp](marked.cpp) compute (2) by separating a small table of values common to all cycle types. Here is the algebra behind that table.

Write $`Z=R_\theta\,\mathrm{diag}(a,b)\,R_\varphi^{\mathsf T}`$ using the usual two-dimensional rotations. Signed $a,b$ are allowed. This parametrizes all real matrices. View the root and the vertices in marked triples as pinned. Along each alternating cycle a free vertex contributes the matrix $Z$ or its transpose, with the matching-edge indices contracted by summation.

* An untouched cycle of length $k$ contributes $a^k+b^k$.
* Each pinned vertex starts a path to the next pinned vertex in its cycle. A path with $k$ free vertices has two terms, one for each singular mode. Mode zero contributes $a^k$, mode one contributes $b^k$. Multiply by the corresponding column of the rotation at each endpoint, using $\theta$ on the first colour and $\varphi$ on the second. This follows by matrix multiplication and orthogonality. For $k=0$ the two edges at the ends are the same edge and the two terms give the identity matrix.
* The root and each marked triple form separate pinned groups. For one colour and a group of size $d$ with $u$ endpoints of mode one, summation over its shared bit contributes

```math
F_{d,u}(\theta)=
\sum_{i=0}^1(R_\theta)_{i0}^{d-u}(R_\theta)_{i1}^u .
```

Use the analogous expression in $\varphi$ for the other colour.

Thus each mode choice uses just the total exponent of $b$ and two indices. Each index records the mode-one counts for the root and the first and second marks with place values $1,2,8$ respectively, skipping absent marks. The number of paths is $m_0=1+3s$. The table sizes are $40\cdot2^2$, $37\cdot8^2$ and $34\cdot32^2$.

#### Integer evaluation of the table

A single mode term need not be a polynomial in $Z$, so we specify a linear extension of $\Phi$ on the parametrized expressions. Put

```math
Q=\begin{pmatrix}1&\mathrm i\\1&-\mathrm i\end{pmatrix},\qquad
u=a-b,\quad v=a+b .
```

The entries of $QZQ^{\mathsf T}$ in row-major order are

```math
u e^{\mathrm i(\theta+\varphi)},\quad
v e^{\mathrm i(\theta-\varphi)},\quad
v e^{\mathrm i(-\theta+\varphi)},\quad
u e^{-\mathrm i(\theta+\varphi)}.
```

A monomial in these entries with exponents $(A,B,C,D)$ gives $u^{A+D}v^{B+C}$ and frequencies $(A+B-C-D,A-B+C-D)$. The degree, exponent of $u$ and two frequencies determine all four exponents uniquely. These monomials form a basis of degree $n$ polynomials in the four entries of $Z$, since $Q$ is invertible. Assign to each resulting Fourier monomial the value of $\Phi$ on that transformed monomial, computed by two binomial expansions in `qstep`. Assign zero to unmatched frequencies and powers. This linear map agrees with $\Phi$ on $P$.

In a mode term use $a=(v+u)/2$, $b=(v-u)/2$ and expand the rotation factors by the exponential formulas for sine and cosine. The common additional denominator is $2^{n+2m_0}$. For example the coefficients denoted by `kraw(x,y)` are the coefficients of $(1+z)^x(1-z)^y$. The checker uses pairs of integers for complex numbers and checks that the imaginary part vanishes. It verifies symmetry in the two colours, symmetry in the two marks and equality of complementary modes for the endpoint parities that occur. The latter holds for the table entries with even total number of mode-one endpoints. Every chosen path contributes two such endpoints. This justifies taking a factor two and fixing one path mode. The comparison is made before rounding.

The implementation rounds each table entry outward as prescribed after (1), in units $10^{-14}$, and then sums mode choices. It folds in both terms of every untouched cycle. The rest of this argument uses the resulting rounded kernels. All subsequent projections act on those same kernels.

## Using the pair incidences twice

Fix a rooted alternating cycle type. In the following sums both indices run over **all** triples. Write $K(T,D)$ for the rounded two-mark entry, extended by zero for intersecting triples. Set

```math
F(T,D)=\mathbf{1}_{T\cap D=\varnothing}(K_{TD}-k_T-k_D+K_0)
```

with the indicated zero extension. The number of labelled closed triples disjoint from $T$ is $741-3\cdot57+3\cdot3-g(T)=579-g(T)$ by inclusion-exclusion. Hence

```math
\sum_{T,D}g(T)g(D)K(T,D)=
 \sum_T g(T)(579-g(T))(2k_T-K_0)+
 \sum_{T,D}g(T)g(D)F(T,D).
```

We now bound the last term. For each $T$ take an arbitrary price $p(T,e)$ on pairs and write $P(T,D)=\sum_{e\subset D}p(T,e)$. Choose another price $q$ and define $Q'$ in the same way. The code uses `project` on the rows of $F$ to get $p$, and on the rows of $P^{\mathsf T}$ to get $q$. These heuristics for choosing integers need no approximation guarantee. Let

```math
Z=F-P-P^{\mathsf T}+Q'.
```

The routine `checkprice` finds an upper bound $R_T$ on $\sum_D g(D)Z(T,D)$. Start with $r_e=\max_{D\supset e} Z(T,D)$. Each triple's three prices sum to at least $3Z(T,D)$. Decrease each price in turn by the least current slack on triples containing the pair, preserving all inequalities. Multiplying by $g(D)$ and summing gives $R_T=\sum_e r_e$. The design identity and exchange of the two summations therefore give

```math
\sum_{T,D} g(T)g(D)F(T,D)\le\sum_T g(T)H_T,\qquad
H_T=3\sum_e(2p(T,e)-q(T,e))+R_T .
```

For each $T$ the code also obtains $L_T\le\sum_D g(D)K(T,D)$. Apply `project` to $-K(T,\cdot)$, subtract the resulting three-price sums and apply `checkprice` to the residual. Negate the total upper bound, including three times the sum of the initial pair prices.

Now in (1) write $1/g=g-(g-1/g)$ for positive $g$. Use the upper bound on the double sum for the first part and the lower bound $L_T$ for the subtracted part. There are $39\cdot38=1482$ ordered distinct-colour pairs. Scaling one pair's contribution by 1482 gives the upper bound

```math
1482K_0+\sum_T A_T(g(T)),\qquad A_T(0)=0,
```

```math
A_T(i)=\frac{60}{37}\left[-k_T+
 \frac3{4760}\left(i\big((579-i)(2k_T-K_0)+H_T\big)
 -(i-1/i)L_T\right)\right]\quad(1\le i\le3).
```

Here $1482\cdot10/N=60/37$. The scaling means that we must **average** these bounds over the distinct-colour pairs.

### One inequality per cycle type

Let $(a_0,a_1,a_2,a_3)=(0,0,0.01325,0.02560)$. Then

```math
\frac1W\sum_T a_{g(T)}=0.01415\delta-0.0009\rho .
```

Use another pair price $v_e$ from the price file. Let $v_T=\sum_{e\subset T}v_e$, and let $j_T$ count how many of the two specified colours close $T$. For each cycle type [offdiagonal.py](offdiagonal.py) bounds

```math
1482K_0+\sum_T\left(
 \frac3{37}v_T+
 \max_{j_T\le i\le3}\left(A_T(i)-a_i/W-i v_T\right)
\right).
\tag{3}
```

This bounds the scaled expression minus the charge, since $g(T)\ge j_T$ and $\sum_T g(T)v_T=3\sum_e v_e=(3/37)\sum_T v_T$.

To see why the orbit reduction is valid, label each cycle consecutively with the first colour matching positions $0,1$ then $2,3$ and so on, starting the distinguished cycle at the root. Keep that cycle fixed. Rotate the others by even steps, reflect by an odd offset minus the old index and permute equal-length undistinguished cycles. All operations preserve the two named matchings. The canonical representative sorts the least images of the individual block masks. The code visits all 9,139 triples, retaining a map to the representative and the size of each orbit.

The kernel entries are invariant, and `project` commutes with these permutations since it uses only incidence sums and the same integer divisions at corresponding entries. Thus rows of $P^{\mathsf T}$ are recovered by transporting the argument pair to the representative. The greedy bound `checkprice` need only hold at each representative. Its price inequalities transport to the entire orbit, regardless of the order of the greedy steps. The final $v_e$ are constant on pair orbits. No invariance of the rest of the colouring is needed.

The verifier checks (3) below $`0.0026+0.0065\,\mathbf{1}_{\text{root square}}`$ across all 385 cycle types. Averaging and restoring the charge gives at most $0.0026+0.01415\delta+0.0056\rho$. Adding the diagonal bound and rounding up gives the [claimed upper bound](README.md#the-contradiction).
