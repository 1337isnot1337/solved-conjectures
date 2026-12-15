# Fourier entropy of Boolean polynomials with bounded pair codegree

**Partial theorem toward [Friedgut–Kalai, ProofAtlas rank 305](https://www.proofatlas.ai/open-problems/#problem-fourier-entropy-influence-conjecture).** [Issue #2389](https://github.com/1337isnot1337/solved-conjectures/issues/2389) · [Scope, sources and checks](AUDIT.md).

**Stronger result.** The [incidence theorem](BICLIQUES.md) allows any fixed number of variables in place of a pair, with a constant depending on this number and the codegree bound. Its proof uses the estimates below.

Take independent uniform bits and write a Boolean sign in its unique multilinear form over the binary field,
```math
 f(x)=(-1)^{c+\sum_{e\in\mathcal E}\prod_{j\in e}x_j}.
```
Here the edges are distinct nonempty subsets of the variables. Suppose each **pair** of distinct variables belongs to at most $`D`$ edges.

**Theorem.** For each fixed $`D\ge1`$ there is a finite $`C_D`$ such that
```math
 H(f)=\sum_S \widehat f(S)^2\log_2\frac1{\widehat f(S)^2}
 \ \le\ C_D\sum_i \Pr[f(x)\ne f(x\oplus e_i)] = C_D I(f).
```
Zero summands are omitted and $`e_i`$ here denotes a unit vector. There is no restriction on the degrees of monomials, how often one variable occurs, or the ordering of the monomials. In particular this covers all linear hypergraphs, extending the ordered linear case of [the earlier phase theorem](https://github.com/1337isnot1337/solved-conjectures/blob/348b76987e7e289893c7e2ecb1356e0b6354aa27/results/fei-gated-phase-extensions/PROOF.md). Dependence on $`D`$ leaves the unrestricted conjecture open.

The proof looks for a dense set of frequencies inside a monomial. Two complications arise. Sparse projections from different monomials can add coherently. Also a long monomial can appear dense just because many shorter monomials were activated. We control the first effect by estimating inner products after fixing two blocks to ones. For the second we count short paths and connected families of overlapping activation events.

## 1. The induction criterion

Use the orthonormal characters $`\chi_S(x)=(-1)^{\sum_{j\in S}x_j}`$. Write $`p_i`$ for flip influence and $`E_i`$ for the entropy of membership of $`i`$ in a squared-spectrum sample given all its other bits. All entropies are in bits.

It suffices to find, for every nonconstant sign in the class, a coordinate with $`p_i>0`$ and $`E_i\le C p_i`$ for a constant depending only on $`D`$. This is the [good coordinate criterion](https://doi.org/10.5281/zenodo.24139705). Indeed write
```math
 f=a+(-1)^{x_i}b,\qquad g=f|_{x_i=0}=a+b,\qquad \|b\|_2^2=p_i .
```
The other-frequency marginal has masses $`m_S=\widehat a(S)^2+\widehat b(S)^2`$ by Parseval. Its entropy exceeds the average of the two restriction entropies by at most $`4p_i/\ln 2`$. To see this, the difference is the average relative entropy of the two laws with masses $`(\widehat a\pm\widehat b)^2`$ against $`m`$. Use $`\ln u\le u-1`$ to bound it by
```math
 \frac1{\ln 2}\sum_{m_S>0}
 \frac{4\widehat a(S)^2\widehat b(S)^2}{m_S}.
```
The remaining cost is exactly $`E_i`$. Restriction and cancelling repeated terms preserve the pair bound. The average remaining influence is $`I(f)-p_i`$, so induction proves the assertion.

For any collection $`T`$ of other frequencies let $`P_T`$ be the Fourier projection onto it. Put $`z_i=\|P_Tg\|_2^2`$ and $`r_i=\|(1-P_T)b\|_2^2`$. Then
```math
 E_i\le 2z_i+3p_i+L(r_i),\qquad
 L(u)=u\log_2(\mathrm e/u),\quad L(0)=0.
 \tag{1}
```
Indeed the mass of $`m`$ on $`T`$ is at most $`2z_i+3p_i`$. On the complement, concavity of binary entropy bounds the cost by $`r_i\log_2(\mathrm e/r_i)`$ since its total mass is at most one. This implements the separation method of [Shmalo](https://doi.org/10.5281/zenodo.24144358) with the zero restriction as comparison sign.

## 2. Reduction to small loads

Constants implicit in estimates can depend on $`D`$. Set
```math
 \lambda_i=\sum_{e\ni i}2^{1-|e|}.
```
Fix a sufficiently small constant $`\delta>0`$ and then a sufficiently large integer $`K`$, both depending only on $`D`$. If a nonsingleton edge has size at most $`K`$, take $`i`$ in that edge. In the derivative polynomial in the remaining bits the coefficient of its residual monomial after fixing the outside bits is one with probability at least $`2^{-D}`$. Indeed kill every strict superset by setting one outside bit to zero for each. Then some assignment on the residual edge gives derivative one. Thus $`p_i\ge 2^{-K-D}`$ and the trivial unit bound on erasure entropy suffices.

Otherwise every nonsingleton has size greater than $`K`$. At a coordinate $`i`$ form the family
```math
 \mathcal A_i=\{A=e\setminus\{i\}: i\in e,\ |e|\ge2\},
 \qquad u_A=2^{-|A|},\qquad \lambda'_i=\sum_{A\in\mathcal A_i}u_A .
```
Each bit occurs at most $`D`$ times here. Let $`P`$ be the parity of the events that the bits of $`A`$ are all one. We claim
```math
 \min(\Pr[P=1],\Pr[P=0])\ \ge\ c_D\min(\lambda'_i,\delta).
 \tag{2}
```

Choose a set of bits to resample independently. The hit sets (those meeting these bits) can be made to have total weight $`s`$ between $`\min(\lambda'_i,\delta)`$ and $`2\delta`$, by adding bits one by one, since each increment is at most $`D2^{-K}`$. Call the two inputs $`X,Y`$. The inclusion-minimal hit sets carry at least $`s/D`$ weight since each lies in at most $`D`$ hit sets and supersets have no greater weight.

For a minimal hit set $`A`$, condition on its activation at $`X`$. Kill at $`X`$ all other hit sets $`B`$ with $`|A\cap B|>|A|/2`$ by setting one bit outside $`A`$ to zero per set. There are at most $`2D`$ such sets. Kill them and $`A`$ at $`Y`$ using a resampled bit in each. This costs a factor at worst $`2^{-4D-1}`$. For the remaining hit sets simply subtract the union bound for activation at either input jointly with activation of $`A`$ at $`X`$. Summed over $`A`$, disjoint pairs cost at most $`2s^2`$. Intersecting pairs cost at most
```math
 4Ds\sup_{j\ge K} j2^{-j/2}.
```
Indeed the joint probability at either input is at most $`u_Au_B2^{|A\cap B|}`$, which is at most the weight of the shorter set times the square root of the weight of the longer. Charge to the shorter set, which meets at most $`D`$ times its length many sets. The successful events are disjoint over $`A`$ and force opposite parities, proving (2) for small $`\delta`$ and large $`K`$.

Thus if some $`\lambda'_i\ge\delta`$ we can use $`E_i\le1`$, regardless of any singleton term. Otherwise a singleton term gives $`p_i\ge1-\delta`$ by a union bound. We may henceforth assume all edges have size greater than $`K`$ and
```math
 c_D\lambda_i\le p_i\le\lambda_i=\lambda'_i\lt\delta
 \quad\text{for every }i .
 \tag{3}
```
Write $`\Lambda=\sum_i\lambda_i`$. We will prove $`\sum_i E_i=O_D(\Lambda)`$ in this regime.


## 3. Choosing the test

Fix the numerical constants
```math
 a_0=1/1024,\quad R=2^{20}D,\quad
 \epsilon=a_0/(8R),\quad \eta=1/(1000(D+1)).
```
For $`A=e\setminus\{i\}`$ write $`k=|A|`$. Call $`e`$ bad if two distinct vertices of $`e`$ are joined by a path of one or two edges of sizes strictly below $`k/16`$. For two edges this means that they intersect and each contains one endpoint. Otherwise call it good. A residual set inherits its edge's designation. Let $`b_i^*`$ be the sum of $`u_A`$ over the bad sets in $`\mathcal A_i`$. Then
```math
 \sum_i L(b_i^*)=O_D(\Lambda).
 \tag{4}
```
Indeed if $`d_v`$ counts edges of size below $`k/16`$ through $`v`$, then $`d_v\le2^{k/16}\lambda_v`$. The number of endpoint pairs from paths of length at most two is at most $`k^2\sum_v d_v^2`$, allowing an edge paired with itself. Each pair occurs in at most $`D`$ edges. Thus at length $`k+1`$ at most $`Dk^2 2^{k/8}\Lambda`$ edges are bad by (3). Subadditivity of $`L`$ and summability after multiplication by $`(k+1)L(2^{-k})`$ prove (4).

For each $`i`$ use the union $`T`$ of the tests
```math
 T_A=\{S:|S\cap A|\ge a_0 k\}
```
over good sets in $`\mathcal A_i`$. All other frequencies, including those outside $`A`$, are unrestricted in each test. We first prove
```math
 \sum_i z_i=O_D(\Lambda).
 \tag{5}
```

Fix a good $`A`$. In $`g=f|_{x_i=0}`$ delete the monomials $`h`$ meeting $`A`$ in at least $`\epsilon k`$ bits, giving $`g'`$. The squared distance is at most $`4\sum_h2^{-|h|}`$ over these deletions. Their total charge over $`i,A`$ is $`O_D(\Lambda)`$:

* For $`|h|\le 2k`$, each such $`e`$ contains at least $`\epsilon |h|/2`$ vertices of $`h`$. Counting pairs in $`h`$ bounds the number of these edges by a constant depending only on $`D`$. Also $`k\le |h|/\epsilon`$, so the choices of $`i`$ cost $`O_D(|h|)`$.
* For $`|h|>2k`$, a fixed $`A`$ has at most $`D k^2`$ deletions by the same pair bound. They cost $`O_D(2^{-k})`$.

It remains to show $`\|P_{T_A}g'\|_2^2=O_D(2^{-k})`$, since squared norms are subadditive up to a factor two. By Parseval off $`A`$, the squared mass is the average of the corresponding masses on $`A`$ after randomly fixing its complement. An edge touching $`A`$ is active when all its outside bits are one. The spectrum on $`A`$ is confined to subsets of the union of the active intersections with $`A`$.

Short edges of size below $`k/16`$ touch $`A`$ at most once. Groups of short edges touching different vertices use disjoint outside bits by goodness. At each vertex the probability of any such activation is at most $`\delta`$ by (3). The probability they cover at least $`a_0 k/4`$ vertices is at most $`2^k\delta^{a_0 k/4}`$.

All remaining edges touching $`A`$ have outside size at least $`k/32`$. We use this observation twice. In any family of $`R`$ such edges, if $`d`$ is the minimum outside size and $`M`$ the union size outside, counting pairs gives
```math
 D\binom M2\ge R\binom d2,\qquad M\ge 512d.
 \tag{6}
```
In particular $`M\ge16k`$. Among edges meeting $`A`$ at least twice there are at most $`Dk^2`$ candidates. The probability that at least $`R`$ are active is at most $`(Dk^2)^R2^{-16k}`$. Fewer than $`R`$ cover at most $`R\epsilon k`$ vertices.

For edges meeting $`A`$ once, make a graph on the active edges, joining them when they intersect **outside** $`A`$. A component of size at least $`R`$ contains a connected set of exactly $`R`$ edges. Root such a set at an edge of minimum outside size $`d`$, then order it by connected growth. Given the root and a maximum outside size $`m`$, each next edge has at most $`DkRm`$ choices by specifying its vertex in $`A`$ and a previously used outside bit. All members activate together with probability $`2^{-M}`$. Since $`M\ge\max(512d,m)`$, this is at most $`2^{-d}2^{-7k}2^{-m/2}`$. Sum $`2^{-d}`$ over possible roots to get at most $`k\delta`$. Summing the remaining polynomial in $`k,m`$ against the exponential factors gives $`O_D(2^{-k})`$.

If all components are smaller, covering at least $`a_0 k/2`$ vertices in this last group requires at least $`a_0 k/(2R)`$ components. Selecting one edge from each gives that many disjoint outside sets. For $`j=\lceil a_0 k/(2R)\rceil`$ the probability of this is at most
```math
 (k\delta)^j/j!\le(2\mathrm e R\delta/a_0)^j
```
by summing products of activation probabilities. Choose $`\delta`$ sufficiently small that both bounds involving its powers are at most $`2^{-k}`$. These choices depend only on $`D`$ and are compatible with (2). Outside the listed events the union has size below $`a_0 k`$, proving (5).


## 4. The pivotal part

We prove for some $`\rho=\rho(D)>0`$ that
```math
 r_i\le C_D\bigl(b_i^*+\lambda_i^{1+\rho}\bigr).
 \tag{7}
```
Here and below $`C_D`$ may increase from line to line. Fix $`i`$ and put $`\lambda=\lambda_i>0`$. For a set of bits $`U`$ let $`1_U`$ denote the event indicator that they are all one. Then $`b`$ is $`g`$ times the parity indicator of the residual events. Dropping all bad events changes it by squared norm at most $`b_i^*`$.

Join two good residual sets $`A,B`$ when
```math
 |A\cap B|>(1-\eta)\max(|A|,|B|).
```
Each set has at most $`2D`$ neighbours by the read bound. Approximate the remaining pivotal part by the real sum
```math
 \sum_{C}(-2)^{|C|-1}v_C,\qquad
 v_C=g1_U,\qquad U=\bigcup_{A\in C}A,
 \tag{8}
```
over nonempty cliques, singletons included. When all active sets form a clique this is exact by expanding parity. If there are $`m`$ active sets and some nonadjacent pair, the squared error is $`O_D((1+m)^2)`$ since each active set belongs to only $`O_D(1)`$ active cliques. This is $`O_D(1)`$ times the number of active nonadjacent pairs, by the degree bound for large $`m`$ and by existence of one pair for bounded $`m`$.

Disjoint pairs contribute at most $`\lambda^2`$ in expectation. For intersecting nonadjacent sets of sizes $`k\le l`$, joint activation costs at most $`2^{-k-\eta l}`$. A shorter set meets at most $`Dk`$ others and $`2^{-k}\le\lambda`$. Thus the total squared error in (8) is $`O_D(\lambda^{1+\eta/2})`$.

Choose a longest member $`A`$ of each clique as anchor, of length $`k`$. We have
```math
 |U\setminus A|\le2D\eta k\le k/500.
```
There are $`O_D(1)`$ cliques per anchor and $`O_D(1)`$ whose union contains any given bit. Write $`Q_A=1-P_{T_A}`$. Since $`(1-P_T)Q_A=1-P_T`$, it suffices to bound the squared norm of the sum (8) with $`v_C`$ replaced by $`w_C=Q_Av_C`$. This common final projection is important. Projecting the terms separately and adding their squared norms would miss cross terms.

Define the sparse kernel
```math
 K_A(x_A)=\sum_{S\subseteq A,\ |S|\lt a_0 k}
             \chi_S(\mathbf1)\chi_S(x_A),\qquad
 N_k=\sum_{j\lt a_0 k}\binom kj\le 2^{k/80}.
```
The last inequality is the binomial entropy bound since binary entropy at $`1/1024`$ is less than $`1/80`$ (bound it by $`a_0\log_2(\mathrm e/a_0)`$). Projection in the anchor variables gives exactly
```math
 w_C=2^{-k}K_A(x_A)1_{U\setminus A}g(x_{A\gets\mathbf1}),
 \qquad \|w_C\|_2^2\le 2^{-2k}N_k.
 \tag{9}
```
Here $`x_{A\gets\mathbf1}`$ means that the bits in $`A`$ are set to one. Summing the diagonal terms and all pairs with intersecting unions costs $`O_D(\lambda^{3/2})`$. Indeed each clique meets $`O_D(k)`$ others, so use twice the absolute inner product bounded by the sum of squared norms, then sum $`O_D(k2^{-2k+k/80})`$ per anchor.

### Disjoint unions

Take cliques with disjoint unions $`U,V`$ and respective anchors $`A,B`$ of lengths $`k\le l`$. First exclude pairs for which an edge of $`g`$ of size below $`l/16`$ meets both unions. For fixed first clique and length $`l`$ there are at most $`O_D(kl2^{l/16})`$ excluded second cliques. Choose a vertex in $`U`$, an edge through it (at most $`2^{l/16}`$ choices by (3)), a vertex in that edge and a second clique containing that vertex. By (9) each absolute inner product costs at most $`2^{-k-l}N_k N_l`$. Summing over $`l\ge k`$ and first cliques costs $`O_D(\lambda^{3/2})`$.

For every remaining pair we show
```math
 |\langle w_C,w_{C'}\rangle|\le C_D 2^{-k-l}.
 \tag{10}
```
Fix all bits in $`(U\setminus A)\cup(V\setminus B)`$ to one, paying their probability, at most one. Given all bits outside $`U\cup V`$, the average of the product in (9), apart from $`2^{-k-l}`$, factors into
```math
 M_A=\mathbb E_{x_A} K_A(x_A)g(x_{B\gets\mathbf1}),
 \qquad
 M_B=\mathbb E_{x_B} K_B(x_B)g(x_{A\gets\mathbf1}).
```
The two factors can depend on the same outside bits.

We prove $`\mathbb E M_A^2=O_D(1)`$ and the analogous bound for $`B`$. Here is the argument for either anchor $`J`$ of size $`s`$, with its own union $`W`$ and opposite union $`W'`$. In the sign being averaged, the forced bits are $`F=(W\setminus J)\cup W'`$. Only monomials meeting $`J`$ at least twice can contribute more than a single character factor, and there are at most $`Ds^2`$ of these. Each has size at least $`s/16`$ by goodness. Keep those with $`|h\setminus F|\lt s/32`$. Their number is $`O_D(1)`$:

* Such an edge must meet $`W'`$, as $`|W\setminus J|\le s/500`$.
* Being a crossing edge, it has size at least $`l/16`$ by the exclusion above. Thus it contains at least $`l/16-s/32-s/500\ge l/40`$ vertices of $`W'`$. Count pairs there, using $`|W'|\le 2l`$.

Delete the other monomials meeting $`J`$ at least twice. After conditioning outside, the resulting sign is a character up to sign times a bounded number of monomial signs. Its Fourier absolute sum is $`O_D(1)`$ since each monomial sign has absolute sum at most three and multiplication convolves coefficients. Hence the modified $`M_J`$ is bounded by the same constant, as the sparse kernel uses coefficients of modulus at most one.

The expected absolute change in $`M_J`$ is at most $`2N_s Ds^2 2^{-s/32}`$ by the union bound over deleted terms on the unforced bits. Multiply this first-moment estimate by the pointwise bound $`2N_s`$. The expected square of the change is therefore at most $`4Ds^2 2^{s/40-s/32}=O_D(1)`$. Cauchy–Schwarz now proves (10) without any independence assumption on the two factors.

The sum of (10) is $`O_D(\lambda^2)`$. All coefficients in (8) are bounded in terms of $`D`$, so the projected sum has squared norm $`O_D(\lambda^{3/2})`$. Combining the three errors by squaring the triangle inequality proves (7) with $`\rho=\eta/2`$.

## 5. Conclusion

Since $`r_i\le1`$, (7) gives
```math
 L(r_i)=O_D\bigl(L(b_i^*)+\lambda_i\bigr).
```
Indeed split according to the larger summand, use monotonicity on the unit interval, truncate the bound at one and use $`L(u^{1+\rho})=O_\rho(u)`$. Equations (1), (3), (4) and (5) give $`\sum_i E_i=O_D(I(f))`$. Thus a good coordinate always exists in the small-load case as well. Section 1 completes the induction.

The restriction on pairs enters several distinct steps. In particular the bounded number of neighbours in (8) and the pair count in (6) do not follow from small individual influences.
