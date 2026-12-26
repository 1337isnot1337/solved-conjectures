# Prescribed consecutive prime gaps under the Elliott–Halberstam conjecture

OpenAI Codex and Cinna Davis

## 1. The conditional result

Write $`p_n`$ for the $`n`$th prime and $`P`$ for the prime indicator. We assume the **ordinary Elliott–Halberstam conjecture** in the following form. For every fixed $`0<\epsilon<1`$ and $`A>0`$,

```math
 \sum_{q\le x^{1-\epsilon}}\max_{(a,q)=1}
 \left|\pi(x;q,a)-\frac{\mathop{\mathrm{li}}(x)}{\varphi(q)}\right|
 \ll_{\epsilon,A} x(\log x)^{-A}.
 \tag{EH}
```

Here $`\pi(x;q,a)`$ counts primes at most $`x`$ in the indicated class. We use this estimate at common endpoints, with a single prime variable. No hypothesis on general convolutions, counts of prime pairs or primes in short intervals enters the proof.

**Theorem (conditional on EH).** Fix $`0<d_0<d_1<\infty`$ and $`C>0`$. There are constants $`c>0`$ and $`X_0`$ depending only on these data such that for every real $`X\ge X_0`$, at least $`cX/\log X`$ pairs of consecutive primes $`p_n,p_{n+1}\in(X,2X]`$ satisfy

```math
 \begin{gathered}
 d_0\log X\lt p_{n+1}-p_n\lt d_1\log X,
 \\ p_n-p_{n-1}>C\log X,\qquad p_{n+2}-p_{n+1}>C\log X .
 \end{gathered}
```

The two exterior gaps flank **the same pair**. Their other endpoints may lie outside the block.

**Consequence for Erdős 5.** Under EH every nonnegative real number is a limit point of $`(p_{n+1}-p_n)/\log n`$, including the value 1 singled out by Erdős. Indeed, take a sequence of fixed open intervals shrinking about the desired positive value, or tending to zero from the right. Use the theorem separately for each interval on successively larger disjoint blocks. Uniformly there, the prime number theorem gives $`\log n=\log X-\log\log X+O(1)`$ and $`\log p_n=\log X+O(1)`$. Both normalizations therefore give the same finite limit. This leaves the unconditional problem open. See Erdős, 1955, p. 4, <https://users.renyi.hu/~p_erdos/1955-12.pdf#page=4> and <https://www.erdosproblems.com/5>.

**Proof strategy.** Place narrow windows at the vertices of an odd cycle whose edge lengths lie in the desired interval. Use a square of a divisor sum to suppress primes outside the windows. If isolated pairs are scarce, the weighted count of prime pairs on each edge must be small. We will show that the limiting matrix of pair counts, with equal positions excluded even within one window, has diagonal at most 2 and becomes positive semidefinite on subtracting the all-ones matrix. These two constraints contradict small counts all around an odd cycle.

A direct variance calculation keeps a large contribution from equal positions. We remove it by replacing prime indicators with averages of indicators of products of two primes. For two such products we hold one smaller factor in a fixed logarithmic range while the exponent of the other tends to zero. This order makes ordinary EH sufficient. The estimates hold for fixed window widths. We obtain no rate for shrinking widths.

## 2. Divisor sums and suppression

Take $`X`$ integral for now, put $`L=\log X`$ and let $`E`$ average uniformly over integers $`X<u\le 2X`$. All numerical shifts are $`O(L)`$. We use $`\mu,\varphi,\tau,\Lambda`$ for the Möbius, Euler totient, divisor counting and von Mangoldt functions, respectively. A real smooth function $`F`$ on a nonnegative orthant will have a smooth compactly supported extension. Its **budget** is any $`\rho`$ such that $`F(x)=0`$ on the orthant when $`\sum_i x_i>\rho`$. For $`d`$ arguments define

```math
 D_F(n_1,\ldots,n_d)=
 \sum_{e_i\mid n_i}\left(\prod_i\mu(e_i)\right)
 F\left(\left(\frac{\log e_i}{L}\right)_i\right).
```

In dimension zero this is a scalar. We distinguish coordinates of the functions from the positions $`u+a`$ assigned to them. Several coordinates can have the same position.

### The mixed moment formula

We use OpenAI, *Positive lower density of large prime gaps*, Proposition 5.1, (13)–(14), <https://raw.githubusercontent.com/openai/math/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Positive-lower-density-of-large-prime-gaps-September-25-2026/main.pdf#page=9>. For a fixed product of divisor sums occupying $`v`$ distinct positions, with total budget less than 1, its mean is

```math
 L^{-v}\left(\mathfrak S(\mathcal H)\,\mathcal C+
 O\big(L^{-1/2}(\log L)^{O(1)}\big)\right).
 \tag{1}
```

With total budget less than $`1/2`$ we may also multiply by $`P(u+a)\log(u+a)`$ at one further distinct position. The set $`\mathcal H`$ consists of the distinct shifts including this mark when present. With $`\nu_\lambda`$ the number of their residue classes modulo the prime $`\lambda`$,

```math
 \mathfrak S(\mathcal H)=\prod_{\lambda}
 (1-\nu_\lambda/\lambda)(1-1/\lambda)^{-|\mathcal H|}.
```

The error in (1) is additive and uniform in the shifts for each fixed family. When positions have multiplicity at most two, replace each $`F`$ by $`(-1)^d\partial_1\cdots\partial_d F`$. Give all coordinates at the same position one common argument, evaluate singleton arguments at zero and integrate the product over the other arguments in $`[0,\infty)`$. This gives $`\mathcal C`$. Higher multiplicities give finite constants. For groups of functions on disjoint sets of positions their constants multiply, even at higher multiplicity. Section 4 explains this last fact and the variant with prescribed divisors that we need.

We average (1) over distinct shifts selected from fixed finite unions of intervals of cardinality $`\asymp L`$, within an interval of length $`O(L)`$. The average singular series is $`1+o(1)`$. To see this, truncate at $`z=(\log L)/4`$. The period is $`L^{1/4+o(1)}`$ by the prime number theorem. The joint residue distribution before removing collisions differs in total variation from uniform by $`O(L^{-3/4+o(1)})`$, and collisions cost $`O(1/L)`$ in probability. The truncated product with the prescribed number of coordinates in the exponent is bounded by a fixed power of $`\log z`$. For independent uniform residues the expected unoccupied fraction at $`\lambda`$ is $`(1-1/\lambda)^{|\mathcal H|}`$ with the nominal number of positions. The Chinese remainder theorem gives mean one. For distinct shifts, the nonzero product $`\Delta`$ of their pair differences has size at most $`L^{O(1)}`$. The sum of $`1/\lambda`$ over $`\lambda>z`$ dividing it is at most $`\log|\Delta|/(z\log z)=o(1)`$. The other tail errors sum to $`O(\sum_{\lambda>z}\lambda^{-2})=o(1)`$. This is a uniform multiplicative estimate for the tail, valid also when the truncated product vanishes. After identifying prescribed coincidences, the proof applies when each surviving position independently ranges over a fixed finite union of intervals of total length $`\asymp L`$, subject only to distinctness. In these applications we split the windows by index first. The domains before identification are then identical or disjoint. When excluding a distinguished mark from $`R`$, we sum over the mark together with the other positions and require distinctness.

### The square

Let $`R`$ be such a union of integer intervals with $`|R|=\ell L+O(1)`$, $`\ell>0`$. Take a finite family of symmetric smooth real functions $`f_d`$ supported compactly inside $`\{x_i>0,\ \sum x_i<\rho\}`$, with a scalar allowed at $`d=0`$ and missing functions zero. Define

```math
 \begin{aligned}
 F_d(x)&=\int_{y_i\ge x_i}f_d(y)\,dy,\qquad
 Z_R(f)=\sum_{A\subseteq R}D_{F_{|A|}}\big((u+a)_{a\in A}\big),
 \\ w&=\|f\|_\ell^2=\sum_{d\ge0}\frac{\ell^d}{d!}\|f_d\|_2^2>0,\qquad
 W=Z_R(f)^2/w,
 \\ (\mathcal Af)_d(x)&=f_d(x)+\int_0^\infty f_{d+1}(x,t)\,dt,\qquad
 \eta=\ell\|\mathcal Af\|_\ell^2/w .
 \end{aligned}
```

We can make $`\eta`$ arbitrarily small at any positive budget. Here are details of the construction from OpenAI Codex and Cinna Davis, *Frequent consecutive prime gaps near prescribed multiples*, §10, <https://github.com/1337isnot1337/solved-conjectures/blob/4ded0f2498df1e09e229c44af68b18c4030ad5be/research/erdos-5-prime-chains/MULTIPLES.md>.

Choose smooth $`g\ge0`$ compactly supported in $`(0,\infty)`$ with $`\int g^2=1`$, $`\int g=\sqrt\ell`$ and $`\int t g(t)^2\,dt<\rho/3`$. Start with $`1/t`$ multiplied by a smooth cutoff between 0 and 1, equal to 1 on $`[1,H]`$ and supported on $`[1/2,2H]`$. Normalize its squared norm and dilate by $`g(t)\mapsto a^{-1/2}g(t/a)`$ to set its integral. The first moment of the resulting square is at most $`\ell\log(4H)/(\log H)^2`$, which suffices for large $`H`$. Take a smooth cutoff $`0\le\chi\le1`$ equal to 1 through $`\rho/2`$ and zero from $`3\rho/4`$ onward. Put $`r=\lfloor\sqrt n\rfloor`$, $`\alpha_d=\ell^d/d!`$ and use only $`n-r<d\le n`$, setting

```math
 f_d(x)=\frac{(-1)^d}{\sqrt{r\alpha_d}}\,
 n^{d/2}\prod_{i=1}^d g(nx_i)\ \chi\left(\sum_i x_i\right).
```

Without the cutoff each level has squared weighted norm $`1/r`$ and the next-level integral is $`-\sqrt{(d+1)/n}\,f_d`$ on shared levels. Under the product probability density $`\prod_i n g(nx_i)^2`$ the coordinate sum has mean below $`\rho/3`$ and variance $`O_g(1/n)`$. With probability $`1-o(1)`$ it stays below $`\rho/2-\sup(\mathop{\mathrm{supp}}g)/n`$, uniformly on these levels. Thus the cutoff changes both the profiles and their next-level integrals by a relative $`o(1)`$ in squared-norm error, using nonnegativity of $`g`$ to bound the integrals. The two unmatched ends cost $`O(1/r)`$ in squared weighted norm. Hence $`w\to1`$ and $`\eta\to0`$. Choose a finite family separately for each $`j`$ so that $`0<\rho_j<10^{-4}`$, $`\rho_j\downarrow0`$ and $`\eta_j\to0`$. Denote the resulting weight by $`W_j`$.

**Order of limits.** Freeze the windows before these choices. Always take $`X\to\infty`$ at fixed $`j`$ before $`j\to\infty`$. In particular no bound on dimension or error constant uniform in the family is needed. We write $`o_j(1)`$ for errors tending to zero as $`X\to\infty`$ at fixed $`j`$ and fixed auxiliary data.

Expanding $`Z_R^2`$, unequal subsets give zero main term in (1) because a singleton sets a coordinate of $`f_d`$ to zero argument. Equal subsets contribute $`\ell^d\|f_d\|_2^2/d!`$ in the limit. For $`Z_R^8`$ each pattern with $`v`$ distinct positions costs $`O_j(L^v)`$ choices, canceled by $`L^{-v}`$ after singular-series averaging, and $`8\rho_j<1`$. On a prime at $`a\in R`$ its only contributing divisor is 1. Grouping subsets according to whether they contain $`a`$ replaces $`Z_R(f)`$ by $`Z_{R\setminus\{a\}}(\mathcal Af)`$ exactly. There is one added integral per remaining subset. Formula (1) and $`\log(u+a)=L+O(1)`$ on the nonnegative marked square give

```math
 E W_j=1+o_j(1),\qquad E W_j^4=O_j(1),\qquad
 E\left[W_j\sum_{a\in R}P(u+a)\right]=\eta_j+o_j(1).
 \tag{2}
```

The same expansion with further divisor sums on disjoint positions multiplies the leading constants, subject to the total budget and the same averaging of the shifts.

## 3. An odd cycle and the cost of a third prime

Choose $`t\in(d_0,d_1)`$ and an integer $`m`$ so large that $`tm/(m+1)`$ also lies in this interval. Starting from zero, go out in $`m`$ steps of length $`t`$ and return in $`m+1`$ steps of length $`tm/(m+1)`$. Coprimality of $`m,m+1`$ makes the $`k=2m+1`$ vertices distinct. Translate them by $`C+2`$ and call the resulting points $`v_1,\ldots,v_k`$ in cycle order. Fix $`D>\max_i v_i+C+3`$. For a small fixed $`0<b<1`$ let

```math
 I_i=(v_i L,(v_i+b)L]\cap\mathbb Z,\qquad
 I=(0,DL]\cap\mathbb Z,\qquad R=I\setminus\bigcup_i I_i.
```

Take $`b`$ below the minimum vertex separation and the distances of both step lengths to the ends of $`(d_0,d_1)`$. The windows are disjoint, and every pair of shifts on an edge has absolute difference in $`(d_0L,d_1L)`$. Here $`\ell=D-kb`$. We impose one more smallness condition on $`b`$ below, before choosing the weights.

Write $`A_{ih}`$ for the uniform average over ordered pairs $`a\in I_i,\ c\in I_h`$ with $`a\ne c`$, **including this exclusion when $`i=h`$**. Put

```math
 M_{ih}(U,V)=L^2 A_{ih} E[W_j\,U(u+a)V(u+c)].
```

Take a fixed smooth one-variable function $`G`$ of budget $`1/20`$ with $`G(0)=1`$. The square $`D_G^2`$ majorizes $`P`$ at the arguments in the block since the prime itself exceeds $`X^{1/20}`$. Put $`K=\int_0^\infty G'(x)^2\,dx`$. Formula (1) gives $`0\le M_{ih}(P,P)\le K^2+o_j(1)`$. In any sequence of blocks take common subsequential limits, first in $`X`$ for each fixed $`j`$, then in $`j`$, and denote the resulting entries by $`c_{ih}`$. They are symmetric. Further extractions can preserve these values.

Suppose the theorem fails for integral $`X`$. Then along some sequence tending to infinity the number of qualifying pairs is $`o(X/L)`$. Take an edge $`ih`$. If there are just two primes in $`u+I`$, one in each indicated window, write the two in increasing order as $`u+a'<u+c'`$. They are consecutive, with

```math
 p_{n-1}\le u,\qquad p_{n+2}\ge u+\lfloor DL\rfloor+1,\qquad
 a'>(C+2)L,\qquad \lfloor DL\rfloor+1-c'>(C+2)L .
```

This proves both strict exterior inequalities even if the integers immediately outside the interval are prime. Only $`O_D(L)`$ translates can cross the block's upper boundary. Each qualifying pair accounts for at most $`\lfloor DL\rfloor`$ translates. Thus this event has probability $`o(1)`$ and weighted mass $`o_j(1)`$ by (2) and Cauchy–Schwarz. In $`M_{ih}`$ it contributes just one ordered pair per such translate, with the fixed normalization factor $`L^2/(|I_i||I_h|)\to b^{-2}`$.

Any other contributing pair has a third prime in $`u+I`$. Bound the two endpoints by $`D_G^2`$, then sum a prime mark over possible third positions, excluding both endpoints. This overcounts by a nonnegative amount. The marked budget $`4/20+2\rho_j<1/2`$ is unconditional. A third shift in $`R`$ invokes deletion as in (2). The two detector factors $`K/L`$, the mark $`1/L`$, the sum over $`R`$ and the normalization $`L^2`$ give $`K^2\eta_j+o_j(1)`$. A third shift among the windows gives $`K^2kb+o_j(1)`$ by the same distinct-shift average without deletion. Consequently the failure sequence has

```math
 0\le c_{ih}\le K^2kb\qquad(ih\text{ an edge}).
 \tag{3}
```

The rest of the proof establishes on EH, with no failure assumption,

```math
 c_{ii}\le2,\qquad (c_{ih}-1)_{i,h=1}^k\succeq0 .
 \tag{4}
```

Indeed, (4) gives real vectors $`z_i`$ with inner products $`c_{ih}-1`$ and norms at most 1. Write $`\delta_b=K^2kb<1`$. By (3) and Cauchy–Schwarz each norm is at least $`1-\delta_b`$ and $`\|z_i+z_h\|^2\le2\delta_b`$ on each edge. The alternating sum of the $`k`$ successive edge sums around the odd cycle equals $`2z_1`$. Thus $`2(1-\delta_b)\le k\sqrt{2\delta_b}`$. Fix $`b`$ so small that this fails, possible since $`K,k`$ are independent of $`b`$. It remains to prove (4).

## 4. One prime in arithmetic progressions

For $`0<s<1/20`$ define a normalized semiprime indicator

```math
 H_s=\int_s^{2s}\frac{dx}{x(1-x)},\qquad
 S_s(n)=\frac{1}{H_s}
 \sum_{\substack{X^s\lt p\le X^{2s}\\p\mid n,\ p\ {\rm prime}}}P(n/p).
```

At most one small prime contributes a nonzero summand, even across the disjoint ranges of Section 8. Its cofactor must be a prime exceeding $`X^{1-2s}`$, too large to be a second small factor. Also $`H_s\ge\log 2`$. The prime number theorem and partial summation give, for fixed $`s`$,

```math
 \sum_{X^s\lt p\le X^{2s}}\frac{1}{p(1-\log p/L)}
 \longrightarrow H_s ,
 \tag{5}
```

where such sums run over primes. Take $`U=P`$ (write $`s=0`$) or $`U=S_s`$ at the first position. For a fixed pair of windows use either of the following positive linear functionals. The second is an unweighted comparison on ordinary integers.

```math
 \begin{aligned}
 \mathcal E(B)&=L^2 A_{ih}E[W_j U(u+a)B(Y)], &&Y=u+c,
 \\ \mathcal E_0(B)&=L E[B(Y)], &&Y=u.
 \end{aligned}
```

### Prescribing factors of the second integer

Use ordered tuples of $`d`$ distinct primes $`q_l`$ with product $`Q\mid Y`$, including the empty tuple with $`Q=1`$. Set

```math
 x_l=\log q_l/L,\quad y=1-\sum_l x_l,\quad M=Y/Q,\quad
 z=\log M/L=y+\log(Y/X)/L.
```

Let $`g(x)`$ be continuous with compact support in $`x_l>0,\ y>0`$. The empty tuple uses a scalar test and $`y=1`$. Let $`F_1,\ldots,F_e`$, $`e\ge1`$, be smooth one-variable functions, possibly depending smoothly on $`y`$ or $`z`$, with uniformly smooth compact extensions on the parameter range. Suppose that the sum $`B`$ of their budgets satisfies

```math
 1-y+B+2\rho_j < 1-2s
 \tag{6}
```

with fixed positive slack throughout the support, including nearby parameter values used for $`z`$. We can use budgets depending on the parameters. For either functional $`\mathcal L=\mathcal E,\mathcal E_0`$ we then have, at fixed $`j,s`$ as $`X\to\infty`$,

```math
 \mathcal L\left(
 \sum_{Q\mid Y}^{\rm ord} g(x)\prod_{\nu=1}^e D_{F_\nu}(M)\right)
 =
 \int g(x)\,\mathcal C(F_1,\ldots,F_e)\prod_{l=1}^d\frac{dx_l}{x_l}+o(1).
 \tag{7}
```

Here the constant is the one-position constant of (1), with parameter evaluated at $`y`$. We also use bounded tests with boundaries of measure zero. With no quotient factors and no prefix $`Q`$ the corresponding first moment has a different normalization,

```math
 L A_{ih} E[W_j U(u+a)]=1+o(1).
 \tag{8}
```

### Arithmetic error

In the marked calculation freeze the prime $`p`$ in $`S_s`$ or set $`p=1`$ for $`P`$. The variable required to be prime is $`r=(u+a)/p`$, of size $`T=X/p`$. All prefix primes and any $`p>1`$ eventually exceed the shift diameter. A prefix prime cannot divide an integer at a distinct position. Also $`p>1`$ cannot occur at any divisor position or among the $`q_l`$.

We restrict the divisors of $`M`$ in the expansion to be coprime to $`Q`$. A discarded **term** requires $`q_l^2\mid Y`$ for some $`l`$. No extra condition on the other terms is retained. The proportion of integers with a prime square divisor of base above $`Z`$ is $`O(Z^{-1}+X^{-1/2})`$ here, by summing the counts of multiples through $`3X`$. All absolute expansions, including the fixed normalizations and choices of shifts, have second moments bounded by fixed powers of $`L`$. Indeed each fixed set of coordinates costs a product of fixed powers of divisor functions, with ordered prefix choices bounded by $`\tau(Y)^d`$. Apply Hölder across shifts and the usual divisor moment bounds $`\sum_{n\le 3X}\tau(n)^a\ll_a X L^{O_a(1)}`$. There are only polynomially many choices in $`L`$ at fixed dimension. Cauchy–Schwarz therefore suffices for $`Z=X^{\delta}`$ on the compact support, and even for $`Z=L^A`$ with $`A`$ chosen sufficiently large after fixing the family.

On $`Q\mid Y`$ a remaining quotient divisor $`e'`$ divides $`M`$ exactly when it divides $`Y`$. Each divisor $`e'`$ at shift $`b'`$ imposes $`pr\equiv a-b'\pmod {e'}`$, including $`Q`$ at $`c`$. Let $`m`$ be the least common multiple of $`Q`$ and all divisor variables. For a consistent choice of residues the Chinese remainder theorem gives one class of $`r\bmod m`$ since $`(p,m)=1`$. At each prime of $`m`$ the participating shifts must agree modulo that prime. Their common residue must differ from $`a`$ there for the class to be reduced. A nonreduced class contributes zero since, with some fixed $`\kappa>0`$ by (6),

```math
 m\le X^{1-y+B+2\rho_j}\le X^{1-2s-\kappa}
 \le T X^{-\kappa}\lt r .
```

In particular $`p`$ costs a shortening of the interval. It does not multiply $`m`$.

For fixed shifts and $`p`$, the number of assignments over a modulus $`m`$ is at most $`\tau(m)^J`$ for fixed $`J`$, since each component, including each ordered prefix prime, divides $`m`$. At any common endpoint $`v\asymp T`$ write $`E_m(v)`$ for the maximal reduced-class discrepancy in (EH). Reducing the fixed slack if needed, for each fixed $`A>0`$,

```math
 \sum_m \tau(m)^J E_m(v)
 \le\left(\sum_m E_m(v)\right)^{1/2}
     \left(\sum_m \tau(m)^{2J}E_m(v)\right)^{1/2}
 \ll_A T L^{-A}.
```

Here the range is through $`T X^{-\kappa}`$, $`E_m(v)\ll T\tau(m)/m`$ trivially, and $`\sum_{m\le T}\tau(m)^{2J+1}/m\ll L^{O_J(1)}`$. Choose the saving in EH after all multiplicities and logarithmic losses are fixed. Summation over $`p`$ costs $`\sum 1/p=O(1)`$ on the fixed range. In the unmarked comparison the total elementary residue error is $`O(X^{1-\kappa}L^{O(1)})`$ before normalization.

For moving profiles, each assignment coefficient is bounded with derivative $`O(1/X)`$ in $`u`$ since $`z'=1/(YL)`$. Group all assignments active anywhere on the interval, covered by the same slack. Partial summation costs the endpoint errors plus at most a constant times

```math
 X^{-1}\int_X^{2X}\sum_m \tau(m)^J E_m((u+a)/p)\,du .
```

Apply EH pointwise in this common variable and then integrate. We never sum maxima over variable endpoints. In the comparison the same partial summation uses ordinary residue counting. Thus the main densities per unit $`du`$ on compatible classes are $`1/(p\varphi(m)\log((u+a)/p))`$ in the marked case and $`1/m`$ in the comparison.

### Evaluation of the density

Factor out $`1/\varphi(Q)`$ in the marked case and $`1/Q`$ in the comparison. All divisor coordinates now omit primes dividing $`pQ`$ (only $`Q`$ in the comparison). The remaining local densities agree with those of (1), with the mark at $`a`$ and all quotient coordinates at $`c`$ in the marked calculation. In the comparison there is just one position. We spell out the relevant Fourier calculation from the proof of Proposition 5.1, (25)–(29), <https://raw.githubusercontent.com/openai/math/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Positive-lower-density-of-large-prime-gaps-September-25-2026/main.pdf#page=13>.

Index divisor coordinates by $`\gamma`$. Write each profile by Fourier inversion of its compact extension multiplied by $`\exp(\sum x_i)`$, using the convention

```math
 F(x)=\int \Phi_F(\xi)\exp\left(-\sum_\gamma (1+i\xi_\gamma)x_\gamma\right)\,d\xi .
```

The transforms are rapidly decreasing, uniformly for our fixed smooth families. Put $`w_\gamma=1+i\xi_\gamma`$, $`w_S=\sum_{\gamma\in S}w_\gamma`$ and $`\sigma=1`$ in the marked case, 0 otherwise. Before the finite prime omissions the factor at $`\lambda`$ is

```math
 P_\lambda=1+\frac{1}{\lambda-\sigma}
 \sum_{\varnothing\ne S\ {\rm allowed}}(-1)^{|S|}\lambda^{-w_S/L}.
```

Allowed subsets have equal shifts modulo $`\lambda`$ and avoid the mark there when present. Absolute summation under the integral is justified by $`\prod_\lambda(1+O(\lambda^{-1-1/L}))\ll L^{O(1)}`$. This and rapid decay allow restriction to $`\max|\xi_\gamma|\le\sqrt L`$ with error smaller than any fixed inverse log power.

Let $`J_i`$ be the set of coordinates at the $`i`$th distinct divisor position, $`1\le i\le v`$. Divide the factor by

```math
 B_\lambda=\prod_{i=1}^v\ \prod_{\varnothing\ne S\subseteq J_i}
 (1-\lambda^{-1-w_S/L})^{(-1)^{|S|+1}}.
```

Outside primes dividing shift differences the quotient is $`1+O(\lambda^{-2})`$ by matching the first-order terms. Setting the exponents $`w_\gamma/L`$ to zero gives $`P_\lambda=(\lambda-\nu_\lambda)/(\lambda-\sigma)`$ and $`B_\lambda=(1-1/\lambda)^v`$, hence the local singular-series factor. Fix $`H`$ greater than the diameter of the shifts divided by $`L`$. For every prime up to $`HL`$ the change in each quotient is $`O(L^{-1/2}\log\lambda/\lambda)`$ on the restricted frequencies. Partial products there are bounded by $`\exp(O(\sum_{\lambda\ll L}1/\lambda))=(\log L)^{O(1)}`$. Telescoping over all primes up to $`HL`$ and using the summable tail gives the additive error of (1) for the correction product. Omitting the primes of $`pQ`$ replaces their $`P_\lambda`$ by 1. Each such $`P_\lambda=1+O(1/\lambda)`$ uniformly, so this costs $`O((\log L)^{O(1)}\sum_{\lambda\mid pQ}1/\lambda)`$ in the correction product. No division by a potentially zero small-prime correction occurs. Replacing $`1/\varphi(Q)`$ by $`1/Q`$ has the same relative large-prime cost.

The product of the $`B_\lambda`$ is a product of zeta functions and reciprocals. The expansion $`\zeta(1+w_S/L)=L/w_S+O(1)`$ gives a factor $`L^{-1}`$ per position and the multiplier

```math
 K_{J_i}(w)=\prod_{\varnothing\ne S\subseteq J_i} w_S^{(-1)^{|S|+1}} .
```

The relative error here is $`O(L^{-1/2})`$ on the restricted frequencies. Each multiplier grows at most polynomially, since $`\Re w_S=|S|`$. Integrating the product of these multipliers against the product of the transforms gives $`\mathcal C`$. This proves factorization for disjoint groups of functions and continuity uniform on compact smooth families. A single coordinate gives $`w_\gamma`$ and a double coordinate gives $`w_1w_2/(w_1+w_2)`$, recovering the derivative rule by integration of the exponential in the shared argument. The calculation applies at each common $`u`$ in the density integral. Thus replacing the smooth parameter $`z`$ by $`y`$ costs $`o(1)`$ after averaging and normalization.

For $`v_R`$ distinct positions in the weight, the marked density now contains $`L^{-v_R-1}`$ from the divisor positions including the quotient, and the extra prime density is

```math
 \frac{1+O(1/L)}{pL(1-\log p/L)} .
```

The matched subsets and averaged singular series give the weight norm divided by itself as in §2. The normalization $`L^2`$ cancels the remaining two factors of $`L^{-1}`$. In the comparison only the quotient and $`L`$ remain. The sums of $`1/Q`$ give $`\prod_l dx_l/x_l`$ by Mertens' theorem, and (5) cancels $`H_s`$ when present. Excluding equal prefix primes or $`p=q_l`$ costs at most a constant times $`\sum_{\lambda>Z}\lambda^{-2}=o(1)`$ on the compact ranges with common lower prime bound $`Z\to\infty`$. This proves (7), including the extension to bounded Riemann-integrable tests on compact ranges by the same reciprocal sums. Omitting the quotient position and prefix removes one factor of $`L^{-1}`$ and proves (8).

### Three estimates used below

* A squared one-variable detector $`D_F^2`$ has constant $`\int |F'|^2`$. For four copies with $`F(x)=\psi(x/h)`$ and fixed smooth compact $`\psi`$, the constant is $`O_\psi(1/h)`$. Indeed the one-position density sum is identical with logarithmic parameter $`hL`$ and profile $`\psi`$. Applying the density evaluation with both parameters for fixed $`h>0`$ gives precisely the factor $`1/h`$.
* Suppose only that $`q_l>L^A`$, $`y\ge\delta>0`$ and (6) has fixed slack. For a fixed squared detector and bounded nonnegative coefficients $`g_Q`$ on ordered tuples with $`\sum_Q g_Q/Q=O(1)`$, we have

```math
 \mathcal L\left(\sum_{Q\mid Y}^{\rm ord}g_Q D_F(M)^2\right)
 \le \left(\int |F'|^2+o(1)\right)\sum_Q g_Q/Q+o(1).
 \tag{9}
```

  Choose $`A`$ sufficiently large after fixing the profiles and ranks. The square-divisor estimate above still applies. The density errors are uniform before summation against $`g_Q/Q`$, and omitting $`p=q_l`$ only decreases the nonnegative leading bound. The discrepancy estimates already sum absolute errors. This proves (9) even as some $`x_l`$ approach zero.
* For fixed $`0<t<1/20`$ majorize the prime cofactor in $`S_t`$ at the second position by $`D_G^2`$. Formula (7) with one prefix prime gives $`M_{ih}(U,S_t)\le K\log 2/H_t+o(1)\le K+o(1)`$. The budget is at most $`2t+1/10+2\rho_j<1-2s`$. This includes $`s=t`$ at distinct positions. With no prefix the same detector gives $`M_{ih}(U,P)\le K+o(1)`$. The leading bounds are absolute for our choice of $`G`$. The errors need only tend to zero at fixed parameters.

## 5. Small factors and prime powers

Write $`\omega(Y)`$ for the number of distinct prime divisors and $`\Omega(Y)`$ for their number with multiplicity. For fixed $`r\ge1`$ and either functional, write $`t_i=\log q_i/L`$ for the logarithms of the factors of $`Y`$ when $`\Omega(Y)=r`$. We need

```math
 \begin{aligned}
 \limsup_{X\to\infty}\mathcal L\left(
 1_{\Omega(Y)=r}\prod_i t_i\right)&\ll_r 1,
 \\ \limsup_{X\to\infty}\mathcal L\left(
 1_{\Omega(Y)=r,\ \min_i t_i\le\epsilon}\prod_i t_i\right)&\ll_r\epsilon
 \qquad(0<\epsilon<1/(4r)).
 \end{aligned}
 \tag{10}
```

The leading bounds hold independently of fixed $`j,s`$ in their stated ranges. First we prove the unweighted estimates

```math
 A_{ih} E[U(u+a)1_{\omega(u+c)\le r}]\ll L^{-2+o(1)},\qquad
 E[1_{\omega(u)\le r}]\ll L^{-1+o(1)}.
 \tag{11}
```

Set $`\theta=1/(4r)`$. If some prime $`q\le X^\theta`$ has full power in $`Y`$ above $`X^{2\theta}`$, discard that integer. Summing over bases the proportion of multiples of the first such power costs $`O(X^{-\theta}+X^\theta/X)`$. For every other integer counted in (11), let $`Q`$ contain exactly the full prime powers with bases at most $`X^\theta`$. Then $`Q\le X^{1/2}`$ and $`Y/Q`$ has no prime divisor at most $`X^\theta`$.

Fix $`p,Q`$ as in §4, now allowing powers in $`Q`$. In the two-position case $`(p,Q)=1`$ on contributing rows, since otherwise $`p>1`$ would divide the nonzero shift difference. On the resulting class write $`u=u_0+pQ n`$. The forms $`(u+a)/p`$ and $`(u+c)/Q`$ in $`n`$ have leading coefficients $`Q,p`$ and determinant up to sign $`a-c`$. Their product has two roots modulo every prime outside the divisors of $`B_0=2pQ|a-c|`$. The interval length is $`N=X/(pQ)\ge X^{2/5}`$. The integer $`n`$ must avoid those roots through $`z_0=N^\xi`$ for a fixed $`0<\xi<\min(\theta,1/100)`$, since the first form is a large prime and the second has no such small factor.

For clarity, here is an upper-bound sieve with room for the errors. Take $`D_0=N^{1/10}`$ and let $`P_0`$ be the product of primes up to $`z_0`$ not dividing $`B_0`$. Use squarefree indices dividing $`P_0`$. Put $`g_0(d)=2^{\omega(d)}/d`$, $`h_0(d)=\prod_{\lambda\mid d}2/(\lambda-2)`$ and $`G_0=\sum_{d\le D_0,\ d\mid P_0}h_0(d)`$. Choose coefficients by inversion from

```math
 \sum_{\substack{d\le D_0\\ l\mid d,\ d\mid P_0}}\lambda_d g_0(d)
 =\mu(l)h_0(l)/G_0\qquad(l\le D_0,\ l\mid P_0).
```

Then $`\lambda_1=1`$ and $`|\lambda_d|\le1/g_0(d)\le D_0`$. Squaring the sum of these coefficients over divisors of the product of the forms majorizes the sifted indicator. By the Chinese remainder theorem the main term is

```math
 N\sum_{d,e}\lambda_d\lambda_e g_0([d,e])
 =N\sum_l h_0(l)^{-1}\left(\sum_{l\mid d}\lambda_d g_0(d)\right)^2
 =N/G_0 ,
```

using $`1/g_0((d,e))=\sum_{l\mid(d,e)}1/h_0(l)`$. Endpoint errors are $`O(D_0^6)`$ since there are at most $`D_0^2`$ pairs, with coefficient products and numbers of roots each at most $`D_0^2`$. Under the full product measure proportional to $`h_0(d)`$ on divisors of $`P_0`$, the mean of $`\log d`$ is at most $`2\sum_{\lambda\le z_0}(\log\lambda)/\lambda=2\log z_0+O(1)`$. At least half the mass lies below $`D_0`$ for large $`X`$. Mertens' product gives $`G_0\gg(\log z_0)^2/(\log L)^{O(1)}`$. Indeed $`\log B_0=O(L)`$, so excluded primes through $`L`$ cost at most a power of $`\log L`$ and larger excluded primes have bounded reciprocal sum. The count is $`O_r(NL^{-2}(\log L)^{O(1)})`$. For the one-position count use just $`u/Q`$, $`N=X/Q`$, $`g_0(d)=1/d`$ and $`h_0(\lambda)=1/(\lambda-1)`$ multiplicatively. This saves one power of $`L`$.

The sum of $`1/Q`$ is bounded by $`\sum_{l=0}^r(\sum_{q\le X^\theta}1/(q-1))^l\ll_r(1+\log L)^r`$ over prime bases. The sum over $`p`$ costs $`O(1)`$. This proves (11).

In (10) a factor at most $`L^A`$ gives $`\prod_i t_i\ll_{r,A}(\log L)/L`$. By Hölder, boundedness of $`U`$, (2) and (11), its total contribution is at most

```math
 O_{j,r,A}\left(L^2\frac{\log L}{L}(L^{-2+o(1)})^{3/4}\right)=o(1).
```

The comparison costs $`O_{r,A}(L(\log L/L)L^{-1+o(1)})=o(1)`$. Repetitions above $`L^A`$ cost $`o(1)`$ by §4 with $`A`$ sufficiently large. Among the remaining squarefree integers take as prefix just the primes through $`X^\theta`$, in all orders for an upper bound. Their product is at most $`X^{1/4}`$. The remaining quotient has a squared detector equal to 1, using a smooth profile of value 1 at zero and budget $`1/(10r)<\theta`$. Apply (9) at each prefix length, weighting its primes by $`\prod_{q\mid Q}(\log q/L)`$ and bounding the other factors by 2 each. The total support is at most $`1/4+1/(5r)+2\rho_j<1-2s`$. Since $`\sum_{q\le X^\alpha}(\log q)/(qL)=\alpha+O(1/L)`$ for fixed $`\alpha>0`$, the reciprocal sums are bounded, including the empty prefix. If the minimum is at most $`\epsilon`$ then at least one prefix prime lies below or at $`X^\epsilon`$, saving $`O_r(\epsilon)`$ in the limit. This proves (10).

## 6. Comparing the quadratic divisor sum

From here $`o_*(1)`$ means an error whose absolute iterated upper limit is zero. For $`U=S_s`$ this means

```math
 \limsup_{s\downarrow0}\limsup_{j\to\infty}
 \limsup_{X\to\infty}|\mathrm{error}|=0 .
```

Omit the outer $`s`$ limit for $`U=P`$, and use only $`X\to\infty`$ for $`\mathcal E_0`$. Every test and rank is fixed before these limits. In (10) the upper-limit constants are uniform as indicated, while the threshold in $`X`$ may depend on $`j,s`$, the rank and the cutoffs.

For $`\Lambda_2=\mu * \log^2`$ (Dirichlet convolution) and a compact interior prefix test as in (7), we claim

```math
 \mathcal L\left(\sum_{Q\mid Y}^{\rm ord}g(x)
                 \frac{\Lambda_2(M)}{L^2}\right)
 =2\int g(x)y\prod_l\frac{dx_l}{x_l}+o_*(1).
 \tag{12}
```

The argument follows Bombieri's asymptotic sieve, using the smooth truncation in Terence Tao's *Notes on the Bombieri asymptotic sieve*, (11)–(18), <https://terrytao.wordpress.com/2016/07/17/notes-on-the-bombieri-asymptotic-sieve/>. A fixed positive cost in (6) from the weight or the prime factor would prevent taking the truncation all the way to the endpoint. We first keep the truncation fixed.

Take $`\delta>0`$ with all $`x_l,y\ge\delta`$ on the support. There are $`O_{d,\delta}(1)`$ eligible prefixes per integer. In this section the window indices are suppressed and $`h`$ denotes a cutoff parameter. Choose $`0<h<\delta/16`$ sufficiently small that (10) applies at $`\epsilon=h/8`$ for ranks $`d+1,d+2`$. Choose smooth cutoffs bounded between zero and one on the positive axis, with $`\chi(v)=1`$ for $`v\le1`$ and zero for $`v\ge2`$, and $`\psi(0)=1`$ supported below $`1/8`$ on that axis. Set

```math
 V=D_{\psi(\cdot/h)}(M),\qquad
 F_z(v)=(z-v)^2\big(1-\chi((z-v)/h)\big).
```

Use the stated value 1 of $`\chi`$ also for negative arguments. Then $`F_z`$ vanishes for $`v\ge z-h`$. The expression $`V^2D_{F_z}(M)`$ fits (7) whenever $`2\rho_j+2s<h/2`$ and $`X`$ is sufficiently large, since its total cost including the prefix and weight is at most

```math
 1-y+2\rho_j+2(h/8)+z-h
 =1+2\rho_j-3h/4+O(1/L)<1-2s-h/8.
```

The parameter derivatives have the same support bound. Thus the smoothed expressions under the two functionals have the same main term. For the semiprime source this means choosing sufficiently small fixed $`s`$ for this $`h`$, then sufficiently large fixed $`j`$, then taking $`X`$ large. We estimate the error of the replacement separately for each functional. For the unweighted comparison $`\mathcal E_0`$ take $`s=0`$ and omit the weight cost from (6).

### Inserting the square

The finite difference of $`(z-v)^2`$ over the distinct prime divisors of $`M`$ gives $`\Lambda_2(M)/L^2`$. Three or more distinct prime divisors give zero. For $`M=q^\alpha`$ it is $`(2\alpha-1)t_q^2`$, and for $`M=q^\alpha r^\beta`$ with distinct primes it is $`2t_q t_r`$, where $`t_q=(\log q)/L`$. In particular $`|V|\le4`$ on the nonzero terms since at most four squarefree divisors occur.

Repetitions at primes above $`L^A`$ are negligible as in §4, including coincidences between the prefix and the quotient. If $`M`$ has a prime factor $`q\le L^A`$ and the coefficient is nonzero, the formulas just given and $`\alpha t_q\le2`$ bound the coefficient by $`O_A((\log L)/L)`$. In this case $`\omega(Y)\le d+2`$. By (11) and the same Hölder estimate as in §5, the total is $`o(1)`$ with or without $`V^2`$. This disposes of prime powers of arbitrary multiplicity.

On the remaining squarefree integers, insertion of $`V^2`$ is exact unless a factor of $`M`$ is at most $`X^{h/8}`$. On the nonzero terms the quadratic coefficient is bounded by a constant depending on $`d,\delta`$ times the product of all the normalized prime logarithms of $`Y`$, since prefix logarithms are at least $`\delta`$. Now (10) at ranks $`d+1,d+2`$ gives an insertion cost $`O_{g,\delta}(h)`$ in upper limit.

### Removing the end of the divisor sum

Here the bound is needed on **all** integers, including those where the original finite difference vanished. Put $`R_0=\mathop{\mathrm{rad}}M`$ and $`w_M=\log(M/R_0)/L`$. Complement each squarefree divisor $`d'`$ by $`e'=R_0/d'`$. Then $`\mu(d')=\mu(R_0)\mu(e')`$ and $`z-\log d'/L=w_M+\log e'/L`$. Therefore

```math
 \frac{\Lambda_2(M)}{L^2}-D_{F_z}(M)=\mu(R_0)D_{H_{w_M}^{\,*}}(M),
 \qquad H_w^{\,*}(v)=(v+w)^2\chi((v+w)/h).
```

The right side is zero for $`w_M\ge2h`$. Its absolute value is bounded pointwise by

```math
 |D_{H_0^{\,*}}(M)|+\int_0^{2h}|D_{\partial_w H_w^{\,*}}(M)|\,dw .
```

This integral handles the dependence of $`w_M`$ on the integer. Let $`\mathcal J`$ denote either positive functional with the ordered prefix sum weighted by $`|g|`$. For fixed $`h`$ the following bounds hold in upper limit by (7),

```math
 \mathcal J(V^4)\ll_g h^{-1},\qquad
 \mathcal J(D_{H_0^{\,*}}^2)\ll_g h^3,\qquad
 \sup_{0\le w\le2h}\mathcal J(D_{\partial_w H_w^{\,*}}^2)\ll_g h .
```

The quotient budgets are at most $`h/2,4h,4h`$ respectively. The first bound uses the fourth-power scaling in §4. For the second and third, the derivatives in $`v`$ are respectively $`O(h)`$ and $`O(1)`$ on an interval of length at most $`2h`$. The families have bounded smooth seminorms for each fixed $`h`$, uniformly in $`w`$. Cauchy–Schwarz after inserting $`V^2`$ now gives cost

```math
 O_g\big(h^{-1/2}(h^{3/2}+2h\,h^{1/2})\big)=O_g(h).
```

Combining both costs, the absolute iterated upper limit of the difference between the two original functionals in (12) is $`O_{g,\delta}(h)`$. Now let $`h\downarrow0`$. No estimate at total support exactly one has been used.

### Evaluating the comparison

The identity $`\Lambda_2=\Lambda\log+\Lambda*\Lambda`$ follows by multiplying $`1*\Lambda=\log`$ by $`\log n`$ and convolving with $`\mu`$. The first summand sums to $`\sim Z\log Z`$ through $`Z`$ by the prime number theorem. For the convolution first keep the first argument through $`Z^{1-\nu}`$ for fixed $`0<\nu<1`$. The prime number theorem applies uniformly to the second sum, giving $`((1-\nu)+o(1))Z\log Z`$ by $`\sum_{n\le v}\Lambda(n)/n=\log v+O(1)`$. The rest costs $`O(Z(\nu\log Z+1))`$ by the Chebyshev bound. Letting $`\nu\downarrow0`$ yields $`\sum_{M\le Z}\Lambda_2(M)\sim 2Z\log Z`$. For $`Z=X/Q\ge X^\delta`$ this gives, uniformly,

```math
 \frac1{XL}\sum_{X/Q\lt M\le2X/Q}\Lambda_2(M)=\frac{2y+o(1)}{Q}.
```

Sum over the ordered prefixes by Mertens' theorem. This proves (12).

## 7. Finite moments and the two prime replacements

Fix $`i,h`$ and a source $`U`$. Throughout this section $`c=M_{ih}(U,P)`$ is the **finite-parameter** value, bounded in upper limit by §4. For $`r\ge1`$ define a symmetric positive functional on continuous tests on $`[0,2]^r`$ by

```math
 B_r(f)=\mathcal E\left(
 \sum_{Y=q_1\cdots q_r}^{\rm ord,distinct}
 f(t_1,\ldots,t_r)\prod_{l=1}^r t_l\right),\qquad
 t_l=\log q_l/L .
```

The factors in the sum are primes. At each fixed rank the masses are bounded in upper limit by (10), allowing a factor $`r!`$ for orderings. We have $`\sum t_l=1+O(1/L)`$ and $`B_1(1)=c+o_*(1)`$. On $`\Delta_r=\{t_i\ge0,\ \sum_i t_i=1\}`$ let $`dt`$ denote Lebesgue measure in the first $`r-1`$ coordinates, of mass $`1/(r-1)!`$, with unit mass at rank one.

For each fixed continuous test $`f`$ of the first $`r-1`$ coordinates we have

```math
 B_{r+1}(f)+B_r(t_r f)=2\int_{\Delta_r} t_r f\,dt+o_*(1).
 \tag{13}
```

Indeed use (12) with prefix length $`r-1`$ and multiply its test by $`\prod_{l<r}x_l`$. First cut off continuously away from all faces. A prime remainder gives $`t_r^2`$, hence $`B_r(t_r f)`$. Two distinct remaining primes give $`2t_rt_{r+1}`$ accounting exactly for the two orders, with no additional factorial. Repetitions are negligible by §6. For the cutoff removal, a small prefix logarithm is already a small factor. A small residual $`y`$ forces every remaining logarithm to be small up to $`O(1/L)`$. Apply (10) at the two fixed ranks, then send the cutoff margin to zero. The simplex integral has the same convergence by boundedness. Rank one uses the empty prefix with scalar test.

For these tests $`\int_{\Delta_{r+1}} f\,dt=\int_{\Delta_r} t_r f\,dt`$ by integrating the final split coordinate. Subtract the alternating model by setting

```math
 a_r=1+(-1)^{r-1}(c-1),\qquad
 \Gamma_r(f)=B_r(f)-a_r\int_{\Delta_r}f\,dt .
```

Since $`a_r+a_{r+1}=2`$, the right side of (13) for $`\Gamma`$ is just $`o_*(1)`$. Starting at $`\Gamma_1(1)=o_*(1)`$, symmetry and the sum of the coordinates give

```math
 \Gamma_{r+1}(1)=-\Gamma_r(1)/r+o_*(1)=o_*(1)
```

inductively. For $`r\ge2`$ put $`x=t_1`$. Symmetry of the other $`r-1`$ coordinates gives, for each fixed continuous $`f`$,

```math
 \Gamma_{r+1}(f(x))=-\frac{\Gamma_r((1-x)f(x))}{r-1}+o_*(1).
```

Replacing their sum by $`1-x`$ costs $`o_*(1)`$ by the bounded masses. Iteration gives

```math
 \Gamma_2((1-x)^n)=(-1)^n n!\,\Gamma_{n+2}(1)+o_*(1)=o_*(1)
 \qquad(n\ge0\text{ fixed}).
```

This is the homogeneous projection argument of Karalis and Cleveland, Proposition 4.1, Step 1, <https://zenodo.org/records/25349427/files/Prime-gaps-of-at-most-six-under-the-Elliott-Halberstam-conjecture.pdf#page=5>, applied with the alternating sign and only one projected coordinate. Polynomial approximation on $`[0,2]`$ and bounded total variations now give

```math
 B_2(f(x))=(2-c)\int_0^1 f(x)\,dx+o_*(1)
 \tag{14}
```

for each continuous $`f`$. Only finitely many ranks are used at any fixed accuracy. In particular positivity on the constant test gives $`(c-2)_+=o_*(1)`$. Taking $`U=P`$ proves the diagonal bound in (4). The value of the parity parameter $`c-1`$ is still undetermined.

Fix $`0<t<1/20`$. Use the test equal to $`1/(H_t x(1-x))`$ on $`(t,2t]`$ and zero elsewhere. Bracket it by continuous functions whose integrals on $`[0,1]`$ differ arbitrarily little. Positivity of $`B_2`$ and boundedness of $`|2-c|`$ in upper limit justify (14) for this test even at its endpoints. On its support $`t_2=1-x+O(1/L)`$, and exactly one ordering puts the smaller prime in that range. The replacement of $`1-x`$ by $`t_2`$ in the denominator costs $`o_*(1)`$ since the test stays away from 0 and 1. Thus

```math
 M_{ih}(U,S_t)+M_{ih}(U,P)=2+o_*(1).
 \tag{15}
```

For $`U=P`$ this holds in the order $`X\to\infty`$ then $`j\to\infty`$. For $`U=S_s`$ it holds in the order $`X\to\infty`$, $`j\to\infty`$, then $`s\downarrow0`$. **The target $`t`$ remains fixed throughout the second application.** Setting $`t=s`$ would move the test while the margin in (6) is being recovered. We have only the upper bound of §4 for equal semiprime ranges at distinct positions.

## 8. Removing equal positions and completing the proof

Fix any countable decreasing sequence of exponents in $`(0,1/20)`$ tending to zero. By the bounds in §§3–4, we can take common subsequences for all windows and all pairs of indicators $`P,S_s`$ in this list, first in $`X`$ at each $`j`$, then in $`j`$, by diagonal selection of bounded real moments. Write $`m_{ih}(U,V)`$ for these iterated limits, preserving $`m_{ih}(P,P)=c_{ih}`$.

Apply (15) with $`U=P`$ and each fixed $`s`$ as target. Exchanging the positions gives $`m_{ih}(S_s,P)=m_{hi}(P,S_s)=2-c_{ih}`$. Applying (15) again, now with $`U=S_s`$ and fixed $`t`$ from the list, gives

```math
 \lim_{s\downarrow0} m_{ih}(S_s,S_t)=c_{ih}.
 \tag{16}
```

Here $`s`$ runs down the list. The absolute upper-limit formulation of (15) ensures this for the chosen inner limits, independently of the subsequences.

For any fixed $`N`$ choose $`N`$ decreasing exponents from the list with disjoint intervals $`(s,2s]`$ so that for distinct chosen $`s,t`$,

```math
 |m_{ih}(S_s,S_t)-c_{ih}|\le1/N\quad\text{for every }i,h .
```

Choose each new exponent by (16) against the finitely many earlier targets. Reversing the order of two exponents just exchanges the windows. Put

```math
 T_N=\frac1N\sum_{s\ {\rm chosen}} S_s,\qquad
 B_i^{(N)}=\frac L{|I_i|}\sum_{a\in I_i}T_N(u+a).
```

By (8) the first moments $`E[W_j B_i^{(N)}]`$ tend to 1 in the inner limits. In $`E[W_j B_i^{(N)} B_h^{(N)}]`$ the distinct-position part tends to $`c_{ih}+O(1/N)`$. Indeed the equal-exponent terms have weight $`1/N`$ in total and are bounded by §4. When $`i=h`$ the distinct-position normalization contributes the factor $`(|I_i|-1)/|I_i|\to1`$.

Only $`i=h`$ admits equal positions. The uniqueness of the contributing small prime and the disjoint intervals give $`T_N^2\le T_N/(N\log 2)`$ pointwise. The extra term is therefore bounded by

```math
 \frac{L^2}{|I_i|^2}E\left[W_j\sum_{a\in I_i}T_N(u+a)^2\right]
 \le\frac{L}{|I_i|N\log 2}\, E[W_j B_i^{(N)}],
```

with iterated upper limit at most $`1/(bN\log 2)`$. For any fixed real vector $`\alpha`$ use

```math
 0\le E\left[W_j\left(\sum_i\alpha_i(B_i^{(N)}-1)\right)^2\right].
```

By (2) and the preceding bounds, taking the two inner limits gives
$`\sum_{i,h}\alpha_i\alpha_h(c_{ih}-1)\ge -O_{b,k}(1/N)\|\alpha\|_2^2`$, using an upper limit for the equal-position term if necessary. Only now let $`N\to\infty`$. This proves positive semidefiniteness in (4), with the all-ones matrix subtracted, and completes the contradiction in §3 for integral blocks.

For real $`X`$ apply the integral result at $`\lfloor X\rfloor`$ with a fixed strictly interior gap interval and a larger fixed exterior threshold. The logarithm ratio tends to 1. The block endpoints change by at most two units, costing at most a bounded number of pairs. Decreasing the positive constant if necessary proves the theorem for all sufficiently large real $`X`$. $`\square`$

## 9. Comparison with earlier results and verification scope

### Which distribution hypothesis is used?

The assumption (EH) is Hypothesis 1.1 of Chris Karalis and Robert Cleveland, *Prime gaps of at most six under the Elliott–Halberstam conjecture*, <https://zenodo.org/records/25349427/files/Prime-gaps-of-at-most-six-under-the-Elliott-Halberstam-conjecture.pdf#page=1>. D. H. J. Polymath, Definition 2.1 and Claims 2.2 and 2.6, [p. 5](https://arxiv.org/pdf/1407.4897v4#page=5) and [p. 6](https://arxiv.org/pdf/1407.4897v4#page=6), distinguish ordinary EH for the prime discrepancy from generalized EH (GEH) for specified divisor-bounded Dirichlet convolutions with a Siegel–Walfisz condition on one input.

For clarity, the dyadic von Mangoldt form of ordinary EH at every fixed level below 1 suffices for (EH). Fix $`Q=x^{1-\epsilon}`$. Decompose an endpoint sum down to size $`x^{1-\epsilon/2}`$ into dyadic intervals. On all larger pieces there is fixed exponent slack for $`Q`$. Rounding and endpoint inclusion cost $`O(Q\log^2 x)`$ in all. The remainder is negligible by summing the trivial progression bound $`O((x^{1-\epsilon/2}/q+1)\log x)`$ and its mean term over $`q\le Q`$. To center on interval length, use the prime number theorem with arbitrary log-power savings and $`\sum_{q\le Q}1/\varphi(q)\ll\log(2Q)`$. The removed mass at primes dividing $`q`$ is $`O(\log^2 x)`$ per modulus before division by $`\varphi(q)`$.

For prime powers of exponent at least two let $`\mathcal P`$ be their set through $`x`$, of size $`O(\sqrt x\log x)`$, and let $`m_q`$ be its maximum class count. Two different elements can coincide modulo at most $`x^{o(1)}`$ moduli by the divisor bound on their difference. Thus

```math
 \sum_{q\le Q}m_q
 \le Q+\left(Q\sum_{q\le Q}m_q(m_q-1)\right)^{1/2}
 \le Q+\sqrt Q\,|\mathcal P|x^{o(1)} .
```

This absorbs the logarithmic weights. Partial summation to prime counts uses the same argument at each common intermediate endpoint above the cutoff, with fixed slack, and the trivial bound below it. This proves the required implication. Throughout §§4–7 the distribution estimate is applied to a prime cofactor once its smaller partner is fixed. Its full cost in the allowed exponent is visible in (6).

### Benatar and the normalized limit set

Jacques Benatar, *Goldbach versus de Polignac numbers*, v3, Proposition 1.2, <https://arxiv.org/pdf/1505.03104v3#page=2>, states under $`\mathrm{EH}^*[\theta]`$ for some $`2/3<\theta<1`$ that the set $`\mathscr L`$ of limit points of $`(p_{n+1}-p_n)/\log p_n`$ satisfies

```math
 \liminf_{T\to\infty}\frac{\mathop{\mathrm{meas}}(\mathscr L\cap[0,T])}{T}
 \ge 2/3 .
```

Equation (4.3), <https://arxiv.org/pdf/1505.03104v3#page=13>, gives a difference in $`\mathscr L`$ from any three ordered distinct nonnegative centers. Theorem 1.1 of that paper, with a distribution level above one half, concerns a separate Goldbach and de Polignac alternative.

The modified hypothesis in (4.1), <https://arxiv.org/pdf/1505.03104v3#page=9>, asks, for sufficiently small fixed $`\epsilon>0`$ depending on $`\theta`$, $`0<c<\theta`$ and squarefree $`q_0`$ with largest prime factor at most $`N^{\epsilon/\log\log N}`$, for the bound

```math
 \sum_{\substack{q\le N^{\theta-c}\\q_0\mid q\\(q,Z(N^{2\epsilon}))=1}}
 \max_{(a,q)=1}\left|\psi(N;q,a)-\frac N{\varphi(q)}\right|
 \ll_{A,c}\frac N{\varphi(q_0)(\log N)^A}.
```

Here $`Z`$ is the exceptional prime from Benatar's Lemma 4.1, or 1 when there is no exceptional modulus. Simply restricting the ordinary EH sum to these moduli gives no extra factor $`1/\varphi(q_0)`$ when $`\varphi(q_0)`$ grows faster than all fixed log powers. The exponent ranges also differ. We use no equivalence between the hypotheses.

Even the complement of $`(1,2)`$ in $`[0,\infty)`$ meets every three-center difference set, since two adjacent differences in $`(1,2)`$ have sum greater than 2. An assertion of this type leaves room for a missed interval. The theorem here supplies positive frequency in each prescribed fixed open interval in every sufficiently large block, with both exterior inequalities.

### Sieve and parity precedents

* William Banks, Tristan Freiberg and James Maynard, Theorem 1.1, <https://arxiv.org/pdf/1404.5094v2#page=2>, obtained a difference among nine centers unconditionally. Jori Merikoski, Theorem 1, <https://arxiv.org/pdf/1811.03008v3#page=2>, obtained four. His Remark 2, <https://arxiv.org/pdf/1811.03008v3#page=6>, explains the sufficiency of a coefficient strictly below 2 in his pair estimate. Our diagonal bound reaches 2. The separate matrix constraint in (4) is essential here.
* Goldston, Pintz and Yıldırım, Theorems 1 and 4, <https://arxiv.org/pdf/1103.3986#page=1> and <https://arxiv.org/pdf/1103.3986#page=2>, give a positive proportion of gaps below each fixed positive normalized threshold unconditionally and a corresponding short span for triples under EH. Two lower bounds on cumulative counts do not give a lower bound for the intervening interval.
* Tao's account cited in §6 discusses scalar parity ambiguity for a shifted prime under EH and a two-site semiprime comparison under GEH. Karalis and Cleveland, <https://doi.org/10.5281/zenodo.25349427>, use ordinary EH with a change of prime variable. Their Theorem 1.2 and Corollary 1.3, <https://zenodo.org/records/25349427/files/Prime-gaps-of-at-most-six-under-the-Elliott-Halberstam-conjecture.pdf#page=2>, concern an admissible triple of affine forms. When two prime-pair counts through one form are negligible on the triple scale, they obtain two primes with that form a semiprime in successive limits. They deduce gaps at most six infinitely often under EH. We use the ideas of their homogeneous projection and their prime-cofactor calculation in Proposition 8.2, Step 1, [p. 12](https://zenodo.org/records/25349427/files/Prime-gaps-of-at-most-six-under-the-Elliott-Halberstam-conjecture.pdf#page=12) and [p. 13](https://zenodo.org/records/25349427/files/Prime-gaps-of-at-most-six-under-the-Elliott-Halberstam-conjecture.pdf#page=13). We prove the needed identities here for the weighted pair averages. Their triple theorem is not an input.
* For comparison, Maynard's Theorem 1.4, <https://arxiv.org/pdf/1311.4600#page=3>, gives a bound of 12 for the lower limit of consecutive gaps under EH. Polymath's Theorem 1.4(xii), <https://arxiv.org/pdf/1407.4897v4#page=3>, gives six under GEH. Xinrui Li, <https://hexagonmath.org/pdf/2612.03948v1#page=1>, uses parity alternation under GEH for a bounded-gap alternative. Brice Pouly, <https://hexagonmath.org/pdf/2611.01206v1#page=1>, studies localization of parity defects in correlations of divisor weights. The present argument gives no improved bound for a fixed integer gap.

### Exterior isolation and frequency

OpenAI, Theorem 1.1, <https://raw.githubusercontent.com/openai/math/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Positive-lower-density-of-large-prime-gaps-September-25-2026/main.pdf#page=1>, gives positive frequency in the upper tail of the gap distribution. Yuchen Ding, Huixi Li and Zihan Zhang, Theorem 1.4, <https://arxiv.org/pdf/2612.11137#page=4>, place a large gap on each side of one prime for a positive fraction of primes. Here the two large gaps flank a pair of consecutive primes whose own separation lies in a prescribed interval. Huixi Li and Chaohang Ma, Theorem 1.3, <https://arxiv.org/pdf/2612.31565#page=3>, bound the lower Banach density of fixed integer gaps recurring infinitely often. That quantifier does not prescribe the block of occurrence.

The unconditional work of OpenAI Codex and Cinna Davis cited in §2 gives frequencies across several candidate distances, with exterior gaps measured outside an entire string. Its choice of multiplier can vary and it also addresses narrower ranges than the fixed widths here. In this proof the extra distribution hypothesis enters the successive replacements used to obtain (4). The suppression argument in §§2–3 alone does not select a prescribed interval.

**Verification scope.** This is a written conditional proof. Internal mathematical reviews covered the weighted progression comparison, small-factor estimates, finite moments, geometric argument and how they fit together in the manuscript. This text incorporates the resulting revisions. We invoke the mixed moment formula (1) from the cited OpenAI preprint. The comparisons above concern the stated results and the indicated arguments. They do not constitute independent verification of all the cited papers or an exhaustive priority search. No formal verification is claimed. The proof gives neither an asymptotic law for prime gaps nor counts of prime pairs at a specified individual shift. An unconditional derivation or replacement of (4) remains open here.
