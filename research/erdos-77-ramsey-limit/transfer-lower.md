# Lower tails and the sharp cut distance for logarithmic homogeneous sets

OpenAI Codex and Cinna Davis, 26 December 2026

For a sample of order $`m`$, the lower bound on the clique number of an admissible color survives ordinary cut error $`m^{-2+o(1)}`$. The proof controls a fractional moment of the number of ways to complete a partial clique. Combining this with the companion upper bound gives the two-sided law for the largest homogeneous set at cut error $`o((\log m)^2/m^2)`$ for every fixed target. Given any positive multiple of this scale, we construct a two-part target depending on that multiple for which the law fails. We also bound the fraction of exceptional samples in terms of measurable restrictions of the target.

## 1. Statements and conventions

Use natural logarithms and put $`L=\log m`$. A graphon is a measurable symmetric function from the unit square to $`[0,1]`$. For a fixed target $`P`$ and a sampling kernel $`Q=Q_m`$, consider either experiment.

* Draw $`m`$ independent uniform labels. Given these labels, include each unordered pair of distinct positions independently with probability $`Q(x_i,x_j)`$.
* Take a uniform induced subgraph on $`m`$ vertices of a deterministic graph on $`N\ge m`$ vertices. Here $`Q`$ is its adjacency graphon with equal vertex cells. In two colors put zero on red diagonal cells and use the exact complement for blue, including those cells.

Write $`\omega_m`$ for the clique number of the color considered. For red target $`W`$ and blue target $`1-W`$, let $`H_m`$ denote the larger of the two clique numbers. For measurable rectangles define

```math
 \|F\|_\square=\sup_{A,B}\left|\int_{A\times B}F\right|,
 \qquad
 \delta_m=\delta_\square(Q,P)=\inf_{\phi,\psi}\|Q^\phi-P^\psi\|_\square .
```

Use common measure-preserving pullbacks with the same map on both coordinates of each kernel. Complementation preserves this distance. Put

```math
 \begin{aligned}
 e_k(P)&=\mathop{\mathrm{ess\,inf}}_{x_1,\ldots,x_k}
 \frac1{\binom k2}\sum_{i\lt j}-\log P(x_i,x_j),
 \\ e(P)&=\lim_{k\to\infty}e_k(P),\qquad
 c(P)=2/e(P),\qquad L(W)=\max\{c(W),c(1-W)\}.
 \end{aligned}
```

The labels in the essential infimum are independent and uniform. We take $`-\log0=\infty`$, $`2/0=\infty`$ and $`2/\infty=0`$. Deleting each position in turn and averaging shows that $`e_k`$ is nondecreasing. All finite tuple laws are unchanged by pullback.

A color $`P`$ is **admissible** if a countable measurable partition up to null sets and a common $`b>0`$ exist with $`P\ge b`$ almost everywhere on each part square. Between parts the probabilities may vanish. A positive-mass part gives $`e(P)\le\log(1/b)`$.

**Theorem 1 (lower tail).** Fix an admissible $`P`$ and a finite $`0<a<c(P)`$. In either experiment, if $`\delta_m\le m^{-2+o(1)}`$, then $`\Pr(\omega_m\ge aL)\to1`$. In fact there are constants $`b_1,b_2>0`$ such that, except with probability at most $`e^{-b_1m}`$ for all large $`m`$, deleting any set of at most $`b_2m`$ sampled vertices still leaves a clique of size at least $`aL`$.

The exponent hypothesis means an eventual upper bound $`m^{-2+\epsilon_m}`$ for some real sequence $`\epsilon_m\to0`$. The threshold and target are fixed. We first prove convergence of the probability in Sections 2–4 and strengthen it in Section 7.

**Theorem 2 (sharp two-sided law).** In either experiment, for every fixed $`W`$,

```math
 \delta_m=o(L^2/m^2)\quad\Longrightarrow\quad
 \frac{H_m}{L}\xrightarrow{\Pr} L(W).                                  \tag{1}
```

Under the same hypothesis each admissible color converges individually after division by $`L`$ to its own coefficient. An infinite limit means divergence in probability. For an eventually positive deterministic budget $`h_m`$, the implication from $`\delta_m\le h_m`$ for all sufficiently large $`m`$ to this homogeneous limit for **every fixed target and every such sequence** holds for each experiment exactly when $`h_m=o(L^2/m^2)`$. Sections 5 and 6 prove the two directions.

**Theorem 3 (exceptional restrictions).** Use either $`X_m=\omega_m`$ with admissible target $`P`$ and $`C(P)=c(P)`$, or $`X_m=H_m`$ with arbitrary red target $`P=W`$ and $`C(P)=L(P)`$. Write $`P|E`$ for the kernel restricted to $`E^2`$ with normalized Lebesgue measure on $`E`$. For finite $`a>0`$ put

```math
 b(a)=\sup\{|E|: E\text{ measurable},\ |E|>0,\ C(P|E)\le a\},
 \qquad \sup\varnothing=0 .
```

In either experiment, for $`a_m\to a`$ and $`\delta_m\le m^{-2+o(1)}`$,

```math
 \limsup_{m\to\infty}\Pr(X_m\lt a_mL)^{1/m}\le b(a).                       \tag{2}
```

In the host experiment the probability is the fraction of exceptional induced subgraphs counted by vertex sets. For the homogeneous number the right side vanishes below $`2/\log 2`$. At that coefficient, a positive limsup forces a square of positive measure on which the target is fair. Sections 8–9 give the proof, including the size of that square. At the sharper cut rate of Theorem 2 and a fixed threshold coefficient, Section 10 gives a reverse bound in terms of the left limit of $`b`$.

The earlier transfer argument achieved $`m^{-4+o(1)}`$ for the lower bound. We use its localization, row weights, maximization over subsets of positions, truncation and overlap count. See <https://github.com/1337isnot1337/solved-conjectures/blob/4d75fdcac354826500bf3f47a6a3242564700beb/research/erdos-77-ramsey-limit/transfer.md#L78-L278>. The weighted discrepancy estimate occurs in the earlier upper argument at <https://github.com/1337isnot1337/solved-conjectures/blob/4d75fdcac354826500bf3f47a6a3242564700beb/research/erdos-77-ramsey-limit/transfer-upper.md>. To retain its saving in the fractional moment we allow missing factors and remove the pairs joining the partial clique to its extension first.

## 2. Regions, slots and the weighted cut bound

Put $`d=e(P)`$. Choose finite $`a<u<c(P)`$, $`D_*>d`$ and $`0<\sigma<1`$ with $`uD_*<2-2\sigma`$. This is possible also when $`d=0`$. Fix

```math
 \begin{gathered}
 t=\lfloor uL\rfloor,\qquad R=m^{2-\sigma},\qquad
 \alpha=\beta=\sigma/4,\quad q=1+\alpha,
 \\ \eta=\sigma^2/128,\qquad 0<\zeta<\eta(1-a/u).
 \end{gathered}
```

Choose a common representation with probability measure $`\mu`$ and rectangle error $`\delta\le\delta_m+m^{-5}`$. Suppress the maps and pull back the regions constructed on the target interval. Each of $`t`$ labeled positions, called slots, will carry an **unnormalized** restriction $`\mu_i`$ of $`\mu`$. Write $`\mu_U=\bigotimes_{i\in U}\mu_i`$, and let $`I_U`$ integrate a specified product on the pairs of $`U`$ against $`\mu_U`$. Empty products equal one and $`I_\varnothing=1`$.

We construct symmetric multipliers $`1\le r_{ij}\le r_{\max}=O(1)`$ and factors $`C_{ij}=r_{ij}P'`$, $`D_{ij}=r_{ij}Q'`$ from finite conditional expectations. We need

```math
 \prod_{j\ne i}r_{ij}\le R,\qquad
 0\le C_{ij}\le1,\quad 0\le D_{ij}\le r_{ij},\qquad
 I_{[t]}(C)\ge m^{-\zeta t},                                           \tag{3}
```

where the pointwise inequalities hold almost everywhere **on the assigned slot rectangles**. The discrepancy bound for bounded real tests will be

```math
 \left|\iint (D_{ij}-C_{ij})f(x_i)g(x_j)\,d\mu_i\,d\mu_j\right|
 \le r_{ij}\lambda\|f\|_{2,\mu_i}\|g\|_{2,\mu_j},
 \qquad \lambda=O(\delta m^{\sigma/8}).                               \tag{4}
```

### A fixed pattern and its row products

Choose $`H`$ large and $`\xi>0`$ small enough that $`u(\xi+\log(1/b)D_*/H)/2<\zeta/2`$. Fix $`k\ge2`$ with $`d+H/k<D_*`$. There is a positive-measure set of tuples in prescribed parts $`A_i`$ satisfying $`P(x_i,x_j)\ge q^0_{ij}>0`$ with

```math
 \frac{2}{k^2}\sum_{i\lt j}-\log q^0_{ij}+H/k\lt D_* .
```

Indeed the essential infimum with this normalization before adding $`H/k`$ is $`(1-1/k)e_k(P)\le d`$. Use the strict slack and a countable cover by choices of parts and positive rational thresholds. On finite grids starting at these thresholds and ending at one with successive ratios at most $`e^\xi`$, choose a coordinatewise maximal feasible pattern $`q_{ij}`$ of positive measure. Let $`p_{ij}`$ be the next grid value, or one at the top.

For any fixed $`\tau>0`$ there are disjoint positive-measure regions $`V_i\subset A_i`$ on whose cross rectangles $`P\le p_{ij}`$ almost everywhere and $`P\ge q_{ij}`$ except on at most a $`\tau`$ fraction. To see this, take a typical witness $`y`$ to the pattern and form

```math
 U_i=A_i\cap\bigcap_{h\ne i}\{x:P(x,y_h)\ge q_{ih}\}.
```

Off the top of a grid the raised-coordinate event is null. By Fubini its section with the other $`k-2`$ coordinates fixed is null for almost every witness. This section contains the pairs in $`U_i\times U_j`$ reaching the raised threshold. At the top the upper bound is automatic. As $`U_i`$ is defined using only the other coordinates, almost surely $`y_i`$ is a density point of $`U_i`$ on the witness event. Each pair is also a density point of its lower relation. Intersect the $`U_i`$ with sufficiently small dyadic intervals of the same length around the respective $`y_i`$. These intervals are disjoint almost surely for fine enough level, and intersecting with sets of relative density tending to one preserves the desired lower test.

Minimize $`z^TAz`$ on the probability simplex for $`A_{ii}=H`$, $`A_{ij}=-\log p_{ij}`$ off the diagonal. The uniform vector gives value below $`D_*`$. At a minimum, varying two positive coordinates gives $`(Az)_i=z^TAz`$ on the support. Also $`\sum_i z_i^2\le D_*/H`$. Round $`tz_i`$ on this support with bounded errors to obtain $`n_i`$ slots in $`V_i`$ summing to $`t`$. Use multiplier $`1/p_{ij}`$ between groups $`i,j`$ and one inside each group. A slot in group $`i`$ has log row product

```math
 t((Az)_i-Hz_i)+O(1)\le tD_*+O(1)\le(2-\sigma)L
```

eventually. The multipliers are bounded independently of $`m`$.

### Restricting the weight

Take conditional expectations $`P',Q'`$ on the square of one finite partition refining the regions and any host cells, with both $`L^1`$ errors at most $`e^{-m^2}`$. Approximate first by rectangular step functions to half the tolerance and use contraction of conditional expectation. The upper bounds on the regions persist. For a host $`Q'=Q`$. In independent sampling a coupling with common edge uniforms changes the graph with probability at most $`\binom m2 e^{-m^2}`$. We use this precision also for Section 7.

Averaging both set tests and integrating their level sets gives $`\|Q'-P'\|_\square\le\delta`$. There is a nonnegative step weight $`w`$ of integral one such that

```math
 \left|\iint (Q'-P')fg\,d\mu\,d\mu\right|
 \le 8K_G\delta
 \left(\int wf^2\,d\mu\int wg^2\,d\mu\right)^{1/2}.
```

Indeed the matrix of cell differences times both cell masses has bilinear norm on the real unit cubes at most $`4\delta`$ by splitting signs. Grothendieck factorization gives two Euclidean unit weights and operator norm at most $`4K_G\delta`$. See Pisier, Theorem 1.1 and (1.3)–(1.4), <https://webusers.imj-prg.fr/~gilles.pisier/grothendieck.UNCUT.pdf#page=3> and <https://webusers.imj-prg.fr/~gilles.pisier/grothendieck.UNCUT.pdf#page=4>. Average the two vectors of **squared** weights and divide by the positive cell masses to define $`w`$. Each probability vector is bounded by twice its average with the other. Jensen on each cell proves the display. For zero discrepancy one may take $`w=1`$. Restrict the region for each slot further to $`w\le m^{\sigma/8}`$ to define $`\mu_i`$. Zero extension of the two tests yields (4) with $`\lambda=8K_G\delta m^{\sigma/8}`$.

### A lower bound on the restricted product

We check the last part of (3) before and after averaging the kernel. Put $`c_0=1/(2k^k)`$. By Nikiforov, Theorem 1, <https://arxiv.org/pdf/math/0703554#page=1>, for large $`n`$ a graph with $`c_0 n^k`$ or more unordered $`k`$-cliques contains a complete $`k`$-partite subgraph with each side of size at least $`a_0\log n`$, for some $`a_0>0`$. Choose a fixed integer $`B_0`$ with $`B_0a_0\zeta/6>u`$ and then use $`\tau<1/(16k^2B_0^2)`$ in the construction of the regions.

Draw $`M=\lfloor m^{\zeta/6}\rfloor`$ independent labels before imposing the weight cap. With probability tending to one each region supplies $`D_0=\lfloor c_0' M\rfloor`$ disjoint blocks of $`B_0`$ labels, for a sufficiently small fixed $`c_0'>0`$. Select by region membership alone. Given the membership list, the labels have independent regional laws. The chance that a transversal of blocks fails any cross lower test is at most $`\binom k2 B_0^2\tau<1/16`$. By Markov, with conditional probability at least $`7/8`$ at least half the transversals pass.

Join blocks from different regions when all their pairs pass. On the last event this gives at least $`D_0^k/2=c_0(kD_0)^k`$ unordered cliques. Apply the cited theorem with $`n=kD_0`$. A region cannot occur on two sides of the resulting complete partite graph, so each side uses exactly one region. Expanding blocks gives more than $`t`$ labels in each region since $`\log n=(\zeta/6)L+O(1)`$. Keep the prescribed counts. The probability that **any** preliminary label violates the weight cap is at most $`M m^{-\sigma/8}=o(1)`$. No independence of this event from the lower tests is needed.

With probability at least $`1/2`$ eventually, some injection of the slots into the preliminary draw therefore satisfies the restrictions and all cross lower tests. The union bound over at most $`M^t`$ injections gives measure at least $`1/(2M^t)\ge m^{-\zeta t/3}`$ for these tuples. Almost everywhere there the product of the factors $`r_{ij}P`$ is at least

```math
 \exp\left(-\xi t^2/2-\log(1/b)\sum_i n_i^2/2\right)
 \ge m^{-\zeta t/2},
```

using $`\sum_i n_i^2\le t^2D_*/H+O(t)`$. All old and new target factors are at most one on their slot rectangles. Telescoping changes the integral by at most $`t^2r_{\max}e^{-m^2}`$ on replacing $`P`$ by $`P'`$. Since $`1/3+1/2<1`$, this proves (3).

## 3. Relative comparison and the fractional moment

### Full products

Maximize $`m^{\eta|U|}I_U`$ over subsets of the $`t`$ slots and over **full** products choosing $`C`$ or $`D`$ on each pair. Let $`S`$ be a maximizing set, $`s=|S|`$ and $`T`$ the maximizing integral without the prefactor. By (3), $`T>0`$. For every $`B\subseteq S`$ and every full choice on it,

```math
 I_B\le L_B:=T m^{\eta(s-|B|)}.                                      \tag{5}
```

Consider changing one pair $`ij`$ between $`C_{ij}`$ and $`D_{ij}`$. Write $`Z`$ for the product avoiding both endpoints and $`f,g`$ for the other incident products at $`i,j`$ respectively. The following estimate also holds with arbitrary other factors omitted. Given the remaining labels, $`f,g\le R/r_{ij}`$. Apply (4) and $`f^2\le (R/r_{ij})f`$ and likewise for $`g`$. Cauchy–Schwarz against $`Z`$ times the other slot measures gives

```math
 |\Delta|\le \lambda R
 \left(\int Zf\right)^{1/2}\left(\int Zg\right)^{1/2}.                   \tag{6}
```

Each integral uses just the surviving slots after deleting the opposite endpoint, with all omissions inherited. **Only for full choices** on $`S`$ do we now invoke (5) to bound both integrals by $`m^\eta T`$. Telescoping from the maximizer to each pure product gives

```math
 \max\{|I_S(D)-T|,|I_S(C)-T|\}\le t^2\lambda R m^\eta T=o(T),          \tag{7}
```

since the coefficient is at most $`m^{-7\sigma/8+\eta+o(1)}`$. The bound on $`C`$ gives $`T\le1+o(1)`$. By (3), $`m^{\eta s}T\ge m^{(\eta-\zeta)t}`$, so $`s\ge (1-\zeta/\eta)t-o(1)`$. Fix $`\epsilon>0`$ with $`s\ge(a+\epsilon)L`$ eventually, using $`u(1-\zeta/\eta)>a`$.

### Products with missing factors

For disjoint $`J,B\subseteq S`$ keep the full product $`D_B`$ on pairs inside $`B`$. On pairs inside $`J`$ and pairs between $`J,B`$ choose $`E_{ij}\in\{1,D_{ij}\}`$ independently. Write $`E_J`$ for the product inside $`J`$. Define the extension and its moment by

```math
 F(x_J)=\int D_B\prod_{i\in J,\,j\in B} E_{ij}\,d\mu_B,\qquad
 H(J,B,E)=\int E_J F^q\,d\mu_J .
```

We will show that the finite maximum satisfies

```math
 M_*=\max_{J,B,E}\frac{H(J,B,E)}{L_B^q}\le1+o(1).                       \tag{8}
```

Start with a present factor $`D_{ij}`$ joining $`i\in J`$ to $`j\in B`$. Write $`K=J\setminus\{i\}`$, $`B'=B\setminus\{j\}`$. Let $`F_0,F_C`$ be the extensions with just this factor replaced by $`1,C_{ij}`$ respectively. Then $`F_C\le F_0`$ and convexity gives

```math
 F^q-F_0^q\le qF^\alpha(F-F_0)\le qF^\alpha(F-F_C).
```

Write $`H,H_0`$ for the moments with $`F,F_0`$. Let $`G(x_K)`$ be the extension after deleting slot $`i`$ and $`F'(x_J)`$ the extension after deleting slot $`j`$. Inherit all other factors. We have $`F\le RG`$, and the corresponding moments are

```math
 H_{-i}=\int E_KG^q\,d\mu_K,\qquad
 H_{-j}=\int E_J(F')^q\,d\mu_J .
```

Fix $`x_K,x_{B'}`$ and let $`Z`$ be the product of all surviving factors avoiding $`i,j`$ in the integrand of $`E_J(F-F_C)`$, after opening the extension integral. The tests for $`E_J F^\alpha(F-F_C)`$ are

```math
 \begin{aligned}
 f(x_i)&=F(x_J)^\alpha
          \prod_{h\in K}E_{ih}\prod_{h\in B'}E_{ih},
 \\ g(x_j)&=\prod_{h\in K}E_{hj}\prod_{h\in B'}D_{jh}.
 \end{aligned}
```

Here $`F^\alpha`$ uses a separate integration over all of $`B`$ and is independent of the current variables $`x_j,x_{B'}`$ as a function of the labels. In particular the tests separate. The row products give

```math
 f^2\le (R/r_{ij})R^\alpha G^\alpha f,\qquad
 g^2\le (R/r_{ij})g .
```

Use (4) and then Cauchy–Schwarz against $`Z\,d\mu_K\,d\mu_{B'}`$, assigning the factor $`G^\alpha`$ to the integral of $`g`$. With unmarked outer integrations against $`d\mu_K\,d\mu_{B'}`$ we obtain

```math
 \begin{aligned}
 H-H_0
 &\le q\lambda R^{1+\alpha/2}
 \left(\int Z\int f\,d\mu_i\right)^{1/2}
 \left(\int ZG^\alpha\int g\,d\mu_j\right)^{1/2}
 \\ &=q\lambda R^{1+\alpha/2}
 \left(\int E_J F^\alpha F'\,d\mu_J\right)^{1/2} H_{-i}^{1/2}
 \\ &\le q\lambda R^{1+\alpha/2}
 H^{\alpha/(2q)}H_{-j}^{1/(2q)}H_{-i}^{1/2}
 \\ &\le q\lambda R^{1+\alpha/2}m^{\eta/2}M_*L_B^q .
 \end{aligned}                                                         \tag{9}
```

The first integral leaves the extension with only $`j`$ deleted. The second integrates to $`\int E_KG^\alpha G\,d\mu_K`$. The next step is Hölder with exponents $`q/\alpha,q`$ against $`E_J\,d\mu_J`$. In the last step only $`H_{-j}`$ uses $`L_{B'}=m^\eta L_B`$. The three exponents on $`M_*`$ sum to one. This argument never divides by an extension value.

Erase all joining factors by (9). Now $`F=I_B(D)`$ is constant in the outer variables. For each present factor inside $`J`$, the increase of the current moment over its erased version is at most the absolute change to $`C_{ij}`$, since $`C_{ij}\le1`$. By (6) it is at most

```math
 \lambda R\sqrt{H_{-i}H_{-j}}\le \lambda R M_*L_B^q.
```

Both moments here include $`I_B(D)^q`$ and keep $`B`$ unchanged. The maximum in (8) covers both inherited incomplete products. Erasing inside $`J`$ before the joining factors could leave the endpoints coupled through $`F^q`$.

At the end the outer masses are at most one and the remaining moment is at most $`I_B(D)^q\le L_B^q`$ by (5). Starting from a maximizer in (8) takes at most $`t^2`$ erasures in total. Thus

```math
 M_*\le1+q t^2\lambda R^{1+\alpha/2}m^{\eta/2}M_* .
```

The coefficient of $`M_*`$ on the right is at most $`m`$ raised to

```math
 -2+\sigma/8+(2-\sigma)(1+\sigma/8)+\sigma^2/256+o(1)
 =-5\sigma/8-31\sigma^2/256+o(1)<0.
```

Absorbing this term proves (8).

## 4. Counting cliques and handling repeated cells

First draw independent labels with the **approximating kernel $`Q'`$**. For each injection of $`S`$ into the sample, give it weight $`Y`$ equal to its clique indicator times all slot restriction indicators and $`\prod_{i,j\in S,\,i<j}r_{ij}`$. Keep this weight only if, for every nonempty $`J\subseteq S`$,

```math
 F_{J,S\setminus J}(x_J)\le Tm^{\beta|J|},                              \tag{10}
```

where the extension uses all factors present. Before truncation the expectation is $`I_S(D)=(1+o(1))T`$ by (7). For $`|J|=h`$, integrate $`D_JF\mathbf1_{\{F>Tm^{\beta h}\}}`$ and use (8). The loss is at most

```math
 (Tm^{\beta h})^{-\alpha} H(J,S\setminus J,D)
 \le (1+o(1))T m^{-(\alpha\beta-q\eta)h}.
```

Here $`\alpha\beta-q\eta=\sigma^2(7-\sigma/4)/128>0`$. Summing over at most $`s^h`$ tests of each size gives $`\mathbb E Y=(1+o(1))T`$.

For two injections with $`h>0`$ common positions expose the labels and internal edge uniforms of the first. Let $`J`$ be the shared slots in the **second** ordering. If its restrictions there or (10) for this $`J`$ fail, its weight is zero. Otherwise drop the other tests and the shared edge indicators. The conditional mean of the second weight is at most

```math
 \left(\prod_{i,j\in J,\,i\lt j}r_{ij}\right)Tm^{\beta h}
 \le R^{h/2}Tm^{\beta h}.                                              \tag{11}
```

Indeed the square of the displayed product is at most the product of the row bounds over $`J`$. This works for every identification of slots. The fraction of second injections with overlap $`h`$ is bounded by $`\binom sh(s)_h/(m)_h`$, where $`(v)_h=v(v-1)\cdots(v-h+1)`$. Disjoint injections are independent. For the sum of the weights, the second moment divided by the square of the mean is at most

```math
 1+(1+o(1))\sum_{h=1}^s
 \left(\frac{s^2}{m-s}m^{1-\sigma/2+\beta}\right)^h=1+o(1).
```

This proves existence with high probability, and the coupling of Section 2 transfers it to $`Q`$.

For a host, order the sample uniformly and give each vertex an independent mark with law $`\mu`$ conditioned on its pulled-back vertex cell. On the $`v\le2s`$ positions of any second-moment term this is the independent law conditioned on distinct cells there. Each nonnegative term is multiplied by at most $`N^v/(N)_v=1+O(s^2/N)`$, including for disjoint injections.

For the first moment we need a lower bound. Under independent sampling, retain the test (10) for the pair $`i,j`$ and integrate out the other slots. The weight lost to a collision of this pair is at most

```math
 Tm^{2\beta}\int_{\{\text{same cell}\}}D_{ij}\,d\mu_i\,d\mu_j
 \le Tm^{2\beta}r_{\max}/N.                                            \tag{12}
```

The unrestricted collision probability is $`1/N`$ and the slot measures are unnormalized. The total loss is $`o(T)`$ since $`2\beta<1`$ and $`N\ge m`$. Conditioning on distinct cells in those $`s`$ positions therefore preserves the first moment to relative error $`o(1)`$. The second-moment conclusion follows even for $`N=m`$. This finishes the first assertion of Theorem 1.

## 5. Combining the two tails

We use the companion [*Sharp cut distance for upper tails of logarithmic cliques*](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-77-ramsey-limit/transfer-sharp.md) (OpenAI Codex and Cinna Davis, 26 December 2026), Section 1, Theorem 1, first assertion and equation (1). In the notation and both laws of Section 1 above, for **any** fixed $`P`$ and each fixed finite $`u>c(P)`$ it gives

```math
 \delta_m=o(L^2/m^2)\ \Longrightarrow\ \Pr(\omega_m\ge uL)\to0.
```

Indeed one can take the fixed $`z=z_0`$ in that equation eventually, including when $`\delta_m=0`$. This is the only general upper-tail input to (1). For the lower tail the same hypothesis gives eventually

```math
 \delta_m\le L^2/m^2=m^{-2+2\log L/L},
```

which suffices for Theorem 1 here. For each admissible color with finite coefficient, thresholds strictly on either side now give convergence in probability. If its cost is zero, all fixed positive lower thresholds are available. If a color has infinite cost, the companion upper theorem alone gives convergence to zero.

When both colors are admissible, intersect their partitions and take the smaller of their two lower bounds. The upper tail of the maximum follows by a union bound and the lower tail by using a color attaining the larger coefficient. This includes an infinite maximum and requires no independence of the two colors.

### When no common partition exists

We recall the divergence argument of <https://github.com/1337isnot1337/solved-conjectures/blob/4d75fdcac354826500bf3f47a6a3242564700beb/research/erdos-77-ramsey-limit/transfer.md#L68-L76>, since its sparse regions will be used again in Section 9. Here $`\delta_m=o(1)`$ suffices.

For $`0<b<1/2`$ the indicator of $`\{W<b\}\cup\{W>1-b\}`$ has positive clique density at every order. Otherwise its sampled clique number would be bounded and the countable-partition theorem of Doležal, Hladký and Máthé, Theorem 2.3, <https://arxiv.org/pdf/1510.02335v3#page=3>, would give the missing partition. Finite Ramsey and a finite union over subtuples and colors give, at each order $`k`$, a positive-measure family of tuples with all pair probabilities below $`b`$ in one color. Along an unbounded sequence of orders the same opposite color has mean cost at most $`-\log(1-b)`$ on these tuples. Monotonicity and then $`b\downarrow0`$ show $`\min\{e(W),e(1-W)\}=0`$, hence $`L(W)=\infty`$.

For any small fixed $`\theta>0`$, choose $`b`$ small and $`k`$ large. Dyadic differentiation at a typical such tuple gives disjoint equal intervals whose union $`V`$ has positive mass and mean of the sparse color on $`V^2`$ below $`\theta/2`$. Indeed the off-diagonal means are at most $`b`$ plus an arbitrarily small error and the diagonal rectangles occupy fraction $`1/k`$. The cut bound preserves the mean up to $`o(1)`$. The count in $`V`$ divided by $`m`$ and the count of ordered sparse edges there divided by $`m(m-1)`$ concentrate about $`|V|`$ and the corresponding kernel integral on $`V^2`$. In their second moments overlapping indices cost $`O(1/m)`$, and at most four host marks differ in law from independent marks by at most $`6/N`$ in total variation. Thus with high probability this subgraph has linear order and sparse density at most $`\theta`$.

By the Erdős–Szemerédi theorem an $`n`$-vertex graph of density at most $`\theta`$ has a homogeneous set of size at least $`C_\theta\log n`$ for large $`n`$, with $`C_\theta\to\infty`$ as $`\theta\downarrow0`$. See Theorem 2, <https://users.renyi.hu/~p_erdos/1972-08.pdf#page=2>, and Bukh and Sudakov, Theorem 2.1, <https://www.ias.edu/sites/default/files/math/csdm/05-06/bsudakov_induced_subgraphs_of_ramsey_graphs.pdf#page=3>. As in the transfer proof, to use the density formula even near zero, adjoin a disjoint graph on $`\lceil\sqrt\theta\, n\rceil`$ vertices with density between $`1/3`$ and $`2/3`$ and homogeneous number $`O(\log n)`$ with an absolute constant. A fair random graph supplies one by concentration and a first moment. This brings the density between positive constant multiples of $`\theta`$ and adds at most the auxiliary graph's homogeneous number. Taking $`\theta`$ sufficiently small gives any fixed multiple of $`L`$ with probability tending to one. This proves sufficiency in Theorem 2.

## 6. A two-part target for every positive boundary multiple

The earlier constant-target construction at <https://github.com/1337isnot1337/solved-conjectures/blob/4d75fdcac354826500bf3f47a6a3242564700beb/research/erdos-77-ramsey-limit/transfer-upper.md#L152-L164> plants a square large enough to supply the whole clique. The [companion upper bound](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-77-ramsey-limit/transfer-sharp.md), Section 8, gives boundary examples for each fixed target and prescribed upper threshold in its range, with a multiple depending on them. We reverse the order of choices. Given **any** $`A>0`$, we choose a fixed target depending on $`A`$. Both diagonal probabilities in each color are positive, although the smaller one depends on the budget. A small planted clique joins a typical clique in the other part.

Take $`0<g\le1`$ with $`g^2<A`$, and put

```math
 p=e^{-4/g},\quad D=\log(1/p)=4/g,\quad d=\log(1/(1-p))\lt D .
```

On equal halves $`U,V`$ use $`W=p`$ on $`U^2`$, $`W=1-p`$ on $`V^2`$ and $`W=1`$ across. Both colors are admissible. For a tuple with $`j`$ of its $`k`$ labels in $`U`$, write $`x=j/k`$. Its mean red cost is

```math
 \frac{D j(j-1)+d(k-j)(k-j-1)}{k(k-1)}
 =Dx^2+d(1-x)^2+O(1/k)
```

uniformly in $`j`$. Every count has positive probability. The limiting minimum occurs at $`x=d/(D+d)`$ and is $`Dd/(D+d)`$. Mixed blue tuples have infinite cost and the cheaper pure blue cost is $`d`$. Hence

```math
 L(W)=c(W)=2/d+2/D=2/d+g/2,\qquad c(1-W)=2/d.
```

Raise the red probability to one on $`S_m^2`$ for $`S_m\subset U`$ of measure $`gL/m`$. For all sufficiently large $`m`$ this is feasible. The cut distance is exactly $`(1-p)g^2L^2/m^2`$ by nonnegativity in this alignment and invariance of the full integral under every alignment. With high probability at least $`7gL/8`$ labels hit $`S_m`$ and at least $`\lfloor m/3\rfloor`$ hit $`V`$, by the means and variances of the counts. On the first $`\lfloor m/3\rfloor`$ positions in $`V`$, the red graph has independent edges of probability $`1-p`$. By Theorem 1 here for that constant kernel it contains a clique of size at least $`(2/d-g/8)L`$ with high probability. One can take coefficient $`2/d-g/16`$ first, since $`\log\lfloor m/3\rfloor=L+O(1)`$. All edges to the planted set are red, giving

```math
 H_m\ge (2/d+3g/4)L=(L(W)+g/4)L                                      \tag{13}
```

with probability tending to one.

For hosts take $`N=2m^6`$, equal halves and $`\lfloor NgL/m\rfloor`$ planted vertices in the first half. Use the designated deterministic edges and generate each remaining unordered pair independently with its assigned probability. For each ordered cut the centered sum has independent unordered-pair contributions of ranges at most two. Hoeffding at $`C N^{3/2}`$ and a union bound over at most $`4^N`$ cuts work with probability tending to one for large fixed $`C`$. Separate linearity gives the same maximum over fractional cuts. Rounding and diagonal cells cost $`O(1/N)`$, so relative to the perturbed kernel the cut error is $`O(N^{-1/2})=O(m^{-3})`$ on this event. The strict slack gives $`\delta_m\le A L^2/m^2`$.

Under joint host and sample randomness the two counts are hypergeometric with variances at most their means. Under the joint law, conditional on the ordered list of sampled vertices and before conditioning on cut success, the required graph within $`V`$ again has independent edges. Thus (13) holds with joint probability tending to one. Among hosts satisfying the cut estimate the mean conditional failure probability is at most the joint failure probability divided by the probability of that cut estimate, hence tends to zero. Choose such a deterministic host with failure probability no larger than this mean at each order.

If $`h_m/(L^2/m^2)`$ fails to tend to zero, it is at least some fixed $`A>0`$ along an infinite subsequence. Use the same target there and at all remaining orders. Off the subsequence take the unchanged kernel in the independent law. In the host law take even orders as large as needed to meet the positive budget, by the same cut concentration without planting. Failure along the subsequence proves necessity in Theorem 2. Eventual positivity avoids an empty feasible family of hosts at zero budgets. This argument leaves room for a sufficiently small multiple for a **specified target and gap**, as in the companion upper theorem. It does not establish an optimal error for the lower tail alone.

## 7. Exponential failure probability and deletion of vertices

We prove the second assertion of Theorem 1. The main step is to distribute the expected witness weight so that pairs of witnesses meeting at one vertex contribute only $`O(L^2/m)`$ to the second moment.

### Uniformity of the construction

Choose the initial bad fractions of the cross lower tests at most $`\tau/8`$ in Section 2. Fix $`\gamma>0`$ less than half the minimum region mass. On the common finite partition used for $`P',Q'`$ consider each union $`A`$ of cells of base mass at most $`\gamma`$. Delete $`A`$ from all regions before restricting to the weight cap. This leaves at least half of each mass, so the bad fractions increase by at most a factor of four. The upper tests and within-region bound persist. The preliminary block proof of (3) works uniformly, with one choice of $`c_0'`$ for all deletions. Its probability argument is used separately to prove each deterministic integral bound. There is no joint random event over all deletions. The approximation and weight are fixed before any deletion. Equation (4) follows by the same zero extensions.

We record precisely the uniform version needed in Section 9. The base probability law and the regions may vary with sample size if we have the same fixed pattern, thresholds, multipliers, within-region bound and rounded multiplicities of Section 2, with the same strict parameter inequalities. The region masses must have a common positive lower bound, the upper tests must hold almost everywhere and cross bad fractions must be at most $`\tau/8`$ under the current base law. The cut bound is with respect to that law. Indeed the row and product estimates use the same costs and multiplicities, and the preceding argument supplies (3)–(4) after every allowed deletion with uniform slack. The error bounds in Sections 3–4 are then uniform, including the common margin $`\epsilon`$ in the size of the witness.

For independent labels we also allow a partition into host cells and require distinct host cells within each witness. The largest host cell mass need only be $`O(1/m)`$, since the unrestricted collision probability in (12) is at most that largest mass. These host cells are coarser than the finite approximation cells. Actual sampling without replacement is used only for the original equal-mass host.

### Balancing the single-vertex marginals

For each $`A`$ choose the slots and truncated weight from Sections 3–4, now denoted by $`s_A,Y_A`$, including the distinctness requirement in the cell case. We have $`(a+\epsilon)L\le s_A\le t`$. Divide each weight by its own independent mean $`(1+o(1))T_A`$, writing $`U_A=Y_A/\mathbb E Y_A`$. Define, for the unrestricted base law,

```math
 g_{Ai}(x)=\mathbb E[U_A\mid x_i=x],\qquad
 z_A=\frac1{s_A}\sum_i g_{Ai}.
```

These are nonnegative step densities of integral one, vanishing on $`A`$. Choose a convex combination $`z=\sum_A p_A z_A`$ minimizing $`\|z\|_2^2`$ in their finite convex hull. Differentiating along segments gives $`\langle z,z_A\rangle\ge\|z\|_2^2`$ for each $`A`$. Now $`A_*=\{z>1/\gamma\}`$ is an eligible union of cells by its mass. Since $`z_{A_*}`$ vanishes on it,

```math
 \|z\|_2^2\le \langle z,z_{A_*}\rangle\le 1/\gamma .                    \tag{14}
```

Give each injection for $`A`$ weight $`p_AU_A/(m)_{s_A}`$. Let $`Z_0`$ be the sum of all weights and $`Z_v`$ the sum over injections using sample position $`v`$. Under independent sampling $`\mathbb E Z_0=1`$. We claim

```math
 \mathbb E\sum_v Z_v^2=O(L^2/m),\qquad
 \mathbb E Z_0^2\le 1+O(L^2/m).                                        \tag{15}
```

The first sum counts each ordered pair of injections with multiplicity equal to the intersection size. For two independent uniform injections for $`A,A'`$, the probability that a specified pair of slots matches with no other match is at most $`1/m`$. Given these injections the weights are independent conditional on that single shared label, as they share no edge trial. The contribution for exactly one common position is bounded by

```math
 \frac1m\left\|\sum_A p_A\sum_i g_{Ai}\right\|_2^2
 \le \frac{t^2}{m}\|z\|_2^2\le\frac{t^2}{\gamma m},
```

since pointwise $`0\le\sum_A p_A s_A z_A\le tz`$.

For $`h\ge2`$ common positions expose the first injection and use (11) for the second, whose normalization uses its own $`T_{A'}`$. Its conditional mean after normalization, omitting the deterministic coefficient of the injection, is at most

```math
 2m^{\beta h}\min\{r_{\max}^{\binom h2},R^{h/2}\}.
```

The first normalized weight has mean one. Multiply this bound by $`h(t^2/(m-t))^h`$, using the overlap probability bound for the two sizes. For $`2\le h\le\lceil12/\sigma\rceil`$ the first term in the minimum gives total $`O(L^4m^{-2+2\beta})=o(1/m)`$. Above that range the second gives a geometric tail with ratio $`O(L^2m^{-\sigma/4})`$, still $`o(1/m)`$ after the factor $`h`$. This proves the first bound in (15). For the second, disjoint pairs contribute at most one and all others are bounded by the first sum.

In the uniform host experiment the second moments in (15) transfer by the factor $`1+O(t^2/N)`$ on each term as in Section 4. The first moment of $`Z_0`$ can only increase since the weights already require distinct cells.

### From weighted counts to an exponential bound

By (15), $`Z_0\ge1/2`$ with probability tending to one in both experiments. Markov gives probability bounded below for this and $`\sum_v Z_v^2\le C_0L^2/m`$ together for a fixed $`C_0`$. Any deletion set $`D`$ destroying all cliques of size at least $`aL`$ must hit every positive witness in at least $`\epsilon L`$ positions. The remaining subclique need not satisfy the slot tests. Consequently

```math
 \epsilon L Z_0\le\sum_{v\in D}Z_v
 \le\sqrt{|D|\sum_v Z_v^2}.
```

On the indicated event this forces $`|D|\ge\epsilon^2m/(4C_0)`$. Thus the minimum required number $`D_{\min}`$ has expectation at least $`c_1m`$ for some $`c_1>0`$. Here the independent cell version counts only cliques using distinct cells.

Changing one position with all its incident edges changes $`D_{\min}`$ by at most one, since that position can always be deleted as well. For independent sampling reveal independent blocks consisting of each label and its edge uniforms to predecessors. For a uniform host draw reveal successive vertices, coupling two choices of the next one by swapping them in the remaining draw. The final unordered sets agree or differ by one replacement. In either case the conditional ranges of the Doob martingale increments have length at most one. The bounded-range martingale inequality gives

```math
 \Pr(D_{\min}\le c_1m/2)\le e^{-c_1^2m/2}.
```

The coupling error $`\binom m2 e^{-m^2}`$ in Section 2 is absorbed by reducing the exponential constant. This proves Theorem 1, including the uniform version just specified.

## 8. Conditioning on an exceptional sample

We prove (2). For a host, draw independent labels and count only cliques using distinct cells in each relevant color. Extend the set of represented vertices uniformly to an $`m`$-set. It is uniform by permutation symmetry of the equal-mass cells. The statistic on that extension dominates the distinct-cell statistic. Thus the failure probability under uniform restriction is at most the independent failure probability, without a collision penalty. Write $`X`$ for the statistic in this independent model or the original independent graphon model, as applicable. Failure passes to every subsample at the same absolute threshold.

Suppose on a subsequence that failure $`\mathcal F=\{X_m<a_mL\}`$ in the independent model has probability at least $`\exp(-(D+o(1))m)`$ for a finite $`D\ge0`$. Use the true kernel at index $`m`$ on the common representation, with independent labels of law $`\mu`$ and independent uniform pair variables, even for deterministic probabilities. We can use standard probability spaces for the common representations. Push the base measure forward by the pair of alignment maps to the unit square. Every cut there pulls back to a cut on the original space, and both coordinate marginals are uniform. Condition on $`\mathcal F`$. The conditional law is exchangeable under permutations of positions with their pair variables. Let $`D_j`$ be the relative entropy of the first $`j`$ labels and their internal pair variables from the original product law. With $`D_0=0`$ and $`d_j=D_j-D_{j-1}`$, we have

```math
 0\le d_1\le\cdots\le d_m,\qquad
 D_m=-\log\Pr(\mathcal F)\le (D+o(1))m .
```

Indeed the chain rule identifies each increment with the mean conditional divergence of one new label and its uniforms to the past. Drop the last past vertex and the new uniform to it. Marginalization and convexity under forgetting past information can only lower the divergence. Exchangeability identifies the smaller quantity with the preceding increment.

Set $`r_0=\lfloor m/L\rfloor`$ and $`n=\lfloor m/L^3\rfloor`$. Then $`d_j\le D_m/(m-j+1)`$, so $`d_{2r_0+n}\le D+o(1)`$. For some $`r_0\le r\le2r_0`$ we have $`d_{r+n}-d_{r+1}=o(1)`$, since the sum of these differences over $`r`$ is at most $`n d_{2r_0+n}`$ and $`n=o(r_0)`$.

Let $`Y`$ be the first $`r`$ labels and their internal uniforms. For each of the next $`n`$ positions keep a block consisting of its label **and all its uniforms to the first $`r`$ positions**. Conditional on $`Y`$ let $`R_Y`$ be the joint law of these blocks and the uniforms internal to the new positions. Write $`M_Y`$ for their common one-block marginal, $`M`$ for the unconditioned one-block law and $`U_n`$ for fresh internal uniforms. By splitting the log density ratio,

```math
 \begin{aligned}
 D_{r+n}-D_r
 &=n\mathbb E\,\mathrm{KL}(M_Y\Vert M)
   +\mathbb E\,\mathrm{KL}(R_Y\Vert M_Y^{\otimes n}\otimes U_n),
 \\ \mathbb E\,\mathrm{KL}(M_Y\Vert M)&=d_{r+1}.
 \end{aligned}
```

The second term is at most $`n(d_{r+n}-d_{r+1})=o(n)`$. **Now** drop the uniforms to the past. With $`\nu_Y`$ the marginal of one new label and $`\rho_Y`$ the joint law of the new labels and their internal uniforms, data processing gives

```math
 \mathbb E\,\mathrm{KL}(\nu_Y\Vert\mu)\le D+o(1),\qquad
 \mathbb E\,\mathrm{KL}(\rho_Y\Vert\nu_Y^{\otimes n}\otimes U_n)=o(n).   \tag{16}
```

Dropping the uniforms earlier would not justify subtracting $`nd_{r+1}`$.

By Markov the second divergence is $`o(n)`$ on a set of pasts of probability $`1-o(1)`$ for a suitable deterministic tolerance. Averaging the first divergence there selects a past where it is at most $`D+o(1)`$. We may also require inherited failure almost surely under $`\rho_Y`$. Denote the selected label law by $`\nu_m`$. Applying data processing to the failure indicator gives

```math
 \mathrm{KL}(\nu_m\Vert\mu)\le D+o(1),\qquad
 (\nu_m^{\otimes n}\otimes U_n)(X_n\lt a_mL)\ge e^{-o(n)} .                 \tag{17}
```

Here the kernel, alignment and any host cells remain those at index $`m`$. In particular $`\log n/L\to1`$.

## 9. Finding a restriction of the fixed target

### Passing to the limit in the label laws

Project $`\nu_m`$ by the alignment map to the original target interval. By data processing the projected densities $`f_m`$ have entropy at most $`D+o(1)`$ relative to Lebesgue measure. Any density $`f_0`$ of entropy at most $`D+1`$ relative to a probability measure $`\mu_0`$ satisfies

```math
 \int_{\{f_0>K\}} f_0\,d\mu_0\le\frac{D+1+1/e}{\log K}\qquad (K>1),     \tag{18}
```

since $`x\log x\ge-1/e`$. This gives uniform absolute continuity. Extract a subsequence converging on finite unions of dyadic intervals. Approximation in Lebesgue measure extends the convergence to every measurable set. The limiting finitely additive probability is countably additive by the same uniform absolute continuity. Denote it by $`\nu=f\,dx`$. On each dyadic partition Jensen and passage to the limit give entropy at most $`D`$. Dyadic differentiation and Fatou applied to $`x\log x+1/e`$ give $`\int f\log f\le D`$. Products of the projected laws converge on all measurable sets of the square to $`\nu^{\otimes2}`$ by the same approximation using rectangles and the doubled entropy bound. Thus integrals of fixed bounded measurable functions there converge as well.

Let $`E=\{f>0\}`$. Jensen gives $`\log(1/|E|)\le D`$. The law $`\nu`$ and normalized Lebesgue measure on $`E`$ have the same null sets, including on every finite power. Hence they give the same essential tuple costs and admissibility conditions. We show that $`C(P|E)\le a`$.

### A color with large coefficient

Suppose some relevant admissible color on $`E`$ has coefficient larger than $`a`$. Fix a finite $`a'>a`$ strictly below that coefficient. Use Section 2 for this color on $`E`$ with law $`\nu`$ and lower threshold $`a'`$, with initial bad fractions below $`\tau/32`$. One may differentiate relative to $`f`$ on $`E`$, or use uniform coordinates for this atomless law. The regions lie in $`E`$, and all almost-everywhere upper tests and within-region lower bounds there hold for Lebesgue measure as well. By convergence of the projected laws and their products, the region masses stay bounded below and the bad fractions are at most $`\tau/16`$ eventually.

On the common space restrict the **unprojected** law $`\nu_m`$ to $`d\nu_m/d\mu\le K`$ and renormalize. Choose a sufficiently large fixed $`K`$ by (17)–(18) so that the discarded mass is below $`1/4`$ in total and below a quarter of every eventual lower bound for the region masses. The bad fractions increase by at most $`(4/3)^2<2`$. The retained probability law has density at most $`2K`$ relative to $`\mu`$. Under this law the cut error is at most $`4K^2\delta`$ by integrating level sets of the two weighted tests. In a host the maximum cell mass is at most $`2K/N`$.

Under the product law in (17), except with probability $`e^{-\Omega(n)}`$, there are at least $`n'=\lfloor n/2\rfloor`$ retained labels. Given the retention indicators the first $`n'`$ such labels are independent with the retained law and their internal uniforms are fresh. We have

```math
 \log n'\sim L,\qquad 4K^2\delta\le (n')^{-2+o(1)},\qquad
 2K/N=O(1/n')\quad\text{in the host case}.
```

The fixed pattern and all its cost and multiplicity estimates have been kept, as required in Section 7. Thus except with probability $`e^{-\Omega(n)}`$ there is a clique, with distinct cells when required, of size at least $`a'\log n'>a_mL`$ eventually. This contradicts (17).

### No common partition on the restriction

In the single-color case admissibility passes to every positive restriction. For the homogeneous statistic the remaining case is absence of a common partition on $`E`$. By the argument of Section 5 for the law $`\nu`$, for any sufficiently small fixed $`\theta>0`$ there is a region of positive $`\nu`$-mass on which the mean of one color is below $`\theta`$. By product convergence the corresponding projected means are eventually below $`3\theta/2`$. Apply the same truncation with discarded mass sufficiently small compared to this region's mass. Its retained mass stays bounded below. Restriction to the retained labels multiplies the mean by at most $`(4/3)^2`$, and the cut estimate gives mean below $`3\theta`$ for the sampling kernel eventually.

In the retained independent sample of size $`n'`$ the region has linear order and induced density below $`4\theta`$ except with probability $`e^{-\Omega(n)}`$. Indeed its normalized vertex count and ordered edge count with denominators $`n'`$ and $`n'(n'-1)`$ have differences $`O(1/n')`$ per independent vertex block. Their expectations are the region mass and the kernel integral on its square, so fixed small deviations suffice.

In the cell case count these edges first and then discard repeated cells. The conditional collision probability at each draw is at most $`2Kn'/N=o(1)`$. For any fixed $`0<\rho<1`$, a union bound over specified collision positions bounds the probability of at least $`\rho n'`$ repeats by $`2^{n'}(2Kn'/N)^{\lceil\rho n'\rceil}`$. Choose $`\rho`$ sufficiently small compared to the lower bound on the region mass. Outside an exponentially unlikely event the distinct set still has linear order and density below $`8\theta`$, by bounding the change of denominator. No independence after discarding is used. The sparse graph theorem from Section 5 with sufficiently small fixed $`\theta`$ now gives a homogeneous set larger than $`a_m L`$, again contradicting (17).

We conclude that $`C(P|E)\le a`$ and $`|E|\ge e^{-D}`$. For any positive limsup $`p_*`$ of the original probability roots take a subsequence realizing it and $`D=-\log p_*`$. The host comparison of Section 8 preserves the required lower bound on independent failure. This proves (2) and in fact produces a restriction of mass at least $`p_*`$.

### The fair coefficient

By Theorem 2 of *A logarithmic Ramsey limit for every fixed graphon*, <https://github.com/1337isnot1337/solved-conjectures/blob/4d75fdcac354826500bf3f47a6a3242564700beb/research/erdos-77-ramsey-limit/sampling.md#L28-L32>, every positive restriction has homogeneous coefficient at least $`2/\log2`$, with equality only for the constant half graphon up to null sets. Below that threshold, (2) gives probability at most $`e^{-Cm}`$ eventually for every fixed $`C>0`$. A union bound over $`e^{O(m)}`$ trials with the prescribed sampling law as each marginal then tends to zero, even for dependent trials.

At the threshold, if for some specified $`a_m\to 2/\log2`$ the limsup of $`\Pr(H_m\le a_m L)^{1/m}`$ is $`p_*>0`$, apply the proof with the strict threshold $`(a_m+1/L)L`$. It gives $`|E|\ge p_*`$ and $`W=1/2`$ almost everywhere on $`E^2`$. In particular $`p_*=1`$ forces the entire target to be fair. This is a necessary condition for a given vanishing tolerance.

## 10. The reverse probability bound at strict gaps

Under $`\delta_m=o(L^2/m^2)`$, for fixed $`a>0`$ and either choice of statistic in Theorem 3, we have

```math
 \sup_{0\lt u\lt a} b(u)
 \le\liminf_m\Pr(X_m\lt aL)^{1/m}
 \le\limsup_m\Pr(X_m\lt aL)^{1/m}\le b(a).                                 \tag{19}
```

In particular the root limit is $`b(a)`$ at left continuity points. We make no assertion of equality at jumps.

Fix a positive-mass $`E`$ with $`C(P|E)<a`$. Require all independent labels to lie in its pullback, at cost $`|E|^m`$. The conditional cut error relative to the fixed normalized restriction is at most $`\delta/|E|^2=o(L^2/m^2)`$. Indeed use the restricted common space and the corresponding normalized target map. The sampling kernel is now viewed under the conditional label law. A measurable map from a uniform interval realizes this law and carries the normalized target projection with it. The restriction of the target is fixed. The independent upper theorem cited in Section 5 applies to each required color, giving $`X_m<aL`$ with conditional probability tending to one.

For a host it suffices to add distinctness of all cells to this event. We justify that it costs a factor $`1-o(1)`$ here. The target must have $`\int\min(P,1-P)>0`$. For a binary target every positive restriction has infinite homogeneous coefficient by finite Ramsey and a finite choice of slots and color at each order. For an admissible single color a positive piece of a partition part would be complete on a binary restriction. Either would contradict the chosen finite bound.

Let $`B_j`$ be the original host cells in the common representation and define $`v_j(x)=\int_{B_j}(Q-P)(x,y)\,d\mu(y)`$. The discrepancy for fixed $`x`$ has constant weak sign on each cell by binarity of $`Q`$. For independent uniform signs $`\varepsilon_j`$, second and fourth moments and Hölder give

```math
 \mathbb E\left|\sum_j\varepsilon_j v_j(x)\right|
 \ge \|v(x)\|_2/\sqrt3
 \ge \frac{1}{\sqrt{3N}}\int |Q-P|(x,y)\,d\mu(y).
```

Indeed the second moment is $`\|v\|_2^2`$ and the fourth is at most $`3\|v\|_2^4`$. For each sign choice take the row sign of the sum. Splitting the two tests into positive and negative parts bounds the integrated absolute value by $`4\delta`$. Therefore

```math
 4\sqrt{3N}\,\delta\ge \iint\min(P,1-P)\,d\mu\,d\mu>0 .
```

It follows that $`N\ge m^{4-o(1)}`$. Conditional on all labels in the pullback of $`E`$, the largest cell mass is at most $`1/(N|E|)`$, so a collision costs probability at most $`\binom m2/(N|E|)=o(1)`$. The independent upper theorem above allows these unequal cell probabilities. The uniform-host failure probability is the independent failure probability conditional on distinct cells in the original law, hence at least the unconditional probability of failure, distinctness and all labels in the pullback of $`E`$ together. In either law the lower bound is $`|E|^m(1-o(1))`$. Taking roots and the supremum over all such $`E`$ proves (19), with the empty case immediate.

## 11. Scope

The fixed-kernel theorem of Doležal, Hladký and Máthé, Theorem 2.5, assumes positive essential infimum. Their Proposition 2.1 illustrates why unrestricted individual colors require care. See <https://arxiv.org/pdf/1510.02335v3#page=4> and <https://arxiv.org/pdf/1510.02335v3#page=3>. The earlier transfer theorem and its source comparisons are at <https://github.com/1337isnot1337/solved-conjectures/blob/4d75fdcac354826500bf3f47a6a3242564700beb/research/erdos-77-ramsey-limit/transfer.md#L44-L66> and <https://github.com/1337isnot1337/solved-conjectures/blob/4d75fdcac354826500bf3f47a6a3242564700beb/research/erdos-77-ramsey-limit/transfer-sources.md>.

For $`n^{-1/3+\delta}\le p\le1/2`$ with fixed $`\delta>0`$, Alon and Sudakov find a large independent set meeting few pairs of any prescribed collection in $`G(n,p)`$, simultaneously for all collections with high probability. See Lemma 2.4, <https://people.math.ethz.ch/~sudakovb/resilience-chromatic.pdf#page=6>. The deletion assertion of Theorem 1 concerns removal of vertices at a fixed strict gap in the clique coefficient.

For related large deviations in cut distance under sampling from a fixed graphon see Grebík and Pikhurko, (1.8) and Theorem 1.3(b), <https://pikhurko.github.io/E/GrebikPikhurko26ejp.pdf#page=5>. The absence of a logarithmic clique is a moving event. Changing a vanishing fraction of the pairs can create such a clique. The proof of (2) uses an exponential estimate after a change of label law to handle this event.

The results concern sampling near a fixed target. They give no cut approximation rate for arbitrary extremal colorings and no unconditional improvement to a diagonal Ramsey number. The existence of the limit asked for by Erdős in question (4), printed page 10 of <https://users.renyi.hu/~p_erdos/1981-32.pdf#page=2>, remains unresolved here. See <https://www.erdosproblems.com/77>.
