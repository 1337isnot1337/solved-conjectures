# Copies of the doubly exponential pattern after positive-measure deletions

**OpenAI Codex and Cinna Davis**

Erdős 120 · <https://www.erdosproblems.com/120> · Research issue 532 · <https://github.com/1337isnot1337/solved-conjectures/issues/532>

Erdős asks whether every infinite real pattern has a positive-measure measurable set avoiding all its nonconstant similarities. We study the opposite phenomenon for a restricted family of sets. Write

```math
N_i=2^i,\qquad a_i=2^{-N_i},\qquad i\ge 1.
```

We construct compact sets of measure arbitrarily close to one in which every fixed nonzero scale works at very few centers. After certain further deletions of positive measure, almost every surviving center still admits copies at arbitrarily small scales. The scales there have length zero and infinite Hausdorff measure for every positive logarithmic correction to length. The deletions can depend on a long initial binary prefix and inspect digits much farther out. We also give examples for which simpler deletion rules cannot describe even a positive-measure subset.

The question for unrestricted measurable sets remains open here.

## 1. Results and quantifiers

Use Lebesgue measure $`|\cdot|`$, the natural logarithm unless indicated, and the terminating expansion at dyadic points of $`[0,1)`$. Digit $`m`$ of $`x`$ is $`\lfloor 2^m x\rfloor\bmod 2`$. For a fixed real sequence $`v`$ suppose

```math
0<\liminf_{i\to\infty}\frac{|v_i|}{a_i}
\le \limsup_{i\to\infty}\frac{|v_i|}{a_i}<\infty .
\tag{1}
```

For measurable $`F\subseteq\mathbb R`$ put

```math
X_F(t)=\{x\in\mathbb R\mid x+t v_i\in F\ \text{for all }i\},
\qquad
S_F(x,\rho)=\{t\in(0,\rho)\mid x\in X_F(t)\}.
```

A row means one index $`i`$ in these conditions. We require every row, including the initial ones.

### The deletions

For each $`0<\varepsilon<1`$, Section 2 constructs compact sets $`K_D\subseteq K\subseteq[0,1]`$ with $`|K_D|>1-\varepsilon`$. The parameter $`D`$ selects any subfamily of a specified list of optional holes. Use the layer indices $`l`$ and numbers $`J_l=4^l`$ from that construction.

For all sufficiently large integers $`b`$, select an integer shift $`1\le s_b\le b`$. Within block $`b`$ put

```math
l_h=b^3+b(h-1),\qquad d_h=2J_{l_h},\qquad
m_h=N_{d_h}+s_b\quad(1\le h\le b),\qquad M_b=N_{d_1-1}+s_b.
\tag{2}
```

The indices $`l_h`$ increase strictly across successive blocks. For each binary prefix of length $`M_b`$, forbid any list of at most $`2^b q_b`$ words on positions $`m_1,\ldots,m_b`$. The list can depend on the whole prefix. Denote this deletion by $`V_b`$ and assume

```math
0\le q_b\le 1,\qquad \sum_b bq_b<\infty .
\tag{3}
```

The cost $`|V_b|`$ is at most $`q_b`$ by conditioning on the prefix. A block may be empty. Write $`F_0=K_D\setminus\bigcup_b V_b`$. We can make $`|F_0|`$ arbitrarily close to one by choosing $`\varepsilon`$ small and starting the deletions sufficiently late. Removing only the relative interiors of the finite unions of binary cells gives a compact representative inside $`K_D`$, changing at most countably many endpoints.

For a further condition choose an infinite set $`\mathcal L`$ of ordinary or unused optional layers. Exclude every layer reserved for a finite word in (2). If there are no finite words, no layers need be reserved. Prescribe integers $`1\le s'_l\le l`$ and put

```math
d(l)=2J_l,\qquad p(l)=N_{d(l)}+s'_l,\qquad
\mathcal P=\{p(l)\mid l\in\mathcal L\}.
\tag{4}
```

Let $`C_0`$ be any Borel event on the sequence of digits in $`\mathcal P`$, read in increasing order. We use the same name for its inverse image in $`[0,1)`$. There is no regularity or summability requirement on this event.

### Theorem 1

The conclusions below hold in each of the following cases, always assuming **$`F`$ is Lebesgue measurable and $`|F|>0`$**.

* **Finite words.** Fix any $`v`$ satisfying (1). Assume $`|F\triangle F_0|=0`$ with (2) and (3).
* **An infinite decision.** Take $`v_i=a_i`$ for every $`i`$, or $`v_i=-a_i`$ for every $`i`$. Assume $`|F\triangle(F_0\cap C_0)|=0`$. Here take no finite deletions or the Hamming deletions of Section 7, which forbid exactly one word per prefix and have $`q_b=2^{-b}`$.

In the second case the positive-measure hypothesis concerns the intersection. Positive measure of $`C_0`$ alone gives no such guarantee. Section 8 gives a separate strengthening of this case.

For almost every $`x\in F`$, simultaneously for all $`\rho,\theta>0`$,

```math
|S_F(x,\rho)|=0,\qquad
\mathcal H^{h_\theta}(S_F(x,\rho))=\infty,\qquad
h_\theta(r)=r(\log(1/r))^\theta\quad\text{near zero}.
\tag{5}
```

There is also a sequence of scales $`\tau\downarrow0`$ such that for almost every $`x\in F`$ the set

```math
\{u\in[0,1]\mid x+\tau(1+u)v_i\in F\ \text{for all }i\}
\tag{6}
```

has content tending to one for each $`g_\theta(r)=r(1+\log(1/r))^\theta`$, $`0<\theta\le1`$. Content means the infimum of the sums of $`g_\theta`$ of the lengths over countable interval covers with lengths at most one, with $`g_\theta(0)=0`$. One sequence works for all these fixed exponents. We claim neither convergence uniform as $`\theta\downarrow0`$ nor convergence along every band.

For every fixed $`t\ne0`$, $`X_F(t)`$ is null. For literal subsets $`F\subseteq K`$ the stronger covering estimate is

```math
N(X_F(t),r)=O_{v,t,\varepsilon}\bigl(\log(1/r)(\log\log(1/r))^7\bigr)
\qquad(r\downarrow0),
\tag{7}
```

where $`N`$ counts intervals of length $`r`$. Thus no prescribed countable family of nonzero scales suffices at almost every surviving center.

The exceptional set of centers and the sequence in (6) may depend on the fixed data, including $`v`$, the event and the actual representative $`F`$. A null addition can insert copies at a fixed small scale with centers dense in an interval, invalidating (7). Conversely, for a given $`x`$ with a null set of all successful positive scales, deleting their images in any one nonzero row kills every such copy there while retaining $`x`$ if it belonged to $`F`$. There is no common conull set for all null changes.

## 2. A compact set with few centers at each scale

Put

```math
W_l=2^{J_l},\qquad L_l=3W_l/2,\qquad \Lambda_l=2^{L_l}.
```

Reserve layers $`l=2^k`$ for optional holes. Assign the other layers the pairs $`(q,j)`$ with $`q\ge2`$, $`j\ge1`$ in order of increasing $`qj`$, breaking ties arbitrarily. Count the indices before discarding a finite initial segment of all layers. We have $`q,j\le l+2`$ and $`l=O(qj\log(2qj))`$, by summing the numbers of pairs at product at most $`qj`$ and allowing for the skipped powers of two.

At an ordinary layer set

```math
M=2^{2^j},\quad h=1/M,\quad P=\lceil C_\varepsilon q^3j^3\rceil,\quad
p_l=1/P,\quad I_l=4l,\quad B=8q^2P,\quad
n=\lceil4B\log(2MP)\rceil .
```

Use $`n`$ consecutive row indices ending at $`J_l`$ and put $`b_i=a_{J_l-n+i}/q`$ for $`1\le i\le n`$. For late layers $`n`$ is at most $`2^l`$ times a polynomial in $`l`$, so these rows exceed $`I_l`$. We have $`b_{i+1}\le b_i/B`$ and $`q^2 b_1<h/(100(l+1)^2)`$.

In each mesh interval $`U`$ of length $`h`$ choose independently a frequency

```math
\lambda_U=\Lambda_l+\sum_{i=1}^n\frac{D_i}{B b_i},
```

where the $`D_i`$ are independent uniforms on $`\{1,\ldots,B\}`$, drawn afresh in each interval. The added sum is at most $`2q\,2^{W_l}`$, so $`\Lambda_l\le\lambda_U\le2\Lambda_l`$. Let $`U^+`$ extend $`U`$ by $`h/(100(l+1)^2)`$ on both sides, with open ends. The ordinary hole is the union over $`U`$ of

```math
\{y\in U^+\cap[0,1]\mid \|\lambda_U y\|<3p_l\},
```

where $`\|\cdot\|`$ denotes distance to the nearest integer. Even with radius $`6p_l`$, its measure is $`O(p_l)`$. On an interval of length $`w`$ this enlarged test costs at most $`12p_l(w+1/\lambda_U)`$ by counting periods, and $`M/\Lambda_l`$ tends to zero.

We choose the frequencies to work for every vector with $`1\le |u_i|\le q^2`$. For a fixed vector and one mesh interval, the phases $`\lambda_U b_i u_i`$ fail to be $`1/P`$-dense on the circle with probability at most $`P\exp(-n/B)`$. Indeed, fix one of $`P`$ equally spaced targets and expose $`D_n,\ldots,D_1`$ in that order. At step $`i`$ the possible partial phases for row $`i`$ advance by $`u_i/B`$ through at least a full turn counting the closing gap. Some choice gets within $`q^2/B`$ of the target. The unexposed terms move the phase by at most $`q^2/(B-1)`$. The sum is less than $`1/(2P)`$. Each step has conditional success probability at least $`1/B`$, and the target grid has covering radius $`1/(2P)`$.

To make the choice simultaneous, partition each coordinate of

```math
\left((u_i b_i/(B b_d))_{i,d},(\Lambda_l u_i b_i)_i\right)\pmod1
```

into $`Q=4PBn`$ equal arcs. Take one representative per occupied product cell. There are at most $`Q^{n^2+n}`$ representatives. Each completed phase varies by at most $`(1+nB)/Q<1/P`$ within its cell. Set

```math
m=\left\lceil\frac{2(n^2+n)\log Q}{\log(2MP)}\right\rceil .
```

If $`m\le M`$, the probability some representative fails in at least $`m`$ mesh intervals is at most

```math
Q^{n^2+n}\bigl(MP\exp(-n/B)\bigr)^m<1.
```

For $`m>M`$ the same existence assertion is immediate. Fix such choices layer by layer. For every vector, outside fewer than $`m`$ mesh intervals its phases are $`2/P`$-dense.

Let $`K`$ be the compact remainder after all ordinary holes. If $`x+t v_i\in K`$ for all $`i`$, then $`x\in K`$ by taking the limit. Fix an integer $`q`$ with $`1/q\le |t v_i|/a_i\le q`$ eventually. At the layers $`(q,j)`$ with large $`j`$, write $`t v_{J_l-n+i}=b_i u_i`$. On any good interval containing $`x`$, a displacement lands within phase distance $`2/P`$ of an integer, and the enlargement of the interval contains the displaced point. This contradicts membership. Only $`m=O_{q,\varepsilon}(2^j j^7)`$ intervals remain since $`n=O_{q,\varepsilon}(2^j j^3)`$ and $`\log Q=O_{q,\varepsilon}(j)`$. Taking $`2^{-2^j}\le r<2^{-2^{j-1}}`$ proves (7).

At an optional layer $`l=2^k`$ set $`p_l=(l/4)^{-1/2}`$ and $`I_l=k+8`$. Use a single frequency in $`[\Lambda_l,2\Lambda_l]`$ on the whole interval. For an explicit choice, assign integers $`|s|\le k`$ with each integer recurring infinitely often. Take $`n=l/4`$ and $`j_i=2\cdot4^{c+2(i-1)}`$ with $`c`$ least such that $`j_1\ge l^2`$. Put

```math
\lambda=\Lambda_l+\frac{2^s}{n}\sum_{i=1}^n i\,2^{N_{j_i}} .
```

Here $`j_n=O(l^2 2^l)=o(J_l)`$, giving the required frequency range. Remove $`\|\lambda y\|<3p_l`$ in $`[0,1]`$ exactly when $`k\in D`$. The argument below uses only the frequency range for these layers.

Both kinds of layers satisfy

```math
\sum_l I_l p_l<\infty,\qquad N_{I_l}\ge256l\quad\text{eventually}.
\tag{8}
```

For ordinary layers use the bound on $`l`$ in terms of $`qj`$ and sum $`(qj)^{-2}\log(2qj)`$. For optional ones sum $`O((k+8)2^{-k/2})`$. Starting late gives $`|K_D|>1-\varepsilon`$ even with every optional hole present.

If $`F`$ differs from a subset of $`K`$ by a null set, take a Borel hull $`Z`$ of that discrepancy of measure zero. At fixed $`t\ne0`$ the extra centers lie in $`\bigcup_i(Z-t v_i)`$, a null set. Applying Fubini on bounded scale intervals to the Borel superset defined by $`K\cup Z`$ proves the length assertion in (5).

## 3. Constructing a random scale

For the rest of the proof omit zero rows without renumbering. At those rows only $`x\in F`$ is required. Choose $`C\ge2`$ so that $`a_i/C\le |v_i|\le C a_i`$ on the remaining indices. All starts will be late enough that the finitely many exceptional indices precede the first periodic cutoff and $`q_b\le1/4`$ in every processed block.

Take $`x,U`$ independent uniforms on $`[0,1]`$. Start at layer $`a=b_0^3`$, where $`b_0`$ tends to infinity, with

```math
\tau_a=2^{-W_a/4},\qquad t_0=\tau_a(1+U).
```

Each step adds $`ez`$ to the current scale, with $`z\in[0,1]`$ chosen by a conditional law described below. In each layer process the periodic hole first if present, then at most one digit step. Write $`t_-`$ and $`t_+`$ for the scale before and after a step. In temporary digit tests use fractional parts, including outside the unit interval.

### Periodic steps

Let $`\lambda`$ be the frequency in the mesh interval of $`x`$, or the global frequency at a used optional layer. For $`I_l<i\le J_l`$ require

```math
\|\lambda(x+v_i t_+)\|>8p_l,\qquad e=(\lambda |v_{J_l}|)^{-1}.
```

Use uniform $`z`$ conditioned on these tests.

### Finite words

At layer $`l=l_h`$ of (2), let $`d=d_h`$, $`m=m_h`$, $`A=d-2`$ and $`f=2^{m-1}`$. Use $`e=(f|v_A|)^{-1}`$. The condition on digit $`m`$ is a half-circle test on $`f(x+v_i t_+)`$ modulo one. At the first step of this block admit rows $`4b<i\le A`$. At step $`h>1`$ admit $`d_{h-1}<i\le A`$. All rows admitted in this block stay active until its end. At most $`4b+2b`$ rows through $`d_b`$ are omitted.

On admission read the prefix of $`x+v_i t_-`$ through depth

```math
D_h=\begin{cases}
M_b & h=1,
\\ m_{h-1} & h>1.
\end{cases}
```

This fixes the table and all preceding bits of the word. Let $`p`$ be the fraction of completions forbidden by this information. If $`p\le1/2`$, use the fair law on the remaining bits conditioned on avoiding the forbidden words. Otherwise flag the row for this block and use the fair law. The flag keeps the procedure defined on all histories. We will bound the probability of needing it.

At each step sample one target bit for every active row, independently given the history, with the next-bit probabilities of the assigned laws. Use uniform $`z`$ conditioned on realizing this list with every phase at distance greater than $`2\xi_l`$ from the endpoints of its prescribed half-circle, where $`\xi_l=2^{-12l}`$. Continue each row's law using its own target bits. Zero-probability histories can be given fair transitions.

### Infinite decision

Use this step only in the second case of Theorem 1. At $`l\in\mathcal L`$ use the same $`d,m,A,f,e`$ with $`d=d(l)`$ and $`m=p(l)`$. All $`1\le i\le A`$ are active. Each row is admitted once, at its first such step since the start, and remains active at all subsequent steps of this type. On admission read the word $`w`$ of $`x+v_i t_-`$ on all earlier positions of $`\mathcal P`$, including those before the start.

For a finite word $`w`$ put $`c(w)=2^{|w|}\mu(C_0\cap[w])`$, where $`\mu`$ is fair product measure and $`[w]`$ the corresponding observed cylinder. Fix $`0<\eta<1`$ so that $`\gamma=\log_2(1/(1-\eta))<1/4`$. When $`c(w)\ge1-\eta`$, use the fair suffix conditioned on $`C_0`$ after $`w`$. After the suffix $`u`$ its next-bit probabilities are

```math
\pi(\omega)=\frac{c(wu\omega)}{2c(wu)}\qquad(\omega=0,1)
```

whenever $`c(wu)>0`$. Otherwise use a fair default. For an admission with $`c(w)<1-\eta`$, flag the row and use a fair suffix throughout. Sample and realize the list as for finite words, now with trim $`2\zeta_l`$ where $`\zeta_l=2^{-8A}`$.

The periodic, finite-word and infinite-word steps have separate rules. In particular the earlier bits used to update one word are its own target bits. Given a nonflagged admission, the probability of each subsequent target cylinder $`[u]`$ in that row is exactly

```math
2^{-|u|}\frac{c(wu)}{c(w)}.
\tag{9}
```

Indeed, iterated conditioning multiplies the successive one-bit probabilities, since every intervening kernel is normalized and the row's next target probability has no other dependence. Equality on cylinders determines the law on all Borel events. Thus failure of $`C_0`$ in that target word has probability zero, also after intersecting the failure with any later guard event. Positivity of every finite-prefix probability alone would not imply membership in a Borel event. The same calculation for finite words gives the conditioned law on their completions.

### Step sizes and guards

Index individual steps chronologically by $`j`$, including identity steps in empty slots for scale comparisons. Uniform upper bounds for $`e`$ at layer $`l`$ are

```math
E_{\mathrm{per},l}=C2^{-W_l/2},\qquad
E_{\mathrm{dig},l}=2C2^{-3N_{2J_l}/4}.
```

Write $`E_j`$ for the corresponding bound. These bounds follow from the definitions and $`N_{d-2}=N_d/4`$. We have $`N_{2J_l}=W_l^2`$ and $`W_{l+1}=W_l^4`$. Hence for late starts

```math
\sum_{n>j}E_n\le2E_{j+1},\qquad
2C f_j\sum_{n>j} E_n<\delta_j^2 ,
\tag{10}
```

where $`f_j=\lambda`$ or $`2^{m-1}`$ at an actual step, and $`\delta_j=\xi_l`$ except that $`\delta_j=\zeta_l`$ at infinite-word steps. Indeed the periodic frequency is at most $`2^{1+3W_l/2}`$ and the digit frequency at most $`2^{W_l^2+l}`$. The limiting scale $`t`$ lies between $`\tau_a`$ and $`3\tau_a`$.

Record two types of guards without conditioning the process on their success.

* At each ordinary layer require $`x`$ to be farther than $`h/(10(l+1)^2)`$ from both ends of its mesh interval.
* For each newly admitted row require $`x+v_i t_-`$ to have distance greater than $`5CE_j`$ from $`2^{-D}\mathbb Z`$. Take $`D=D_h`$ for finite words and the last earlier observed position for the infinite word, skipping this guard when there is no earlier position.

Let $`G_j`$ denote passage of the guards through step $`j`$, and $`G=\bigcap_jG_j`$. A guard at admission preserves the read prefix at all later times by (10). The trims then preserve the assigned digits. We next prove all the normalization and probability estimates used in the construction.

## 4. Phase estimates

For uniform $`z\in[0,1]`$, consider $`n`$ translated circle arcs tested at signed frequencies with increasing absolute values $`1=f_1<f_2<\cdots<f_n`$ and successive ratios at least $`R`$. If every arc length is at least $`\xi`$ and $`R\xi>4`$, the joint probability lies between the product of the lengths times

```math
(1-4/(R\xi))^{n-1}\quad\text{and}\quad(1+4/(R\xi))^{n-1}.
\tag{11}
```

For the lower bound keep only full preimage intervals contained in their parent. For the upper bound count all full intervals meeting the parent, allowing multiplicities and extensions past its endpoints. A parent of length $`w`$ yields counts between $`wf_j-2`$ and $`wf_j+2`$. Each interval has length equal to the new arc length divided by $`f_j`$. At the first step there are at most two fragments with the exact combined length. At the second step the combined error is at most four intervals. Thereafter every parent has length at least $`\xi/f_{j-1}`$. Multiplication gives (11).

We need both a forward estimate and an estimate after projecting onto row $`k`$. In the latter replace the phase input by

```math
y+(v_i-v_k)(t_-+ez)
\tag{12}
```

with $`y,t_-`$ held fixed. Remove the test for $`k`$ if present. The estimates are uniform in these translations and all sufficiently late layers.

**Periodic steps.** Let $`B`$ be the number of active rows and $`\beta_l=1-16p_l`$. The forward acceptable length is at least $`\beta_l^B(1-p_l)`$. The projected length with threshold $`8p_l-\xi_l`$ is at most $`\beta_l^B(1+O(p_l))`$.

**Finite-word steps.** For any list of prescribed bits on $`B`$ active rows the trimmed forward length is at least $`2^{-B}(1-\epsilon_l)`$ with $`\epsilon_l=2^{-2l}`$. For any list on the $`B'`$ retained rows the projected length with the ordinary untrimmed half-circles is at most $`2^{-B'}(1+\epsilon_l)`$.

To prove these estimates the forward frequencies in $`z`$ are $`v_i/|v_T|`$, where $`T=J_l`$ or $`A`$ respectively. The minimum absolute frequency is one, since row $`T`$ is active. Consecutive absolute frequencies in increasing order have ratios at least $`2^{N_H}/C^2`$, with $`H=I_l`$ or $`4b`$ respectively. In the latter case $`N_{4b}\ge256l`$ for large $`b`$ since $`l\le b^3+b^2`$. Use (11) with $`\xi=\xi_l`$. Trimming in the finite-word case multiplies the main volume by $`(1-8\xi_l)^B`$.

For projection, retain the original frequencies and treat $`v_k/|v_T|`$ as a common phase. If $`k>T`$, its magnitude is at most $`C^2 2^{-N_T}<\xi_l`$. Otherwise include it among the frequencies, restoring the minimum one if $`k=T`$. The same separation bound holds even for $`k\le H`$, since then $`N_i-N_k\ge N_H`$ for every retained $`i`$. It also holds if $`k`$ was an omitted index between active rows. Divide the common phase modulo one into bins of length $`\xi_l`$ and replace it within each bin by an endpoint. In the small omitted case use zero. Expand each tested arc on both sides by $`\xi_l`$ to allow for the replacement.

Apply (11) to the original retained frequencies and the bin, when present. The periodic arc lengths now cost at most $`\beta_l+4\xi_l`$ each, and a finite-word bit at most $`1/2+2\xi_l`$. The relative error per box is $`O((B+1)/(R\xi_l))`$ with $`R\ge2^{256l}/C^2`$. This relative estimate persists on summing the bin volumes, which total one. Both this error and $`(B+1)\xi_l`$ are $`o(2^{-2l})`$ since $`B\le2J_l`$. For periodic steps use also $`1/\beta_l=1+O(p_l)`$ for the possible missing row and $`2^{-2l}=o(p_l)`$. The estimates follow. No separation of the differences $`v_i-v_k`$ was assumed.

**Infinite-word steps.** If nonzero integer frequencies have pairwise distinct powers of two dividing them exactly, any prescribed half-circle tests with arbitrary translations have product probability. Indeed, for the smallest valuation $`w`$, translating $`z`$ modulo one by $`2^{-w-1}`$ interchanges that test and its complement, preserving every other test. Remove it and repeat. Here the forward frequencies are $`\pm 2^{N_A-N_i}`$, so every prescribed list has probability $`2^{-A}`$ before trimming. The trim loses at most $`8A\zeta_l=o(2^{-A-2l})`$ in absolute length. This proves the same forward estimate as for finite words.

Thus all the kernels used above are defined. They are Borel by integration of their measurable indicators. Successive sampling, for example by independent uniforms and conditional distribution functions, defines the infinite process.

## 5. Projecting the law onto one row

Write $`t_j`$ for the scale after step $`j`$ and $`L`$ for its layer. For every Borel set $`V\subseteq\mathbb R`$ and every row $`k`$ we claim the following bounds, with constants uniform in late starts and finite horizons.

With only finite words we have

```math
\Pr(G_j,\ x+v_k t_j\in V)\le C_1 |V|.
\tag{13}
```

With the infinite decision we have

```math
\Pr(G_j,\ x+v_k t_j\in V)\le C_2(1-\eta)^{-k}|V|,
\qquad
\Pr(G_j,\ x+v_k t_j\in V)\le C_3(L+1)^\gamma |V|.
\tag{14}
```

The first bound in (14) passes to the limit for fixed $`k`$. The second controls errors of positive measure at finite stages. A zero row is immediate.

### The cost of a whole word

Relative to Lebesgue measure in the increment variable $`z`$, the transition density on a realized digit list is at most

```math
(1-\epsilon_l)^{-1}\prod_{i\ \mathrm{active}}2\pi_i(\omega_i),
\tag{15}
```

where $`\omega_i`$ is the realized bit and $`\pi_i`$ its probability given the past. Indeed the list is unique at every point of positive density, and Section 4 gives the lower bound for its realization length. In a finite word, the product of $`2\pi_i`$ for one row from its admission through any partial horizon is at most $`(1-p)^{-1}`$ if conditioned and equals one if flagged. This is the probability of the sampled prefix relative to its fair probability. For the infinite word the corresponding bound is $`(1-\eta)^{-1}`$ by (9).

Remove the factors of row $`k`$ in **all** finite words before integrating. At the first step of block $`b`$ the admission cost is at most $`(1-q_b)^{-1}`$. A fixed $`k`$ can first enter later in a block at most once, since the ranges $`(d_1,d_b]`$ are disjoint across blocks. Its cost then is at most two. The total cost of removal is bounded by

```math
2\prod_{b\ge b_0}(1-q_b)^{-1}<\infty.
```

Discarding one bit at a time at cost two would give no such bound.

### Recovering the history

Fix $`U`$ and all the actual increment variables through a finite horizon $`j`$. On $`G_j`$ substitute $`y=x+v_k t_j`$ for $`x`$ in the integral against product Lebesgue measure in $`x,U,z_1,\ldots,z_j`$. This is a translation on each of finitely many pieces specified by ordinary mesh intervals. It is injective on the guarded domain. Indeed, given the past at an ordinary step $`n`$, the value $`y-v_k t_-`$ is within $`2CE_n`$ of $`x`$, strictly inside the mesh tolerance. This recovers the interval and hence $`e`$. All other step lengths are fixed. Inductively one recovers $`t_j`$ and then $`x`$.

At a row's admission at step $`n`$ the prefix used in its law can be read at $`y+(v_i-v_k)t_-`$. Its difference from the original input is $`v_k(t_j-t_-)`$ of size at most $`2CE_n`$. At the end of any earlier digit step the analogous expression with $`t_+`$ recovers the target bit by (10) and the trim. Consequently each retained $`\pi_i`$ can be computed from $`y,U`$ and the preceding increment variables before the current variable is integrated. For the present step the phase in (12) differs from the original phase by less than $`\delta_n^2`$. The relaxed periodic test or untrimmed digit test of Section 4 is therefore necessary.

Use any default mesh interval for an invalid query and a fair law for impossible histories. After removing whole likelihood products as above, enlarge the projected domain to all $`y\in V`$ and all the increment variables in $`[0,1]`$. Use the recovered past and only the necessary tests. Each factor then depends only on $`y,U`$ and the variables through its own step. Integrate the last increment first and proceed backwards.

At a periodic step the bound from Section 4 divided by the forward normalization costs at most $`(1+O(p_l))/(1-p_l)`$. At a finite-word step sum over the retained lists after discarding the test of $`k`$ if present. There is no sum over its removed bit, since on the original domain it was unique. With $`B'`$ retained tests the projected volume bound cancels the factors $`2^{B'}`$ and leaves at most

```math
\frac{1+\epsilon_l}{1-\epsilon_l}\sum_{\omega}
\prod_{i\ \mathrm{retained}}\pi_i(\omega_i)
=\frac{1+\epsilon_l}{1-\epsilon_l}.
```

The products of these costs converge by (8) and $`\sum_l\epsilon_l<\infty`$. This proves (13).

### Two estimates in the infinite word

For the first estimate in (14), remove all infinite-word likelihoods of rows $`i\le k`$ through the entire horizon at cost at most $`(1-\eta)^{-k}`$. Any retained row has $`k<i\le A`$. In the projection the frequencies are

```math
\pm\bigl(2^{N_A-N_i}-2^{N_A-N_k}\bigr).
```

Their valuations are the distinct integers $`N_A-N_i`$. The projected untrimmed tests have exact product probabilities by Section 4. Thus only $`(1-\epsilon_l)^{-1}`$ remains at each such step, also when there are no retained rows.

For the second estimate, fix the terminal layer $`L`$ and use one cutoff $`B_0=\lceil\log_2(256(L+1))\rceil`$ for the entire integral. Remove the infinite-word likelihoods of all rows $`i\le B_0`$ and row $`k`$ at cost at most $`(1-\eta)^{-B_0-1}=O((L+1)^\gamma)`$. If any row remains, apply the common-phase binning of Section 4 to the untrimmed tests, now with $`H=B_0`$. The minimum frequency is still one, restored by the common phase if $`k=A`$, and $`N_{B_0}\ge256(L+1)`$ works even at earlier layers. If none remains, simply omit the tests. The reverse cost per step is at most $`(1+\epsilon_l)/(1-\epsilon_l)`$ as before. This proves (14).

For the limit versions of (13) and the first bound of (14), integrate a nonnegative continuous compactly supported function, restrict to $`G\subseteq G_j`$, and use dominated convergence as $`t_j\to t`$. Regularity gives the bound for all Borel sets. In particular no row on $`G`$ lands in a fixed Borel null set outside a joint event of probability zero, by countable subadditivity.

## 6. Successful paths and the size of their scale sets

Let $`F_{\mathrm{mod}}`$ denote $`F_0`$ or $`F_0\cap C_0`$ as appropriate. Enclose $`F\triangle F_{\mathrm{mod}}`$, all dyadic points and all endpoint exceptions in a Borel null set $`Z`$. The Borel set $`F'=F_{\mathrm{mod}}\setminus Z`$ lies in $`F`$ and has the same measure. We show

```math
\Pr\left(\{x\in F'\}\cap
\left(G^c\cup\bigcup_i\{x+v_i t\notin F'\}\right)\right)=o(1)
\tag{16}
```

as $`a=b_0^3\to\infty`$. The limit estimates in Section 5 already handle $`Z`$.

### Guards and earlier layers

The total measure of excluded ordinary mesh margins is $`O(\sum_{l\ge a}(l+1)^{-2})`$. Charge a **first** admission guard failure using (13) or the second bound of (14) only through the preceding step. Before the first increment use translation of $`x`$ for fixed $`U`$. All intermediate outputs lie in $`[-1,2]`$. The cost of the digit guards is bounded by a constant times

```math
\sum_{l\ge a} (l+1)^\gamma J_l\,2^D E_{\mathrm{dig},l}=o(1),
```

using $`\gamma=0`$ in the finite case and summing only actual digit steps. Indeed $`D\le N_{2J_l}/2+l`$ in (2), and in (4) it is at most $`N_{2J_{l-1}}+l`$. Thus the projection argument uses no prior assumption about guard success.

Exclude centers within $`3C\tau_a`$ of $`0,1`$ and all endpoints of earlier periodic holes and completed finite blocks. A periodic layer has $`O(\Lambda_l+M)`$ endpoints, with $`M=1`$ at an optional layer. A completed block ending in layer $`l`$ has $`O(2^{N_{2J_l}+l})`$ endpoints. The total excluded length tends to zero since $`N_{2J_{a-1}}=o(W_a)`$. All remaining outputs stay in $`(0,1)`$ and retain membership in every earlier finite condition. The infinite event will be treated by its conditional sections.

### Periodic holes

Active rows avoid their layer's hole in the limit by (10). At ordinary layers the mesh guard and $`C a_i\ll h/(100(l+1)^2)`$ for $`i>I_l`$ keep such outputs in the correct interval and outside all other enlarged supports. For $`i>J_l`$ the phase displacement is at most $`2\Lambda_l C2^{-2W_l}=o(p_l)`$. Excluding centers in the radius $`6p_l`$ holes for processed layers costs $`O(\sum_{l\ge a}p_l)=o(1)`$ and handles these high rows.

For rows $`i\le I_l`$ apply the finite-horizon estimate at the end of this step to the hole enlarged by $`C\sum_{n>j}E_n`$. It has measure $`O(p_l)`$ because the phase enlargement is less than $`p_l`$ by (10) and extending each support by this radius preserves the period count of Section 2. The total cost tends to zero by

```math
\sum_l(l+1)^\gamma I_l p_l<\infty.
\tag{17}
```

For ordinary layers this is bounded by a constant times $`\sum_{q,j}(qj\log(2qj))^{1+\gamma}/(q^3j^3)`$, and for optional layers by a constant times $`\sum_k(k+8)2^{(\gamma-1/2)k}`$.

### Finite words

At step $`h>1`$, newly admitted rows have $`i>d_{h-1}`$. Their displacement at any time is at most $`C2^{-2N_{d_{h-1}}}`$. Excluding centers within this distance of the grid at depth $`m_{h-1}`$ ensures agreement with $`x`$ through that depth for every history. The cost is $`O_C(2^{s_b-N_{d_{h-1}}})`$. Do the same at the end of the block for all $`i>d_b`$. These costs are summable with vanishing tails.

Let $`P_{b,h}(x)`$ be the conditional probability of $`V_b`$ given the binary prefix of $`x`$ through $`D_h`$ under Lebesgue measure. It is the fraction of forbidden completions at this prefix. By partitioning into the first crossing cylinders and summing the mass of $`V_b`$ in them,

```math
|\{x\mid\max_h P_{b,h}(x)>\alpha\}|\le q_b/\alpha .
```

Consequently $`\Delta_b(x)=\max(q_b,\max_h P_{b,h}(x))\to0`$ almost everywhere, by summability at each reciprocal integer threshold. First admissions have $`p\le q_b`$ regardless of the shifted prefix. Later admissions have $`p=P_{b,h}(x)`$ outside the boundary exclusions. Thus almost every center eventually has no flags for any history. The probability of an exception in the processed tail tends to zero. The conditional law and the guards ensure that every admitted row then avoids $`V_b`$ almost surely on $`G`$.

For the at most $`6b`$ omitted rows, (13) in the limit costs $`O(b q_b)`$ per block in the finite case. In the infinite case apply the second bound of (14) at the final step of the block. Enlarge $`V_b`$ by the maximum remaining displacement, adding at most $`2^{m_b+1}C\sum_{n>j}E_n=o(2^{-b})`$ by (10). The total cost is bounded by a tail of $`\sum_b O(b(1+b^3+b^2)^\gamma 2^{-b})`$. Here the restriction to the indicated Hamming blocks, or no blocks, suffices.

### Infinite decision

At the first infinite-word step after the start, all earlier observed digits agree with those of $`x`$ for every row except on a set of centers of vanishing measure. The last earlier depth is at most $`N_{2J_{a-1}}+a`$, and the displacement is at most $`3C\tau_a`$. The corresponding grid-neighborhood measures are summable in the starts.

At a later such step let $`l'`$ be the preceding observed layer. Every new row satisfies $`i\ge d(l')-1`$. Its displacement is at most $`C2^{-N_{d(l')-1}}`$. We can ensure agreement at every observed digit **before** $`p(l')`$, with the last of those depths at most $`N_{2J_{l'-1}}+l'`$. The cost is at most

```math
O_C\left(2^{N_{2J_{l'-1}}+l'-N_{d(l')-1}}\right),
```

summable over $`l'`$. The digit at $`p(l')`$ itself may differ.

For almost every $`x\in C_0`$, $`c(w_n(x))\to1`$ along its observed prefixes. This is bounded martingale convergence for the increasing observed-coordinate sigma fields, whose union generates the event. Since $`c(w)`$ is the average of its two children, both children have probability at least $`1-2(1-c(w))`$. Thus the possible last-bit discrepancy is harmless. For almost every such center, over all sufficiently late starts and histories the admission deficits $`1-c(w)`$ tend uniformly to zero. No flags are then needed. By (9) and the guards, almost surely on $`G`$ every output satisfies $`C_0`$. Taking the union of the exceptional probabilities over the countable rows is legitimate. Together the preceding estimates prove (16).

### Interval probabilities and content

Choose a deterministic subsequence of starts along which the errors in (16) are summable. By integration, for almost every fixed $`x\in F'`$ the conditional probability of success tends to one along this subsequence. Fix such a center satisfying also the preceding almost-everywhere conclusions on admissions and grid boundaries.

For this center the joint density of $`U`$ and the increment variables through any horizon in layer $`L`$ is bounded by $`\exp(o(J_L))`$. The estimate holds for each sufficiently late fixed start as $`L\to\infty`$, and the ratio of the log bound to $`J_L`$ tends to zero uniformly over $`L\ge a`$ as $`a\to\infty`$. Indeed the normalization losses in (15) have summable logarithms. Periodic steps contribute $`O(\sum_{l=a}^L J_lp_l)`$. For each processed finite block, including the last partial one, the log cost is $`O(J_{l_*}\Delta_b(x))`$, where $`l_*`$ is its last processed step. This follows by charging $`-\log(1-p)`$ just once per admitted row. The $`l_*`$ are distinct, so geometric growth of $`J_l`$ and $`\Delta_b(x)\to0`$ give the asserted estimate. In the infinite decision each row costs at most $`-\log c(w)`$ once. There are at most $`2J_L`$ such rows and the late admission deficits tend uniformly to zero. For a fixed start the finitely many early admissions contribute only a constant.

Freeze all increment variables through $`j`$. Since the lengths $`e`$ depend only on the fixed center and the stage data, $`t_j`$ is affine in $`U`$ with slope $`\tau_a`$. Write $`u=t/\tau_a-1`$ and $`e_0=E_{\mathrm{per},a}/\tau_a`$. Then $`0\le u-U\le2e_0`$. If an interval $`I`$ has length $`0<r<e_0`$, choose $`j`$ by $`E_{j+1}\le\tau_a r<E_j`$. The tail moves $`t_j`$ by at most $`2E_{j+1}`$. Integrating in $`U`$ first and applying the density bound gives

```math
\Pr_x(u\in I)\le5r\exp(o(J_L)).
\tag{18}
```

Uniformly here $`\log\log(1/r)\gg J_L`$, since $`E_j\le C2^{-W_L/2}`$ and $`\tau_a=2^{-W_a/4}`$. For every fixed $`\theta>0`$ the right side of (18) is $`o(g_\theta(r))`$, both as $`r\downarrow0`$ at fixed start and uniformly in this range as the starts tend to infinity. For $`e_0\le r\le1`$ use $`\Pr_x(u\in I)\le r+4e_0`$. Dividing by $`g_\theta(r)`$ gives at most $`1+o(1)`$, by splitting at $`\sqrt{e_0}`$. The mass above $`u=1`$ is at most $`2e_0`$.

Restrict the law to successful paths with $`u\in[0,1]`$. Its mass tends to one along the subsequence. Summing the interval bounds over any cover gives the lower bound $`1-o(1)`$ for the content in (6), and the unit interval gives the upper bound one. For any $`\rho>0`$ fix a successful start of positive mass with $`2\tau_a<\rho`$. At this fixed start (18) is little-oh of $`g_\theta(r)`$ as $`r\downarrow0`$. After rescaling, the mass of each interval of length $`s`$ is $`o(h_\theta(s))`$ uniformly in its location. Thus covers of the successful scales with diameters tending to zero have costs tending to infinity, proving (5). The center and subsequence were chosen before $`\rho`$ and $`\theta`$. This finishes Theorem 1.

### A comparison with testing a whole word at once

There is a useful alternative to (2) in the finite-word case. At each sufficiently late layer $`l`$ let $`u=2J_l`$, $`d_0=u-l+1`$ and choose an integer $`1\le s_l\le l`$. After any prefix through $`M=N_{d_0-1}+s_l`$, forbid at most a fraction $`q_l`$ of all words on

```math
N_d+s_l,\qquad d_0\le d\le u,\qquad \sum_l lq_l<\infty .
```

For a positive-measure set agreeing modulo null sets with $`K_D`$ minus these holes, (5) holds for every fixed $`v`$ satisfying (1), with the same order of quantifiers. The positions tested here fit in a polynomial window, a distinction used in Section 7.

To prove this, replace the finite-word steps by one step per layer after the periodic test. Take $`A=d_0-2`$, $`f_d=2^{N_d+s_l-1}`$, $`e=(f_{d_0}|v_A|)^{-1}`$ and $`E=2C2^{-3N_{d_0}/4}`$. The bounds (10) hold with these lengths and maximum digit frequency $`f_u`$ since $`N_{d_0}/W_l=2^{J_l-l+1}`$ and $`W_{l+1}/N_u=2^{2J_l}`$. Guard the prefix through $`M`$ on every active row $`4l<i\le A`$. We have $`2^M E\le 2C2^{-N_{d_0}/4+s_l}`$.

For active tests only, pad each forbidden list to the same fraction $`Q_l=2^{-l}\max(1,\lceil 2^l q_l\rceil)`$. At late layers $`2^{-l}\le Q_l\le q_l+2^{-l}<1/4`$. Draw $`z`$ uniformly conditioned on all $`B`$ active rows giving allowed words with every tested half-circle trimmed by $`2\xi_l`$. We verify a forward length at least $`(1-Q_l)^B(1-Q_l)`$ and a projected upper bound $`(1-Q_l)^B(1+O(Q_l))`$.

Up to the common normalization and factors in $`[1/C,C]`$, the frequencies have base-two exponents $`N_d-N_i`$. These positive differences are distinct, since $`2^d-2^i=2^i(2^{d-i}-1)`$ determines $`i`$ and then $`d`$. They are multiples of $`N_{4l}`$, with minimum $`N_{d_0}-N_A`$. The normalized minimum frequency is one. In the projection discard row $`k`$ if active and include each common phase with exponent $`N_d-N_k\ge N_{d_0}-N_A`$. For $`k>4l`$ the same divisibility and uniqueness give gaps at least $`N_{4l}`$, and omitted phases have magnitude at most $`C^2 2^{-N_{4l}}`$. For $`k\le4l`$ all common phases are included. Their gaps from retained exponents in the same column are at least $`N_{4l}`$, and different columns are separated by at least $`N_{d_0}-N_A`$. If $`k=A`$, the common phase restores the minimum frequency.

Use (11) with at most $`l(B+1)`$ coordinates and ratio at least $`2^{N_{4l}}/C^2`$. In the forward calculation the disjoint trimmed boxes give main volume $`(1-Q_l)^B(1-8\xi_l)^{lB}`$. In the projection bin each included common phase at precision $`\xi_l`$ as in Section 4. With $`B'`$ retained rows an upper bound for the summed main volumes is $`(1-Q_l)^{B'}(1+8\xi_l)^{lB'}`$, since the bin volumes sum to one. The box errors are relative and $`l(B+1)\xi_l=o(2^{-l})`$, giving both claimed estimates.

The reverse calculation of Section 5 now incurs a factor $`1+O(Q_l)`$ per layer. The prefix guards recover the lists before the current variable, and the product is finite. As in Section 6, first guard failures have summable costs and rows above $`u`$ agree through $`N_u+s_l`$ outside grid neighborhoods of measure $`O_C(2^{s_l-N_u})`$. The $`4l+u-A`$ untested rows through $`u`$ cost $`O(lq_l)`$ by (13) for the original unpadded hole. Earlier endpoints and periodic errors are unchanged. The log density cost through layer $`L`$ is $`O(\sum_{l\le L}J_l(p_l+Q_l))=o(J_L)`$. Since $`\log\log(1/E)\gg J_l`$, the same small-interval argument proves (5).

## 7. Which simpler sets can lie inside the examples

We give two positive-measure examples. In the first, the finite tables in (2) cannot be replaced even on a positive-measure subset by arbitrary tables with a fixed polynomial bound on the range of digit positions tested. In the second, the extra Borel decision cannot be dispensed with even if all the finite tables on schedule (2) are available. The statements below specify the other operations allowed at the same time.

### Comparison classes

Start with a finite union of intervals in $`[0,1]`$ and remove any combination of the following two kinds of holes, allowing null changes.

1. For a **local hole** $`T_j`$, a finite union of intervals modulo null sets, fix integers $`u_j,d_j\ge0`$. In every dyadic cell of depth $`u_j`$ the hole must be covered modulo null sets by subcells of depth $`u_j+d_j`$ of total relative length at most $`r_j`$. Require $`\sum_j r_j(d_j+2)^\alpha<\infty`$ for some $`\alpha>0`$.
2. For a **window test** choose integers $`1\le a_j\le c_j\le\max(2,a_j)^L`$ for some fixed finite $`L`$. For every prefix through $`a_j-1`$ forbid at most a fraction $`r_j`$ of all words on positions $`a_j,\ldots,c_j`$. Require $`\sum_j r_j<\infty`$ for these tests. All windows and prefix tables may be chosen after seeing the target.

Call the resulting set $`H`$. Finite intersections are allowed, using the minimum exponent and maximum power. Every $`K_D`$ belongs to the local class. Indeed in a cell at depth $`L_l`$ mark the subcells at depth $`L_l+\lceil\log_2(1/p_l)\rceil+2`$ meeting the hole. At most a bounded number of supports meet the parent, since its length $`1/\Lambda_l`$ is much smaller than the ordinary mesh. Each marked interval lies in a phase arc enlarged by at most $`p_l`$ at both ends for its support. The period count gives a covered fraction $`O(p_l)`$. The sum $`\sum_l p_l(1+\log(1/p_l))^\alpha`$ converges by the parameters in Section 2.

Allow a further measurable factor $`C_*`$ with the following approximation property. For **one** positive integer $`s`$ there are events $`C_i`$ measurable in all digits other than $`N_i+s`$ such that

```math
\sum_i |C_*\triangle C_i|<\infty .
\tag{19}
```

In particular $`C_*=[0,1]`$ is allowed. Measurability in the other digits is stronger than probabilistic independence from a single digit. If several factors are combined via (19), the approximation must hold for their intersection at a common shift.

### The first example

Take $`K_*`$ to use all optional layers. Choose $`s_b`$ in (2) so that each positive integer recurs infinitely often. For every large $`b`$ use the following $`2^b-1`$ positions.

* First use $`N_i+s_b`$ for $`2^b-1-b`$ consecutive indices ending at $`d_1-1`$.
* Finish with $`m_1,\ldots,m_b`$ of (2).

Label these positions bijectively by the nonzero vectors of $`\mathbb F_2^b`$, with the last $`b`$ labels a basis. The syndrome is the sum of each bit times its label. Delete the event $`U_b`$ of syndrome zero. This is the binary Hamming code condition. The initial digits occur through $`M_b`$, and each initial word prescribes exactly one forbidden terminal word. Thus $`U_b`$ is a valid $`V_b`$ with $`q_b=2^{-b}`$. The compact representative $`\widetilde F`$ of $`K_*\setminus\bigcup_b U_b`$ inside $`K_*`$ has measure arbitrarily close to one for small $`\varepsilon`$ and a sufficiently late start. Theorem 1 applies.

**Proposition 2.** No positive-measure set $`H\cap C_*`$ as above is contained modulo null sets in $`\widetilde F`$. This remains true if $`H`$ is also intersected with any Borel decision on the free positions (4) outside the reserved layers of (2).

**Proof.** Work in fair binary product space, identified with the interval modulo null sets. Let $`\Phi_b`$ flip the coordinate labelled by the syndrome, doing nothing at zero. Each zero-syndrome word has exactly $`2^b`$ preimages, itself and all its one-coordinate neighbors, with outside bits unchanged. Thus $`\Phi_b`$ sends Lebesgue probability to $`\nu_b`$, Lebesgue probability conditioned on $`U_b`$. In particular the image law is absolutely continuous for every $`b`$. The maximum displacement tends to zero because the first position tends to infinity.

Under $`\nu_b`$ all digits except the last $`b`$ positions of the block may be generated as independent fair bits. Those last positions are functions of the earlier labelled bits. Given any positive-mass prefix, the conditional density of a subsequent window relative to fair bits is at most $`2^v`$ if it contains $`v`$ of the last positions. This follows by reading from left to right, since earlier forced bits reveal no information about future fair bits.

Uniformly in $`h<b`$, $`\log m_{h+1}/\log m_h=(1+o(1))4^b`$. Hence every polynomial window with a fixed $`L`$ contains at most one terminal position for all late $`b`$, and the corresponding cost under $`\nu_b`$ is at most $`2r_j`$. For a local hole the same bound works unless the $`d_j`$ additional digits contain at least two terminal positions. Then $`d_j\ge2^{b^2}`$ for large $`b`$ by (2), and $`2^v\le2^b\le C_\alpha(d_j+2)^\alpha`$. Apply this estimate inside each prefix to its dyadic cover. In either class the tail of the summed costs under $`\nu_b`$ tends to zero uniformly for late $`b`$.

For a finite truncation of $`H`$ the flip changes membership only near finitely many endpoints up to null sets. The tail bounds control passage into any omitted hole. Consequently

```math
|\{x\in H\mid\Phi_b(x)\notin H\}|\longrightarrow0 .
\tag{20}
```

The free positions in (4) are untouched for all late $`b`$. The terminal layers were excluded, and the earlier labelled indices lie within $`2^b`$ below $`2J_{b^3}`$, far from every other $`2J_l`$. The additive offsets cannot bridge the gaps of their powers of two. Hence a further decision on (4) preserves (20).

Suppose $`Z_*=H\cap C_*`$ is contained in $`\widetilde F`$ modulo null sets. Its image points under the flip lie in $`U_b`$, which meets $`Z_*`$ only in a null set. Absolute continuity and (20) imply that for all but $`o(1)`$ measure of $`Z_*`$ the flip must leave $`C_*`$. For the subsequence $`s_b=s`$, write $`\sigma_i`$ for the single flip at $`N_i+s`$. Since $`\sigma_i`$ preserves measure and fixes $`C_i`$ modulo null sets,

```math
|C_*\triangle\sigma_i^{-1}C_*|\le2|C_*\triangle C_i|.
```

Summing over the block indices gives $`o(1)`$ by (19), as even the smallest index tends to infinity. Thus $`|Z_*|=0`$. In particular taking $`H=K_*`$ proves that the actual measure lost is positive, however small the tail budget.

The flip argument also shows why a pointwise choice of shift does not remove the obstruction. Under (20), for almost every $`x\in Z_*`$ and each positive $`s`$, infinitely many single flips at $`N_i+s`$ must leave $`C_*`$. For a fixed $`s`$, points with no such exit in any sufficiently late matching block form a null set by the $`o(1)`$ estimate. Take the countable intersection over $`s`$. This does not force an exit in every late block.

### The second example

Choose $`s'_l`$ on $`\mathcal L`$ in (4) so each positive integer recurs infinitely often. In successive new blocks indexed by $`b`$ use $`2^b-1`$ previously unused positions of $`\mathcal P`$ with a common shift, arranging again that every positive shift recurs. Choose each block after the previous one and each later position within it larger than the preceding position to the power $`b`$, with gaps at least $`2^{b^2}`$. This is possible since positions for each shift are unbounded. Give these blocks the same Hamming labels and let $`C_0`$ exclude their zero syndromes. With a sufficiently late start, $`\widetilde F\cap C_0`$ has positive measure arbitrarily close to $`|\widetilde F|`$ and satisfies the second case of Theorem 1.

**Proposition 3.** In this example no positive-measure $`H\cap C_*`$ is contained in $`\widetilde F\cap C_0`$ modulo null sets, even allowing $`H`$ all the tables on schedule (2) with arbitrary allowed shifts and prefix lists satisfying (3), in addition to the two comparison classes. Here $`H`$ has no extra unrestricted decision on $`\mathcal P`$.

Use the flips of the **new** blocks. The local and polynomial estimates still hold by the imposed gaps. Every terminal digit queried by a table of (2) avoids the new forced positions, even when its shift changes within the permitted range. Its entire queried word is fair given the table prefix under the new conditioned law, since these positions are unforced and later than the prefix. Each such table thus costs at most $`q_b`$ with its own table index $`b`$. Summability gives (20), and the same proof using (19) finishes the claim. Taking $`H=\widetilde F`$ proves strictly positive additional loss. This conclusion concerns the specified schedule. Redesigning all the separated blocks after seeing the target is a different question.

## 8. Separate refinement for prescribed signs

**Proposition 4.** In the infinite-decision case of Theorem 1 one may allow all finite tables satisfying (2) and (3) and take $`v_i=\sigma_i a_i`$ with any fixed signs $`\sigma_i\in\{-1,1\}`$. The bound (13) then holds uniformly in $`k`$ and the horizon even with the infinite word.

The preceding results do not depend on this refinement. The issue is that a small fixed error at each infinite-word step would accumulate over arbitrarily many steps. We control the contribution of earlier rows by taking a power of their likelihoods over the entire history.

### A finite sign inequality

Suppose $`X_1,\ldots,X_n`$ take values $`\pm1`$ with fair marginals and every product moment of two or more distinct signs has absolute value at most $`\delta`$. If $`1<p\le2`$ and $`2^n\delta\le(p-1)/12`$, then for nonnegative functions $`g_i`$ of individual signs,

```math
\mathbb E\prod_i g_i(X_i)
\le\prod_i\bigl(\mathbb E g_i(X_i)^p\bigr)^{1/p}.
\tag{21}
```

A zero mean is immediate. Otherwise divide each function by its mean to write $`g_i(X_i)=1+s_i X_i`$ with $`|s_i|\le1`$. Expanding the product, the singleton terms vanish and every higher monomial in the $`s_i`$ has absolute value at most $`\sum_i s_i^2`$. Thus the left side is at most $`1+2^n\delta\sum_i s_i^2`$. On $`0<u\le2`$ the second derivative of $`u^p`$ is at least $`p(p-1)/2`$. Taylor's inequality and continuity at zero give

```math
\frac{(1+s)^p+(1-s)^p}{2}\ge1+\frac{p(p-1)}4s^2 .
```

Taking the $`1/p`$ power gives at least $`1+(p-1)s^2/12`$, using $`\sqrt{1+u}\ge1+u/3`$ for $`0\le u\le1`$. Multiply to get (21).

### The projected bits

The forward half-circle identity is unchanged by the signs. As in Section 5 remove row $`k`$ from the infinite-word likelihood through the horizon, costing at most $`(1-\eta)^{-1}`$. At an infinite-word step with $`k\le A`$ the retained frequencies in (12) are

```math
\sigma_i 2^{N_A-N_i}-\sigma_k 2^{N_A-N_k}.
```

The bits for $`i>k`$ are jointly independent fair bits, independent of the whole earlier list. Indeed their valuations $`N_A-N_i`$ are distinct and strictly smaller than the valuations for $`i<k`$. At each stage with least remaining valuation $`w`$, translation by $`2^{-w-1}`$ flips that bit while preserving the remaining tests. All earlier bits also have fair marginals since their frequencies are nonzero integers.

For $`k\ge2`$ let $`R=2^{N_k-N_{k-1}}`$ and $`P_i=2^{N_k-N_i}`$ for $`i<k`$. In the uniform variable $`w=\{2^{N_A-N_k}z\}`$, the earlier frequencies are $`\sigma_i P_i-\sigma_k`$. Write $`w=(j+u)/R`$ with $`j`$ uniform on $`\{0,\ldots,R-1\}`$ and $`u`$ independently uniform on $`[0,1]`$. Given $`j`$, omitting $`-\sigma_k u/R`$ in each phase gives frequencies $`\sigma_i P_i/R`$ in $`u`$ with distinct valuations. The resulting bits are independent and fair for every $`j`$ and all fixed translations. Restoring the term changes any one bit with probability at most $`4/R`$ by the two endpoint neighborhoods.

Encode the bits as signs. A product of earlier signs differs from the corresponding independent product by at most two, and only if some bit changed. Every nonempty product of distinct earlier signs therefore has absolute expectation at most $`8(k-1)/R`$. For all large $`k`$, (21) holds with $`n=k-1`$, $`\delta=8(k-1)/R`$ and $`p=1+1/k`$ because $`R=2^{2^{k-1}}`$.

If $`k>A`$ the common phase in the increment variable has magnitude at most $`2^{-N_A}`$, less than $`\zeta_l`$ for late layers. This and (10) fit inside the trim. Drop that phase from the necessary tests, keeping its fixed translation. The remaining bits then have the independent forward law.

### Integrating the powers

Fix a sufficiently large $`k`$ throughout the reverse calculation. In (15) at infinite-word steps write $`L_i=2\pi_i(\omega_i)`$. For rows $`i<k`$ retain only the power $`L_i^{1/p}`$. On the actual path the product of the complementary powers through the whole horizon costs at most

```math
(1-\eta)^{-(k-1)(1-1/p)}
=(1-\eta)^{-(k-1)/(k+1)}
\le(1-\eta)^{-1}
```

by (9). This estimate is made before enlarging the projected domain. For $`i>k`$ keep $`L_i`$ unchanged. In the reverse integral each $`L_i`$ is a function of the present bit with fair mean one, since its probabilities have been recovered from the past. For $`k\le A`$ integrate the later factors by independence and apply (21) to the earlier functions $`L_i^{1/p}`$. The resulting bound is one. For $`k>A`$ independence and concavity give the same bound. For the finitely many smaller $`k`$ use the first argument of (14), discarding all rows through $`k`$ at a bounded total cost. Only the summable normalization errors remain.

All finite-word and periodic estimates allowed arbitrary signs from the start. This proves (13) for the combined construction. Use it in the limit to charge the omitted finite rows by $`O(bq_b)`$, and through the preceding stage for each first guard failure. The admission, membership and scale estimates of Section 6 now apply verbatim with (3). This proves Proposition 4.

## 9. Limits and sources

The free positions in (4) are prescribed. Arbitrary measurable subsets may depend on intervening digits which the scale changes without controlling. Even two extra tests can collide. If $`p_j-p_i=N_j-N_i`$, the phases at positions $`p_j,p_i`$ in rows $`j,i`$ for the positive dyadic pattern have identical slopes as functions of $`t`$. At $`x=0`$ opposite target half-circles are incompatible. With a positive trim the incompatibility persists on an interval near zero. This defeats independent realization of arbitrary lists. It does not rule out coupling the choices.

Even (13) cannot pay for an arbitrary positive-measure hole by summing its bound over infinitely many rows. The exclusions in Section 7 concern representations of subsets in the indicated digit coordinates. They do not supply a set meeting every nonconstant copy. Nor do the survival results imply that every positive-measure set contains a copy.

* Paul Erdős, problem 4.33.7*, printed page 204, gives the original question. The modern statement makes measurability explicit. <https://users.renyi.hu/~p_erdos/1974-27.pdf#page=8> · <https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/120.lean>
* The earlier project note by OpenAI Codex and Cinna Davis proves results for prescribed observable digits of density one and for a sparse set of positions with logarithmic gauges. It also gives examples with null center sets at every fixed nonzero scale. We use its conditional suffix idea and tolerance of one preceding bit. Here the periodic holes and finite tables coexist with the sparse infinite decision. <https://github.com/1337isnot1337/solved-conjectures/blob/4be7f131d18e05ff8735cf4bfd3c592e3d2a98e4/research/erdos-similarity/DIGITS.md>
* The restricted-dilation report iis 2611.00203, Section 2, obtains copies at dyadic scales for summable dyadically periodic deletions of polynomial complexity. Our examples have null center sets for each such scale. <https://isitsolved.com/journal/2611.00203/erdos-120-for-the-doubly-exponential-pattern-restricted>
* Richard W. Hamming's single-error code supplies the labels in Section 7. The argument there proves the pushforward property directly. <https://doi.org/10.1002/j.1538-7305.1950.tb00463.x> · <https://mathworld.wolfram.com/HammingCode.html>
* Miroslav Chlebík, pages 11–12, gives a centered covering criterion for bounded patterns containing zero and credits the functional formulation to Bourgain. It requires control for arbitrary holes. Here adjoining the limit zero preserves universality, since one can first pass to a positive-measure compact subset of any measurable target and use closedness. <https://arxiv.org/pdf/1512.05607#page=11> · <https://arxiv.org/pdf/1512.05607#page=12>

OpenAI Codex developed and wrote the arguments for this research project with Cinna Davis. The proofs are written arguments with no claim of formal verification or priority.
