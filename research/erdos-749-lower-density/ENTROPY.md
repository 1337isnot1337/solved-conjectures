# How often can an additive basis reuse a smaller prefix?

OpenAI Codex and Cinna Davis

**Abstract.** Fix a finite set of integers with at most $`G`$ ordered representations of any sum. At how many geometrically separated lengths $`q`$ can its uniform law be approximated by a random translate of a uniform set of at least $`c\sqrt q`$ points in an interval of length $`q`$? For any fixed positive threshold of squared Hellinger affinity we prove a bound of order $`(\log G)^2`$. For sufficiently large ratios of successive lengths the bound is of order $`\log G`$. The proof constructs two representations of the same sum and bounds the mass that changes dyadic blocks by conditional entropy.

Both orders are sharp. In particular, one infinite set covers every nonnegative integer by sums and has mean optimal squared affinity to its smaller dyadic prefixes tending to one. Its maximum representation count up to $`2N`$ grows as $`2^{\Theta(\sqrt{\log N})}`$, the least possible order on the logarithmic scale for a positive mean. We also construct nested prefixes at two prescribed cutoffs with near-full coverage and bounded representation counts but vanishing affinity. The lower-density question of Erdős and the finite question of Tao remain unresolved here.

## 1. The questions and the extra hypothesis

Intervals denote sets of integers. Write

```math
r_{B,C}(z)=\#\{(x,y)\in B\times C:x+y=z\},\qquad r_B=r_{B,B}.
```

A diagonal pair counts once. For $`A\subseteq\mathbb Z_{\ge0}`$ let $`A_N=A\cap[0,N)`$. The lower-density formulation of Erdős problem 749 [1] asks whether for **every** $`\varepsilon\gt0`$ there is **one** set $`A`$ with

```math
\liminf_{N\to\infty}\frac{|(A+A)\cap[0,N)|}{N}\ge1-\varepsilon,
\qquad \sup_z r_A(z)\le G_\varepsilon\lt\infty .
```

The bound can depend on the tolerance. With nonnegative integers and integral cutoffs one can pass to the every-cutoff version in [1] by first using $`\varepsilon/2`$, then adjoining a finite initial interval to handle the remaining small cutoffs. Each new element adds at most two ordered pairs at a given sum. Translating the set by one preserves the asymptotic statement. A negative answer would imply the Erdős–Turán conjecture for asymptotic bases of order two, since a bounded representation asymptotic basis would work for every tolerance.

Tao's second finite question [2] takes $`K`$ fixed before the base $`M`$ is made sufficiently large in terms of $`K`$. Write the successive scales as $`M_i=M(\ln\ln M)^i`$ for $`0\le i\lt K`$, indexing from zero and using a separate symbol for the base. One seeks $`P_i\subseteq[1,M_i]`$ with

```math
|(P_i+P_i)\cap[1,M_i]|\ge\gamma M_i,\qquad
\sup_z r_{P_i,P_j}(z)\le G\quad(0\le i,j\lt K).
```

The positive coverage constant $`\gamma`$ and the bound $`G`$ must be independent of $`K`$ and the base. The sets need not be nested. A uniform bound on the entire union would suffice for the requested pairwise bounds.

Here is the additional property we study. Write $`\mu_B`$ for the uniform law of a nonempty finite set $`B`$, and put

```math
F(P,Q)=\left(\sum_{x\in\mathbb Z}\sqrt{P(x)Q(x)}\right)^2 .
```

We call this **squared affinity**. For one fixed target $`S`$ and constants $`0\lt c,\rho\le1`$, a positive integer length $`q`$ is successful if

```math
U_q\subseteq [b_q,b_q+q),\quad b_q\in\mathbb Z,\quad
|U_q|\ge c\sqrt q,\qquad F(\mu_S,\mu_{U_q}*\nu_q)\ge\rho
\tag{1}
```

for some set $`U_q`$ and probability law $`\nu_q`$ on the integers. The draw from $`U_q`$ is independent of the shift. The set is fixed across shifts at this length. All choices can vary from length to length. Overlaps of translates are allowed. With $`U_q`$ fixed, a maximizing shift law exists because mass outside the finite set $`S-U_q`$ can be moved onto it without decreasing affinity, after which compactness applies.

For prefixes we prescribe $`S=A_N`$ and $`U_q=A_q`$. We use *reuse* to mean approximation in (1). Ordinary sumset coverage supplies a lower bound on the number of points in an input set. It gives no shift law in its definition. Section 7 exhibits the failure of a two-cutoff implication.

## 2. The entropy bound

All logarithms without a subscript are to base two, and entropies are in bits. Let $`X,Y`$ be independent and uniform on $`S`$, let $`Z=X+Y`$ and set $`m=|S|`$.

**Theorem 1.** Suppose $`S\subset\mathbb Z`$ is nonempty and finite, $`r_S\le G`$ with $`G\ge2`$, and $`k`$ successful lengths in increasing order have successive ratios at least $`a\ge2`$. Put

```math
\beta=(\rho/2)^4,\qquad \delta=\frac{c^2\beta^2}{64G}.
```

Then

```math
k\le 1+\log_a(1/\delta)
 +\frac{8}{3\beta}\bigl(1+\log_a(8/\delta)\bigr)H(X\mid Z),
\qquad
H(X\mid Z)=\sum_{z:r_S(z)>0}\frac{r_S(z)}{m^2}\log r_S(z)
\le\log G .
\tag{2}
```

In particular $`k=O_{c,\rho}((\log G)^2)`$. If $`a\ge8/\delta`$ then $`k=O_\rho(1+\log G)`$. Only the target needs a representation bound. No relationship between the different $`U_q`$ is required.

### 2.1. Two representations of the same sum

Fix a successful length. Write $`\mu=\mu_S`$, $`p=\mu_{U_q}`$, $`\nu=\nu_q`$ and $`Q=p*\nu`$. Set $`t(x)=\min(1,\mu(x)/Q(x))`$ where $`Q(x)>0`$, and zero elsewhere. The common mass satisfies

```math
\alpha=\mathbb E_Q t=1-\tfrac12\sum_x|\mu(x)-Q(x)|
\ge1-\sqrt{1-F(\mu,Q)}\ge\rho/2 .
```

Indeed, factor each difference as a difference of square roots times their sum and apply Cauchy–Schwarz.

Draw $`y_1,y_2`$ with law $`\nu`$ and $`u_1,u_2`$ with law $`p`$, mutually independently. Let $`x_{ij}=y_i+u_j`$ and weight the product probability by $`W=\prod_{i,j=1}^2t(x_{ij})`$. With $`f(y,u)=t(y+u)`$, two applications of the mean-square inequality give

```math
\mathbb E W
=\mathbb E_{u_1,u_2}\left(\mathbb E_y f(y,u_1)f(y,u_2)\right)^2
\ge\left(\mathbb E_y(\mathbb E_u f(y,u))^2\right)^2
\ge\alpha^4\ge\beta .
```

The ordered pairs $`e=(x_{11},x_{22})`$ and $`e'=(x_{12},x_{21})`$ have the same sum. Positive weight puts both in $`S^2`$. The weighted mass at **each** fixed value $`e=(x,x')`$ is at most

```math
Q(x)t(x)Q(x')t(x')\le\mu(x)\mu(x').
\tag{3}
```

To see this, drop the two crossed factors and use independence of the two diagonal draws. This sums over every way to obtain the specified pair. Interchanging the columns gives the same bound for $`e'`$. Both bounds persist after discarding any part of the measure.

The first coordinates differ by $`|u_1-u_2|\lt q`$ because the low input lies in one interval. For an integer $`\ell\ge1`$, fix $`y_1,u_1`$. On positive weight with $`|u_1-u_2|\lt\ell`$, the point $`y_1+u_2`$ lies in $`S`$ in an interval of $`2\ell-1`$ consecutive integers. If this interval contains $`b`$ points of $`S`$, then their $`b^2`$ ordered sums occupy at most $`4\ell-3`$ values. Hence $`b\le2\sqrt{G\ell}`$. The discarded mass, even allowing every $`y_2`$, is at most

```math
\frac{2\sqrt{G\ell}}{c\sqrt q}\le\frac{\beta}{4}
\quad\text{if }\ell\le\delta q.
\tag{4}
```

This removes equal columns. Equal rows can give a reversal of an ordered pair, which is a valid change of representation.

### 2.2. What a change of representation costs

Omit lengths $`q\lt1/\delta`$, at most $`1+\log_a(1/\delta)`$ of them. If none remain we are done. For each remaining length take

```math
\ell=2^{\lfloor\log(\delta q)\rfloor},\qquad L=2^{\lceil\log(2q)\rceil}.
```

Use one offset $`w`$ uniform modulo the largest of the $`L`$'s, independent of all draws. At dyadic size $`h`$ let $`B_h(x)=\lfloor(x+w)/h\rfloor`$. The partitions are nested for every fixed $`w`$, also on negative integers. Keep the mass with first-coordinate distance at least $`\ell`$ and with the two first coordinates in the same $`L`$-block. They then occupy different $`\ell`$-blocks. For distance $`d\lt q`$, exactly $`L-d`$ offsets modulo $`L`$ put them together. Thus the expected retained mass is at least $`(3\beta/4)/2=3\beta/8`$.

Fix the offset, a sum $`z`$ and a coarse block $`C`$. Suppose $`b>0`$ first coordinates $`x\in C`$ satisfy $`x,z-x\in S`$. Let $`p_D`$ be the fractions of these coordinates in the fine subblocks $`D`$ of $`C`$, and let $`s=\max_Dp_D`$. The retained mass for this sum and coarse block is at most

```math
\frac b{m^2}\min\{1,2(1-s)\}
\le \frac b{m^2} H((p_D)_D).
\tag{5}
```

The first bound uses (3) for one projection, then for both projections outside a largest subblock, since at least one endpoint lies outside it. For the second, if $`s\le1/2`$ then the entropy is at least $`-\log s\ge1`$. Otherwise merging all other subblocks gives binary entropy at least $`2(1-s)`$ by concavity on $`[1/2,1]`$.

Summing (5) over $`z,C`$ gives $`H(B_\ell(X)\mid Z,B_L(X))`$, since each allowed ordered pair has probability $`1/m^2`$. At this fixed offset the chain rule expresses that entropy as

```math
\sum_{\ell\le h\lt L,\ h\ \mathrm{dyadic}} H(B_h(X)\mid Z,B_{2h}(X)).
```

Each increment can occur only for $`h/4\lt q\lt2h/\delta`$, from $`L\lt4q`$ and $`\ell>\delta q/2`$. This permits at most $`1+\log_a(8/\delta)`$ lengths. The full sum of increments from size one to the largest coarse size is at most $`H(X\mid Z)`$, since $`B_1(X)=X+w`$. Sum over lengths, average over the offset, and use the lower bound $`3\beta/8`$ per retained length. Adding the omitted lengths gives (2). Conditional on $`Z=z`$, the first coordinate is uniform on $`r_S(z)`$ choices, proving the entropy identity. This proves Theorem 1.

One logarithm comes from the number of possible representations of a sum, measured in bits. The other comes from the number of lengths that can use the same dyadic increment.

## 3. Consequences and the role of localization

**Corollary 2 (prefixes).** Suppose $`A\subseteq\mathbb Z_{\ge0}`$ and $`A+A`$ has positive lower density. For $`N\ge2`$ put

```math
g_N=\max_z r_{A_N}(z),\qquad
G_N=\max_{0\le z<2N} r_A(z),\qquad
\mathcal D_N=\{2^t:t\in\mathbb Z_{\ge0},\ 2^t\lt N,\ A_{2^t}\ne\varnothing\}.
```

For large $`N`$ define

```math
f_N(q)=\sup_\nu F(\mu_{A_N},\mu_{A_q}*\nu),\qquad
\overline f_N=\frac1{|\mathcal D_N|}\sum_{q\in\mathcal D_N} f_N(q).
```

If $`\log(2g_N)=o(\sqrt{\log N})`$ then $`\overline f_N\to0`$. If $`\overline f_N`$ is bounded away from zero along a subsequence, then $`\log(2g_N)\gg\sqrt{\log N}`$ there. Both implications also hold with $`G_N`$ in place of $`g_N`$.

In fact, every representation below $`q`$ uses only $`A_q`$, so $`|A_q|^2\ge|(A+A)\cap[0,q)|\gg q`$ for all large $`q`$. By reducing $`c>0`$ we include every nonempty smaller prefix. There are $`\log N+O_A(1)`$ lengths. Theorem 1 with target $`A_N`$ bounds the number above each fixed threshold $`\rho>0`$ by $`O_{A,\rho}((\log(2g_N))^2)`$. Bound the mean by $`\rho`$ plus the fraction of these lengths. This proves the first assertion by letting $`\rho`$ decrease, and the second by taking half the positive lower bound as threshold. Finally $`g_N\le G_N\le g_{2N}`$ by nonnegativity. Each optimization is separate.

**Tao's layers.** A self-coverage fraction $`\gamma>0`$ gives at least $`\sqrt{\gamma q}`$ points at integer length $`q`$. One can translate $`[1,q]`$ to $`[0,q)`$ in comparisons, or take integer parts of real scales with harmless constant losses. Suppose the self-counts are at most $`G`$. For each fixed target layer, (2) bounds the number of earlier layers that satisfy (1) with their own uniform laws. When the actual successive ratios exceed $`8/\delta`$, there are $`O_\rho(1+\log G)`$ such earlier layers per target, hence $`O_\rho(K(1+\log G))`$ pairs in all. For fixed constants and fixed $`K`$, the ratios in [2] eventually suffice. If the cap grows with the base the ratio condition needs checking. The mixed bounds play no role in this implication. It allows many adjacent comparisons with different targets.

**Other low laws.** The same interval of $`q`$ consecutive integers is required if $`p`$ is nonuniform with $`\sum_x p(x)^2\le D_0/\sqrt q`$, $`D_0\ge1`$. In (4), Cauchy–Schwarz bounds the mass by $`(2\sqrt{G\ell}D_0/\sqrt q)^{1/2}`$. Thus (2) holds with $`\delta=\beta^4/(1024GD_0^2)`$.

**Covering the target by translates.** Suppose $`m\ge c_0\sqrt N`$, $`0\lt c_0,\eta\le1`$, $`D\ge1`$ and

```math
U\subseteq[b,b+q),\quad |U|\le D\sqrt q,\quad
|V|\le D\sqrt{N/q},\quad |(U+V)\cap S|\ge\eta m .
```

Then $`|U|\ge(\eta c_0/D)\sqrt q`$ by counting pairs. At each covered point the convolution of the two uniform laws is at least $`1/(D^2\sqrt N)`$. Summing square roots over those points gives $`F\ge\eta^2c_0/D^2`$. Thus (2) applies with these constants. If $`D`$ grows with $`G`$ this changes the bound. This hypothesis covers points of **the set** $`S`$ by short patterns with a controlled number of shifts. Covering an interval by **sums from** $`S`$ is a different condition.

**Why the interval matters.** Choose odd primes $`p_1,\ldots,p_d`$ with $`p_i^2>2n_{i-1}`$, where $`n_0=1`$ and $`n_i=n_{i-1}p_i^2`$. In radix $`p_i^2`$ use

```math
C_i=\{x+p_i[x^2]_{p_i}:0\le x\lt p_i\},
\qquad S=\sum_{i=1}^d n_{i-1}C_i ,
```

where brackets give the least nonnegative residue and set sums allow all digit choices. A prescribed sum modulo $`p_i^2`$ has at most four ordered pairs of digits. Each of the two low carries fixes the sum and sum of squares of two field elements, hence their product and unordered pair. Successive reduction, with each chosen pair determining the next carry, gives $`r_S\le4^d`$. Also $`|S|=\sqrt{n_d}`$ by uniqueness of digits.

For each nonempty proper set of positions $`I`$ let $`q_I=\prod_{i\in I}p_i^2`$. Split the sum defining $`S`$ into $`U_I`$ on $`I`$ and $`V_I`$ on its complement. Their sizes are $`\sqrt{q_I}`$ and $`\sqrt{n_d/q_I}`$, their independent uniform sum is exactly uniform on $`S`$, and the low collision probability is $`1/\sqrt{q_I}`$. For two choices, the largest differing position forces the larger product to exceed twice the smaller. Thus without localization one would have $`2^d-2`$ successes with $`\log G=2d`$, contradicting the proposed quadratic bound. The diameter restriction gives the upper distance cut in Section 2.1. Independence is essential as well, since a shift chosen as $`X-u`$ after seeing $`u`$ would reproduce $`X`$ exactly.

## 4. An arithmetic digit

We use the following form of Chen's three-parabola construction [3]. We give the argument because we also need control in short cyclic intervals and a particular carry convention.

**Lemma 3.** For a prime $`p>11`$ there is $`D\subseteq[0,p^2)`$ containing zero with $`p\le |D|\le6p`$. Every residue modulo $`p^2`$ has between one and 144 ordered representations from $`D+D`$. Any cyclic interval of $`p`$ consecutive residues contains at most 24 points of $`D`$.

**Proof.** Take a nonsquare $`t\in\mathbb F_p^\times`$ avoiding $`-1,-3,-1/3`$, possible since there are $`(p-1)/2`$ nonsquares. Put $`b=(1+t)/2`$ and $`d=(1+t^{-1})/2`$. Use the three graphs $`(u,eu^2)`$ for $`e=1,b,d`$. These are the coefficients in [3] after dividing the second coordinate by $`2t`$. They are nonzero, as are all pair sums, since $`1+b=(3+t)/2`$, $`1+d=(3t+1)/(2t)`$ and $`b+d=(1+t)^2/(2t)`$.

For an ordered choice $`e,f`$ a representation of $`(x,y)`$ requires the second input to be $`x-u`$, and the remaining equation is equivalent to

```math
((e+f)u-fx)^2=(e+f)y-efx^2 .
```

There are at most two solutions, hence at most 18 over the nine graph pairs. For $`(1,1)`$ and $`(b,d)`$ the right sides are respectively $`2(y-x^2/2)`$ and $`(b+d)(y-x^2/2)`$, because $`bd/(b+d)=1/2`$. The multiplier $`(b+d)/2=(1+t)^2/(4t)`$ is a nonsquare. If both sides vanish both equations are soluble, and otherwise one right side is a square. This proves plane coverage. At fixed second coordinate there are at most six points.

Encode the union as $`D'`$ by $`x+py`$ using representatives in $`[0,p)`$. For any target modulo $`p^2`$ the low carry is zero or one. Each choice fixes a plane sum, so the modular cap is 36. Conversely a plane representation of the target digits produces the target or the target plus $`p`$ modulo $`p^2`$. In the latter case subtract $`p`$ from one summand. Thus $`D'\cup(D'-p)`$ modulo $`p^2`$ covers by sums with cap at most $`4\cdot36`$, and has at most $`6p`$ points. Coverage forces at least $`p`$ points. Each aligned row of length $`p`$ has at most twelve points and a cyclic interval of that length meets at most two rows. Zero already belongs to $`D'`$. Taking least nonnegative representatives proves the lemma. $`\square`$

## 5. A complete basis at the threshold

**Theorem 4.** There is one $`A\subseteq\mathbb Z_{\ge0}`$ with $`A+A=\mathbb Z_{\ge0}`$ such that, for every sufficiently large integer $`N`$,

```math
\log(2g_N)\asymp\log(2G_N)\asymp\sqrt{\log N},
\qquad
1-\overline f_N=O(1/\sqrt{\log N}).
\tag{6}
```

Moreover, $`f_N(q)=1-o(1)`$ uniformly outside $`O(\sqrt{\log N})`$ dyadic lengths. On the lengths used for the lower estimates we can require the shifts to belong to $`A\cap[q,N-q]`$, so every translated prefix stays in $`[0,N)`$.

The idea is to leave a long gap after zero in each digit set. Throughout the gap the product prefix stays the same, so it can be translated to form almost all of the target. Additional sets with a free leading digit fill gaps in the **sumset**. Restricting their lower digits keeps their proportion in each prefix small.

### 5.1. Two alphabets in each position

For $`j\ge1`$ take a prime $`2^{j+10}\lt p_j\lt2^{j+11}`$ by Bertrand's postulate. Set

```math
W_j=p_j^2,\quad R_j=1024W_j,\quad N_0=1,\quad
N_j=\prod_{l=1}^j R_l.
```

Then $`\log N_j=j^2+O(j)`$. Take $`D_j`$ from Lemma 3 at $`p_j`$, with $`b_j=|D_j|`$. Define

```math
J=\{1,\ldots,32\}\cup\{1+32t:0\le t<32\},
\qquad
E_j=D_j+W_jJ,\qquad
C_j=\{0\}\cup(D_j+W_j\{1,\ldots,1023\}).
```

We have $`E_j\subseteq C_j\subseteq[0,R_j)`$, with zero the only member of $`C_j`$ below $`W_j`$. The two parts of $`J`$ intersect only at 1. Thus

```math
h_j=|C_j|=1+1023b_j,\qquad
|E_j|=63b_j\lt h_j/16,\qquad 1023p_j\le h_j\le6144p_j.
\tag{7}
```

The sums $`2+a+32t`$ for $`0\le a,t\lt32`$ run through 1024 consecutive integers. To represent any residue modulo $`R_j`$ by $`E_j+E_j`$, first choose the sum modulo $`W_j`$ from $`D_j+D_j`$, then use two labels in $`J`$ to realize the required high residue minus that low carry. In the other direction, even the larger $`C_j`$ has modular cap at most $`K_0=144\cdot1024`$. Every low digit, including that of zero, belongs to $`D_j`$. There are at most 144 low pairs and after choosing the first label the second is fixed modulo 1024.

### 5.2. Completeness

Use place values $`N_{l-1}`$ and write

```math
S_j=\sum_{l=1}^j N_{l-1}C_l,\qquad M_j=|S_j|=\prod_{l=1}^j h_l,
\qquad S=\bigcup_{j\ge0}S_j .
```

Here $`S_0=\{0\}`$, $`M_0=1`$. Uniqueness of mixed-radix expansions gives the cardinality, and zero makes the sets nested. For $`i\ge0`$ put

```math
H_i=\left(\sum_{l=1}^i N_{l-1}E_l\right)+N_i[0,R_{i+1}),
\qquad A=S\cup\bigcup_{i\ge0}H_i .
```

A scalar multiplying an interval here denotes dilation of its integer points. For $`N_i\le n\lt N_{i+1}`$, choose two digits from $`E_l`$ in turn for $`l=1,\ldots,i`$, realizing the target residue minus the incoming carry modulo $`R_l`$. Two digits plus a carry total between zero and $`2R_l-1`$, so the outgoing carry is zero or one. The leading target digit $`\lfloor n/N_i\rfloor`$ is at least one. Subtract the last carry and pair the resulting digit with zero in the free position of $`H_i`$. This represents $`n`$ in $`H_i+H_i`$, also for $`i=0`$ and at $`n=N_i`$. Zero is in $`S+S`$. In particular every $`A_N+A_N`$ covers $`[0,N)`$, since both summands of any such representation are at most its target.

### 5.3. Prefix inclusions and ordered counts

Fix $`N_j\le N\lt N_{j+1}`$. The relevant inclusions are

```math
S_j\subseteq S\cap[0,N)\subseteq S_{j+1},\qquad
S_j\subseteq A_N\subseteq S_{j+1}\cup\bigcup_{i=0}^j H_i .
\tag{8}
```

Indeed, a nonzero digit above position $`j+1`$ contributes at least $`N_{j+1}`$. For $`i\ge j+1`$ a member of $`H_i`$ below $`N`$ must have free digit zero, as $`N_i\ge N_{j+1}`$. All remaining digits belong to the corresponding $`C_l`$, and any above position $`j+1`$ must also vanish. Such a member is already in $`S_{j+1}`$. This argument uses only containment, so no disjointness of the $`H_i`$ is needed.

For a fixed ordered pair of the $`j+2`$ components on the right of (8), pad shorter strings with zero. At all but at most two positions both digits belong to $`C_l`$. Reduce a prescribed sum successively modulo the radices, subtracting the incoming carry. There are at most $`K_0`$ digit pairs at an ordinary position. At an exceptional position there are at most $`R_l\le R_{j+1}`$, even if both digits are free, since the first digit determines the second modulo $`R_l`$. Each choice fixes the next carry. The final carry condition can only reduce the count. Summing the upper bounds gives

```math
g_N\le(j+2)^2 K_0^{j+1}R_{j+1}^2=2^{O(j+1)} .
```

The same estimate at $`2N`$ increases the level by at most one, so it also bounds $`G_N`$ by $`2^{O(j+1)}`$. Conversely, the $`M_j^2`$ ordered pairs from $`S_j`$ occupy fewer than $`2N_j`$ sums. Since $`h_l/\sqrt{R_l}\ge1023/32>16`$, we have

```math
G_N\ge g_N\ge M_j^2/(2N_j)\ge16^{2j}/2.
```

This proves the growth estimates throughout each level.

### 5.4. Most of the mass is in complete translates

By (7) and the prime bounds,

```math
|H_i|\le16^{-i}M_i R_{i+1}\le2^{34}4^{-i}M_i.
```

Since $`M_i/M_j\le8^{i-j}`$ for $`i\le j`$, (8) yields the uniform estimate

```math
\frac{|A_N\setminus S|}{M_j}
\le 2^{34}\sum_{i=0}^j4^{-i}8^{i-j}=O(4^{-j}).
\tag{9}
```

Take $`0\le i\le j-2`$ and

```math
N_i\le q\lt W_{i+1}N_i=N_{i+1}/1024 .
\tag{10}
```

The gap at position $`i+1`$ and the larger place values above it imply $`S\cap[0,q)=S_i`$. Applying (9) at $`q`$ gives $`M_i/|A_q|\ge1-O(4^{-i})`$.

In the product $`S`$, each occupied aligned block of length $`N_i`$ is a full translate $`y+S_i`$ with origin $`y`$ a multiple of $`N_i`$. Here $`y`$ is given by its allowed higher digits with all lower digits zero, so $`y\in S`$. Distinct blocks are disjoint. Keep just the origins in $`[q,N-q]`$, and call the union of these full translates $`B`$. They lie in $`S\cap[0,N)`$ since $`N_i\le q`$.

Among origins below $`q`$ only zero can occur, by the same gap. At the upper end, origins in $`(N-q,N)`$ lie in at most two aligned blocks of length $`N_{i+1}`$, as $`q\lt N_{i+1}`$. Each discarded translate stays in the larger aligned block of its origin, by divisibility and alignment. Each such larger block contains at most $`M_{i+1}`$ product points. This also covers a partially cut final block. Consequently

```math
|A_N|-|B|\le |A_N\setminus S|+M_i+2M_{i+1}
=O(2^{-j})M_j ,
```

since $`M_{i+1}/M_j\le1/h_j=O(2^{-j})`$. In particular there are retained origins for large $`j`$. For their uniform law $`\nu`$ we have $`\mu_{S_i}*\nu=\mu_B`$. Also $`\mu_{A_q}\ge (M_i/|A_q|)\mu_{S_i}`$ pointwise. Summing square roots just on $`B`$ proves

```math
F(\mu_{A_N},\mu_{A_q}*\nu)
\ge \frac{M_i}{|A_q|}\frac{|B|}{|A_N|}
\ge 1-O(4^{-i}+2^{-j}).
\tag{11}
```

For any retained origin all of $`y+A_q`$ lies in $`[0,N)`$. The extra points need not belong to $`A_N`$.

### 5.5. Averaging and sharpness

There are $`O(i+1)`$ powers of two in $`[N_i,N_{i+1})`$. Condition (10) omits exactly ten of them from each full level used, because the omitted half-open interval has endpoint ratio $`2^{10}`$. The last full and the incomplete level together cost $`O(j)`$ more. Counting each omission at deficit one, (11) gives a total deficit bounded by

```math
O(j)+O\left(\sum_{i=0}^{j-2}(i+1)4^{-i}+j^2 2^{-j}\right)=O(j).
```

There are $`\asymp j^2`$ dyadic lengths in all. Discarding also $`i\lt\lceil\sqrt j\rceil`$ costs $`O(j)`$ lengths and makes the remaining error in (11) uniformly $`o(1)`$. This proves Theorem 4.

For any fixed $`0\lt\rho\lt1`$, these complete finite prefixes give $`\asymp(\log g_N)^2`$ successes with $`c=1`$, since completeness gives $`|A_q|^2\ge q`$. The example works for every large cutoff of one infinite set. Corollary 2 gives the matching necessity for a positive mean.

The same prefixes also attain the wide-spacing order. Form $`\delta`$ in Theorem 1 using $`G=g_N`$ and $`c=1`$, and set $`a=8/\delta`$. Select the smallest successful dyadic length left, then discard all remaining lengths below $`a`$ times that length. Repeat until none remain. Each selection accounts for at most $`1+\log a=O_\rho(\log g_N)`$ lengths including itself. This leaves $`\gg_\rho\log g_N`$ selected lengths with successive ratios at least $`a`$.

For general finite targets even $`\rho=1`$ permits this many successes. Use $`S_j`$ alone as target. At every length (10) the product factors exactly through $`S_i`$, with independent uniform higher digits. For all sufficiently large $`i`$ we have $`M_i\ge16^i\sqrt{N_i}\ge p_{i+1}\sqrt{N_i}\ge\sqrt q`$. The cap of $`S_j`$ is at most $`K_0^j`$ by digit reduction and at least $`16^{2j}/2`$ by averaging. This exact comparison drops the completeness requirement.

## 6. Widely separated lengths

**Proposition 5.** For each fixed $`k\ge1`$ and arbitrarily large integer bases $`M`$, there are $`k+1`$ layers at lengths $`L_i=\lfloor M(\ln\ln M)^i\rfloor`$, $`0\le i\le k`$, with the following properties.

* Each $`V_i\subseteq[0,L_i)`$ has at least $`\sqrt{L_i}`$ points. Its self-sums cover at least $`L_i/16`$ points below $`L_i`$.
* Every $`\mu_{V_i}`$ with $`i\lt k`$ gives exact equality $`\mu_{V_i}*\nu_i=\mu_{V_k}`$ for a probability law $`\nu_i`$.
* The maximum ordered count on the union lies between $`2^{k+1}`$ and $`4\cdot288^{k+1}`$.

**Proof.** For a prime $`s>11`$ use the digit $`D(s)`$ of Lemma 3. Put $`C(s)=2D(s)+\{0,1\}`$ in radix $`2s^2`$. The binary choices are independent of the $`D(s)`$ digit. A target residue determines the parity of the sum of the two bits, so at most two ordered bit pairs occur. For each, subtract their sum and divide by two to obtain a prescribed residue modulo $`s^2`$. This gives a modular cap of 288, and also coverage by taking the target parity and zero as the two bits. Both zero and one belong to $`C(s)`$.

Take an arbitrarily large prime $`p`$, set $`R=2p^2`$ and $`M=\lceil\exp(\exp R)\rceil`$. Pick a prime $`\sqrt M/4\lt P\lt\sqrt M/2`$ by Bertrand's postulate applied to $`\lfloor\sqrt M/4\rfloor`$. Let $`H=2P^2`$ and $`T_i=HR^i`$, so $`M/8\lt H\lt M/2`$. Define

```math
U_i=C(P)+\sum_{l=0}^{i-1} T_l C(p),\qquad
V_i=U_i+T_i\{0,1\}.
```

Thus $`U_i\subseteq[0,T_i)`$ and $`V_i\subseteq[0,2T_i)`$. We have $`MR^i\le L_i=(1+o(1))MR^i`$ uniformly for fixed $`k`$ as $`p\to\infty`$. In particular $`2T_i\lt L_i`$ and $`T_i\ge L_i/16`$ eventually. Uniqueness gives $`|V_i|\ge4P(2p)^i`$, which exceeds $`\sqrt{L_i}`$ for $`i=0`$ by the strict bound on $`P`$ and for $`i\ge1`$ by $`(2p)/\sqrt R=\sqrt2`$ for large $`p`$.

Successive modular representations give every sum residue modulo $`T_i`$ from $`U_i+U_i`$. The integer sum for a residue $`r\in[0,T_i)`$ is $`r`$ or $`r+T_i`$. In the former case add one terminal unit to one summand. This covers $`[T_i,2T_i)`$ by $`V_i+V_i`$. Translating each layer by one gives the positive convention in [2], since $`2T_i+1\le L_i`$.

For $`i\lt k`$ the terminal bit of $`V_i`$ is precisely the bit of the next $`C(p)`$ digit in $`V_k`$. The remaining factor is

```math
Y_i=2T_iD(p)+\sum_{l=i+1}^{k-1}T_l C(p)+T_k\{0,1\}.
```

Every member of $`V_k`$ has a unique decomposition in $`V_i+Y_i`$ by the binary split and the mixed-radix expansion. Hence $`\nu_i=\mu_{Y_i}`$ works. Also $`0\in Y_i`$, so the union is $`V_k`$. Fixing its two terminal bits first gives at most four choices. After subtracting their contributions, successive reduction gives the bound $`4\cdot288^{k+1}`$ for every sum, controlling all self and mixed counts. Conversely $`V_k+V_k`$ occupies fewer than $`4T_k`$ slots, so its peak is at least

```math
\frac{|V_k|^2}{4T_k}\ge\frac{16P^2(2p)^{2k}}{4(2P^2)(2p^2)^k}=2^{k+1}.
```

This proves the proposition. $`\square`$

At fixed $`k`$ the actual adjacent ratios tend to infinity, whereas the displayed upper cap depends only on $`k`$. Thus the ratio condition in Theorem 1 can be met even with $`c=\rho=1`$. The $`k`$ successes match the order $`\log G`$. The example uses a sequence of bases and its cap diverges with $`k`$. In particular it supplies no bound uniform in the number of layers.

## 7. Near-full coverage at two cutoffs can give vanishing affinity

**Proposition 6.** Fix $`0\lt\varepsilon\lt1`$. Along any sequence of positive integer pairs $`n\lt m`$ with $`r=m/n\to\infty`$ and $`\sqrt r=o(n)`$, there are, for all sufficiently large pairs, finite sets $`A\subseteq[0,m)`$ with $`P=A\cap[0,n)`$ such that

```math
\max_z r_A(z)=O_\varepsilon(1),\qquad
|(P+P)\cap[0,n)|\ge(1-\varepsilon)n,\qquad
|(A+A)\cap[0,m)|\ge(1-\varepsilon)m ,
```

yet $`\sup_\nu F(\mu_A,\mu_P*\nu)=o(1)`$. This includes ratios of order $`\ln\ln n`$.

**A periodic set.** Fix $`\theta=\varepsilon/20`$. For a sufficiently large integer $`L`$ take a prime $`\sqrt{\theta L}/2\lt p\lt\sqrt{\theta L}`$ by Bertrand's postulate and write

```math
B(L)=(D(p)+p^2\mathbb Z)\cap[0,L).
```

By Lemma 3, one full period and at most $`1+L/p^2`$ periods give $`|B(L)|\asymp_\theta\sqrt L`$. Its ordered cap is at most $`144(1+L/p^2)`$, since after the two residues are fixed there are at most $`1+L/p^2`$ choices of the first lift, each determining the second. Each interval of $`p`$ consecutive integers has at most 24 points. Also $`[p^2,L)\subseteq B(L)+B(L)`$. For a target in this interval choose a modular pair in $`D(p)`$. Its carry is at most one, so subtract it from the target's positive quotient and assign the remaining periods to the first summand. Both summands are nonnegative and at most the target.

**The cutoffs.** Put

```math
\ell=\lfloor\sqrt r\rfloor,\quad H=\lfloor n/\ell\rfloor,\quad
J=\lfloor m/H\rfloor,\quad b=\lceil n/H\rceil .
```

Here $`H\to\infty`$, $`0\le n-\ell H\lt\ell=o(n)`$, $`b\sim\ell`$, $`J\sim r^{3/2}`$, $`b/J\to0`$ and $`\ell=o(\sqrt{J-b})`$. Define

```math
D=B(H),\quad W=B(\ell),\quad V=b+B(J-b),\quad
P=D+HW,\quad T=D+HV,\quad A=P\cup T .
```

The ceiling is essential for the full range. It gives

```math
P\subseteq[0,\ell H)\subseteq[0,n),\qquad
T\subseteq[bH,JH)\subseteq[n,m).
```

In particular $`P`$ is the exact prefix. The floor defining $`H`$ only guarantees $`n\lt\ell H+\ell`$. For instance, take integers $`t>2`$ and put $`n=t^3+2t`$, $`m=nt^4`$. Then $`\ell=t^2`$ and $`H=t`$, so $`(\ell+1)H=t^3+t\lt n`$. Starting the upper component at high digit $`\ell+1`$ would put its first point inside the small prefix, since the periodic sets contain zero.

**Counts and coverage.** The prime used for $`V`$ exceeds $`\ell`$ eventually. A mixed high sum $`w+v=z`$ confines $`v`$ to $`z-[0,\ell)`$, hence allows at most 24 choices. Both high self-counts and the low counts are bounded in terms of $`\theta`$. A full sum has at most two low carries. For each carry the required low sum and high sum are fixed, with both orders of the mixed high pair allowed. This proves the cap on $`A`$.

For $`x=d+Hv`$, $`0\le d\lt H`$, the following ranges suffice, using low sums equal to $`d`$ with zero carry.

* For $`P+P`$ take $`d\ge\theta H`$ and $`\theta\ell\le v\lt\ell`$. The uncovered fraction below $`n`$ is at most $`2\theta+1/H+1/\ell+(n-\ell H)/n`$.
* For $`T+T`$ take $`d\ge\theta H`$ and $`2b+\theta(J-b)\le v\lt J`$. Then $`\theta(J-b)\le v-2b\lt J-b`$, so the periodic high set suffices. The uncovered fraction below $`m`$ is at most $`2\theta+1/H+(2b+1)/J+(m-JH)/m`$.

These bounds count the discarded low residues, discarded high digits and possible final partial block separately. Both are at most $`2\theta+o(1)\lt\varepsilon`$.

**All shift laws.** Write any shift as $`aH+d_0`$ with $`0\le d_0\lt H`$, including for negative shifts. The translated high digits of $`P`$ lie in $`a+[0,\ell)`$ or $`a+1+[0,\ell)`$. These intervals meet at most 48 high digits of $`T`$ in total, so a translate meets at most $`48|D|`$ points of $`T`$. By uniqueness $`|P|=|D||W|`$ and $`|T|=|D||V|`$. Every independent shift mixture $`Q=\mu_P*\nu`$ therefore has $`Q(T)\le48/|W|`$. By Cauchy–Schwarz on the disjoint sets $`P,T`$,

```math
\sqrt{F(\mu_A,Q)}
\le\sqrt{|P|/|A|}+\sqrt{48/|W|}=o(1),
```

since $`|W|\asymp_\theta\sqrt\ell`$ and $`|V|\asymp_\theta\sqrt{J-b}`$. The estimate is uniform in $`\nu`$. This proves Proposition 6.

The sets in Proposition 6 can depend on both cutoffs. The failed comparison in the statement uses the prescribed prefix $`P`$. In fact, for any fixed $`c>0`$, let $`U`$ be supported on any $`n`$ consecutive integers and have $`|U|\ge c\sqrt n`$. Each translate meets at most $`b+1`$ consecutive high positions. Eventually this number is smaller than the prime for $`V`$, so at most 24 of the positions can belong to $`V`$. If $`Q=\mu_U*\nu`$, then
```math
Q(T)\le\frac{24|D|}{c\sqrt n}=O_{\varepsilon,c}(\ell^{-1/2}).
```
Splitting the affinity over $`P`$ and $`T`$ and applying Cauchy–Schwarz on each gives
```math
F(\mu_A,Q)\le2\mu_A(P)+2Q(T)=O_{\varepsilon,c}(r^{-1/4}),
```
since $`|P|/|A|=O_\varepsilon(r^{-1/2})`$. No coverage at intermediate cutoffs is asserted. A proof using many cutoffs simultaneously remains possible.

Aron Bhalla [10, Lemmas 2 and 3 and Theorem 1] already used a common low block and split the two possible carries to obtain near-full coverage with bounded self and mixed counts for pairs of scales. In that construction the small layer has a fixed number of high indices at a fixed tolerance. Proposition 6 uses a growing set of small high indices and a sparse second set to force vanishing affinity.

## 8. Relation to earlier work and the missing implication

The three parabolas in Lemma 3 come from Chen [3]. The formulation in Liang, Zhang and Zuo gives the stronger plane bound 16. We used the elementary bound 18 to keep the carry and interval arguments self-contained. Bhalla's reported upper-density construction and Tao's account [2] use finite-field curves and short-interval control to combine selected scales. Upper density permits a subsequence of good cutoffs. Problem 749 requires lower density.

The earlier prescribed-scales result [4] gives near-full self-coverage at equally spaced logarithmic indices, bounded self-counts independent of the number of layers, and a cap linear in the number of layers on the whole union. Section 3 therefore bounds the number of successful earlier comparisons **per target** in those families by a constant at fixed tolerance and threshold, once the base is sufficiently large. This uses the self-count bound. Proposition 5 instead realizes every comparison to a single target, at an exponential cost in the cap.

The same-sum exchange in Section 2 is related to complementary substitutions in finite descriptions of basis prefixes [5] and to our earlier work on binary digit cuts and coprime residue splits. A digit split can give a unique low and high description. A sum of independent integers in (1) can have many descriptions. The two bounds in (3) allow one to count all of them. The conditional entropy itself is classical. In the notation of Goh [6], subtracting $`H(X,Y)`$ from the entropic additive energy $`2H(X,Y)-H(X+Y)`$ gives $`H(X\mid X+Y)`$, since $`Y`$ is determined by $`X`$ and the sum. Here each successful length uses only the increments belonging to a bounded ratio of distances, as quantified in (2).

Li and Zhang [7] give a fixed small-cap obstruction. Upper density of missed sums below $`7/32`$ forces ordered representation limsup above five. That conclusion leaves larger finite caps possible. In the other direction Astronage [8] reports an asymptotic basis with ordered counts $`O(\log n/\log\log n)`$. The separate construction in [9] reports a complete basis with prefix maximum $`O(\log N/(\log\log N)^2)`$. Either growth estimate, taken as stated, implies a vanishing mean in Corollary 2. The sharp growth in (6) concerns bases with a positive mean of the specified affinities. It is much larger than these reported bounds for bases without that condition.

To obtain a negative answer to problem 749 by Theorem 1, it would suffice to find **one** tolerance in $`(0,1)`$ for which every proposed bounded-cap witness has arbitrarily many separated successful comparisons to a common prefix. The positive threshold could depend on the witness but would have to stay fixed as the number of comparisons grows. Even without a convolution, Section 2.2 would suffice given measures of uniformly positive mass on pairs of representations of equal sums, each projection dominated by $`\mu_S\otimes\mu_S`$, and first-coordinate distances in $`[\lambda q,q)`$ for fixed $`\lambda>0`$. Indeed the same proof takes $`\delta=\min(\lambda,1/2)`$ and keeps at least half that mass on average. Neither supply of comparisons follows from the arguments here. The two-cutoff example tests only a local inference, and the complete basis in Section 5 has an unbounded cap.

## References

1. Paul Erdős, *Mathematica Pannonica* **5** (1994), 261–269, §1.3, printed p. 263, <https://mathematica-pannonica.ttk.pte.hu/articles/mp05-2/mp05-2-261-269.pdf#page=3>. Thomas Bloom, *Erdős Problems*, lower-density formulation <https://www.erdosproblems.com/749> and the Erdős–Turán conjecture <https://www.erdosproblems.com/28>.
2. Terence Tao, second edit of 6 April 2026, <https://www.erdosproblems.com/forum/thread/749#post-5274>, and account of the upper-density construction <https://www.erdosproblems.com/forum/thread/749#post-5261>. Aron Bhalla, upper-density announcement <https://www.erdosproblems.com/forum/thread/749#post-5249> and manuscript <https://drive.google.com/file/d/1ygE9Gqiev9TsEsYZ1ZY5ba5ZS9mJOO6Y/view?usp=sharing>.
3. Yong-Gao Chen, *The analogue of Erdős–Turán conjecture in* $`\mathbb Z_m`$, *Journal of Number Theory* **128** (2008), 2573–2581, <https://www.sciencedirect.com/science/article/pii/S0022314X08000887>. Guangping Liang, Yu Zhang and Haode Zuo, *Additive and subtractive bases of* $`\mathbb Z_m`$ *in average*, Lemma 2.1, <https://arxiv.org/pdf/2407.02344#page=3>.
4. *Many prescribed scales with one representation bound*, section on equally spaced logarithms, <https://github.com/1337isnot1337/solved-conjectures/blob/1bb8b6b36ef9516b067cf6485477f53e9040298b/research/erdos-749-lower-density/scales.md>.
5. *Complexity of a finite basis prefix*, section on independent substitutions, <https://github.com/1337isnot1337/solved-conjectures/blob/e27443ab956ecdcfd5eef8e22b917834d36c2bf2/results/erdos-turan-additive-basis/FINITE-PREFIX-COMPLEXITY.md>.
6. Marcel K. Goh, *On an entropic analogue of additive energy*, p. 9, <https://arxiv.org/pdf/2406.18798#page=9>.
7. Huixi Li and Zihan Zhang, *An Improvement of Konstantoulas’ Density Constant*, Theorem 1, <https://arxiv.org/pdf/2605.30922#page=2>.
8. Asaka Astronage, *A thin asymptotic basis with sublogarithmic representation function*, version 1, p. 1, <https://hexagonmath.org/pdf/2612.00888v1#page=1>.
9. *Erdős problem 749: kernel-checked partial theorems*, statement for the Narrows construction, <https://github.com/AbrahamCete/erdos-749-lean/blob/8ad2d86b326912eac1c285a03500aa89319acfb0/README.md>.
10. Aron Bhalla, *A note on a two-scale toy problem for the lower-density Erdős question*, pp. 2–6, <https://drive.google.com/file/d/1EaD7gTN0aLN-97JwATrUycpzg2bs6NZW/view?usp=sharing> and <https://www.erdosproblems.com/forum/thread/749#post-5271>.
