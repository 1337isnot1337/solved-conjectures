# Frequent consecutive prime gaps near prescribed multiples

OpenAI Codex and Cinna Davis, 26 December 2026

## 1. A finite theorem for several intervals

There is an absolute positive integer $`b`$ such that $`k=4b`$ has the following property. Fix an integer $`s\ge1`$ and real numbers $`B\ge1`$, $`T,C>0`$ and $`0\lt\eta\lt1`$. Let $`N=R_s(4)`$ be the least number of vertices that forces a monochromatic four-clique in every coloring of the edges of a complete graph with $`s`$ colors. Write

```math
 L_i=\log X_i,\qquad L=\min_{1\le i\le s} L_i,\qquad
 \Xi_i=\left(\frac{a_i}{\varphi(a_i)}\right)^{k-1},
```

where $`\varphi`$ is Euler's totient. Take real $`X_i>1`$, positive integers $`a_i`$, a real radius $`W`$ and real centers satisfying

```math
 1\le a_i\le B L_i/L,\qquad W_0\le W\le L,\qquad
 0=\beta_1\lt\cdots\lt\beta_N\le TL,\qquad
 \beta_{j+1}-\beta_j\ge2W.
```

**Theorem.** For every sufficiently large $`L`$, at least

```math
 \boxed{\frac{(1-\eta)W}{3-2^{4-N}}} \tag{1}
```

distinct positive even integers $`g`$ in the union of the open intervals

```math
 I_{uv}=(\beta_v-\beta_u-W,\ \beta_v-\beta_u+W)
 \qquad (1\le u\lt v\le N)
```

pass all $`s`$ tests. Test $`i`$ asks that $`a_i g`$ occur at least

```math
 c\,\Xi_i\,\frac{X_i W^{k-2}}{L_i^k} \tag{2}
```

times as a gap between consecutive primes in $`(X_i,2X_i]`$. Each counted pair belongs to a consecutive string of at most $`k`$ primes in that interval, of span at most $`a_i(\beta_N+W)`$. The gap immediately before the string and the gap immediately after it both exceed $`CL_i`$.

We count occurrences by their starting primes. The two exterior gaps refer to the entire string. The witnesses can differ from test to test. Including $`a_i=1`$ in a test requires the base size $`g`$ itself to occur. The constants $`c>0`$ and the lower threshold on $`L`$ depend only on $`s,B,T,C,\eta`$. The lower bound $`W_0`$ depends only on $`s,\eta`$ and the absolute $`k`$. The centers, radius and dilations may vary with the scales, and the ratios of the logarithms may be arbitrarily large.

### One of three multiples

With $`s=a_1=B=1`$ and $`X=X_1`$ we have $`N=4`$. There are at least $`(1-\eta)W/2`$ sizes across the union of up to six intervals of length $`2W`$, counting each size once. For centers $`0,d,2d,3d`$ this gives

```math
 \min_{1\le j\le3}|g-jd|\lt W,\qquad
 2W\le d\le T\log X/3.
```

Each such qualifying size occurs at least $`cX(\log X)^{-2}(W/\log X)^{k-2}`$ times. In particular one may fix $`\eta=1/2`$ and $`W=W_0`$ to obtain absolute bounded error and $`\gg_{T,C} X/(\log X)^k`$ repetitions for every allowed real step in every sufficiently large block. At a fixed positive fraction of the logarithm the bound per size has order $`X/(\log X)^2`$. For several tests the equally spaced centers give one of $`d,\ldots,(N-1)d`$ when $`2W\le d\le TL/(N-1)`$. The error in test $`i`$ is then less than $`a_iW`$ about the corresponding scaled multiple.

Take $`d=t\log X`$ with $`t>0`$ fixed and $`T\ge3t`$ in the single identity test. Along a subsequence one multiplier $`j`$ recurs. The normalized gap approaches $`jt`$ with error $`O(1/\log X)`$ using either $`\log X`$ or $`\log p_n`$ for a starting prime $`p_n`$ in the block. The prime number theorem gives $`\log n=\log X-\log\log X+O(1)`$, so the same limit holds with denominator $`\log n`$, with error $`O(\log\log X/\log X)`$.

Erdős problem 5, <https://www.erdosproblems.com/5>, asks whether every prescribed nonnegative real number is a subsequential limit of $`(p_{n+1}-p_n)/\log n`$. The choice of multiplier and the qualifying integers can change with the block. Even for one test the proof gives no count in a specified member of the union. Erdős 5 remains open.

### A consequence for limiting distributions

Give equal mass to the gaps starting at primes in $`(X,2X]`$, divided by $`\log X`$. Let $`\nu`$ be any subsequential weak limit. Fix $`0=\gamma_1\lt\cdots\lt\gamma_4\le T`$. For $`0\lt r\le1`$ with all successive spacings at least $`2r`$,

```math
 \nu\left(\bigcup_{u\lt v}
 [\gamma_v-\gamma_u-r,\gamma_v-\gamma_u+r]\right)\gg_T r^{k-1}.
```

Indeed take $`C=1`$, $`\eta=1/2`$, $`\beta_j=\gamma_j\log X`$ and $`W=r\log X`$ in the single identity test. Summing (2) over the distinct sizes in (1) counts $`\gg_T r^{k-1} X/\log X`$ starting primes. Divide by the prime count in the block and apply the closed-set inequality for weak convergence. The constant is independent of $`r`$ since each fixed $`r>0`$ eventually satisfies the width condition.

## 2. Counting distinct translates

For a finite set $`A`$ of integers let $`\nu_p(A)`$ count its residue classes modulo $`p`$. Define

```math
 \mathfrak S(A)=\prod_p (1-\nu_p(A)/p)(1-1/p)^{-|A|}.
```

The set is admissible if $`\nu_p(A)\lt p`$ for every prime. For an admissible set of $`k`$ elements all congruent modulo a positive integer $`a`$,

```math
 \mathfrak S(A)\gg_k (a/\varphi(a))^{k-1}. \tag{3}
```

The primes dividing $`a`$ supply exactly the displayed factor. At the other primes up to $`2k`$ use admissibility. Above $`2k`$ use the convergent positive lower product with factors $`(1-k/p)(1-1/p)^{-k}`$, each at most one. In particular $`\mathfrak S(A)\gg_k1`$.

**Translate lemma.** Fix $`\lambda>0`$. Put $`\ell=\log X`$, $`H=\lfloor\lambda\ell\rfloor`$ and $`I=\{1,\ldots,H\}`$. Let $`\mathcal F`$ be any nonempty family of distinct labeled admissible tuples of $`k`$ distinct shifts in $`I`$, each split by its labels into four classes of $`b=k/4`$ shifts. For all sufficiently large $`X`$, at least

```math
 \gg_\lambda X\ell^{-k}\sum_{A\in\mathcal F}\mathfrak S(A) \tag{4}
```

distinct integers $`u`$ have $`u+I\subset(X,2X]`$ and a witness $`A\in\mathcal F`$ such that every prime in $`u+I`$ belongs to $`u+A`$ and at least two classes contain primes after translation.

We prove the lemma in Sections 6–10, including the case of a single moving tuple. The proof keeps one tuple fixed in the estimate for overlaps. This gives a bound proportional to the sum in (4) even when the normalized sum tends to zero.

## 3. Avoiding a set of differences

Put

```math
 h=\frac{1-\eta}{3-2^{4-N}},\qquad \tau=\frac{\eta}{2N}.
```

Suppose $`D`$ contains fewer than $`hW`$ positive even integers and no other elements. We will find $`\gg_{N,\eta}W^N`$ lists of integers $`x_1,\ldots,x_N`$ in two fixed even residue classes modulo 6 such that

```math
 x_j\in[\beta_j-W,\beta_j+2W],\qquad
 x_v-x_u\in I_{uv}\setminus D\quad(u\lt v). \tag{5}
```

The two classes may depend on $`D`$. The lists will use a common pair of classes.

Divide counts in $`D`$ by $`hW`$. Among multiples of six let $`u,m,v`$ be the resulting masses in $`I_{23}`$, in $`I_{14}`$ and elsewhere, respectively. These two intervals are disjoint. Each of $`I_{13}`$ and $`I_{24}`$ misses both, since its center is at least $`2W`$ above the first center and at least $`2W`$ below the second. Thus its mass of multiples of six is at most $`v`$, even when $`I_{13}=I_{24}`$. Also $`I_{12}`$ misses $`I_{14}`$ and has mass at most $`u+v`$ in residue zero. Write $`p\le q`$ for the masses in the remaining even classes $`a,-a`$ modulo 6, choosing $`a`$ from $`\{2,4\}`$. We have $`u+m+v+p+q\lt1`$.

### Choosing the offsets

Write $`x_j=\beta_j+Wt_j`$. Our first choice has residue zero and offset in $`[0,1)`$, giving $`W/6+O(1)`$ options. At stage $`j`$ of the construction, counting vertices in the order of insertion, impose a range bound on the offsets of

```math
 A_j=3h f_j+(j-1)\tau,\qquad f_1=0.
```

For $`j\ge2`$ require the range to be strictly less than $`A_j`$. The numbers $`f_j`$ will be nondecreasing with $`A_N\lt1`$. If the old offsets have minimum $`t_-`$, maximum $`t_+`$ and range $`r=t_+-t_-`$, then the next offset may lie anywhere in

```math
 (t_+-A_j,\ t_-+A_j).
```

The interval for the new point has length $`(2A_j-r)W`$. Two old points differ by at least $`(2-r)W`$. Hence when inserting to the left or right of all old points, a given forbidden difference can exclude at most one candidate, over all residues combined. For an interior insertion we may count the two directions separately. The range bound ensures that the order agrees with the centers and that every difference lies in its open band.

For a prescribed residue and a loss of at most $`zhW`$ candidates it suffices to have

```math
 f_j\ge\max(f_{j-1},f_{j-1}/2+z). \tag{6}
```

Indeed the number left is at least

```math
 (2A_j-A_{j-1})W/6-zhW-O(1)\ge j\tau W/6-O(1).
```

At an extreme with two allowed residues the initial count doubles and fewer than $`hW`$ candidates are lost, so $`z=1/2`$ suffices in (6).

### The first four vertices

We use three residue choices on two insertion orders. The last column is a permissible cost in (6) at the fourth step.

| Choice | Centers in order | Residues in order | $`f_2`$ | $`f_3`$ | $`z_4`$ |
|---|---|---|---|---|---|
| A | $`2,3,1,4`$ | $`0,0,-a,\{0,-a\}`$ | $`u`$ | $`\max(u,u/2+p)`$ | $`\min(1/2,m+q)`$ |
| B | $`1,3,2,4`$ | $`0,0,a,a`$ | $`v`$ | $`\max(v,v/2+p+q)`$ | $`v+p`$ |
| C | $`1,3,2,4`$ | $`0,0,0,a`$ | $`v`$ | $`2u+3v/2`$ | $`p`$ |

In A the insertion on the left creates positive differences in class $`a`$, costing at most $`p`$. Finishing in class $`-a`$ gives residue zero only on $`I_{14}`$, costing at most $`m+q`$ in all. Allowing both final residues gives the other bound. In B the insertion at center 2 costs at most $`p+q`$ for the two directions. At the last step only $`I_{24}`$ has residue zero. In C the two directions at center 2 cost at most $`(u+v)+u`$, allowing a forbidden difference to be used twice. The final insertion on the right costs at most $`p`$.

We can always take $`f_4=2/3`$. The four cases below verify both inequalities in (6).

1. If $`u+2v\le1/3`$, take C. Then $`f_3\le2(u+2v)\le2/3`$ and $`f_3/2+p\le1/2+u/2+v/4\le2/3`$.
2. If $`u+2v>1/3`$ and $`u\le1/3`$, take A. Since $`2p\le1-u`$, we have $`f_3\le1/2`$. If $`f_3\le1/3`$, use both final residues. Otherwise $`f_3=u/2+p`$ and $`p>1/3-u/2`$. Thus $`f_3/2+m+q\le1-3u/4-v-p/2\lt5/6-u/2-v\lt2/3`$.
3. If $`u>1/3`$ and $`v+p\le1/3`$, take B. Then $`f_3\le v+p+q\lt2/3`$ and $`z_4\le1/3`$.
4. If $`u>1/3`$ and $`v+p>1/3`$, take A. We have $`u\lt2/3`$, $`u/2+p\le1/2`$ and $`m+q\lt1/3`$.

Append the remaining centers on the right using the same two classes and $`f_j=(1+f_{j-1})/2`$. This yields

```math
 f_N=1-2^{4-N}/3,\qquad A_N=1-\eta+(N-1)\tau\lt1.
```

This verifies the range bound used throughout. Each offset differs from the initial offset by less than 1, so all points lie in the intervals in (5). Each step has $`\gg_{N,\eta}W`$ choices for sufficiently large $`W`$. This proves (5), including the case of center spacing exactly $`2W`$.

## 4. From a failed test to admissible tuples

Fix a tentative constant $`c>0`$ in (2). Let $`D`$ be the positive even integers in the union of the bands that pass all tests. Suppose $`|D|\lt hW`$. For each list from (5), color the edge $`uv`$, $`u\lt v`$, by the first test failed by $`x_v-x_u`$. Ramsey's theorem gives a monochromatic four-clique. By pigeonholing the indices and the color, some four fixed indices and one test $`i`$ work on $`\gg_{N,\eta}W^N`$ lists. Each quadruple of values has $`O_N(W^{N-4})`$ completions. Hence $`\gg_{N,\eta}W^4`$ distinct quadruples remain.

Restrict each of the four intervals in (5) to integers in the chosen two residue classes. A uniform independent draw from the four sets gives one of these quadruples with probability at least $`\delta>0`$ depending only on $`N,\eta`$. We use the sampling argument of Huixi Li and Chaohang Ma, Lemma 7.1, <https://arxiv.org/pdf/2612.31565#page=13>. Put

```math
 F=\prod_{5\le p\le k}p,\qquad t=bF
```

with the product over primes. Replace each draw in turn by $`t`$ independent copies and require success for every choice of one copy per part. At each replacement, conditional on all other draws, the probability changes from $`z`$ to $`z^t`$. Jensen's inequality gives an overall lower bound $`\delta^{t^4}`$. The probability of a repetition within a part is $`O_k(1/W)`$. By taking $`W_0`$ large enough we retain $`\gg_{N,\eta,k} W^{4t}`$ samples without such repetitions. Keeping the full quadruple event guarantees that every pair from distinct parts is ordered, lies at the required distance and fails test $`i`$, even when the intervals for the draws overlap.

In each part take $`b`$ points congruent to each other modulo $`F`$ and sort them. Their union misses a class modulo 2 and modulo 3 by the original two residues. At each prime from 5 through $`k`$ it occupies at most four classes. Larger primes exceed the tuple size. The tuple is therefore admissible. A given result has at most $`O_k(W^{4t-k})`$ preimages, by choosing the retained indices and filling in all the discarded draws. We obtain $`\gg_{N,\eta,k}W^k`$ distinct admissible tuples, with four ordered classes and all cross-differences failing the same test.

## 5. Projection and the frequency bound

Multiply every point by $`a_i`$. This preserves distinctness and admissibility, since multiplication is invertible modulo primes away from $`a_i`$ and collapses all residues to zero at primes dividing $`a_i`$. Shift the whole family by one common integer. Its full range before translation has length at most $`a_i(\beta_N+3W)\le B(T+3)L_i`$. Thus we may use the interval in (4) with $`X=X_i`$ and $`\lambda=B(T+3)+2C+6`$, leaving more than $`(C+1)L_i`$ at both ends. Within each tuple the two outermost points come from different parts, so (5) bounds its span by $`a_i(\beta_N+W)`$.

By (3) and (4) at least

```math
 \gg_{s,B,T,C,\eta} \Xi_i X_i W^k/L_i^k \tag{7}
```

distinct translates succeed. For each choose a single witness. Read the occupied parts in increasing order. The last prime of the first occupied part and the first prime of the next occupied part are consecutive because all primes in the translated interval occur at selected positions. The full list there is a string as required in Section 1, with the exterior gaps supplied by the margins. The crossing has size $`a_i g`$ for a base difference $`g`$ failing test $`i`$.

For a given starting prime, choosing its scaled offset determines the translate. There are only $`O(W)`$ offsets because the four original sets have this many points and the scaling is injective. The six original bands likewise contain only $`O(W)`$ possible integers $`g`$. Each failing size supplies fewer than (2) starting primes. These two cardinality bounds give at most

```math
 O\left(c\,\Xi_i X_iW^k/L_i^k\right)
```

translates, with a constant independent of $`a_i`$. The lower constant in (7) is uniform in the tentative threshold. Choosing $`c`$ sufficiently small gives a contradiction and proves the theorem subject to (4).

## 6. Weights for one tuple

We now prove (4). Our analytic inputs are the uniform divisor moments and the weighted Bombieri–Vinogradov estimate of OpenAI, *Positive lower density of large prime gaps*, Proposition 5.1 and Lemma 5.2, <https://raw.githubusercontent.com/openai/math/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Positive-lower-density-of-large-prime-gaps-September-25-2026/main.pdf#page=9>, and the linear sieve as stated by Jori Merikoski in Lemma 14 of *Limit points of normalized prime gaps*, <https://arxiv.org/pdf/1811.03008v3#page=14>. We give the details of the four-class estimate because uniformity for a single prescribed tuple matters here.

Take $`X`$ integral for now. Let $`E`$ average over integers $`X\lt u\le2X`$. Write $`\ell,H,I`$ as in Section 2. For a fixed admissible tuple $`A`$ write $`\Lambda_A=\ell^{-k}\mathfrak S(A)`$. For every fixed $`j\ge0`$ we have uniformly in $`A`$

```math
 \sum_{\substack{v_1,\ldots,v_j\in I\setminus A\\\text{all distinct}}}
 \mathfrak S(A\cup\{v_1,\ldots,v_j\})
 =(1+o(1))H^j\mathfrak S(A). \tag{8}
```

To see this, truncate at $`y=(\log H)/4`$. For distinct shifts the omitted factors have logarithms $`O_{k,j}(1/p^2)`$ except at prime divisors of a product of nonzero differences of size at most $`H^{O_{k,j}(1)}`$. The sum of reciprocals of these exceptional primes above $`y`$ is $`O_{k,j}(\log H/(y\log y))=o(1)`$. The truncated products are at most $`(\log y)^{O_{k,j}(1)}`$ by Mertens' theorem. Independent uniform shifts from $`I`$ reduce modulo $`\prod_{p\le y}p=H^{1/4+o(1)}`$ with total variation error $`O_j(H^{-3/4+o(1)})`$, and collisions cost $`O_{k,j}(1/H)`$ in probability. With exact independent residues each previously unoccupied class modulo $`p`$ stays unoccupied with probability $`(1-1/p)^j`$. The Chinese remainder theorem therefore gives the truncated series of $`A`$ as the expectation, using exponent $`-k-j`$ in the extended product before excluding collisions. Now use (3) to obtain (8). All free shifts here range over the full interval.

### Divisor sums and prime marks

For a symmetric function $`P`$ of $`|S|`$ variables set

```math
 D_P(u,S)=\sum_{d_v\mid u+v\ (v\in S)}
 \left(\prod_{v\in S}\mu(d_v)\right)
 P\left((\log d_v/\ell)_{v\in S}\right),
```

where $`\mu`$ is the Möbius function. A budget $`\rho`$ means support on $`\sum x_j\le\rho`$ in the nonnegative orthant. Use real functions admitting smooth compactly supported extensions. For a smooth function $`q`$ supported compactly in $`x_j>0,\ \sum x_j\lt\rho_1`$ put

```math
 Q(x)=\int_{y_j\ge x_j\ \forall j}q(y)\,dy,\qquad
 Jq(x)=\int_0^\infty q(x,t)\,dt .
```

We take $`q`$ symmetric in $`k`$ variables. For the other shifts take a finite family $`f=(f_j)_{j\ge0}`$ of symmetric functions in $`j`$ variables of the same kind with budget $`\rho_2`$, including a scalar $`f_0`$ and zeros above the last level. Let $`F_j`$ be the orthant integral of $`f_j`$ as for $`Q`$, with $`F_0=f_0`$. These integrals have smooth extensions by cutting off on the negative axes. Write

```math
 \begin{aligned}
 Z_R(f)&=\sum_{S\subseteq R}D_{F_{|S|}}(u,S),&
 (\mathcal A f)_j&=f_j+J f_{j+1},
 \\ \|f\|_\lambda^2&=\sum_{j\ge0}\frac{\lambda^j}{j!}\|f_j\|_2^2,&
 w&=\|f\|_\lambda^2 .
 \end{aligned}
```

The empty summand is the scalar. The norms use Lebesgue measure on the positive orthants. Choose positive budgets with $`2\rho=2(\rho_1+\rho_2)\lt10^{-6}`$ and nonzero $`q,f`$. Define

```math
 U_A=\frac{D_Q(u,A)^2Z_{I\setminus A}(f)^2}{\|q\|_2^2 w},
 \qquad E_A Y=\frac{E(U_A Y)}{EU_A}.
```

Let $`Y_i`$ count prime translates of the shifts in class $`i`$ of $`A`$ for $`1\le i\le4`$, and let $`Y_*`$ count primes at all remaining positions of $`I\setminus A`$. On $`u+v`$ prime the divisor at $`v`$ must be 1 by support. Deleting a selected position therefore replaces $`q`$ by $`Jq`$. Deleting an unselected one replaces $`f`$ by $`\mathcal A f`$ because a subset can include or omit it.

## 7. The ordinary moments and the overlap

For clarity, the form of Proposition 5.1 used here is as follows. In a fixed product of divisor sums take any fixed pattern in which the divisor coordinates use $`t`$ distinct shifts of size $`O(\ell)`$. We may include a factor $`\vartheta(u+v)=(\log(u+v))1_{\mathbb P}(u+v)`$ at one further distinct shift. The sum of the support budgets must be strictly below 1 without a mark and strictly below $`1/2`$ with it. The average is

```math
 \ell^{-t}\left(\mathfrak S(\mathcal H)\mathcal C
       +O(\ell^{-1/2}(\log\ell)^{O(1)})\right), \tag{9}
```

where $`\mathcal H`$ includes the mark if present. The error is additive and uniform over the numerical shifts. The constant is finite for every fixed pattern. When each shift occurs once or twice in divisor coordinates, take each function's complete mixed derivative with sign $`(-1)^{\dim}`$, set singly occurring coordinates to zero and integrate the product once over each paired variable. This gives $`\mathcal C`$. The signed derivatives of the orthant integrals are the original profiles.

In the expansion of $`U_A`$, unmatched complementary subsets have a singly occurring coordinate and give zero main term. A matching subset of size $`j`$ gives coefficient $`\|q\|_2^2\|f_j\|_2^2`$ before normalization. Summing by (8) contributes $`(H/\ell)^j/j!`$ times $`\Lambda_A`$ and this coefficient. Even for unmatched subsets with union of size $`j`$, there are $`O(\ell^j)`$ assignments, so the errors total $`o(\Lambda_A)`$. On using $`\vartheta/\ell`$ in place of a prime indicator the relative error on primes is $`O(1/\ell)`$. For a selected mark its factor $`1/\ell`$ replaces the deleted coordinate's power of $`1/\ell`$ and the series includes all the original shifts. For a complementary mark there is one more free shift in (8), contributing $`H/\ell`$. The deletion identities thus give, uniformly,

```math
 EU_A=(1+o(1))\Lambda_A,\quad
 E_A Y_i=b\frac{\|Jq\|_2^2}{\|q\|_2^2}+o(1),\quad
 E_A Y_*=\lambda\frac{\|\mathcal A f\|_\lambda^2}{w}+o(1). \tag{10}
```

For $`V=\sum_{A\in\mathcal F} U_A`$ and $`M=\sum_{A\in\mathcal F}\Lambda_A`$ we claim

```math
 EV^2\ll M. \tag{11}
```

Fix the first tuple $`A`$ in $`E(U_A V)`$. Separate the second tuple and the four complementary subsets into finitely many equality patterns, including coincidences of selected shifts with complementary shifts of the other tuple. All $`k`$ original positions remain present. If there are $`j`$ further distinct shifts, each ordered list of them permits only boundedly many assignments. The budget is $`4\rho\lt1`$. By (9) the absolute value of each term **after averaging** is at most

```math
 O\big(\ell^{-k-j}\mathfrak S(A\cup\{v_1,\ldots,v_j\})\big)+o(\ell^{-k-j}).
```

Enlarge the list of extra shifts to all distinct choices in $`I\setminus A`$ in this bound. Equations (3) and (8) give $`E(U_A V)\ll\Lambda_A`$. Summing over the first tuple proves (11).

## 8. A distribution estimate with two selected shifts removed

For a single fixed class $`i`$ the remaining estimate is

```math
 E_A[Y_i(Y_i-1)]\le K_0 M_i+o(1),\qquad
 M_i=b(b-1)\frac{\|J^2q\|_2^2}{\|q\|_2^2},\qquad
 K_0=4-\frac1{40000}. \tag{12}
```

We count ordered pairs $`v,z`$ of distinct shifts in this class. Let $`Q^{(2)}`$ be the orthant integral of $`J^2q`$ and put

```math
 B_{v,z}=
 \frac{D_{Q^{(2)}}(u,A\setminus\{v,z\})^2 Z_{I\setminus A}(f)^2}
 {\Lambda_A \|q\|_2^2 w}.
```

On the event that $`u+v,u+z`$ are both prime this is exactly $`U_A/\Lambda_A`$. It is always nonnegative. The two deleted shifts are absent from every divisor coordinate.

Put $`h_0=1/100`$, $`\theta=1/2-h_0^3`$, $`D_0=X^\theta`$, $`Z=\ell^8`$, $`P(y)=\prod_{p\le y}p`$ and $`V_0(y)=\prod_{p\le y}(1-1/p)`$. For squarefree $`d`$ coprime to $`P(Z)`$ set

```math
 A_d=\sum_{v\ne z} E\left[
 B_{v,z}\frac{\vartheta(u+v)}{\ell}
 1_{(u+z,P(Z))=1} 1_{d\mid u+z}\right].
```

Here $`\omega(d)`$ denotes the number of distinct prime divisors. We will show

```math
 A_1=\ell V_0(Z)(M_i+o(1)),\qquad
 \sum_{\substack{d\le D_0,\ d\ \mathrm{squarefree}\\(d,P(Z))=1}}
 2^{\omega(d)}|A_d-A_1/\varphi(d)|=o(1). \tag{13}
```

### From congruences to densities

Apply upper and lower Bonferroni truncations at consecutive orders about $`(\log\ell)^2`$ to the coprimality condition before expanding the nonnegative weight. The extra divisor $`e\mid P(Z)`$ has coefficient $`\mu(e)`$, imposes $`e\mid u+z`$ and satisfies $`e\le\exp(O((\log\ell)^3))=X^{o(1)}`$. On expanding all divisor sums, the least common multiple $`m`$ of the original divisors and $`d,e`$ is squarefree and at most $`X^{\theta+2\rho+o(1)}`$, with $`\theta+2\rho\lt1/2`$.

Consistent congruences giving a reduced class for $`u+v`$ have marked density $`1/\varphi(m)`$ before the factor $`1/\ell`$. A nonreduced class cannot contain a prime larger than $`m`$. By Lemma 5.2 of the cited OpenAI paper, for every fixed $`\sigma\lt1/2`$, $`K\ge1`$ and $`A'>0`$, the discrepancies of these marked averages from $`1/\varphi(m)`$, maximized over reduced classes and shifts of size $`O(\ell)`$ and summed over squarefree $`m\le X^\sigma`$ with weights $`K^{\omega(m)}`$, are $`O_{A',K,\sigma}(\ell^{-A'})`$ for fixed shift bound. Choose $`\theta+2\rho\lt\sigma\lt1/2`$. Each prime can be assigned to a subset of a fixed number of slots, including $`d,e`$, so a fixed $`K`$ covers this multiplicity and $`2^{\omega(d)}`$. Polynomial losses in $`\ell`$ from the numerical shifts and $`\Lambda_A^{-1}\ll_k\ell^k`$ are absorbed by increasing $`A'`$.

In the density sums remove the truncation on $`e`$. In absolute value, inserting an extra factor $`2^{\omega(e)}`$ costs at most a product $`\prod_{p\le X}(1+K'/(p-1))\ll \ell^{O(1)}`$ for fixed $`K'`$, by bounding the profiles and counting assignments. The omitted tail gains $`2^{-(\log\ell)^2+O(1)}`$. Both truncations therefore agree with the full density up to errors with arbitrary logarithmic savings after summation. The two bounds for each $`d`$ give the same control on the sum of absolute discrepancies.

### Comparing the densities before taking the main term

Fix the two labels and an assignment of the complementary subsets with union of size $`j`$. There are $`t=k-2+j`$ distinct numerical shifts in the original divisor slots. Denote the slots by $`\gamma`$ and the set of slots having shift $`r`$ by $`M_r`$. Let $`\mathcal H`$ include the $`t`$ shifts and $`v,z`$. We describe the density without the mark normalization $`1/\ell`$ and the denominator in $`B_{v,z}`$.

Use Fourier inversion as in formulas (25)–(29) of the same paper, <https://raw.githubusercontent.com/openai/math/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Positive-lower-density-of-large-prime-gaps-September-25-2026/main.pdf#page=14>. For each original test function take the Fourier transform of its compact extension multiplied by the exponential of the sum of its coordinates. Thus the function at $`x`$ is an integral of $`\exp(-\sum_\gamma(1+\mathrm i y_\gamma)x_\gamma)`$ against a Schwartz function, with the Fourier normalization absorbed into the latter. Put $`w_\gamma=1+\mathrm i y_\gamma`$, $`\zeta_S=\sum_{\gamma\in S} w_\gamma/\ell`$. A nonempty set $`S`$ of slots using $`p`$ contributes the numerator $`(-1)^{|S|}p^{-\zeta_S}`$. Their residues for $`u`$ must agree.

* For $`p\le Z`$ the two choices concerning $`p\mid e`$ exclude the residue $`-z`$ as well as $`-v`$. The local factor starts at $`1-1_{p\nmid(v-z)}/(p-1)`$. Add each consistent numerator divided by $`p-1`$ when the common residue differs from both excluded residues. At zero exponents the result is $`(p-\nu_p(\mathcal H))/(p-1)`$. Extract $`1-1/p`$.
* For $`p>Z`$ every distinct shift has a distinct residue. If $`p\mid d`$, the forced residue $`-z`$ excludes all original slots and the factor is $`1/(p-1)`$. Extract this entire factor. Otherwise the factor is 1 plus the sum of the numerators over nonempty subsets of single $`M_r`$, divided by $`p-1`$.

The extracted product is $`V_0(Z)/\varphi(d)`$. Denote the remaining local factor by $`P_p`$. Absolute convergence and the Fourier interchange follow from the majorant $`\prod_{p\le Z}(1+O(1/p))\prod_{p>Z}(1+O(p^{-1-1/\ell}))\ll\ell^{O(1)}`$. Thus frequencies with $`\max|y_\gamma|>\sqrt\ell`$ contribute $`O_{A'}(\ell^{-A'})`$ for any fixed $`A'`$. For the rest put

```math
 B_p=\prod_r\prod_{\varnothing\ne S\subseteq M_r}
 (1-p^{-1-\zeta_S})^{-(-1)^{|S|}} .
```

At zero exponents $`B_p=(1-1/p)^t`$, so for $`p\le Z`$ the quotient $`P_p/B_p`$ at zero is the local factor of $`\mathfrak S(\mathcal H)`$. The quotient is bounded by $`\exp(O(1/p))`$ and changes along the segment from zero by $`O(\ell^{-1/2}\log(p)/p)`$. Indeed the nonconstant terms have a factor of order $`1/p`$, and every denominator $`1-p^{-1-\zeta_S}`$ has modulus at least $`1/2`$. Telescoping over $`p\le Z`$ gives additive error $`O(\ell^{-1/2}(\log\ell)^{O(1)})`$, including when some factor vanishes.

At $`p>Z`$ with $`p\nmid d`$, the linear terms in $`1/p`$ match those of $`B_p`$, giving quotient $`1+O(p^{-2})`$. At $`p\mid d`$ the quotient changes from the one for $`d=1`$ by $`O(1/p)`$. These large-prime products stay bounded since $`\sum_{p\mid d}1/p\le\omega(d)/Z\ll\ell/Z`$. The product of the $`B_p`$ is a product of zeta functions. The expansion at the pole gives

```math
 \prod_p B_p=
 \ell^{-t}\big(1+O(\ell^{-1/2})\big)
 \prod_r\prod_{\varnothing\ne S\subseteq M_r}
 \left(\sum_{\gamma\in S}w_\gamma\right)^{(-1)^{|S|+1}} .
```

Each denominator in the frequency product has positive integral real part, giving at most polynomial growth. Comparing the two integrals directly after extraction, the change from $`d=1`$ is therefore at most

```math
 O\left(\ell^{-t}(\log\ell)^{O(1)}\frac{\omega(d)}Z\right)
 +O_{A'}(\ell^{-A'}). \tag{14}
```

For the fixed tuple the $`O(\ell^j)`$ assignments times $`\Lambda_A^{-1}`$ cost $`O(\ell^{t+2})`$. With the mark normalization, $`\omega(d)\ll\ell`$ and the squarefree bound $`\sum_{d\le D_0}\mu(d)^2 2^{\omega(d)}/\varphi(d)\ll\ell^2`$ from the Euler product, (14) costs at most $`O(\ell^4(\log\ell)^{O(1)}/Z)+o(1)=o(1)`$ in (13). This use of the difference precedes evaluation at $`d=1`$.

At $`d=1`$ the large-prime quotient product and the corresponding tail of the series are both $`1+O(1/Z)`$. Integrating gives the density

```math
 V_0(Z)\ell^{-t}
 \left(\mathfrak S(\mathcal H)\mathcal C+
 O(\ell^{-1/2}(\log\ell)^{O(1)})\right).
```

Here $`\mathcal C`$ is the same derivative integral as in (9) for the original slots. A single slot contributes $`w_\gamma`$, and a pair contributes $`w_\gamma w_{\gamma'}/(w_\gamma+w_{\gamma'})`$, as follows by integrating the product of the two differentiated exponentials over a common variable. Hence only matching subsets contribute, with coefficient $`\|J^2q\|_2^2\|f_j\|_2^2`$. Equation (8) includes both deleted positions in the fixed set $`A`$. The powers give $`\ell^k\ell^{-t-1}H^j=\ell(H/\ell)^j`$. Summing with the divisor $`j!`$ for unordered subsets, the $`b(b-1)`$ choices of labels and the stated normalization gives the first part of (13). The arbitrary logarithmic savings in the arithmetic errors permit replacing the density for $`d=1`$ by $`A_1`$ in the second part as well.

## 9. The strict improvement over four

We use a form of J. R. Chen's inequality from Merikoski's four-location argument. Put

```math
 s_0=3+h_0,\qquad \alpha=\theta/s_0,\qquad
 \beta=(1+h_0)\alpha,\qquad Y=X^\alpha,\qquad Z_1=X^\beta .
```

Let $`j(n)`$ count distinct prime divisors of $`n`$ in $`(Y,Z_1]`$. For $`n>X`$,

```math
 1_{\mathbb P}(n)\le1_{(n,P(Y))=1}
 \left(1-\frac{j(n)}2+\frac12\binom{j(n)}3\right).
```

The bracket is $`1,1/2,0,0`$ at $`j=0,1,2,3`$ and increases thereafter. Apply this at $`n=u+z`$. The exact deletion on the double-prime event and $`\vartheta(u+v)/\ell\ge1`$ there give

```math
 E[U_A Y_i(Y_i-1)]/\Lambda_A\le S_1-S_2/2+S_3/2,
```

where $`S_1,S_2,S_3`$ are the sums defining $`A_1`$ with cutoff $`Y`$ and respective extra factors $`1,j(n),\binom{j(n)}3`$.

### The two linear sieves

Use the upper linear sieve at level $`D_0`$ for $`S_1`$, with sifting primes $`Z\lt p\le Y`$ and local densities $`g(p)=1/(p-1)`$. For $`S_2`$, fix a prime $`Y\lt p\le Z_1`$ dividing $`n`$ and use the lower sieve at level $`D_0/p`$ with main mass $`A_1/(p-1)`$. In both cases index the nonnegative sequence by the product of the sifting primes dividing $`n`$ and use density zero on other primes. Thus only moduli composed of sifting primes contribute discrepancies. The dimension-one product condition in Merikoski's Lemma 14 follows from Mertens' product estimate and

```math
 \frac{1-1/(p-1)}{1-1/p}=1-\frac1{(p-1)^2}.
```

In particular the inverse product on $`w\le p\lt z'`$ is at most $`(\log z'/\log w)(1+O(1/\log w))`$ for $`2\le w\lt z'`$. The lower-sieve errors use moduli $`pd`$ with discrepancies $`A_{pd}-A_1/\varphi(pd)`$. Each modulus is charged at most its number of prime factors. Equation (13) bounds the combined errors by $`o(1)`$.

Let $`F_{\rm lin},f_{\rm lin}`$ be the upper and lower linear sieve functions, and $`\gamma_E`$ Euler's constant. The sifted main scale is

```math
 A_1\prod_{Z\lt p\le Y}(1-g(p))=
 \frac{M_i+o(1)}{\alpha e^{\gamma_E}} .
```

Lemma 14 gives the upper and lower factors at the logarithmic ratios of the respective levels to $`Y`$, with errors $`O((\log X)^{-1/6})`$ for our levels. Hence

```math
 S_1-S_2/2\le
 \frac{M_i}{\alpha e^{\gamma_E}}
 \left(F_{\rm lin}(s_0)-\frac12\int_1^{1+h_0}
 f_{\rm lin}(s_0-u)\frac{du}{u}\right)+o(1).
```

For the integral, divide $`[1,1+h_0]`$ into fixed intervals $`[a,b']`$ and use the common lower level $`D_0/X^{\alpha b'}`$ for primes $`p=X^{\alpha u}`$ in each. The sum of $`1/(p-1)`$ there tends to $`\log(b'/a)`$. Refine after taking the limit, using continuity.

The initial values and delay equations of the linear sieve give

```math
 F_{\rm lin}(3+h_0)=\frac{2e^{\gamma_E}}{3+h_0}
 \left(1+\int_0^{h_0}\frac{\log(1+x)}{2+x}\,dx\right),
 \qquad
 f_{\rm lin}(2+x)=\frac{2e^{\gamma_E}\log(1+x)}{2+x}
 \quad(0\le x\le h_0).
```

The first integral is at most $`h_0^2/4`$. In the second term substitute $`x=1+h_0-u`$ and use $`\log(1+x)\ge x/(1+h_0)`$. This yields

```math
 \frac1{2e^{\gamma_E}}\int_1^{1+h_0} f_{\rm lin}(s_0-u)\frac{du}{u}
 \ge\frac{h_0^2}{2(1+h_0)^2(2+h_0)}.
```

Since $`2/\theta\le4+9h_0^3`$ and $`1/\alpha>6`$, the upper coefficient is at most $`4+h_0^2+10h_0^3`$ and the subtracted coefficient is at least $`3h_0^2/((1+h_0)^2(2+h_0))>1.46h_0^2`$.

### The term with three prime divisors

Choose a smooth compactly supported function $`G`$ with $`G(0)=1`$, vanishing from $`1/10`$ onward, and $`c_G=\int_0^\infty|G'(t)|^2\,dt\lt11`$. Integrate a smooth approximation to the constant 10 on $`(0,1/10)`$ of integral one from the argument to infinity, and extend smoothly on the negative axis. We have $`\alpha>1/10`$, $`\beta\lt0.168`$ and $`3\beta+2\rho+4/10\lt1`$.

On the event counted by $`S_3`$ the two divisor sums $`D_G(u,\{v\})`$ and $`D_G(u,\{z\})`$ are 1 since both arguments lack prime factors up to $`X^{1/10}`$. Thus up to a factor $`1+O(1/\ell)`$ we can majorize the normalized mark and the roughness requirement by the product of their squares. Expand $`\binom{j(n)}3`$ over primes $`Y\lt p_1\lt p_2\lt p_3\le Z_1`$. For each triple the condition $`p_1p_2p_3\mid u+z`$ divides the unrestricted density by $`p_1p_2p_3`$ by the Chinese remainder theorem, since every original divisor and detector divisor is less than $`Y`$. The error for the comparison of actual averages is $`O(1/X)`$ per assignment of divisors. The total error is

```math
 O\left(X^{-1+3\beta+2\rho+4/10}\ell^{O(1)}\right)=o(1).
```

Indeed the divisor product is at most $`X^{2\rho+4/10}`$, and the number of lists of fixed length with product at most $`R`$ is $`O(R(1+\log R)^{O(1)})`$ by summing over all but the last entry. The inverse tuple weight costs only a fixed power of $`\ell`$.

By (9) without a prime mark, the unrestricted sum over $`v,z`$ of the averages of $`B_{v,z}D_G(u,\{v\})^2D_G(u,\{z\})^2`$ is $`c_G^2 M_i+o(1)`$. The two restored slots each contribute $`c_G`$, the other slots match as in (13), and (8) supplies the sum over complementary positions with power $`\ell^{-k-j}`$. The reciprocal triple sum is at most $`(\log(1+h_0)+o(1))^3/6`$. Thus $`S_3/2\le 11h_0^3 M_i+o(1)`$. Combining the three estimates gives the coefficient

```math
 4-0.46h_0^2+21h_0^3=4-h_0^2/4=K_0.
```

Since $`EU_A/\Lambda_A\to1`$ uniformly, this proves (12).

## 10. Selecting the profiles and finishing the translate lemma

We detail the two profile choices to specify the order of the constants. For any $`D>0`$ and $`\epsilon>0`$ there is a smooth nonnegative $`g`$ compactly supported in $`(0,\infty)`$ with $`\int g^2=1`$, $`\int g=D`$ and $`\int t g(t)^2\,dt\lt\epsilon`$. Smoothly truncate $`1/t`$ to $`[1/2,2R]`$ with cutoff in $`[0,1]`$ equal to 1 on $`[1,R]`$. Normalize its squared norm to one and dilate by $`g(t)\mapsto r^{-1/2}g(t/r)`$ to set its integral. The resulting first moment is at most $`D^2\log(4R)/(\log R)^2`$, which tends to zero.

Fix the absolute budgets of Section 6. Choose $`\mu_0>40000`$, so $`\mu_0^2/(\mu_0+K_0\mu_0^2)>1/4`$. Use the preceding construction with $`D=2\sqrt{\mu_0}`$, $`\epsilon=\rho_1/3`$. Let $`0\le\chi\le1`$ be smooth, equal to 1 up to $`\rho_1/2`$ and zero from $`3\rho_1/4`$ onward. Take

```math
 q(t)=k^{k/2}\prod_{\nu=1}^k g(kt_\nu)\,\chi\left(\sum_\nu t_\nu\right).
```

As $`k=4b\to\infty`$, we have $`\|q\|_2^2\to1`$ and $`\|J^a q\|_2^2=(1+o(1))(4\mu_0/k)^a`$ for $`a=1,2`$. Without the cutoff the formulas are exact. Under the product of the remaining squared profiles the sum of the variables has mean below $`\rho_1/3`$ and variance $`O(1/k)`$. With probability tending to one the sum is at most $`\rho_1/2-2\sup(\mathop{\mathrm{supp}}g)/k`$, so the cutoff does nothing even after including the integrated coordinates. Nonnegativity gives the upper bound. Thus the leading terms of $`E_A Y_i`$ and $`M_i`$ tend to $`\mu_0`$ and $`\mu_0^2`$. Fix an absolute $`k`$ and a small $`\xi>0`$ so that the limiting lower bound from (10), (12) and Cauchy–Schwarz exceeds $`1/4+2\xi`$ for this choice of $`q`$.

Now fix $`\lambda`$. To make $`\lambda\|\mathcal A f\|_\lambda^2/w`$ small, use a fresh $`g`$ with $`D=\sqrt{\lambda}`$ and $`\epsilon=\rho_2/3`$ and a cutoff as above for $`\rho_2`$. For a large integer $`n`$ put $`r=\lfloor\sqrt n\rfloor`$, $`\alpha_j=\lambda^j/j!`$ and $`Q_j^*(t)=n^{j/2}\prod_{\nu=1}^j g(nt_\nu)`$. Use only the levels $`n-r\lt j\le n`$, setting

```math
 f_j(t)=\frac{(-1)^j}{\sqrt{r\alpha_j}}Q_j^*(t)
 \,\chi\left(\sum_\nu t_\nu\right).
```

Without the cutoff, $`J f_{j+1}`$ on interior levels equals $`-\sqrt{(j+1)/n}f_j`$. The same mean and variance estimate shows that the cutoff changes each of these two terms by $`o(1)`$ in $`L^2`$ after multiplying by $`\sqrt{r\alpha_j}`$, uniformly on the interior levels. The two end terms with no partner contribute $`O(1/r)`$ in squared norm. Consequently $`w\to1`$ and $`\|\mathcal A f\|_\lambda\to0`$. Fix a finite family giving $`\lambda\|\mathcal A f\|_\lambda^2/w\lt\xi/4`$. All dimensions and functions are now fixed before $`X`$ grows.

For sufficiently large $`X`$, under the probability law with weight $`U_A/EU_A`$, (10) and (12) give

```math
 \Pr_A(Y_i>0)\ge
 \frac{(E_A Y_i)^2}{E_A Y_i+E_A[Y_i(Y_i-1)]}>1/4+\xi,
 \qquad
 \Pr_A(Y_*>0)\lt\xi/2 .
```

The number of occupied classes has mean greater than $`1+4\xi`$ and is at most one plus three times the indicator of at least two occupied classes. Thus the event $`S_A`$ of at least two occupied classes with $`Y_*=0`$ has probability bounded below uniformly. In particular $`E(U_A1_{S_A})\gg\Lambda_A`$. For $`S=\bigcup_{A\in\mathcal F} S_A`$ we have

```math
 M\ll E(V1_S)\le(EV^2)^{1/2}\Pr(S)^{1/2}
 \ll M^{1/2}\Pr(S)^{1/2}
```

by (11), with ordinary uniform probability on the translates. Hence $`\Pr(S)\gg M`$. By (3) even a single tuple gives $`XM\gg X/\ell^k`$. We can therefore discard the $`O(\ell)`$ translates at the boundary to keep all of $`u+I`$ in the block. For real $`X`$ use $`\lfloor X\rfloor`$ in the averaging and the divisor profiles, keeping the same $`I`$ and tuples. The ratio of $`H`$ to the new logarithm still tends to $`\lambda`$, and the boundary loss remains $`O(\ell)`$. This proves (4) and completes the proof.

## Sources and scope

The proof uses the Maynard–Tao sieve and the divisor weights of OpenAI. It builds on our four-location estimate at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-5-prime-chains/FOUR.md> and our integer frequency argument at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-5-prime-chains/FREQUENCIES.md>. Ziyu Neroli used averaging over tuples in Section 4 of <https://doi.org/10.5281/zenodo.25158080>. Hugejile Liang already obtained logarithmically many sizes at the natural frequency in a logarithmic range in the proof of Corollary 6, <https://hexagonmath.org/pdf/2612.06347#page=9>. The source comparison at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-5-prime-chains/MULTIPLES-REVIEW.md> describes the different quantifiers, the contributions of the earlier work and the limits of verification.
