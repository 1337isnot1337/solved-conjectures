# The exponent for rainbow selections in a typical Latin square

*Written research by Cinna Davis and GPT-6.3 Astra, 12 December 2026. [Erdős 810](https://www.erdosproblems.com/810) · [Issue 879](https://github.com/1337isnot1337/solved-conjectures/issues/879) · [Source comparison and checks](RANDOM-LATIN-AUDIT.md)*

A rectangle in a Latin square is **bad** if one or both diagonals repeat a symbol. Write $`B(S)`$ for the number of bad rectangles in a set of cells $`S`$, counting each rectangle once, and $`R(L)`$ for the largest size of a selection with $`B(S)=0`$ in a square $`L`$.

This note proves that the exponent of $`R(L)`$ for a uniform random Latin square exists. It identifies the exponent by an inequality on finite sets of triples, without assuming any independence between entries of the square. The numerical evaluation of the finite-set invariant and the original worst-case coloring problem remain open here.

## The finite inequality and the result

For finite nonempty sets $`X,Y,Z`$ let $`F`$ be the indicator of any subset of $`X\times Y\times Z`$. Take all seven variables $`x,u\in X`$, $`y,v\in Y`$, $`z,w,t\in Z`$ independently and uniformly, allowing coincidences. Put

```math
 q(F)=\mathbb E F(x,y,z),\qquad
 h(F)=\mathbb E\, F(x,y,z) F(u,v,z) F(x,v,w) F(u,y,t).
```

The coordinates are ordered. In particular, the third coordinate is shared by the two opposite triples, and the symbols at the two crosses are free. Define

```math
 \sigma=\sup_{0\lt q(F)\lt1}\frac{\log h(F)}{\log q(F)},\qquad
 \beta=2-\frac{1}{\sigma-1}.
```

Thus $`\sigma`$ is the **least** exponent giving $`h(F)\ge q(F)^\sigma`$ always. The template sizes in the supremum are unbounded.

**Theorem.** We have $`5\le\sigma\le6`$ and $`7/4\le\beta\le9/5`$. For a uniformly random Latin square of order $`n`$,

```math
 \frac{\log R(L)}{\log n}\ \longrightarrow\ \beta
 \qquad\text{in probability}.
```

More precisely the following assertions hold.

**Upper bound.** There are absolute $`c,C>0`$ such that, with probability at least $`1-\exp(-c n^\beta)`$ for sufficiently large $`n`$, **all** selections $`S`$ of size $`m\ge Cn^\beta`$ satisfy

```math
 B(S)\ \ge\ c n^3 (m/n^2)^\sigma .
```

**Lower bound and matching examples.** For each $`D>0`$ and $`\eta>0`$, every sufficiently large square with at most $`Dn^2`$ intercalates (rectangles with both diagonals repeated) has $`R(L)\ge n^{\beta-\eta}`$. Also for every $`n^\beta\le m\le n^2`$ it has **some** selection of size $`m`$ with

```math
 B(S)\ \le\ C_{D,\eta} n^3 (m/n^2)^{\sigma-\eta}.
```

[Kwan, Sah and Sawhney, Theorem 1.1](https://arxiv.org/pdf/2106.11932#page=2) give $`(1+o(1))n^2/4`$ intercalates with high probability, so these assertions prove the convergence.

Consequently the exponent is $`7/4`$ **if and only if** $`h(F)\ge q(F)^5`$ for every finite template. Even one template violating that inequality gives a strictly larger exponent, with an explicit lower bound obtained by using its ratio in place of $`\sigma`$. The [block construction](LATIN-DEVIATIONS.md) and the [direct encoding](RANDOM-LATIN.md) give unconditional numerical bounds.

## 1. Range of the invariant

Write $`a(x,y)=\mathbb E_z F(x,y,z)`$ and $`q=q(F)>0`$. Restrict $`F`$ to pairs with $`a(x,y)\ge q/2`$, calling the new indicator $`G`$. Its density is at least $`q/2`$. At any quadruple where all four row-column pairs carry $`G`$ with a common label $`z`$, the two factors $`a(x,v),a(u,y)`$ obtained by averaging out $`w,t`$ are each at least $`q/2`$. Hence

```math
 h(F)\ge(q/2)^2\,
 \mathbb E_{z,x,u,y,v} G(x,y,z)G(u,v,z)G(x,v,z)G(u,y,z)
 \ge(q/2)^6 .
```

For each fixed $`z`$ use the four-cycle inequality (apply Cauchy–Schwarz first to common-neighbor counts and then to degrees), then average the fourth powers using convexity. Taking the coordinatewise product of $`k`$ copies of a template raises both $`q`$ and $`h`$ to the $`k`$th power. Apply the bound to that product and take $`k`$th roots as $`k\to\infty`$. This gives $`h(F)\ge q^6`$.

For the other direction take all three sets to be the cyclic group of odd order $`b`$, and require $`y-x=z\in A`$ for a progression-free set $`A`$ of size $`b^{1-o(1)}`$. By the [block calculation](LATIN-DEVIATIONS.md#1-independent-labels-on-rows-columns-and-symbols), $`q=|A|/b^2`$ and $`h=|A|/b^6`$. Indeed, the two cross differences would form a progression with the common diagonal difference, so $`x=u`$ and $`y=v`$. The ratio tends to five.

## 2. Selections from a fixed square

Fix a template with $`0\lt q\lt1`$ and $`s=\log h/\log q>1`$. We will choose $`s`$ arbitrarily close to $`\sigma`$ from below or equal to it. Give each row, column and symbol of the square independent labels distributed uniformly in $`X^k,Y^k,Z^k`$ respectively. Take a cell when its three labels meet the template in every coordinate. Put $`a=q^k`$. A cell is taken with probability $`a`$, and a bad rectangle with three different symbols is wholly taken with probability $`h^k=a^s`$. For an intercalate the probability is at most $`a`$ by looking at one cell. There are at most $`n\binom n2`$ bad rectangles since each is specified by a pair of equal entries.

For a rainbow selection choose the smallest $`k`$ such that $`a^{s-1}\le1/n`$, so $`a>q n^{-1/(s-1)}`$. Independently thin the selected cells with a small fixed retention probability $`\rho>0`$. The expected size minus the expected number of remaining bad rectangles is at least

```math
 \rho n^2a-\rho^4(n^3a^s+Dn^2a)
 \ \ge\ (\rho-\rho^4(1+D))n^2a .
```

Choose $`\rho`$ to make the coefficient positive, then delete at most one cell per bad rectangle. Taking $`s`$ close enough that $`2-1/(s-1)>\beta-\eta`$ gives the claimed size for large $`n`$.

For the second assertion take $`s>\sigma-\eta`$. Write $`p=m/n^2`$. When $`p>1/2`$ the trivial bound $`n^3`$ suffices. Otherwise take the largest nonnegative $`k`$ with $`a\ge2p`$, so $`a\lt2p/q`$. The number of taken cells has variance at most $`3n^3 a`$, since two cells with no common row, column or symbol have independent labels and each cell has fewer than $`3n`$ possible dependencies including itself. As $`np\to\infty`$ uniformly here, with probability tending to one at least $`m`$ cells are taken. The expected bad count is at most

```math
 n^3a^s+Dn^2a\ \le\ (1+D)n^3a^s ,
```

using $`n a^{s-1}\ge n p^{\sigma-1}\ge1`$. By Markov's inequality some realization has at least $`m`$ cells and at most twice this bound on bad rectangles. Trimming to $`m`$ proves the result, with constants depending on the chosen template.

## 3. Containers on allowed triples

Consider any $`U\subseteq[n]^3`$ with $`N=|U|`$ and density $`a=N/n^3`$. Make a four-uniform hypergraph on $`U`$. Its edges are the sets

```math
 \{(x,y,z),(u,v,z),(x,v,w),(u,y,t)\},
 \qquad x\ne u,\quad y\ne v,\quad z,w,t\text{ pairwise distinct}.
```

Only rectangles with three symbols are needed here. If $`E`$ denotes the edge count, then

```math
 2E\ \ge\ n^7 a^\sigma-5N n^3 .
```

Indeed the definition of $`\sigma`$ counts all labeled choices, including coincidences. For each of the five excluded equalities, first fix $`(x,y,z)`$ and then at most three free variables. Every remaining edge has exactly two labelings, one for each ordering of the repeated pair. For maximum degrees on specified sets of $`j`$ vertices we have

```math
 \Delta_2\le12n^2,\qquad \Delta_3\le24n,\qquad\Delta_4\le1.
```

Assign two triples to two positions. They determine at least five of the seven variables. Any three positions determine at least six. The constants count the possible injections into the four positions.

We use [Saxton and Thomason, Theorem 3.4 and inequality (1)](https://arxiv.org/pdf/1204.6595#page=13) in the following form. There are absolute constants $`c_0>0`$, $`A\ge1`$, $`0<\theta<1`$ such that for a four-uniform hypergraph with $`N`$ vertices, $`E>0`$ edges and average degree $`d=4E/N`$, the conditions

```math
 0<\tau\le c_0,\qquad
 \Delta_j\le c_0 d\,\tau^{j-1}\quad (j=2,3,4)
```

suffice for the following rule. Each $`I`$ inducing at most $`c_0\tau^4 E`$ edges is contained in a set determined by four subsets of $`I`$ whose union has size at most $`A N\tau`$. This containing set induces at most $`\theta E`$ edges. To see the specialization, fix a sufficiently small constant $`\zeta`$ in that theorem. Each term in its Definition 3.2 for the co-degree function is bounded up to a fixed factor by $`\Delta_j/(d\tau^{j-1})`$. Choose $`c_0`$ small enough that the required co-degree bound holds and the degree measure in part (d) is bounded away from one. Inequality (1) then gives the edge bound. Part (c) gives the union bound on the four subsets, and the final clause of the theorem allows the stated edge count in $`I`$.

## 4. Iteration with disjoint records

Fix $`m\ge C n^\beta`$ and write $`p=m/n^2`$. Take a small absolute $`\epsilon>0`$, a second small constant $`\kappa>0`$, then $`C`$ sufficiently large. Put

```math
 N_0=\epsilon p n^3,\qquad
 E_0=\tfrac14 n^7(\epsilon p)^\sigma .
```

At a stage with $`N>N_0`$ we have $`n a^{\sigma-1}\ge n(\epsilon p)^{\sigma-1}\ge(\epsilon C)^{\sigma-1}`$. Make the latter at least ten, so the coincidence bound gives $`E\ge n^7a^\sigma/4`$. Define

```math
 R=E/E_0\ge1,\qquad N\le N_0 R^{1/\sigma},\qquad
 \tau=\frac{\kappa}{n}R^{-1/4}.
```

For $`2\le j\le4`$,

```math
 d\tau^{j-1}\ \ge
 \ n^{5-j}(\epsilon p)^{\sigma-1}\kappa^{j-1}
 R^{1-1/\sigma-(j-1)/4}.
```

The exponent of $`R`$ is at least $`1/20`$. As $`n(\epsilon p)^{\sigma-1}\ge(\epsilon C)^{\sigma-1}`$, enlarging $`C`$ ensures the three degree conditions at once. Note also that $`\tau^4 E=\kappa^4 E_0/n^4`$ is **independent of the stage**.

Suppose a selection of $`m`$ entries has at most $`c_0\kappa^4 E_0/n^4`$ bad rectangles. Begin with all $`n^3`$ triples allowed, and let $`I`$ be the set of selected triples. While $`N>N_0`$, apply the rule of Section 3 to the remaining $`I`$ on the current $`U`$. Record the four subsets. Remove their union from $`I`$ and from the containing set, and take the rest of that containing set as the next $`U`$. Thus the recorded unions at different stages are disjoint, and each remaining $`I`$ still meets the induced-edge hypothesis. The next edge count is at most $`\theta E`$. For counting purposes fix one container rule for each possible $`U`$ and $`\tau`$.

At this step the number of distinct triples recorded is at most

```math
 A N\tau\ \le\ A\epsilon\kappa m R^{-1/20}.
```

On any path the successive values of $`R`$ decrease by at least a fixed geometric factor until stopping. In particular

```math
 \sum_{\text{steps}} R^{-1/20}(1+\log R)=O(1),
```

since each interval $`[\theta^{-j},\theta^{-j-1})`$ for $`j\ge0`$ has at most one such value, and the resulting series converges. Choose the small constants so at most $`m/2`$ triples are ever recorded. At termination the remaining $`b\ge m/2`$ triples must lie in a set of size at most $`N_0`$.

## 5. Paying for all choices in one probability estimate

By the [Latin prescription bound](RANDOM-LATIN.md#2-cost-of-prescribing-entries), a prescribed set of $`m`$ distinct triples is contained in a uniform Latin square with probability at most

```math
 \exp(O(n\log^2 n))(\mathrm e^2/n)^m .
```

For an inconsistent set the probability is zero. We impose the bound just once for all the recorded and terminal triples together, so the exponential overhead is incurred only once.

Give each recorded triple a weight $`\mathrm e^2/n`$. At one step the sum of the weights of the possible records, multiplying the weights within a record, is bounded by

```math
 \sum_{\ell\le A N\tau}\binom N\ell(16\mathrm e^2/n)^\ell
 \ \le\ (n\tau)^{-A N\tau}(1+16\mathrm e^2\tau)^N .
```

There are at most sixteen membership patterns per element of the union of the four subsets. The inequality uses $`0<n\tau\le1`$. The logarithm of this bound is at most

```math
 O\big(\epsilon\kappa m R^{-1/20}(1+\log(1/\kappa)+\log R)\big).
```

Thus the sum of all path weights is at most $`\exp(O(\epsilon\kappa(1+\log(1/\kappa))m))`$. Indeed, at each node one may divide child weights by the local bound so their sum is at most one. The product of the divisors along every path satisfies the asserted estimate by the geometric sum. The finite tree terminates since the positive integer edge count drops at each step.

At a leaf, $`b`$ is determined by the path and $`m`$. Paying also for the final triples costs at most

```math
 \binom{\lfloor N_0\rfloor}{b}(\mathrm e^2/n)^b
 \ \le\ (2\mathrm e^3\epsilon)^b .
```

First choose $`\epsilon`$ to make this at most $`\exp(-3m)`$ for $`b\ge m/2`$, then $`\kappa\le1`$ small enough to make the path bound at most $`\exp(m)`$ and the total recorded size at most $`m/2`$. These are absolute choices, as $`5\le\sigma\le6`$. Finally choose $`C`$ as required in Section 4. The prescription overhead is $`\exp(o(m))`$. Summing over at most $`n^2`$ values of $`m`$ still gives failure probability $`\exp(-\Omega(n^\beta))`$. Since $`c_0\kappa^4 E_0/n^4`$ is a positive constant times $`n^3 p^\sigma`$, this proves the simultaneous bound and completes the proof.

## Relation to the unrestricted problem

The argument allows exceptional squares. In fact a family of properly colored bipartite counterexamples to the subquadratic bound would give templates with $`h(F)=O(q(F)^5)`$. Pad each of the three parts to a common size $`n`$, increasing the original size parameter by at most a constant factor, and let $`F`$ consist of the $`m=\Omega(n^2)`$ selected triples. If two distinct triples share a symbol then they lie in distinct rows and columns, and one of the two cross cells must be missing. If they coincide, both cross symbols are forced. Therefore

```math
 q(F)=m/n^3,\qquad h(F)=m/n^7,\qquad h(F)/q(F)^5=(n^2/m)^4 .
```

A bound $`h(F)/q(F)^5\to\infty`$ uniform as $`q(F)\to0`$ would rule out this possibility by the [proper bipartite reduction](README.md#further-group-classes-and-the-exact-matching-reduction). The exponent identity alone gives no such divergence.
