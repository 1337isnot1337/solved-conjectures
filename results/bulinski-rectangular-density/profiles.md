# Growth at a point of a limiting density profile

Use $`[n]=\{0,\ldots,n-1\}`$ and $`\mathbb N=\{0,1,\ldots\}`$. Let $`d(S)`$ denote the lower limit of the fraction occupied by $`S\subseteq\mathbb N^2`$ in $`[n]\times[m]`$ as both lengths go to infinity independently. Take $`A,B\subseteq\mathbb N^2`$ with $`0\in B`$, positive integers $`r\lt k`$ and put

```math
 C=A+rB,\quad \alpha=d(A),\quad \beta=d(kB),\quad
 q=r/k,\quad p=(k-r)/r,\quad \theta=\min(1,p).
```

We use the function from [the estimate for probability actions](actions.md). For $`u\gt0`$ define

```math
 R(v)=\frac{v^{1+p}+p v^{1+p-\theta}}{1+p},\qquad
 \Psi(u,\beta)=u\max\{1,R^{-1}(\beta/u)\},\qquad
 \Psi(0,\beta)=0.
```

When $`k=2r`$, for instance, $`\Psi(u,\beta)`$ is the larger of $`u`$ and $`(\sqrt{u^2+8u\beta}-u)/2`$.

## 1. Result

Take any sequence of boxes $`Q_j=[n_j]\times[m_j]`$ with both sides growing to infinity. Normalize the coordinates to the unit square and give every lattice point mass $`1/|Q_j|`$. Pass to a joint weak limit of the measures restricted to $`A`$ and $`C`$. Both limit measures are bounded by area measure, so write them as $`a(x)\,dx`$ and $`c(x)\,dx`$.

**Theorem.** For almost every point of the square,

```math
 c(x)\ \ge\ \Psi(a(x),\beta).                                \tag{1}
```

In particular if the rectangular density of $`A`$ exists, then $`d(C)\ge\Psi(\alpha,\beta)`$. This strictly improves the proposed geometric mean for $`0\lt\alpha\lt\beta`$. At $`k=2,r=1`$ the bound is attained at every positive integer growth ratio $`K`$. Use all heights and take first coordinates modulo $`m\gt 2\cdot 3^{K-1}`$. Let $`A`$ use residue zero and $`B`$ the residues $`3^i-1`$ for $`0\le i\lt K`$. The unordered pair sums are distinct by base three, and every represented residue occurs from some point on. Thus $`\alpha=1/m`$, $`d(C)=K/m`$ and $`\beta=K(K+1)/(2m)`$.

Here is a criterion that allows different densities in different parts of the box. Suppose $`0\lt\alpha\lt\beta`$ and put $`z=(\beta/\alpha)^q`$. It suffices for [Bulinski's Question 1.6](https://arxiv.org/pdf/1604.01462#page=4) that along **one** sequence attaining $`d(C)`$, some joint limit satisfies

```math
 a(x)\le \frac{(1+p)\alpha}{1+p z^{-\theta}}
 \quad\text{almost everywhere}.                               \tag{2}
```

Indeed the right hand side is $`\beta/R(z)`$, so (1) gives $`c(x)\ge za(x)`$. Integrate and use $`\int a\ge\alpha`$. When the rectangular density exists every profile of $`A`$ equals $`\alpha`$ almost everywhere, by testing on anchored rectangles, which proves the earlier special case as well.

For $`k=2r`$ and $`\beta\ge9\alpha`$, condition (2) permits values up to $`3\alpha/2`$. The starting set can then have lower tableau density strictly below $`\alpha`$, as in Section 4. The hypothesis matters. A profile concentrated in narrow strips can have $`\int\Psi(a(x),\beta)\,dx`$ below the desired bound.

## 2. Constructing a probability action at each point

The purpose of the construction is to retain many choices of small translations simultaneously. For almost every $`x`$ we will obtain a probability action, two events $`P,S`$ of probabilities $`a(x),c(x)`$ and a countable increment set $`L`$ with

```math
 P+rL\subseteq S\quad\text{up to null sets},\qquad
 \mu_x(D+kL)\ge\beta\quad\text{whenever }\mu_x(D)\gt0.         \tag{3}
```

By [the action theorem](actions.md#1-statement) this suffices. No existence of an ordinary density for $`A`$ or $`kB`$ is assumed.

Use $`Q_j`$ as a finite torus when translating. Identify $`u\in Q_j`$ with $`\bar u=(u_1/n_j,u_2/m_j)`$ on the unit torus. Its boundary identifications do not change any of the limit measures. A label $`i`$ will stand for a sequence $`b_{i,j}\in B`$ with both normalized coordinates tending to zero. For a countable label set $`I`$ let $`G_I=\bigoplus_{i\in I}\mathbb Z e_i`$, and let $`\pi_j:G_I\to Q_j`$ send $`e_i`$ to $`b_{i,j}`$ modulo the side lengths. The record at a uniformly chosen point $`u\in Q_j`$ is

```math
 \left(\bar u,\omega_{j,u}\right),\qquad
 \omega_{j,u}(g)=\left(1_A(u+\pi_j(g)),1_C(u+\pi_j(g))\right)
 \quad(g\in G_I).
```

Use representatives in $`Q_j`$ for the two indicators. The record space is compact metrizable. Pass to a weak limit of the record laws, with first marginal area measure $`dx`$. Write $`\mu_x`$ for its conditional law on the binary arrays given $`x`$. Such laws exist by disintegration on standard Borel spaces.

Each shift $`(T_g\omega)(h)=\omega(h+g)`$ preserves $`\mu_x`$ for almost every $`x`$. Indeed shifting the record comes from reindexing $`u`$ by $`\pi_j(g)`$, which moves the first coordinate of the record by a distance tending to zero for fixed $`g`$. Test against continuous functions of $`x`$ times cylinder indicators. The group and the algebra of cylinder events are countable, so one null set suffices. Use $`D+g=T_gD`$ for the induced action on events.

Take $`P,S`$ to test for a one in the first and second entries at group coordinate zero, respectively. Their conditional probabilities are $`a(x),c(x)`$ by the original weak limits. With $`L=\{e_i:i\in I\}`$ the first assertion of (3) holds for any such countable label set. For each fixed $`g\in rL`$, $`T_gP`$ tests the first entry at $`-g`$. Apart from a fraction tending to zero where wrapping occurs, a one there forces a one in the second entry at zero.

## 3. Selecting the increments

Start with a single label for the constant zero increment. Given a countable label set with a limiting law as above, fix two cylinder events $`D,E`$ of its array and a dyadic square $`J`$ of the unit torus. We claim we can add $`k`$ labels with sum $`g`$ of their generators such that in every subsequent limiting law

```math
 \int_J\mu_x((D+g)\cap E)\,dx
 \ \ge\ \int_J \mu_x(D)\big(\mu_x(E)+\beta-1\big)\,dx.          \tag{4}
```

On the right only old coordinates occur. To see this, let $`D_j,E_j`$ be the sets of points whose records satisfy $`D,E`$. For fixed $`0\lt\epsilon\lt1`$ average

```math
 \frac{1}{|Q_j|}\sum_{\bar u\in J}
     1_{D_j}(u)\,1_{E_j}(u+b)
```

over shifts $`b`$ in $`W_j=[\lfloor\epsilon n_j\rfloor]\times[\lfloor\epsilon m_j\rfloor]`$, for large $`j`$. The average tends to

```math
 \int_J\mu_x(D)\frac{1}{\epsilon^2}
       \int_{[0,\epsilon)^2}\mu_{x+t}(E)\,dt\,dx .
```

Indeed the normalized point measures of $`D_j,E_j`$ converge weakly to the indicated profiles times area. Use their product measure on pairs of points whose first point lies in $`J`$ and whose difference, second minus first on the torus, lies in $`[0,\epsilon)^2`$. Its boundary has limiting measure zero and $`|W_j|/|Q_j|\to\epsilon^2`$. The floors do not affect this limit.

Discard the shifts outside $`kB`$, keeping the original denominator. The loss is at most $`1-\beta+o(1)`$ times the normalized number of points of $`D_j`$ in $`J`$. A shift in $`W_j\cap kB`$ attains at least the remaining average, since the summands are nonnegative and zero is an allowed shift. As $`\epsilon`$ decreases to zero the displayed limit tends to $`\int_J\mu_x(D)\mu_x(E)\,dx`$ by Lebesgue differentiation. A diagonal choice of $`\epsilon`$ tending to zero sufficiently slowly therefore gives a sequence of allowed shifts with lower limit at least the right hand side of (4). Split each chosen shift into $`k`$ elements of $`B`$. Every summand is small by nonnegativity. Give these sequences the new labels. In the shifted count the condition $`\bar u\in J`$ can be moved to $`\overline{u+b}\in J`$ with vanishing error, proving (4).

Make these choices separately for all triples $`D,E,J`$ at this stage, then take a further subsequence for convergence on the enlarged countable record space. Iterate countably often. A diagonal subsequence gives a joint limiting law on the union of all label sets, since every finite collection of coordinates occurs at a finite stage. Sequences of increments chosen on later subsequences need only be used on the corresponding tails of the diagonal sequence. The laws on the previous coordinates are unchanged. Apply Section 2 to the resulting action.

For fixed cylinders $`D,E`$, (4) now holds for each dyadic square with some $`g\in kL`$ depending on the square. Replacing the integrand on the left by its pointwise supremum over all such $`g`$ and using dyadic differentiation gives, almost everywhere,

```math
 \sup_{g\in kL}\mu_x((D+g)\cap E)
 \ \ge\ \mu_x(D)\big(\mu_x(E)+\beta-1\big).
```

Take one full-measure set for all pairs of cylinders. On each such fiber this inequality extends to all measurable events by approximation in measure. The left hand side changes by at most the sum of the two symmetric-difference measures by invariance. Given $`D`$ of positive probability use $`E`$ equal to the complement of $`D+kL`$. This proves the second assertion of (3), hence (1).

## 4. A nonconstant example

Take $`k=2r`$ and an integer $`M\ge18`$. Divide $`\mathbb N`$ into successive blocks of lengths $`2L_j`$, where $`L_j=M\,2^{j^2}`$ for $`j\ge1`$. Give each integer $`t`$ a sign $`\xi(t)`$ equal to $`+1`$ in the first half of its block and $`-1`$ in the second. Include $`(s,t)`$ in $`A`$ if $`s\bmod M=0`$, and also include residues one and two when $`\xi(s)=\xi(t)`$. Then

```math
 \frac{|A\cap([n]\times[m])|}{nm}
 =\frac2M+\frac{1}{M}
 \left(\frac1n\sum_{s\lt n}\xi(s)\right)
 \left(\frac1m\sum_{t\lt m}\xi(t)\right)+O(1/n).
```

Indeed every change of sign in a row occurs at a multiple of $`M`$, leaving only the final incomplete period to account for. Both sign averages are nonnegative and they vanish at block ends. Thus $`\alpha=2/M`$, whereas along squares ending at the middle of a block the density tends to $`3/M`$. Every weak profile is bounded by $`3/M`$, by containment in the three residue classes. The desired inequality follows for all $`B`$ with $`\beta\ge18/M`$.

For a block beginning at $`u`$ with half-length $`L_j`$, take the union of the two anchored rectangles of dimensions $`(u+L_j)\times(u+2L_j)`$ and $`(u+2L_j)\times(u+L_j)`$. Its density tends to $`5/(3M)`$, as $`u=o(L_j)`$ and the three large squares have densities $`3/M,1/M,1/M`$. So the lower density on unions of two anchored rectangles can be strictly smaller than the starting density in our estimate.

[Actions and Banach densities](actions.md) · [Sources and scope](README.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1411)
