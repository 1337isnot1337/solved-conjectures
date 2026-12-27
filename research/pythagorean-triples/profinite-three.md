# Three colors on profinite groups

OpenAI Codex and Cinna Davis · 27 December 2026. Partial result for https://github.com/1337isnot1337/solved-conjectures/issues/3049 .

**Theorem.** Let the multiplicative group $`G=\mathbb Q_{>0}`$ act ergodically by continuous group automorphisms $`T_g`$ of a compact metrizable profinite abelian group $`K`$, equipped with Haar probability $`m`$. Given a measurable partition into three colors, some color $`E`$ has

```math
m(T_x^{-1}E\cap T_y^{-1}E\cap T_z^{-1}E)>0
```

for some positive integers $`x,y,z`$ with $`x^2+y^2=z^2`$. No separation assumption on the dual module is needed. The result does not settle the three-color question for arbitrary shift systems.

Write the colors as $`\mathbb F_3`$ and let $`f:K\to\mathbb F_3`$ be the coloring. We first prove a rigidity statement for translations, then a result about Haar measures of subgroups of $`K^3`$. The last step constructs such a subgroup from the multiplicative action.

## Changes in just one direction

Let $`H`$ be a closed subgroup of $`K`$. Assume that, for each $`t\in H`$, the difference

```math
D_t(y)=f(y+t)-f(y)
```

takes at most one of the two nonzero values on sets of positive measure. All differences here are modulo 3. We claim that the periods of $`f`$ in $`H`$, up to equality almost everywhere, form an open subgroup of $`H`$.

Write $`p(t)=m\{D_t\ne0\}`$. This is continuous by continuity of translations in $`L^1`$. Fix $`t`$ with $`p(t)>0`$ and write $`e`$ for the nonzero value. If $`D_t(y)`$ and $`D_t(y+t)`$ are both nonzero on a set of positive measure, then $`D_{2t}`$ takes the value $`-e`$. It cannot also take $`e`$, so the two summands agree almost everywhere. It follows that $`3t`$ is a period. In the other case $`p(2t)=2p(t)`$. Repeated doubling cannot double a positive number indefinitely, so $`3\cdot2^j t`$ is a period for some $`j\ge0`$. If $`2s`$ is a period with $`s\in H`$, the two summands of $`D_{2s}`$ can only sum to zero by both vanishing. Thus $`s`$ is a period. We conclude that $`3t`$ is a period for every $`t\in H`$.

The sum of three consecutive increments along $`t`$ now vanishes. Since all belong to $`\{0,e\}`$, they coincide. With $`V_t f(y)=f(y+t)`$, we have $`(V_t-I)^2 f=0`$ in the space of measurable functions modulo null sets over $`\mathbb F_3`$. For $`s,t\in H`$, put $`P=V_t-I`$ and $`Q=V_s-I`$. The operators commute. Expanding

```math
0=(V_{s+t}-I)^2 f=(P+Q+PQ)^2 f=2PQf
```

shows that $`D_{s+t}=D_s+D_t`$ almost everywhere.

Any two nonzero increments have the same support up to null sets. Replace one translation by its negative if necessary so both increments are 1 on their supports. If each support has a positive-measure part off the other, their difference takes both signs. If one properly contains the other modulo null sets, their sum takes both signs. Both are impossible. Hence either every translation is a period, or all nonperiods have the same positive value of $`p(t)`$. Continuity at zero proves the claim.

## A subgroup lemma

Let $`S\le K^3`$ be closed and let $`(A,B,C)`$ have Haar probability on $`S`$. Suppose that

- both projections onto $`(A,B)`$ and $`(A,C)`$ are all of $`K^2`$,
- the projection onto $`(B,C)`$ contains every $`(b,b)`$.

**Lemma.** Every measurable three-coloring $`f`$ satisfies

```math
\Pr(f(A)=f(B)=f(C))>0 .
```

Write $`L=\{t:(0,t)\text{ belongs to the }(B,C)\text{ projection}\}`$. Then $`B,C`$ are independent Haar points given their common coset modulo $`L`$, each uniform in that coset. In fact the projection is exactly $`\{(b,c):c-b\in L\}`$. The other two pairs are independent Haar points on $`K`$.

Suppose the monochromatic event has probability zero. At most one pair matches almost surely. If $`p_i=m\{f=i\}`$, the expected number of matching pairs is at least $`3\sum_i p_i^2\ge1`$ by conditional independence and Jensen's inequality. Thus there is exactly one match almost surely, equivalently

```math
f(A)+f(B)+f(C)\ne0 \quad\text{almost surely}.
\tag{1}
```

We will show that $`f`$ is invariant modulo null sets under some relatively open subgroup of $`L`$. This is immediate if $`f`$ agrees almost everywhere with a locally constant function, by compactness. Otherwise, for each $`a\in K`$, denote by $`\sigma_a`$ the conditional Haar measure of $`(B,C)`$ above $`A=a`$. It is Haar measure on a coset of the kernel in the last two coordinates, and both its marginals are $`m`$ for every $`a`$. Define

```math
h_i(a)=\sigma_a\{(b,c):f(b)+f(c)=-i\}.
```

These functions are continuous. For continuous tests of $`(b,c)`$ this follows by integration over the kernel and descent through the quotient map. Approximate each color indicator in $`L^1(m)`$ by continuous functions in $`[0,1]`$. The two fixed marginal laws make the resulting approximation uniform in $`a`$. By (1), $`h_{f(a)}(a)=0`$ almost everywhere.

There is a point $`a_*`$ in the supports of two distinct restricted measures $`1_{\{f=i\}}m`$ and $`1_{\{f=j\}}m`$. Otherwise the finitely many closed supports would be disjoint and cover $`K`$, giving a locally constant representative. Continuity gives $`h_i(a_*)=h_j(a_*)=0`$. Consequently there is a constant $`d\in\mathbb F_3`$ with

```math
f(b)+f(c)=d\quad\text{for }\sigma_{a_*}\text{-almost every }(b,c).
\tag{2}
```

Take Haar measure on $`D=\{(u,t):(u,0,t)\in S\}`$. It projects onto $`K`$ in $`u`$ and onto $`L`$ in $`t`$. Translation by $`(0,t)`$ in the last two coordinates sends $`\sigma_{a_*}`$ to $`\sigma_{a_*+u}`$. Hence for almost every $`(u,t)\in D`$, equations (1) and (2) imply

```math
D_t(c)\ne -f(a_*+u)-d
\quad\text{for }m\text{-almost every }c .
\tag{3}
```

Choose an open subgroup $`H`$ of $`L`$ on which $`p(t)\lt 1`$, using continuity and profiniteness. For almost every such $`t`$ the excluded value in (3) must be nonzero. Thus at least one sign occurs with probability zero. Each sign probability is continuous in $`t`$, so their product vanishes throughout $`H`$. The preceding rigidity argument gives an open subgroup of $`L`$ consisting of periods, as claimed.

Take an open subgroup $`U\le K`$ with $`U\cap L`$ consisting of periods. Up to a null set, $`f`$ is constant on each coset of $`U\cap L`$. Indeed average its three indicators over that compact group and use Fubini to obtain an invariant representative. Thus whenever the triple lies in $`U^3`$, we have $`f(B)=f(C)`$ almost surely since $`C-B\in U\cap L`$.

The event $`S\cap U^3`$ has positive Haar probability. Its projection to $`(A,B)`$ is an open subgroup of $`K^2`$, since the original projection is a continuous surjective homomorphism of compact groups. The conditional pair law is Haar there. The projected subgroup contains a product $`V^2`$ for some open subgroup $`V\le K`$. On restricting to that product the two entries are independent uniform points of $`V`$, so their colors agree with probability at least $`1/3`$. This gives a positive probability of a monochromatic triple, a contradiction.

## Obtaining a subgroup from Pythagorean triples

For $`q\in G`$ and $`u\in M=\widehat K`$ put $`U_q u=u\circ T_q`$. Use the probability averages of the two-character lemma at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/pythagorean-triples/sparse-primes.md with the omitted prime set empty. They sample positive ratios $`a=x/z,b=y/z`$ with $`x^2+y^2=z^2`$, and give

```math
\mathcal A[\alpha(a)\beta(b)]\longrightarrow
1_{\{\alpha=1\}}1_{\{\beta\in H_0\}}.
\tag{4}
```

Here $`H_0`$ is the Borel subgroup of characters agreeing with some $`\chi(p)p^{it}`$ off finitely many primes. For a subgroup $`D\le G`$, integration of (4) over the Haar probability $`\eta_D`$ on $`D^\perp`$ gives the following consequences. Nested limits pass through these integrals by applying reverse Fatou to bounded absolute errors at each step.

- If $`D`$ has infinite index, the probabilities of $`a`$ or $`a/b`$ lying in any specified coset of $`D`$ tend to zero. Use $`(\alpha,\beta)=(\gamma,1)`$ or $`(\gamma,\overline\gamma)`$ and integrate against $`\overline{\gamma(q)}`$ for the coset $`qD`$. The singleton of the trivial character has zero Haar mass.
- The probability of $`b\in D`$ tends to $`\eta_D(H_0)`$. For any coset of $`D`$ the limiting probability is bounded by this number, by the same integral with $`(\alpha,\beta)=(1,\gamma)`$.

Take $`D_u=\{q:U_q u=u\}`$. For every nonzero $`u`$ this is of infinite index. Otherwise the sum of the finite orbit of the character is a nonconstant invariant function, contradicting ergodicity. Write $`J=\{u:\eta_{D_u}(H_0)>0\}`$. For any finite list $`u_1,\dots,u_l\in J`$, the probability that $`b`$ fixes them all has a strictly positive limit. Indeed

```math
\left(\bigcap_j D_{u_j}\right)^\perp
 =D_{u_1}^\perp+\cdots+D_{u_l}^\perp
```

in additive notation for the dual, since a finite sum of compact groups is closed. Its Haar law is the convolution of the corresponding Haar laws. The mass on the subgroup $`H_0`$ is at least the product of the positive masses.

We can therefore choose a sequence of actual shapes with all of the following eventual properties, for each fixed $`u\ne0`$ and each $`v\in M`$.

- $`U_a u\ne v`$ and $`U_{a/b}u\ne v`$.
- If $`u\in J`$, then $`U_b u=u`$.
- If $`u\notin J`$, then $`U_b u\ne v`$.

Indeed each nonempty equation $`U_q u=v`$ specifies a coset of $`D_u`$. For each finite list the required equalities have joint positive limiting probability, and the undesired collisions have limiting probability zero. Take increasing finite lists using countability of $`M`$.

For these shapes consider the law of $`(T_a y,T_b y,y)`$ with $`y`$ Haar. Passing to a subsequence, each of the countably many Fourier coefficients, given by

```math
1_{\{U_a u+U_b v+w=0\}},\qquad (u,v,w)\in M^3,
```

is eventually constant. The eventually true relations form a subgroup of $`M^3`$. Thus the laws converge weakly to Haar measure on its annihilator $`S`$ by duality and density of character sums. The first two pair projections involving $`A`$ are all of $`K^2`$ by the first condition. For the last pair all eventually true relations have $`v+w=0`$ by the other two conditions. This puts the diagonal in its projection.

The subgroup lemma gives positive monochromatic probability for the limit. Since all marginals are Haar, approximation of each indicator by a continuous function in $`[0,1]`$ with small $`L^1`$ error transfers convergence to these probabilities. Some actual shape therefore gives a monochromatic triple with positive measure. Applying the common transformation $`T_z`$ gives the asserted integer form.
