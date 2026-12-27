# A thin additive basis with few residues and sublogarithmic representation counts

OpenAI Codex and Cinna Davis, 26 December 2026

For sets $`A,B`$ write $`r_{A,B}(n)`$ for the number of ordered pairs $`(a,b)\in A\times B`$ with $`a+b=n`$. Write $`r_A=r_{A,A}`$, so a diagonal pair counts once. In a finite group we use the same notation for addition in that group. For an integer set $`S`$ put $`S(x)=|S\cap[1,x]|`$.

**Theorem.** There is a set $`S`$ of positive integers and a strictly increasing sequence of moduli $`Q_1\mid Q_2\mid\cdots`$ such that

```math
S(x)\ll\sqrt{x},\qquad |S\bmod Q_j|\ll\sqrt{Q_j}\quad(j\ge1),
```

```math
1\le r_S(n)\ll\frac{\log n}{\log\log n}
\qquad\text{for every sufficiently large }n.
```

The residue bound concerns the entire infinite set. Every asymptotic basis occupies at least $`\sqrt Q`$ classes modulo $`Q`$, since its classes have to add to the whole group. We choose the moduli during the proof.

Astronage (<https://hexagonmath.org/pdf/2612.00888v1>) proved the thinness and pointwise bounds together. We impose the square-root bound on the number of occupied classes as well. This forces the mean square of the representation function to be unbounded, as we show in Section 8. Erdős and Turán's question (2), p. 215 (<https://old.renyi.hu/~p_erdos/1944-02.pdf#page=5>) asks whether the maximum must grow for *every* asymptotic basis. That question remains open.

Two problems arise when we keep the low digits of all future summands in prescribed sets. A fixed loss in the size of the digit set would multiply at every new modulus. Section 1 constructs pairs of complementary digit sets with summable losses. The second problem concerns multiplicities. A target can have many representations in its low digits. Bounding the number of continuations separately for each pair would insert a growing factor in the pointwise estimate. We instead control their sum. Section 2 states the needed estimates and deduces the theorem. Sections 3–7 prove those estimates.

Throughout, $`[u]_b`$ denotes the representative in $`[0,b)`$ modulo $`b`$. Intervals used for counting integers contain just their integer points. Let $`\Phi(x)=\log x/\log\log x`$ for $`x\ge\exp(e)`$ and $`\Phi(x)=e`$ below this threshold. Logarithms without a base are natural. All implied constants are absolute unless marked otherwise.

## 1. Complementary digit sets

**Lemma 1.** Let $`p`$ be an odd prime, $`q=p^m`$ with $`m\ge1`$, and $`M=q^2-1`$. There are subsets $`A,B`$ of the cyclic group of order $`M`$ satisfying

```math
A+B=\mathbb Z/M\mathbb Z,\qquad
|A|\le q+O(\sqrt q),\qquad |B|\le\frac{p(q-1)}{p-1}+O(\sqrt q).
```

Every ordered count for $`A+A,A+B,B+B`$ is $`O(p^4)`$. Each set is the union of a part with at most $`O(p^4)`$ representations of each nonzero difference and a part of size $`O(M^{1/4})`$ in one class modulo $`q+1`$.

In particular, for each $`\varepsilon>0`$ there are arbitrarily large cyclic groups in which both sets have size at most $`(1+\varepsilon)\sqrt M`$ and the three representation functions are bounded in terms of $`\varepsilon`$ alone.

### A cyclic basis for the exceptional part

We recall the parabola argument of Tang and Chen and the carry correction, as used in Astronage, Lemmas 2.1 and 5.1 (<https://hexagonmath.org/pdf/2612.00888v1>). They give an absolute bound for all ordered counts of a basis of any finite cyclic group.

For a large modulus $`b`$ take a prime $`\sqrt b<\ell\le2\sqrt b`$. In $`\mathbb F_\ell`$ choose a nonsquare $`w`$ outside $`\{-1,-3,-1/3\}`$. Use the union of parabolas $`y=ax^2`$ for $`a=2,1+w,1+1/w`$. These coefficients are nonzero and no two sum to zero. For a given horizontal sum $`h`$ and coefficients $`a,c`$, the vertical values are

```math
\frac{ac}{a+c}h^2+(a+c)\left(x-\frac{ch}{a+c}\right)^2.
```

The pairs $`(2,2)`$ and $`(1+w,1+1/w)`$ both have $`ac/(a+c)=1`$. Their coefficients $`a+c`$ are respectively a square and a nonsquare. Thus the two pairs cover every target, and all nine ordered pairs of coefficients give at most 18 representations in total. Every affine line meets the union in at most six points.

Encode $`(x,y)`$ as $`[x]_\ell+\ell[y]_\ell`$ modulo $`\ell^2`$ and allow a shift of $`0`$ or $`-\ell`$ on each point. This covers the group since the horizontal carry is zero or one. Fixing both shifts and the carry fixes the field target, so the count is at most $`8\cdot18`$. Take the least nonnegative representatives and also their translates by $`-\ell^2`$ before reducing modulo $`b`$. Each $`t\in[0,b)`$ was a sum $`t`$ or $`t+\ell^2`$ before translation and hence is covered. For each of four shift choices at most nine integers in $`[0,2\ell^2)`$ lie in a given class modulo $`b`$. This still gives an absolute bound. Use the full group for the bounded remaining moduli.

### Two large parts

Let $`k=\mathbb F_q`$ and choose $`\theta`$ in the quadratic extension with $`\theta^2`$ a nonsquare in $`k`$. Work multiplicatively in the cyclic group $`G=\mathbb F_{q^2}^{\times}`$ with subgroup $`H_0=k^\times`$. Define

```math
\begin{aligned}
A_0&=\{x+\theta:x\in k\},
\\ \Lambda&=\{(x^{p-1},x^{p^2-1}+\lambda/x):x\in k^\times,\ \lambda\in\mathbb F_p\},
\\ B_0&=\{1/(s+t\theta):(s,t)\in\Lambda\}.
\end{aligned}
```

Two pairs $`(x,\lambda)`$ give the same point precisely when they differ by a common nonzero prime-field scalar. Equality of the first coordinates forces that ratio on the two values of $`x`$, then equality of the second coordinates determines the value of $`\lambda`$. Thus $`|B_0|=p(q-1)/(p-1)`$, and $`s\ne0`$ prevents a zero denominator.

A representation of $`z=c+d\theta\ne0`$ in $`A_0 B_0`$ amounts to finding a point with $`ct+ds=1`$. For $`c\ne0`$ this becomes

```math
cx^{p^2}+dx^p-x+c\lambda=0.
```

This is a linear equation over $`\mathbb F_p`$ with $`m+1`$ input coordinates and $`m`$ output coordinates. A nonzero solution exists and has $`x\ne0`$. For each $`\lambda`$ the polynomial has at most $`p^2`$ roots. Removing the zero pair and dividing by $`p-1`$ gives at most $`p^2+p+1`$ points. When $`c=0`$ the coordinate $`s`$ is fixed and gives at most $`p`$ points. Each point determines its partner in $`A_0`$.

The upper bounds also hold for $`ct+ds=0`$ with $`(c,d)\ne(0,0)`$. For $`c\ne0`$ omit the term $`-x`$ from the polynomial. Since the cosets of $`H_0`$ are punctured lines through the origin and inversion permutes cosets, every coset meets $`B_0`$ in at most $`p^2+p+1`$ points. It meets $`A_0`$ in at most one point.

### Self products and ratios

The Bose–Chowla argument (<https://arxiv.org/abs/2104.12711>) gives at most two orders in $`A_0 A_0`$. The product determines $`x+y`$ and $`xy`$ by its two coordinates. It follows also that a ratio different from one has at most one representation.

For $`B_0 B_0`$ invert the target. Given $`z=c+d\theta\ne0`$, we have to bound the number of points of $`\Lambda`$ such that $`z/(s+t\theta)=s'+t'\theta`$ also comes from $`\Lambda`$. Thus

```math
D=s^2-\theta^2t^2,\qquad s'=\frac{cs-d\theta^2 t}{D},
\qquad t'=\frac{ds-ct}{D}.
```

All points of $`\Lambda`$ satisfy

```math
F(s,t)=(t-s^{p+1})\bigl(s(t-s^{p+1})^{p-1}-1\bigr)=0.
```

For $`\lambda=0`$ the first factor vanishes. When $`\lambda\ne0`$ put $`h=\lambda/x`$. The two parametrizations

```math
(s,t)=(v,v^{p+1}),\qquad
(s,t)=(h^{1-p},h^{1-p^2}+h)
```

therefore cover all points in question. Each pair of coordinates has a common denominator and degrees at most $`p^2`$ after clearing it. In the second pair use denominator $`h^{p^2-1}`$. The rational functions $`s',t'`$ then have a common denominator and degrees at most $`2p^2`$. Clearing denominators in $`F(s',t')`$ gives a polynomial of degree at most $`2p^2(p^2+p+1)`$ in each parametrization.

To see that neither polynomial vanishes identically, consider $`v=\infty`$ in the first parametrization and $`h=0`$ in the second. In each case $`s,t`$ have poles of respective orders $`u<v_0`$. The denominator $`D`$ has pole order $`2v_0`$, so $`s',t'`$ vanish and the second factor of $`F(s',t')`$ has value $`-1`$. For $`c\ne0`$ the order of vanishing of $`t'`$ is $`v_0`$ and that of $`s'`$ is at least $`v_0`$. For $`c=0`$ these orders are $`2v_0-u`$ and $`v_0`$ respectively. Either way $`t'`$ has smaller order of vanishing than $`(s')^{p+1}`$. This proves nonvanishing in the rational function field. The root bound on the two branches gives at most $`4p^2(p^2+p+1)`$ representations.

For ratios in $`B_0`$ other than one, compare the same curve with its multiple by $`z\ne0,1`$. Now $`s'=cs+d\theta^2t`$ and $`t'=ds+ct`$. At the two places above, $`t/s^{p+1}`$ has value one. If $`d\ne0`$ then $`(s')^{p+1}`$ has larger pole order than $`t'`$. Otherwise $`c\ne0,1`$, and $`t'-(s')^{p+1}`$ has leading term that of $`t`$ times $`c-c^{p+1}\ne0`$. Hence both $`s'`$ and $`t'-(s')^{p+1}`$ have poles. Neither factor of $`F(s',t')`$ vanishes identically. The same degree bound suffices, and inversion just reverses the ratio.

### The missing coset

The cyclic basis above supplies $`E\subset H_0`$ with $`EE=H_0`$, absolute product bound and $`|E|=O(\sqrt q)`$ by summing its counts. Take

```math
A=A_0\cup E,\qquad B=B_0\cup\theta E.
```

Their mixed products now cover $`\theta H_0`$, the only targets left in doubt. In a product involving one small part and one large part, the large element lies in a fixed coset and then determines the other element. Products of small parts have the bound for $`E`$ up to translation. Under a cyclic group isomorphism each small part lies in one class modulo $`q+1`$. This proves Lemma 1.

## 2. Reducing the construction to one level

For $`i\ge1`$ choose an odd prime between $`(i+2)^2`$ and $`2(i+2)^2`$ and denote it by $`p_i`$. Let $`q_i=p_i^{m_i}`$, $`M_i=q_i^2-1`$ and $`Q_i=M_1\cdots M_i`$. The exponents will be chosen successively. Put $`Q_0=1`$. For each $`M_i`$ take the two alphabets $`A_i,B_i`$ of Lemma 1.

Let $`U_i,V_i\subset[0,Q_i)`$ consist of the mixed radix words with digits respectively from $`A_1,\ldots,A_i`$ and $`B_1,\ldots,B_i`$, starting at the least significant end. Set $`U_0=V_0=\{0\}`$ and $`D_i=U_i\cup V_i`$. We have

```math
|D_i|\ll\sqrt{Q_i},\qquad
(D_i+D_i)\bmod Q_i=\mathbb Z/Q_i\mathbb Z,\qquad
\max_v r_{D_i,D_i}(v\bmod Q_i)\le R_i=4\prod_{a=1}^i (C p_a^4) .
```

For the first inequality take $`m_i\ge i`$. The size factors after division by $`\sqrt{M_i}`$ are at most $`1+O(1/p_i+1/\sqrt{q_i})`$ and the excesses are summable. For coverage solve each digit with the incoming carry using $`A_a+B_a`$. For the count, each choice at one digit determines the outgoing carry. The four choices of types of the two words give the factor four. Here $`C\ge1`$ is an absolute constant from Lemma 1, so $`R_i`$ is known before any exponents are chosen.

At level $`i`$ write $`Q=Q_i`$, $`D=D_i`$, $`R=R_i`$, $`M=M_{i+1}`$ and $`p=p_{i+1}`$. Call each $`d\in D`$ a label. For $`0\le v<Q`$ let

```math
\mathcal L_v=\{(d,e)\in D^2:d+e\equiv v\pmod Q\},
\qquad c(d,e)=(d+e-v)/Q\in\{0,1\}.
```

Within $`\mathcal L_v`$ each first label and each second label occurs at most once.

**Lemma 2.** Assume $`Q`$ exceeds an absolute threshold and $`R\le(\log Q)^{1/100}`$, or use the initial level $`Q=1,D=\{0\}`$. For all sufficiently large $`M`$ of the chosen form there exist sets $`T_d\subset[1,3M]`$, one per label, with the following properties.

* For all $`d,e`$ we have $`T_d(x)\ll\sqrt x`$ and $`[2,3M]\subset T_d+T_e`$.
* For every $`v`$ and integer $`z\ge0`$,

```math
\sum_{(d,e)\in\mathcal L_v} r_{T_d,T_e}(z-c(d,e))\ll\Phi(Q(z+1)).
```

* For each $`P=A_{i+1},B_{i+1}`$ and every $`v,z`$,

```math
\sum_{(d,e)\in\mathcal L_v}
\#\{(t,a)\in T_d\times P:t+a\equiv z-c(d,e)\pmod M\}
\ll\Phi(M).
```

The last estimate counts actual integers $`t`$ even when they coincide modulo $`M`$. The lower threshold on $`M`$ can depend on $`Q,p`$ and the labels. The implied constants are absolute.

### Deduction of the theorem

At each level take $`m_{i+1}`$ large enough for Lemma 2, for $`Q_{i+1},R_{i+1}`$ to meet the hypotheses at the next level and for $`\Phi(M_{i+1})`$ to be at least twice its preceding value when $`i\ge1`$. These are only lower bounds. Form $`S`$ as the union over $`i\ge0`$ of

```math
\{d+Q_i t:d\in D_i,\ t\in T_d\},
```

where the terminal sets $`T_d`$ belong to level $`i`$. To represent $`3Q_i\le n<3Q_{i+1}`$, choose the low pair modulo $`Q_i`$ and subtract its carry from $`\lfloor n/Q_i\rfloor`$. The remaining quotient lies between 2 and $`3M_{i+1}`$.

Level $`i`$ contributes nothing below $`Q_i`$ and at most $`O(\sqrt{\min(x,Q_{i+1})})`$ points through $`x`$. Geometric summation proves $`S(x)\ll\sqrt x`$. All levels below $`i`$ together have $`O(\sqrt{Q_i})`$ points. Every later level including $`i`$ reduces into $`D_i`$, proving the residue estimate.

Each level lies in $`[Q_i,4Q_{i+1})`$. The ranges $`[2Q_i,8Q_{i+1})`$ for sums within one level have bounded overlap. At level $`i`$ use the second estimate of Lemma 2 with $`v=[n]_{Q_i}`$ and $`z=\lfloor n/Q_i\rfloor`$. Its cost is $`O(\Phi(n))`$ since $`Q_i(z+1)\le2n`$ when this level contributes.

For a summand at level $`i`$ and the other at any higher level, the higher element after removal of its low label $`e`$ and division by $`Q_i`$ reduces into $`A_{i+1}`$ or $`B_{i+1}`$ modulo $`M_{i+1}`$. The last estimate of Lemma 2 bounds all possible first integers by $`O(\Phi(M_{i+1}))`$. The first integer determines the other, so this covers all higher levels together. Only $`Q_{i+1}\le n`$ contribute. The doubling condition sums the costs to $`O(\Phi(n))`$, including both orders. Overlap between levels can only overcount. This proves the theorem given Lemma 2.

## 3. A table for a family of sets

We adapt the change of coordinates and random triangular tables in Astronage, Sections 2–5 (<https://hexagonmath.org/pdf/2612.00888v1>). The family of inputs now includes restrictions of the next two alphabets. We need an estimate that remembers each input's size.

Put $`\delta=1/1000`$, $`H=\ell^{64}`$ for a sufficiently large prime $`\ell`$, and $`V=(\mathbb F_\ell^2)^{32}`$. Call each coordinate pair a plane. Write $`\pi_j`$ for projection onto the first $`j`$ planes. Let $`\mathcal P`$ be a family of nonempty subsets of $`V`$ such that for a fixed $`B\ge1`$,

```math
\max_{P\in\mathcal P}|P|\le B\ell^{32},\qquad
\sum_{\substack{P\in\mathcal P\\|P|\ge2}}|P|^2\le B H^{1+\delta}.
```

Identical sets may use the same estimate. In particular there are at most $`H`$ distinct singletons. In this section the threshold on $`\ell`$ may depend on $`B`$.

A table allows at each prefix the union of the three parabolas of Section 1 in the next plane, translated vertically by one common scalar for that prefix. There are at most $`3\ell`$ choices of the next point. For any two full tables and any prescribed sum of their words, a pair of valid prefixes giving the required prefix sum has between one and 18 extensions to the next plane. The two translations are already fixed. Thus the full counts lie between one and $`18^{32}`$. An affine line meets a full table in at most six points. In its first nonconstant plane the preceding prefix is fixed.

We will choose an invertible linear map $`G`$ and the first 29 planes of a table. For each $`P\in\mathcal P`$ and $`u\in V`$ the number of points of $`G(u-P)`$ passing those planes will be at most

```math
C_B \rho_P\ell^3,\qquad
\rho_P=|P|/\ell^{32}+\ell^{-1/4}. \qquad (1)
```

Every fiber of $`\pi_{29}`$ in $`G(u-P)`$ will lie on a line. We leave the last three planes random.

### The common coordinates

Begin with a uniform random linear endomorphism $`G`$. For a set of size $`w`$, the expected sum of squared deviations of the fiber sizes of $`\pi_4G`$ from $`w/\ell^8`$ is at most $`w`$. Indeed, distinct points collide with probability $`\ell^{-8}`$. Use this statistic only for $`w\ge\ell^{23}`$. The sum of those $`w`$ is at most $`B\ell^{41+64\delta}`$ by the quadratic budget.

For noncollinear ordered triples the two independent difference vectors have independent uniform images. The expected total number of such triples lying in common fibers at depth $`j`$ is at most

```math
\ell^{-4j}\sum_{P\in\mathcal P,\ |P|\ge2}|P|^3
\le B^2\ell^{96+64\delta-4j}.
```

Also $`\mathbb E|\ker G|<2`$. By Markov's inequality and a union bound over the finitely many statistics, one map satisfies all their bounds up to an absolute factor. Its kernel is trivial for large $`\ell`$.

Since $`(41+64\delta)/2<23`$, every depth-four fiber for a set of size $`w`$ has at most $`w/\ell^8+O_B(\ell^{23})`$ points, using the trivial bound on smaller sets. For $`6\le j\le28`$ every fiber has size $`O_B(\ell^{32-j-3/2})`$. A fiber of size $`a>2\ell`$ contributes at least $`a(a-1)(a-\ell)`$ noncollinear triples, and

```math
3(32-j-3/2)\ge 96+64\delta-4j.
```

The claimed exponent exceeds one, so it covers the smaller fibers as well. At depth 29 the total triple bound is less than one. Hence every such fiber lies on a line. Translation and reflection give the same conclusions for $`G(u-P)`$.

### Fixing the first 29 planes

For a sum $`Y`$ of independent random variables in $`[0,b]`$ with sum of means at most $`\mu`$, convexity on this interval and $`1+x\le e^x`$ give

```math
\mathbb E\exp(tY/b)\le\exp((e^t-1)\mu/b)\qquad(t\ge0). \qquad (2)
```

Give the first four planes zero translations. At most $`(3\ell)^4`$ prefixes survive, so the depth-four fiber bound gives $`O_B(\rho_P\ell^{28})`$ points. Process depths 4 to 6 in one block and then one plane at a time through depth 29. Suppose at depth $`j`$ the bound is $`C_j\rho_P\ell^{32-j}`$. For the next block of length $`k`$ give each prefix at depth $`j`$ an independent uniform vector of $`k`$ vertical translations, shared by all its continuations in the block.

Every incoming point survives with probability at most $`(3/\ell)^k`$. For fixed $`P,u`$ the new survivor count is a sum of independent contributions by starting prefix. In (2) take

```math
\mu=3^k C_j\rho_P\ell^{32-j-k}.
```

Use $`b=C_B\ell^{24}`$ for $`j=4,k=2`$ and $`b=C_B\ell^{32-j-3/2}`$ for $`j\ge6,k=1`$, by the fiber bounds. The chosen upper mean satisfies $`\mu/b\gg_B\ell^{1/4}`$ even for the smallest $`\rho_P`$. Taking $`t=1`$ in (2) bounds the probability of exceeding $`3\mu`$ by $`\exp(-c_B\ell^{1/4})`$. The number of inputs and targets is polynomial in $`\ell`$. A union bound allows fixing this block for all of them. This proves (1) by induction.

### The last three planes

At each starting prefix of depth 29 choose an independent uniform vector of three translations. Let $`Y(P,u)`$ count the final survivors from $`G(u-P)`$. Each starting prefix contributes at most six. Its points lie on a line and must satisfy a full table. The expected total is bounded by (1) times $`(3/\ell)^3`$. In particular

```math
\mathbb E\exp(tY(P,u)/6)\le
\exp\bigl(C_B(e^t-1)\rho_P\bigr)\qquad(t\ge0). \qquad (3)
```

When adding counts with different targets or inputs we will apply (2) to the contributions of the independent prefixes. The counts themselves need not be independent.

### Integer carries

Identify $`V`$ with residues modulo $`H`$ by the bijection $`J`$ that reads the 64 coordinates as digits in base $`\ell`$, least significant first. Let $`W`$ consist of sums of subsets of $`\ell,\ell^2,\ldots,\ell^{64}`$ modulo $`H`$. Then $`|W|\le2^{64}`$, and $`J(x)+J(y)-J(x+y)\in W`$ by the individual digit overflows. If $`\mathcal T`$ is the full table, put

```math
U=J(G^{-1}\mathcal T)-W\pmod H.
```

This is a cyclic basis. A representation of a field sum supplies a modular one by correcting a single operand. Fixing the two corrections and the overflow fixes a field target. Hence the ordered self count is at most $`|W|^3 18^{32}`$, and $`|U|\ll\sqrt H`$ by summing the counts.

For an old set $`P_0`$ of residues modulo $`H`$ take $`P=J^{-1}(P_0)`$. To count its mixed sums with $`U+s`$ at $`y`$, subtract the shift before applying the carry estimate. The count is bounded by a sum of at most $`J_*=2^{128}`$ variables $`Y(P,u)`$ with

```math
u=J^{-1}(y-s+\alpha),
\qquad \alpha\in W-W. \qquad (4)
```

Indeed fixing the correction of the new point and the overflow fixes the field sum. Each old point then determines at most one new summand.

## 4. Scales and windows of the next alphabets

Use $`H=1`$ followed by $`H=\ell^{64}`$ for one prime in each interval $`[2^a,2^{a+1})`$, $`a=1,2,\ldots`$. Bertrand's postulate allows these choices. Consecutive ratios have an absolute upper bound $`D_*`$ and every two jumps increase the scale by at least a factor of two. In particular $`\sum_{H\le X}\sqrt H\ll\sqrt X`$. Fix an integer $`L`$ with $`2L+3\ge3D_*`$.

At a scale $`H\le3M`$ take a common cyclic basis $`U`$ as above and translate it by $`s_d`$ for label $`d`$. Its stage consists of the positive integers

```math
hH+[u+s_d]_H,\qquad 1\le h\le L+1,\quad u\in U.
```

The union of the stages for $`d`$, with the point 1 included and truncated at $`3M`$, will be $`T_d`$. The stage is in $`[H,(L+2)H)`$ and has size $`O(\sqrt H)`$. Two stages at the same scale with any two shifts cover $`[3H,(2L+3)H)`$ together. Solving the low sum and subtracting the carry leaves a height sum between 2 and $`2L+2`$. Their mixed count is absolutely bounded since fixing the first height suffices after a modular solution is chosen. For the bounded initial scales below the absolute threshold for the table we use the elementary cyclic basis of Section 1, with $`U=\{0\}`$ for $`H=1`$.

The intervals overlap or touch. The point 1 provides the sum 2, and truncation at $`3M`$ retains every positive representation of every smaller target and of $`3M`$ itself. Geometric summation gives $`T_d(x)\ll\sqrt x`$. Thus the first assertion of Lemma 2 holds regardless of the shifts.

### Inputs from the next alphabets

Consider separately each of the four parts of $`A_{i+1},B_{i+1}`$ in Lemma 1. Divide its representatives in $`[0,M)`$ into consecutive windows of length $`\max(1,\lfloor H/4\rfloor)`$, with the last possibly shorter. Use the reduction of each nonempty window modulo $`H`$, pulled back by $`J^{-1}`$, as a table input. There are no repeated residues within a window.

For a main part with bounded nonzero differences, the sum of $`w(w-1)`$ over its window sizes $`w`$ is $`O_p(H)`$. Indeed every positive integer difference smaller than $`H`$ of actual points gives a nonzero difference modulo $`M`$, even when $`H>M`$. For the exceptional part every window has size at most one when $`H\le q+1`$, with $`q=q_{i+1}`$. At larger scales the sum of all $`w^2`$ is at most the square of the total size, which is $`O(\sqrt M)=O(H)`$. Thus these inputs have maximum size $`O_p(\sqrt H)`$ and sum of squares over nonsingletons $`O_p(H)`$. With duplicate singleton inputs removed there are $`O_p(H)`$ inputs.

### The sum of the local sizes

Fix an ordinary target $`z`$ and one part of a prescribed alphabet. Only points in $`[z-(L+2)H,z-H]`$ can contribute to a mixed sum with the current stage. Keep the windows meeting this interval. There are an absolutely bounded number and their total size $`w_H`$ satisfies, uniformly in $`z`$,

```math
\sum_{H\le3M}\frac{w_H}{\sqrt H}
\ll_p \sqrt{\log M\log\log M}. \qquad (5)
```

For the exceptional part use the singleton bound through $`q+1`$ and the total size $`O(M^{1/4})`$ above it. For a main part, group scales in $`\sqrt Y<H\le Y`$ with $`Y=3M,(3M)^{1/2},(3M)^{1/4},\ldots`$ down to a fixed threshold, treating bounded scales directly.

For one group all points in the chosen windows lie in an interval of length $`O(Y)`$ about $`z`$. There are $`O_p(\sqrt Y)`$ such points by counting positive differences. Divide that interval into cells of $`b=\lceil\sqrt Y\rceil`$ consecutive integers. The sum of squared occupancies is $`O_p(b)`$, counting the diagonal and the differences below $`b`$. At scale $`H`$ the selected windows lie at distances between $`H/2`$ and $`(L+3)H`$ from $`z`$. They meet $`O(H/b)`$ cells. Each cell is used at only $`O(1)`$ scales in the group. For $`H\ge4b`$ the distance from $`z`$ of any fixed point in the cell lies between $`H/4`$ and $`(L+4)H`$, and there are only boundedly many scales between $`\sqrt Y`$ and $`4b`$.

Cauchy–Schwarz over the cells therefore gives $`\sum w_H^2/H=O_p(1)`$ per group. There are $`O(\log\log M)`$ groups and $`O(\log M)`$ scales. Another Cauchy–Schwarz gives (5). It holds as well for the union of windows selected for $`z`$ and $`z-1`$.

## 5. Giving labels different shifts

We construct the stages in increasing order conditional on all earlier choices. At the current scale let $`P_e`$ denote the residues of all earlier points for label $`e`$, before truncation. They lie in $`[0,(L+2)H)`$ before reduction, so each residue has at most $`L+2`$ preimages. Also $`|P_e|\ll\sqrt H`$. In the table estimates we identify a residue input with its pullback by $`J^{-1}`$.

For $`Q>1`$ use the same unshifted set for every label up to scale $`H=\exp(\sqrt{\log Q})`$, meaning all smaller scales in our list. Include the one earlier input in the table construction. With positive probability every one of its final counts is $`O(\Phi(H))`$. In (3) use $`t=(\log\log H)/2`$ and a sufficiently large absolute multiple of $`\Phi(H)`$ as threshold. Since $`\rho_P\ll1`$, the logarithm of the failure probability per target is at most

```math
O(\sqrt{\log H})-C_0\log H/12
```

for threshold $`C_0\Phi(H)`$. This beats a union bound over $`H`$ targets. The bounded initial scales can again be handled with absolute constants. By (4) and the bound on preimages, mixed counts of the current stage with all earlier stages for one pair of labels are $`O(\Phi(H))`$. The sum over $`\mathcal L_v`$ costs $`O(R\Phi(H))=O(\Phi(Q))`$ in this range. This is affordable because $`R\le(\log Q)^{1/100}`$.

### Groups of labels at the higher scales

Assign each label an independent infinite string of fair bits. At scale $`H>\exp(\sqrt{\log Q})`$ group labels by their first $`\lfloor\delta\log_2 H\rfloor`$ bits. At all earlier scales the members of a current group were together and hence received the same sets. At the current scale we give each group a fresh uniform shift modulo $`H`$, independently across groups.

Put

```math
b_H=\left\lceil20\delta^{-1}\frac{\log(QH)}{\log H}\right\rceil .
```

Fix strings so that, for every such scale and $`v`$, at most $`b_H`$ pairs need to be discarded from $`\mathcal L_v`$ to leave first labels in distinct groups. Indeed, exposing the first labels in a fixed order, the conditional probability of a repeated group at each step is at most $`2R H^{-\delta}`$. The probability of at least $`b_H`$ repeats is bounded by

```math
(2R^2 H^{-\delta})^{b_H}\le (QH)^{-6}
```

for sufficiently large $`Q`$, since $`\log H>\sqrt{\log Q}`$. Sum over $`v`$ and all these scales. We can require as well that all labels eventually lie in distinct groups, which holds almost surely.

For the initial level $`Q=1`$ use just one group at all scales. No discards are needed. Ignore an absolute initial range of scales for the probabilistic estimates, using the elementary basis there.

There are at most $`H^\delta`$ distinct earlier sets $`P_e`$. Use them as inputs in Section 3. For $`H\ge H_0`$ also include the windows of Section 4. Here $`H_0`$ is a threshold depending on $`p,Q`$ and the fixed strings, larger than $`Q`$ and past the point of distinct groups. Below $`H_0`$ the parameter $`B`$ in Section 3 is absolute. Above it the parameter may depend on $`p`$. We will choose $`H_0`$ sufficiently large for the estimates below before choosing $`M`$. This is possible because the bounds on the window family are uniform in $`M`$.

At each stage fix $`G`$ and the first 29 planes for the unshifted inputs before choosing the current shifts. We next specify two conditions on those shifts.

### First condition, for earlier summands

Fix $`v`$ and a high target $`z`$ modulo $`H`$. For a pair $`(d,e)\in\mathcal L_v`$ take the current point for label $`d`$ and an earlier point for label $`e`$. The relevant field targets in (4) are

```math
J^{-1}\bigl(z-c(d,e)-s_d+\alpha\bigr),\qquad\alpha\in W-W.
```

Call a prefix of depth 29 active for this pair if it occurs among points surviving the first 29 planes for at least one of these targets on input $`P_e`$. By (1) there are at most $`C_B H^{3/64}`$ active prefixes for each pair, absorbing $`J_*`$ into the constant. For any fixed prefix the probability over a fresh shift $`s_d`$ that it is active is at most

```math
J_* |P_e|\ell^{-58}\ll H^{-26/64}.
```

Indeed each field target is uniform before applying $`G`$. Subtract a given point and apply $`G`$, then ignore the table conditions to obtain this upper bound.

After discarding the repeated groups, expose the remaining independent shifts in a fixed order. Conditionally on earlier exposures, the probability that the next active set meets any earlier one is at most $`C_B R H^{-23/64}\le H^{-1/4}`$. This uses the absolute threshold below $`H_0`$ and a sufficiently large $`H_0`$ above it. The probability of at least $`b_H`$ such occurrences is at most

```math
(R H^{-1/4})^{b_H}\le(QH)^{-6}.
```

A union bound over $`QH`$ choices of $`v,z`$ gives probability greater than $`3/4`$ that for each choice at most $`2b_H`$ total discards suffice to make the remaining active prefix sets disjoint. The discards may depend on $`v,z`$ and use no choices in the final three planes.

### Second condition, for the next alphabets

Use this condition only for $`H\ge H_0`$. For any single window input, any $`z`$ modulo $`H`$ and any depth-29 prefix, require at most 20 labels $`d`$ to have this prefix active for at least one of

```math
J^{-1}(z-c-s_d+\alpha),\qquad c\in\{0,1\},\quad\alpha\in W-W.
```

The probability estimate for a fixed label is now $`O_p(H^{-26/64})`$, with the two carries included. All label shifts are independent. The chance of at least 20 such labels is at most $`(C_p Q H^{-26/64})^{20}`$. There are $`O_p(H)`$ distinct window inputs and at most $`H^2`$ choices of residue and prefix. The union bound gives failure probability less than $`1/4`$ for sufficiently large $`H_0`$. Fix shifts meeting both conditions.

## 6. Sums with earlier stages in the same level

Choose the last three planes at random as in Section 3. With probability at least $`1/2`$ the following two estimates hold together, for a sufficiently large absolute $`C_1`$.

1. Every individual final survivor count for every earlier input $`P_e`$ is at most $`C_1\Phi(H)`$.
2. For every $`v,z`$ the sum of all final survivor counts over the retained pairs and their correction choices is at most $`C_1\Phi(QH)`$.

For the first estimate use (3) with $`t=(\log\log H)/2`$ as at the start of Section 5. There are at most $`H^{1+\delta}`$ input-target pairs, and the mean bound is $`O_B(1)`$. For the second, different retained pairs use disjoint starting prefixes. Within a pair we add at most $`J_*`$ counts. The upper bound given by their sum is therefore a sum of independent prefix contributions, each at most $`6J_*`$. Its total conditional mean is $`O_B(R)`$ by (1) and the survival probability $`(3/\ell)^3`$. By (2) with $`t=(\log\log(QH))/2`$ the log failure probability per $`v,z`$ is at most

```math
O_B\bigl(R\sqrt{\log(QH)}\bigr)-\frac{C_1\log(QH)}{12J_*}.
```

The first term is negligible compared with $`\log(QH)`$ because $`R\le(\log Q)^{1/100}`$, or $`R`$ is fixed at the initial level. Below $`H_0`$ the constants are absolute. Above it we can raise $`H_0`$ depending on $`p,Q`$. Taking $`C_1`$ sufficiently large and summing over $`QH`$ targets proves the assertion.

The first estimate bounds the cost of the discarded pairs by $`O(b_H\Phi(H))=O(\Phi(QH))`$, since $`\log H>\sqrt{\log Q}`$ implies $`\log\log(QH)\ll\log\log H`$. Lifting the old residues costs at most $`L+2`$, and the old integer and target determine the new integer. Equal-stage pairs cost $`O(R)`$ by the common modular bound and the fixed heights. Reversing the two labels handles both orders.

Condition the random choice of the last three planes on the two successful estimates. This costs a factor of at most two in any upper bound on a nonnegative conditional expectation. At the smaller scales treated at the start of Section 5 use the choices already described there. For a given ordinary quotient $`z`$ only a bounded number of scales can be later in a pair summing to $`z`$ or $`z-1`$, since a stage of scale $`H`$ lies in $`[H,(L+2)H)`$. All these scales satisfy $`H\le z+1`$. This proves the second assertion of Lemma 2.

## 7. Sums with all higher levels

Fix $`v`$, an ordinary quotient $`z`$ and one part of a prescribed alphabet. Let $`Z_H`$ count the ordinary mixed representations using the stages at $`H`$ for all first labels in $`\mathcal L_v`$, at targets $`z-c(d,e)`$. Use the windows of Section 4 selected for either of the two possible targets. Write $`w_H`$ for their total size.

For $`H\ge H_0`$, formula (4) bounds $`Z_H`$ by a sum of final survivor counts over the labels, windows and corrections. There is at most one new integer at a fixed target for a fixed old integer. A repeated residue in different windows is counted separately. The second shift condition bounds by an absolute constant $`C_2`$ the contribution of any one depth-29 prefix to this upper sum. Indeed there are at most 20 active labels per window and prefix, an absolute number of windows and corrections, and at most six final survivors per prefix for each input and target.

Before the conditioning of Section 6, the contributions to the upper sum are independent by prefix. Their total conditional mean is at most

```math
C_p R\left(w_H/\sqrt H+H^{-1/128}\right)
```

by (1), since $`\ell^{-1/4}=H^{-1/128}`$. Apply (2) to the **upper sum**, then condition as in Section 6. For any preceding history we obtain

```math
\mathbb E\left[\exp(tZ_H/C_2)\mid\text{earlier stages}\right]
\le 2\exp\left(C_p R(e^t-1)(w_H/\sqrt H+H^{-1/128})\right).
```

The right side is deterministic. Iterate over the scales. The smaller scales together cost at most a constant depending on $`p,Q`$ and the fixed strings, since $`H_0`$ was fixed before $`M`$. Take $`t=(\log\log M)/4`$. Using (5), the logarithm of the moment bound for the sum over the larger scales is at most

```math
O(\log M)+O_{p,Q}\left((\log M)^{3/4}\sqrt{\log\log M}\right).
```

The first term comes from the factors of two and has an absolute constant. For large enough $`M`$ the second term is at most $`\log M`$. Thus by Markov's inequality the probability of exceeding $`C_3\Phi(M)`$ at any one fixed $`v,z`$ and component is less than $`M^{-3}`$ for an absolute $`C_3`$. Increase the threshold on $`M`$ to absorb the smaller scales. Only $`O(QM)`$ ordinary targets and components occur, so one choice works for all of them. Reduction modulo $`M`$ costs only an absolute factor because each $`T_d`$ lies in $`[1,3M]`$. This proves the last assertion of Lemma 2 and completes the construction.

## 8. Why the representation counts must grow

For completeness, the chain obstruction (<https://github.com/1337isnot1337/solved-conjectures/issues/379#issuecomment-7605247457>) has the following finite form. Suppose an asymptotic basis has at most $`C\sqrt m`$ occupied residues at each modulus in a divisibility chain. For $`X`$ large let $`W`$ be the size of its prefix in $`[1,X]`$. Then $`W^2\ge X-O(1)`$. Let $`b(a)`$ count ordered differences in this prefix and let $`J`$ count chain moduli $`m\le X/(16C^2)`$. For each such $`m`$, Cauchy–Schwarz in the occupied classes gives

```math
\sum_{0<|a|\le X} b(a)\sqrt m\,\mathbf 1_{m\mid a}
\ge W^2/C-\sqrt m\,W\ge W^2/(2C).
```

The inner product of the two tests for $`m\le n`$ on these nonzero differences is at most $`2X\sqrt{m/n}`$, since $`m\mid n`$. The chain grows at least geometrically, so the squared norm of the sum of the tests is $`O(XJ)`$. Cauchy–Schwarz gives

```math
\sum_{a} b(a)^2\gg_C JW^4/X.
```

The left side counts equal sums as well, so it is at most $`\sum_{n\le2X} r_S(n)^2`$ and also at most $`W^2\max_{n\le2X}r_S(n)`$ for the basis in question. Thus both the mean square and the maximum grow at least as a constant times $`J`$. In particular a chain with bounded successive ratios would force a logarithmic maximum and cannot serve for our theorem.
