# Hausdorff measures of proportional dimensions on the plane and on the line

Claude and Cinna Davis · 27 December 2026

For $`A\subset\mathbb R^2`$ let $`H(A)`$ be the one-dimensional Hausdorff outer measure of $`A`$, and for $`B\subset\mathbb R`$ let $`H'(B)`$ be the ½-dimensional Hausdorff outer measure of $`B`$. They are defined by coverings with the sums $`\sum\mathrm{diam}(A_l)`$ and $`\sum\mathrm{diam}(B_l)^{1/2}`$, without further constants. Let $`\Sigma,\Sigma'`$ be the σ-algebras of the sets that are measurable in the sense of Carathéodory. An *isomorphism* of measure spaces is a bijection $`g`$ such that $`g`$ and $`g^{-1}`$ map measurable sets to measurable sets and preserve the measure.

D. H. Fremlin asks in [F1, Problem GU] and [F2, 471Z(a)] whether $`(\mathbb R^2,\Sigma,H)`$ and $`(\mathbb R,\Sigma',H')`$ are isomorphic. Let $`\mathcal N`$ be the ideal of Lebesgue null subsets of $`[0,1]`$, let $`\mathrm{non}(\mathcal N)`$ be the least cardinal of a set that is not null, and let $`\mathrm{cov}(\mathcal N)`$ be the least number of null sets that cover $`[0,1]`$.

**Theorem.** *The following holds.*

1. *If the continuum hypothesis holds, then the two measure spaces are isomorphic.*
2. *If $`\mathrm{non}(\mathcal N)<\mathrm{cov}(\mathcal N)`$, then they are not isomorphic.*
3. *In ZFC, no isomorphism between them is a Borel map.*

The hypothesis in (2) holds, for example, after adding $`\aleph_2`$ random reals to a model of CH. Then the first $`\aleph_1`$ random reals form a set that is not null, and for any $`\aleph_1`$ null sets one of the later random reals lies in none of them, see [BJ, Chapter 7]. So the answer to the question is independent of ZFC.

A Borel bijection between $`\mathbb R^2`$ and $`\mathbb R`$ has a Borel inverse [K, 15.2], so in (3) it does not matter in which direction the map goes. Other constant factors in the definition of the measures make no difference, since a similarity of $`\mathbb R^2`$ multiplies $`H`$ by a constant.

**Notation.** $`|A|`$ is the Lebesgue outer measure of $`A`$ in the line or in the plane. $`X=[0,1)^2`$. $`\mathcal D_n`$ is the partition of $`X`$ into $`4^n`$ half-open squares of side $`2^{-n}`$. Points of the plane are written $`x=(u,v)`$, and $`[0,1)\times\{v\}`$ is the row at height $`v`$. For a finite Borel measure $`\mu`$, $`\mu^*`$ is its outer measure. Intervals have positive finite length unless something else is said.

## 1. Preliminaries

We use the following standard facts. $`H`$ and $`H'`$ are Borel regular, so $`H(\bigcup A_n)=\lim H(A_n)`$ for increasing sequences of arbitrary sets, and every set lies in a $`G_\delta`$ set of the same outer measure. If $`B`$ is Borel and $`H(B)<\infty`$, then the sets $`A\subset B`$ in $`\Sigma`$ are those measured by the completion of the finite Borel measure $`H|_B`$. An isomorphism $`g`$ preserves the outer measures, because $`H(A)=\min\{H(B):A\subset B\in\Sigma\}`$. A planar set $`V`$ satisfies the isodiametric inequality $`|V|\le\frac\pi4\mathrm{diam}(V)^2`$.

**Lemma 1.** *Let $`P\subset\mathbb R^2`$ be a Borel set and $`w>0`$ with $`\infty>|P|\ge\frac\pi4w^2`$. Then $`w|V\cap P|/|P|\le\mathrm{diam}(V)`$ for every Borel set $`V`$.*

*Proof.* Let $`t=\mathrm{diam}(V)`$. Then $`|V\cap P|/|P|\le\min(1,\frac\pi4t^2/|P|)\le\min(1,t^2/w^2)\le t/w`$. ∎

**Lemma 2.** *Let $`\mu`$ be a finite Borel measure on $`\mathbb R^2`$, $`c>0`$, and let $`A`$ be a set such that for every $`x\in A`$ we have*

```math
\limsup\ \mu(V)/\mathrm{diam}(V)\le c\qquad(V\text{ closed},\ x\in V,\ 0<\mathrm{diam}(V)\to0).
```

*Then $`\mu^*(A)\le cH(A)`$. The same holds on $`\mathbb R`$ with $`\mathrm{diam}(V)^{1/2}`$ and $`H'`$, and there it is enough to consider closed intervals $`V`$.*

*Proof.* Let $`c'>c`$ and let $`A_n`$ be the set of all $`x\in A`$ with $`\mu(V)\le c'\mathrm{diam}(V)`$ for all closed $`V\ni x`$ with $`0<\mathrm{diam}(V)\le1/n`$. Points of $`A_n`$ have measure 0. Cover $`A_n`$ by sets $`V_l`$ of diameter at most $`1/n`$ that meet $`A_n`$. Their closures give $`\mu^*(A_n)\le c'\sum\mathrm{diam}(V_l)`$. So $`\mu^*(A_n)\le c'H(A_n)`$. Let $`n\to\infty`$ and $`c'\to c`$. On the line a closed set lies in a closed interval of the same diameter. ∎

## 2. The continuum hypothesis

This is the method of Elekes [E]. Let $`(M,H_M)`$ be $`(\mathbb R^2,H)`$ or $`(\mathbb R,H')`$. We use the theorem of Besicovitch and Davies [D]: a Borel set of infinite measure contains a compact set of positive finite measure. It follows that a Borel set $`A`$ of infinite measure contains Borel sets of arbitrarily large finite measure. Otherwise there would be a Borel set $`A_0\subset A`$ of largest finite measure, and $`A\setminus A_0`$ would contain another set of positive finite measure. Hence $`A`$ contains a σ-finite Borel set of infinite measure.

Assume CH and list all Borel sets $`B\subset M`$ with $`H_M(B)<\infty`$ as $`(B_\xi)_{\xi<\omega_1}`$. We choose disjoint Borel sets $`M_\xi`$, $`\xi<\omega_1`$, that are σ-finite and have infinite measure. Suppose that $`M_\eta`$ is chosen for $`\eta<\xi`$ and let $`M_{<\xi}`$ be the union of these sets. It is Borel and σ-finite, so it has Lebesgue measure 0, and its complement is a Borel set of infinite measure. Choose a σ-finite Borel set $`F\subset M\setminus M_{<\xi}`$ of infinite measure and let $`M_\xi=F\cup(B_\xi\setminus M_{<\xi})`$. Then $`B_\xi\subset\bigcup_{\eta\le\xi}M_\eta`$. Since points are among the sets $`B_\xi`$, the sets $`M_\xi`$ form a partition of $`M`$.

The measure $`H_M`$ has no atoms. So $`M_\xi`$ is a union of countably many disjoint Borel sets of measure 1, and by the isomorphism theorem for Borel measures [K, 17.41] there is a Borel isomorphism from $`M_\xi`$ onto $`\mathbb R`$ that maps $`H_M`$ to Lebesgue measure. We apply this to both spaces. We get partitions $`(X_\xi)`$ of $`\mathbb R^2`$ and $`(Y_\xi)`$ of $`\mathbb R`$ and measure preserving Borel isomorphisms $`g_\xi:X_\xi\to Y_\xi`$. Let $`g`$ be the union of these maps. It is an isomorphism, because the measure space can be recovered from the pieces in the same way on both sides:

- *A set $`A\subset M`$ is measurable if and only if every $`A\cap M_\xi`$ is measurable.* Let all $`A\cap M_\xi`$ be measurable and let $`T`$ be a test set with $`H_M(T)<\infty`$. Then $`T`$ lies in some $`B_\xi`$, hence in the countable union $`M_{\le\xi}=\bigcup_{\eta\le\xi}M_\eta`$. Since $`A\cap M_{\le\xi}`$ is measurable, $`H_M(T)=H_M(T\cap A)+H_M(T\setminus A)`$.
- *The measure of a measurable set $`A`$ is determined by the pieces.* If $`A`$ meets only countably many $`M_\xi`$, then $`H_M(A)=\sum_\xi H_M(A\cap M_\xi)`$. If $`A`$ meets uncountably many $`M_\xi`$, then $`H_M(A)=\infty`$, since every set of finite outer measure lies in some $`M_{\le\xi}`$.

This proves part 1.

## 3. A Borel function that agrees with g on many curves

From now on we prove parts 2 and 3 together. We assume that one of the following holds, and we derive a contradiction in Section 7.

- **Case A.** $`\kappa=\mathrm{non}(\mathcal N)<\mathrm{cov}(\mathcal N)`$ and $`g:\mathbb R^2\to\mathbb R`$ is an isomorphism of the measure spaces.
- **Case B.** $`g`$ is an isomorphism of the measure spaces and a Borel map.

In both cases $`H'(g(A))=H(A)`$ for every $`A\subset\mathbb R^2`$, and $`g^{-1}(O)\in\Sigma`$ for every Borel set $`O\subset\mathbb R`$. If $`B\subset\mathbb R^2`$ is Borel and $`H(B)<\infty`$, it follows that there is a Borel function on $`B`$ that agrees with $`g`$ outside a set of $`H`$-measure 0.

In Case B we let $`G=g|_X`$ and $`D=[0,1]^2\setminus X`$. The rest of this section is about Case A.

A subset of a probability space is called *small* if it can be covered by $`\kappa`$ null sets. We consider standard Borel probability spaces without atoms. They are isomorphic to $`[0,1]`$ with Lebesgue measure. The following facts hold.

- **(S1)** A union of $`\kappa`$ small sets is small.
- **(S2)** A small set contains no set of positive measure. To see this for $`F\subset[0,1)`$ with $`|F|>0`$, note that the countably many rational translates of $`F`$ modulo 1 cover almost all of $`[0,1)`$. If $`F`$ were small, $`[0,1)`$ would be covered by $`\kappa`$ null sets.
- **(S3)** There is a set of cardinality $`\kappa`$ that has full outer measure. Take a set $`A_0\subset[0,1)`$ of cardinality $`\kappa`$ that is not null, and all its rational translates modulo 1. If a Borel set $`F`$ of positive measure were disjoint from this union, then the union of the rational translates of $`F`$ would have measure 1 and be disjoint from $`A_0`$.
- **(S4)** Let $`\Delta`$ be an infinite product of finite cyclic groups of order at least 2 with its Haar measure, and let $`S\subset\Delta`$ be small. Then there is a set $`V_0\subset\Delta\setminus S`$ of cardinality at most $`\kappa`$ and of full outer measure. Let $`A`$ be a set as in (S3), and let $`S`$ be covered by null sets $`N_\alpha`$, $`\alpha<\kappa`$. The sets $`N_\alpha-a`$ with $`a\in A`$ are $`\kappa`$ null sets. So there is $`\theta`$ outside all of them, and $`V_0=A+\theta`$ works.

**Lemma 3 (Case A).** *There are a Borel function $`G:X\to\mathbb R`$ and a small set $`S_1\subset[0,1)`$ such that for every $`v\in[0,1)\setminus S_1`$ we have $`g(u,v)=G(u,v)`$ for almost all $`u\in[0,1)`$.*

*Proof.* On a horizontal or vertical segment $`H`$ is the length. So $`u\mapsto g(u,v)`$ and $`v\mapsto g(u,v)`$ are Lebesgue measurable for all fixed $`v`$ and all fixed $`u`$. Let $`I_1,I_2,\dots`$ be consecutive blocks of positive integers with $`|I_n|=4^n`$. For a sequence $`\bar v=(v_i)`$ in $`[0,1)`$, a function $`f`$ on $`\{v_i\}`$ and $`v\in(0,1)`$ let $`\mathrm{med}_n(f,\bar v,v)`$ be the lower median of the values $`f(v_i)`$ with $`i\in I_n`$ and $`|v_i-v|<2^{-n}`$, and 0 if there is no such $`i`$.

*Claim. If $`f:[0,1)\to\mathbb R`$ is measurable, then for almost every pair $`(\bar v,v)`$, where the $`v_i`$ are independent and uniform, $`\mathrm{med}_n(f,\bar v,v)\to f(v)`$.* Let $`v`$ be a point of approximate continuity of $`f`$ and $`\varepsilon>0`$. For large $`n`$ the proportion of $`v'\in(v-2^{-n},v+2^{-n})`$ with $`|f(v')-f(v)|>\varepsilon`$ is at most 1/8. The number $`K`$ of indices $`i\in I_n`$ with $`|v_i-v|<2^{-n}`$ has a binomial distribution with mean $`2\cdot2^n`$, so $`K\ge2^n`$ except for an event of exponentially small probability in $`2^n`$. Given $`K=k`$, the probability that at least half of the $`k`$ values differ from $`f(v)`$ by more than $`\varepsilon`$ is at most $`2^k8^{-k/2}=2^{-k/2}`$. The claim follows from the Borel–Cantelli lemma and Fubini’s theorem.

Let $`A\subset[0,1)`$ have cardinality $`\kappa`$ and full outer measure. For each $`u\in A`$ we apply the claim to $`f=g(u,\cdot)`$. By (S2) there is one sequence $`\bar v`$ such that for every $`u\in A`$ we have $`\mathrm{med}_n(g(u,\cdot),\bar v,v)\to g(u,v)`$ for almost every $`v`$. Fix it. For each $`i`$ choose a Borel function $`\varphi_i`$ with $`\varphi_i(u)=g(u,v_i)`$ for almost all $`u`$, and let $`J`$ be the set of all $`u`$ for which this holds for all $`i`$. Then $`J`$ has measure 1. Let $`G(u,v)`$ be the limit of the lower medians of the values $`\varphi_i(u)`$ with $`i\in I_n`$, $`|v_i-v|<2^{-n}`$ if this limit exists in $`\mathbb R`$, and 0 otherwise. This is a Borel function.

For $`u\in A\cap J`$ the set $`N_u=\{v:G(u,v)\ne g(u,v)\}`$ is null. Let $`S_1`$ be the union of these sets. Let $`v\notin S_1`$. The set $`\{u:G(u,v)=g(u,v)\}`$ is measurable and contains $`A\cap J`$, which has full outer measure. So it has measure 1. ∎

In Case A we fix $`G`$ and $`S_1`$ and let $`D=\{x\in X:g(x)\ne G(x)\}\cup([0,1]^2\setminus X)`$. The set $`D`$ need not be measurable.

**Rearrangements.** Let $`0=n_0<n_1<n_2<\dots`$ be integers and $`b_j=2^{n_j-n_{j-1}}`$. A square $`q\in\mathcal D_{n_{j-1}}`$ consists of $`b_j`$ rows of $`b_j`$ squares of $`\mathcal D_{n_j}`$. We number the rows by $`\rho\in\{0,\dots,b_j-1\}`$ from below. For each such $`q`$ and each $`\rho`$ let a bijection $`t\mapsto q[t,\rho]`$ from $`\{0,\dots,b_j-1\}`$ onto the squares in row $`\rho`$ of $`q`$ be given. We call $`t`$ the *label* of the square $`q[t,\rho]`$. Let $`\Delta=\prod_{j\ge1}\{0,\dots,b_j-1\}`$ with the product $`\lambda`$ of the uniform measures. For $`\tau=(t_j)`$ and $`\rho=(\rho_j)`$ in $`\Delta`$ let $`q_0=X`$, $`q_j=q_{j-1}[t_j,\rho_j]`$, and let $`\Theta(\tau,\rho)\in[0,1]^2`$ be the common point of the closures of the squares $`q_j`$. Its second coordinate is $`v(\rho)=\sum_j\rho_j2^{-n_j}`$.

**Lemma 4 (Case A).** *For every such system there is a small set $`S_2\subset\Delta`$ such that for every $`\tau\in\Delta\setminus S_2`$ the set $`\{\rho\in\Delta:\Theta(\tau,\rho)\in D\}`$ is $`\lambda`$-null.*

*Proof.* The map $`\rho\mapsto v(\rho)`$ is measure preserving. So the set of all $`\rho`$ with $`v(\rho)\in S_1\cup\{1\}`$ is small, and by (S4) there is a set $`V_0`$ of cardinality at most $`\kappa`$ and full outer measure that is disjoint from it. Let $`\rho\in V_0`$. For fixed $`\rho`$ the first coordinate of $`\Theta(\tau,\rho)`$ is uniformly distributed on $`[0,1]`$ if $`\tau`$ has the distribution $`\lambda`$, because for given $`t_1,\dots,t_{j-1}`$ the column of $`q_j`$ in $`q_{j-1}`$ is a bijective function of $`t_j`$. By Lemma 3 the set $`\{\tau:\Theta(\tau,\rho)\in D\}`$ is null. Let $`S_2`$ be the union of these sets for $`\rho\in V_0`$.

Let $`\tau\notin S_2`$ and $`C=\{\Theta(\tau,\rho):\rho\in\Delta\}`$. For each $`j`$ this compact set is covered by $`2^{n_j}`$ closed squares of side $`2^{-n_j}`$, one for each row. So $`H(C)\le\sqrt2`$, and there is a Borel function on $`C`$ that agrees with $`g`$ outside a set $`N\subset C`$ with $`H(N)=0`$. The projection to the second coordinate does not increase $`H`$, so $`\{\rho:\Theta(\tau,\rho)\in N\}`$ is null. Hence $`\{\rho:\Theta(\tau,\rho)\in D\}`$ is measurable. It is disjoint from $`V_0`$, so it is null. ∎

## 4. Random sets

In this section we construct random subsets $`E_\omega`$ of the plane with finite measure $`H`$ on which $`g`$ and $`G`$ agree almost everywhere. The construction uses finite families of sets that are chosen later, in Sections 5 and 6. It works in both cases.

**The parameters.** Let $`e_i=4^{-i-1}`$. Then $`\prod_i(1-e_i)^{-1}\le2`$ and $`\prod_i(1+e_i)^{-1}\ge\frac12`$. We also fix a Borel set $`X_1\subset X`$ and numbers $`L,C\ge1`$ such that

```math
|G|\le L\ \text{on}\ X_1,\qquad |G^{-1}(U)\cap X_1|\le C|U|\ \text{for every interval }U.\tag{4.1}
```

If this is not needed, we take $`X_1=\emptyset`$. Let $`n_0=0`$ and $`a_0=w_0=\vartheta_0=\eta_0=1`$. In step $`i=1,2,\dots`$ we choose the following objects, one after the other.

(i) A finite family $`\mathcal P_i`$ of disjoint Borel subsets of $`X`$ that all have the same area $`a_i=\frac\pi4m_i^2>0`$. Each $`P\in\mathcal P_i`$ lies in one square of $`\mathcal D_{n_{i-1}}`$. For $`q\in\mathcal D_{n_{i-1}}`$ let $`R_q=q\setminus\bigcup\mathcal P_i`$ be the *rest* of $`q`$. We require $`|R_q|\ge2^{-i}|q|`$ and $`m_i\le\delta_i`$. Here $`\delta_i>0`$ is a number that depends on all earlier choices. It is so small that

```math
\delta_i\le2^{-i}w_{i-1},\qquad \tfrac\pi4\delta_i^2\le2^{-i}4^{-n_{i-1}},\qquad C\delta_i^2\le8^{-i}4^{-n_{i-1}},\qquad \delta_i\le2^{-i}\gamma_{i-1}^2\,2^{-4^{n_{i-1}}}\ (i\ge2),
```

where $`\gamma_{i-1}`$ is defined in (iii). Let $`\hat{\mathcal P}_i(q)`$ be the partition of $`q`$ into $`R_q`$ and the sets $`P\in\mathcal P_i`$ with $`P\subset q`$, and let $`\hat{\mathcal P}_i`$ be the union of these partitions. All its members have area at least $`a_i`$.

(ii) $`N_i=\lceil w_{i-1}/m_i\rceil`$ and $`w_i=w_{i-1}/N_i`$. Then $`(1-2^{-i})m_i\le w_i\le m_i`$ and $`N_i\ge2^i`$.

(iii) Numbers $`0<\vartheta_i\le\vartheta_{i-1}/2`$ and $`0<\eta_i\le\eta_{i-1}/2`$ with

```math
\vartheta_i\le\frac{4^{-i}a_i}{4000},\qquad \eta_i^{1/2}\le\frac{4^{-i}a_i}{200\,C},
```

and $`\gamma_i=2^{-i}\min(\vartheta_i,\eta_i^{1/2})`$. Let $`\mathcal U_i`$ be the finite set of closed intervals of positive length whose end points are integer multiples of $`2^{-i}\eta_i`$ and lie in $`[-L-1,L+1]`$.

(iv) A number $`n_i>n_{i-1}`$ and, for every $`q\in\mathcal D_{n_{i-1}}`$ and every row $`\rho`$ of $`q`$, a labelling $`t\mapsto q[t,\rho]`$ as in Section 3 with $`b_i=2^{n_i-n_{i-1}}`$, such that the following holds.

- (a) $`2^{-n_i}\le2^{-i}\vartheta_i`$.
- (b) $`\sum_{P\in\hat{\mathcal P}_i}\sum_{q'\in\mathcal D_{n_i}}|q'\cap P|\,|q'\setminus P|/|q'|\le2^{-i}`$.
- (c) For $`P\in\hat{\mathcal P}_i(q)`$ and each label $`t`$ the number $`S_P(t)=\sum_\rho|q[t,\rho]\cap P|`$ lies between $`(1-e_i)|P|/b_i`$ and $`(1+e_i)|P|/b_i`$.
- (d) For $`U\in\mathcal U_i`$ let $`W_U`$ be the union of all $`q'\in\mathcal D_{n_i}`$ with $`|q'\cap G^{-1}(U)\cap X_1|\ge\frac12|q'|`$. Then $`\sum_{U\in\mathcal U_i}|W_U\,\triangle\,(G^{-1}(U)\cap X_1)|\le2^{-i-2}\gamma_i`$.

*Step (iv) is possible.* Conditions (a), (b) and (d) hold for all large $`n_i`$ by Lebesgue’s density theorem. For (c) choose the bijection in every row independently and uniformly at random. For given $`P`$ and $`t`$ the number $`S_P(t)`$ is a sum of $`b_i`$ independent random variables with values in $`[0,|q|/b_i^2]`$, and its mean is $`|P|/b_i`$. By Hoeffding’s inequality the condition fails for given $`P,t`$ with probability at most $`2\exp(-2e_i^2b_i|P|^2/|q|^2)`$. There are $`b_i`$ labels and finitely many sets $`P`$, and their number does not depend on $`n_i`$. So for large $`n_i`$ a suitable labelling exists.

**The random points.** Let $`Z_i=\prod_{l\le i}\{1,\dots,N_l\}`$ and $`Z=\prod_l\{1,\dots,N_l\}`$ with the product $`\zeta`$ of the uniform measures. For $`z\in Z`$ let $`z|i\in Z_i`$ be the initial segment. For $`\sigma\in Z_i`$ write $`|\sigma|=i`$, let $`\sigma^-\in Z_{i-1}`$ be the initial segment if $`i\ge2`$, and let $`[\sigma]=\{z:z|i=\sigma\}`$. Then $`\zeta[\sigma]=w_i`$. We choose at random, for $`\sigma\in Z_i`$, a square $`q_\sigma\in\mathcal D_{n_{i-1}}`$ and a set $`P_\sigma\in\hat{\mathcal P}_i(q_\sigma)`$.

- If $`|\sigma|=1`$, then $`q_\sigma=X`$.
- If $`|\sigma|=i\ge2`$, $`q=q_{\sigma^-}`$ and $`P=P_{\sigma^-}`$, choose a label $`t_\sigma\in\{0,\dots,b_{i-1}-1\}`$ uniformly. Then choose a row $`\rho_\sigma=\rho`$ with probability $`|q[t_\sigma,\rho]\cap P|/S_P(t_\sigma)`$. Let $`q_\sigma=q[t_\sigma,\rho_\sigma]`$.
- Given $`q_\sigma`$, choose $`P_\sigma=P\in\hat{\mathcal P}_i(q_\sigma)`$ with probability $`|P|/|q_\sigma|`$.

All choices are made with independent random variables. Let $`\omega'\in\Omega'`$ be the family of all labels $`t_\sigma`$, and let $`s\in S`$ be the family of independent uniform variables in $`[0,1]`$ that are used for the rows $`\rho_\sigma`$ and the sets $`P_\sigma`$. The probability space is $`\Omega=\Omega'\times S`$ with elements $`\omega=(\omega',s)`$. The labels are chosen without regard to the squares and sets that were chosen before. This is important for Lemma 7.

For $`\omega\in\Omega`$ and $`z\in Z`$ let $`x(\omega,z)`$ be the common point of the closures of the squares $`q_{z|i}`$. Let $`\tau(\omega',z)=(t_{z|2},t_{z|3},\dots)`$ and $`\rho(\omega,z)=(\rho_{z|2},\rho_{z|3},\dots)`$. These are elements of $`\Delta`$, and

```math
x(\omega,z)=\Theta(\tau(\omega',z),\rho(\omega,z)).\tag{4.2}
```

Let $`\mu_\omega`$ be the distribution of $`x(\omega,\cdot)`$ under $`\zeta`$, a Borel probability measure on $`[0,1]^2`$. Let $`\mathcal F_i`$ be the σ-algebra generated by the choices for all $`\sigma`$ with $`|\sigma|\le i`$.

**Lemma 5.** *Let $`z\in Z`$.*

1. *$`\tau(\omega',z)`$ has the distribution $`\lambda`$. For every $`\omega'`$ the distribution of $`\rho(\omega',s,z)`$ under $`s`$ has a density with respect to $`\lambda`$ with values in $`[\frac12,2]`$.*
2. *$`x(\omega,z)`$ has a density on $`X`$ with values in $`[\frac12,2]`$. The conditional distribution of $`x(\omega,z)`$, given $`q_{z|1},\dots,q_{z|i}`$ and $`P_{z|1},\dots,P_{z|i-1}`$, has a density on $`q_{z|i}`$ with values between $`\frac12/|q_{z|i}|`$ and $`2/|q_{z|i}|`$.*
3. *$`\mathbb P(q_{z|i}=q)`$ lies between $`\frac12|q|`$ and $`2|q|`$ for $`q\in\mathcal D_{n_{i-1}}`$, and $`\mathbb P(P_{z|i}=P)\le2|P|`$ for $`P\in\hat{\mathcal P}_i`$.*
4. *Let $`i\ge2`$. Given $`\mathcal F_{i-1}`$ and the choices for all $`\sigma\in Z_i`$ with $`\sigma\ne z|i`$, the conditional distribution of $`x(\omega,z)`$ has a density that is at most $`4/|P_{z|i-1}|\le4/a_{i-1}`$.*

*Proof.* The first sentence is clear. Suppose that all labels, the squares $`q_{z|1},\dots,q_{z|i}=q`$ and the sets $`P_{z|1},\dots,P_{z|i-1}`$ are given, and let $`t=t_{z|i+1}`$. The probability of $`\rho_{z|i+1}=\rho`$ is

```math
\sum_{P\in\hat{\mathcal P}_i(q)}\frac{|P|}{|q|}\cdot\frac{|q[t,\rho]\cap P|}{S_P(t)} .
```

By (c) it lies between $`(1+e_i)^{-1}`$ and $`(1-e_i)^{-1}`$ times $`\frac{b_i}{|q|}\sum_P|q[t,\rho]\cap P|=\frac1{b_i}`$. So the probability of every cylinder set of $`\Delta`$ differs from its $`\lambda`$-measure by a factor in $`[\frac12,2]`$. This proves statement 1. If the labels are not given, every square of $`\mathcal D_{n_i}`$ in $`q`$ is chosen with a probability between $`(1+e_i)^{-1}b_i^{-2}`$ and $`(1-e_i)^{-1}b_i^{-2}`$. This gives statements 2 and 3. For statement 4 let $`P=P_{z|i-1}`$. A square $`q'\in\mathcal D_{n_{i-1}}`$ is chosen as $`q_{z|i}`$ with conditional probability at most $`\frac1{b_{i-1}}|q'\cap P|/\min_tS_P(t)\le(1-e_{i-1})^{-1}|q'\cap P|/|P|`$. Given this, $`x(\omega,z)`$ has a density on $`q'`$ of at most $`2/|q'|`$. ∎

For $`P\in\hat{\mathcal P}_i`$ let $`\beta_P(V)=w_i|V\cap P|/|P|`$. This is the measure of mass $`w_i`$ that is uniform on $`P`$. By (i), (ii) and Lemma 1,

```math
\beta_P(V)\le\mathrm{diam}(V)\qquad(P\in\hat{\mathcal P}_i,\ V\text{ Borel}).\tag{4.3}
```

Let $`\mu^i_\omega=\sum_{\sigma\in Z_i}\beta_{P_\sigma}`$. For intervals $`U`$ and $`P\in\hat{\mathcal P}_i`$ let

```math
\Phi_i(P)=\sup_U\ \beta_P(G^{-1}(U)\cap X_1)/|U|^{1/2}.
```

**Lemma 6.** *For almost all $`(\omega,z)\in\Omega\times Z`$ the following holds for $`x=x(\omega,z)`$.*

1. *$`x\in X`$, and $`x\in q_{z|i}`$ for all $`i`$.*
2. *$`x\in P_{z|i}`$ for all but finitely many $`i`$.*
3. *$`\limsup\mu_\omega(V)/\mathrm{diam}(V)\le1`$ for closed sets $`V`$ with $`x\in V`$ and $`0<\mathrm{diam}(V)\to0`$.*
4. *If $`x\in X_1`$, then $`\limsup\mu_\omega(G^{-1}(U)\cap X_1)/|U|^{1/2}\le\limsup_i\Phi_i(P_{z|i})`$ for closed intervals $`U`$ with $`G(x)\in U`$ and $`|U|\to0`$.*

*Proof of 1.* By Lemma 5(2) the point $`x`$ almost surely lies in the interior of $`X`$ and not on the boundary of a dyadic square.

*Proof of 2.* By Lemma 5, for $`P\in\hat{\mathcal P}_i`$ and $`q'\in\mathcal D_{n_i}`$, the probability of $`P_{z|i}=P`$ and $`q_{z|i+1}=q'`$ is at most $`2|P|\cdot(1-e_i)^{-1}|q'\cap P|/|P|\le4|q'\cap P|`$, and given this event $`x\in q'\setminus P`$ has probability at most $`2|q'\setminus P|/|q'|`$. By (b) the probability of $`x\notin P_{z|i}`$ is at most $`8\cdot2^{-i}`$. Use the Borel–Cantelli lemma.

*Comparison of $`\mu_\omega`$ and $`\mu^i_\omega`$.* Let $`W`$ be a union of squares of $`\mathcal D_{n_i}`$. By statement 1, for almost every $`\omega`$,

```math
\mu_\omega(W)=w_{i+1}\,\#\{\sigma\in Z_{i+1}:q_\sigma\subset W\}.
```

Given $`\mathcal F_i`$, the events $`q_\sigma\subset W`$ for $`\sigma\in Z_{i+1}`$ are independent, and by (c) their probabilities are at most $`(1-e_i)^{-1}|W\cap P_{\sigma^-}|/|P_{\sigma^-}|`$. So the conditional mean of $`\mu_\omega(W)`$ is at most $`(1-e_i)^{-1}\mu^i_\omega(W)`$, and the conditional variance is at most $`w_{i+1}^2|Z_{i+1}|=w_{i+1}\le\delta_{i+1}`$. There are $`2^{4^{n_i}}`$ sets $`W`$. By Chebyshev’s inequality and the choice of $`\delta_{i+1}`$, except for an event of probability at most $`2^{-i-1}`$,

```math
\mu_\omega(W)\le(1-e_i)^{-1}\mu^i_\omega(W)+\gamma_i\quad\text{for all unions }W\text{ of squares of }\mathcal D_{n_i}.\tag{4.4}
```

*Proof of 3.* Let $`i\ge2`$, let $`\chi=\mu^i_\omega-\beta_{P_{z|i}}`$, and let $`\Lambda`$ be the set of all points $`y`$ with $`\chi(B(y,r))>2^{-i}r`$ for some $`0<r\le2\vartheta_{i-1}`$, where $`B(y,r)`$ is the closed disc. By Vitali’s covering lemma there are countably many disjoint discs $`B(y_l,r_l)`$ of this kind such that the discs $`B(y_l,5r_l)`$ cover $`\Lambda`$. Since $`\chi`$ has mass at most 1,

```math
\sum_l|B(y_l,5r_l)|\le25\pi\cdot2\vartheta_{i-1}\sum_lr_l\le50\pi\,2^i\vartheta_{i-1}.
```

The measure $`\chi`$ depends only on $`\mathcal F_{i-1}`$ and on the choices for $`\sigma\in Z_i`$, $`\sigma\ne z|i`$. By Lemma 5(4) the point $`x`$ lies in one of the discs $`B(y_l,5r_l)`$ with probability at most $`200\pi\,2^i\vartheta_{i-1}/a_{i-1}\le2^{-i}`$. So for almost all $`(\omega,z)`$ and all large $`i`$ we have (4.4) and $`x\notin\Lambda`$. For such $`i`$ let $`V`$ be a closed set with $`x\in V`$ and $`\vartheta_i\le\mathrm{diam}(V)\le\vartheta_{i-1}`$, and let $`W`$ be the union of all squares of $`\mathcal D_{n_i}`$ that meet $`V`$. By (a), $`\mathrm{diam}(W)\le(1+3\cdot2^{-i})\mathrm{diam}(V)`$ and $`W\subset B(x,2\,\mathrm{diam}(V))`$. So $`\chi(W)\le2^{1-i}\mathrm{diam}(V)`$, and by (4.3) and (4.4)

```math
\mu_\omega(V)\le\mu_\omega(W)\le(1-e_i)^{-1}\big(1+3\cdot2^{-i}+2^{1-i}\big)\mathrm{diam}(V)+2^{-i}\vartheta_i .
```

This proves statement 3, because $`\vartheta_i\le\mathrm{diam}(V)`$ and every small diameter lies in one of the intervals $`[\vartheta_i,\vartheta_{i-1}]`$.

*Proof of 4.* By Lemma 5, $`\mathbb E\,\mu_\omega(A)\le2|A|`$ and $`\mathbb E\,\mu^i_\omega(A)\le\sum_{P\in\hat{\mathcal P}_i}2|P|\cdot|A\cap P|/|P|=2|A|`$ for Borel sets $`A\subset X`$. By (d) and Markov’s inequality, except for an event of probability at most $`2^{-i}`$, the sets $`A_U=W_U\,\triangle\,(G^{-1}(U)\cap X_1)`$ satisfy $`\mu_\omega(A_U)\le\gamma_i`$ and $`\mu^i_\omega(A_U)\le\gamma_i`$ for all $`U\in\mathcal U_i`$. If also (4.4) holds, then for all $`U\in\mathcal U_i`$

```math
\mu_\omega(G^{-1}(U)\cap X_1)\le(1-e_i)^{-1}\mu^i_\omega(G^{-1}(U)\cap X_1)+4\gamma_i.\tag{4.5}
```

Let $`\Lambda'`$ be the set of all $`y\in\mathbb R`$ that lie in a closed interval $`U`$ with $`0<|U|\le2\eta_{i-1}`$ and $`\chi(G^{-1}(U)\cap X_1)>2^{-i}|U|^{1/2}`$. By Vitali’s lemma $`\Lambda'`$ is covered by the five times enlarged intervals $`5U_l`$ of countably many disjoint intervals $`U_l`$ of this kind. Then $`\sum_l|U_l|^{1/2}\le2^i`$, and by (4.1)

```math
\sum_l|G^{-1}(5U_l)\cap X_1|\le5C\sum_l|U_l|\le5C(2\eta_{i-1})^{1/2}2^i\le8C\,2^i\eta_{i-1}^{1/2}.
```

By Lemma 5(4), the probability that $`x\in X_1`$ and $`G(x)\in\bigcup5U_l`$ is at most $`32C\,2^i\eta_{i-1}^{1/2}/a_{i-1}\le2^{-i}`$. So for almost all $`(\omega,z)`$ with $`x\in X_1`$ and all large $`i`$ we have (4.5) and $`G(x)\notin\Lambda'`$. For such $`i`$ let $`U`$ be a closed interval with $`G(x)\in U`$ and $`\eta_i\le|U|\le\eta_{i-1}`$. Let $`U^+`$ be a shortest member of $`\mathcal U_i`$ that contains $`U\cap[-L,L]`$. Then $`|U^+|\le(1+2^{1-i})|U|`$ and $`G^{-1}(U)\cap X_1\subset G^{-1}(U^+)\cap X_1`$. Since $`G(x)\in U^+`$ and $`|U^+|\le2\eta_{i-1}`$, we get

```math
\mu^i_\omega(G^{-1}(U^+)\cap X_1)\le(\Phi_i(P_{z|i})+2^{-i})|U^+|^{1/2}.
```

Together with (4.5) and $`4\gamma_i\le2^{2-i}\eta_i^{1/2}\le2^{2-i}|U|^{1/2}`$ this proves statement 4. ∎

**The set of good points.** Let $`I`$ be an infinite set of positive integers. We say that $`(\omega,z)`$ *hits* if $`P_{z|i}\in\mathcal P_i`$ for infinitely many $`i\in I`$. Let $`\Gamma\subset\Omega\times Z`$ be a Borel set such that every $`(\omega,z)\in\Gamma`$ hits and satisfies the four statements of Lemma 6, and such that $`\Gamma`$ contains almost all $`(\omega,z)`$ that hit. Let $`Z^*(\omega)=\{z:(\omega,z)\in\Gamma\}`$, $`\varrho(\omega)=\zeta(Z^*(\omega))`$ and $`E_\omega=\{x(\omega,z):z\in Z^*(\omega)\}`$. By Lemma 5(3), $`\mathbb P(P_{z|i}\in\mathcal P_i)\ge\frac12|\bigcup\mathcal P_i|`$. So

```math
\int\varrho\,d\mathbb P\ \ge\ \limsup_{i\in I}\ \tfrac12\,\big|\bigcup\mathcal P_i\big|.\tag{4.6}
```

**Lemma 7.** *Let $`\mathcal G\subset\Omega`$ be a measurable set of positive probability such that $`H(E_\omega)<\infty`$ for all $`\omega\in\mathcal G`$. Then there are $`\omega\in\mathcal G`$ and a set $`T\subset Z^*(\omega)`$ with $`\zeta(T)=0`$ such that $`g(x(\omega,z))=G(x(\omega,z))`$ for all $`z\in Z^*(\omega)\setminus T`$.*

*Proof.* In Case B this holds for every $`\omega`$ with $`T=\emptyset`$. Consider Case A. Let $`S_2`$ be the small set of Lemma 4 for our labellings, and let $`Z_0\subset Z`$ be a set of cardinality $`\kappa`$ and full outer measure. For every $`z\in Z_0`$ the set $`\{\omega':\tau(\omega',z)\in S_2\}`$ is small by Lemma 5(1). The union of these sets for $`z\in Z_0`$ is small. So there is $`\omega'`$ outside this union such that $`\mathcal G_{\omega'}=\{s:(\omega',s)\in\mathcal G\}`$ has positive probability. Fix it. For $`z\in Z_0`$ and $`\tau=\tau(\omega',z)`$ the set $`\{\rho:\Theta(\tau,\rho)\in D\}`$ is null. By (4.2) and Lemma 5(1) the set $`\{s:x(\omega',s,z)\in D\}`$ is null. By (S2) there is $`s\in\mathcal G_{\omega'}`$ outside all these sets with $`z\in Z_0`$. Let $`\omega=(\omega',s)`$ and $`T=\{z\in Z^*(\omega):x(\omega,z)\in D\}`$. Then $`T\cap Z_0=\emptyset`$, and it remains to show that $`T`$ is measurable.

Let $`B\supset E_\omega`$ be a Borel set with $`H(B)=H(E_\omega)<\infty`$. There are a Borel function $`g_1`$ on $`B`$ and a Borel set $`N\subset B`$ with $`H(N)=0`$ and $`g=g_1`$ on $`B\setminus N`$. By Lemma 6(3) and Lemma 2, $`\mu_\omega^*(N\cap E_\omega)\le H(N\cap E_\omega)=0`$. So for almost all $`z\in Z^*(\omega)`$ we have $`x(\omega,z)\notin N`$ and $`g(x(\omega,z))=g_1(x(\omega,z))`$. Hence $`T`$ differs by a null set from $`\{z\in Z^*(\omega):g_1(x(\omega,z))\ne G(x(\omega,z))\}`$, which is measurable. ∎

**Lemma 8.** *Let $`f:X\to M`$ be a map, where $`M=\mathbb R^2`$, $`H_M=H`$ and $`\alpha=1`$, or $`M=\mathbb R`$, $`H_M=H'`$ and $`\alpha=\frac12`$. Let $`I'`$ be an infinite set of positive integers such that for almost all $`\omega`$ and all $`z\in Z^*(\omega)`$ we have $`P_{z|i}\in\mathcal P_i`$ for infinitely many $`i\in I'`$. Let $`c>0`$, and let $`\mathrm{diam}(f(P))^\alpha\le cm_i`$ for all $`i\in I'`$ and $`P\in\mathcal P_i`$. Then for almost every $`\omega`$ we have*

```math
H_M(f(E_\omega))\le c\ \zeta\{z:P_{z|i}\in\mathcal P_i\text{ for infinitely many }i\in I'\}.
```

*If $`I'=I`$, the right side is $`c\varrho(\omega)`$ for almost every $`\omega`$.*

*Proof.* For $`j\ge1`$ let $`Z^j`$ be the set of all $`z\in Z^*(\omega)`$ with $`x(\omega,z)\in P_{z|i}`$ for all $`i\ge j`$. These sets increase to $`Z^*(\omega)`$. Let $`k\ge j`$ and let $`\mathcal S`$ be the set of all $`\sigma`$ with $`|\sigma|=i\in I'`$, $`i\ge k`$, $`P_\sigma\in\mathcal P_i`$ such that no proper initial segment of $`\sigma`$ has this property. The sets $`[\sigma]`$ with $`\sigma\in\mathcal S`$ are disjoint, and every $`z\in Z^*(\omega)`$ lies in one of them. So $`f(\{x(\omega,z):z\in Z^j\})`$ is covered by the sets $`f(P_\sigma)`$ with $`\sigma\in\mathcal S`$. We have

```math
\sum_{\sigma\in\mathcal S}\mathrm{diam}(f(P_\sigma))^\alpha\le c\sum_{\sigma\in\mathcal S}m_{|\sigma|}\le\frac c{1-2^{-k}}\ \zeta\big\{z:P_{z|i}\in\mathcal P_i\text{ for some }i\in I'\text{ with }i\ge k\big\}.
```

The diameters tend to 0 for $`k\to\infty`$, and the right side tends to $`c\,\zeta\{z:P_{z|i}\in\mathcal P_i\text{ for infinitely many }i\in I'\}`$. Let $`k\to\infty`$ and then $`j\to\infty`$. The last sentence of the lemma holds by the choice of $`\Gamma`$. ∎

## 5. The function G does not concentrate area

For $`n\ge0`$ and $`q\in\mathcal D_n`$ let $`\nu_q(S)=|q\cap G^{-1}(S)|`$ for Borel sets $`S\subset\mathbb R`$. Let $`0<\varepsilon<1`$ and $`c=\frac\pi4(1+\varepsilon)`$. By the Lebesgue decomposition of $`\nu_q`$ there is a Borel set $`Y_q\subset\mathbb R`$ such that $`\nu_q(S)\ge c|S|`$ for all Borel sets $`S\subset Y_q`$ and $`\nu_q(S)\le c|S|`$ for all Borel sets $`S\subset\mathbb R\setminus Y_q`$. Let $`A_n=\bigcup_{q\in\mathcal D_n}(q\cap G^{-1}(Y_q))`$.

**Proposition 9.** *$`|A_n|\to0`$ for $`n\to\infty`$.*

*Proof.* Suppose that there is $`\eta>0`$ with $`|A_n|\ge\eta`$ for infinitely many $`n`$. We use the construction of Section 4 with $`X_1=\emptyset`$ and with the following families.

*Even $`i`$.* Let $`l`$ be large, and let $`\mathcal P_i`$ consist of squares of $`\mathcal D_l`$, where in each $`q\in\mathcal D_{n_{i-1}}`$ we leave out $`\lceil2^{-i}4^{l-n_{i-1}}\rceil`$ of them. Then $`|\bigcup\mathcal P_i|\ge1-2^{1-i}`$ if $`l`$ is large, and $`m_i=\frac2{\sqrt\pi}2^{-l}`$. So $`\mathrm{diam}(P)=\sqrt{\pi/2}\,m_i\le1.3\,m_i`$ for $`P\in\mathcal P_i`$.

*Odd $`i`$.* Choose $`n\ge n_{i-1}`$ with $`|A_n|\ge\eta`$. Let $`q\in\mathcal D_n`$ and let $`\ell>0`$ be small. We consider the intervals $`U=[k\ell,(k+1)\ell)`$ with $`k\in\mathbb Z`$ and call $`U`$ *rich* for $`q`$ if $`\nu_q(U)\ge\frac\pi4(1+\frac\varepsilon2)\ell`$. We claim that for all small $`\ell`$ the rich intervals satisfy

```math
\sum_{U\text{ rich}}\nu_q(U)\ \ge\ \frac\varepsilon8\,\nu_q(Y_q).\tag{5.1}
```

Let $`\nu_q(Y_q)>0`$. We have $`|Y_q|\le\nu_q(Y_q)/c<\infty`$. For $`\varepsilon'>0`$ there is a finite union $`O`$ of bounded open intervals such that $`O\,\triangle\,Y_q`$ has measure less than $`\varepsilon'`$ for $`\nu_q`$ and for Lebesgue measure. For small $`\ell`$ the same holds for the union $`O_\ell`$ of all intervals $`[k\ell,(k+1)\ell)\subset O`$. The intervals in $`O_\ell`$ that are not rich have total $`\nu_q`$-measure at most

```math
\tfrac\pi4(1+\tfrac\varepsilon2)|O_\ell|\le\frac{1+\varepsilon/2}{1+\varepsilon}\,\nu_q(Y_q)+2\varepsilon' .
```

The rich intervals in $`O_\ell`$ have total measure at least $`\nu_q(Y_q)-\varepsilon'`$ minus this number, that is, at least $`\frac{\varepsilon}{2(1+\varepsilon)}\nu_q(Y_q)-3\varepsilon'`$. Since $`\frac\varepsilon{2(1+\varepsilon)}>\frac\varepsilon4`$, this proves (5.1) if $`\varepsilon'`$ is small.

We choose one small $`\ell`$ for all $`q\in\mathcal D_n`$ and let $`a_i=\frac\pi4(1+\frac\varepsilon2)\ell`$. For every $`q\in\mathcal D_n`$ and every rich $`U`$ we cut $`q\cap G^{-1}(U)`$ into disjoint Borel sets of area exactly $`a_i`$ and a remainder of area less than $`a_i`$. The sets of area $`a_i`$ fill at least half of $`q\cap G^{-1}(U)`$. All these sets together have area at least $`\frac\varepsilon{16}|A_n|\ge\frac{\varepsilon\eta}{16}`$. To get $`|R_{q'}|\ge2^{-i}|q'|`$ for all $`q'\in\mathcal D_{n_{i-1}}`$ we leave out some of the sets with total area at most $`2^{-i}+4^{n_{i-1}}a_i\le2^{1-i}`$. The remaining sets form $`\mathcal P_i`$. There are finitely many of them, and

```math
P\in\mathcal P_i\ \Rightarrow\ G(P)\subset U\text{ with }|U|=\ell,\quad\text{so}\quad\mathrm{diam}(G(P))^{1/2}\le\ell^{1/2}=(1+\tfrac\varepsilon2)^{-1/2}m_i.
```

Let $`I`$ be the set of odd numbers. By (4.6) the mean of $`\varrho`$ is at least $`\varepsilon\eta/32>0`$. For even $`i`$ the probability of $`P_{z|i}\notin\mathcal P_i`$ is at most $`2\cdot2^{1-i}`$ by Lemma 5(3). So $`P_{z|i}\in\mathcal P_i`$ for infinitely many even $`i`$ almost surely, and we may choose $`\Gamma`$ such that this holds for all $`(\omega,z)\in\Gamma`$. By Lemma 8 with $`f=\mathrm{id}`$ and the even numbers, $`H(E_\omega)\le1.3`$ for almost every $`\omega`$. By Lemma 8 with $`f=G`$ and the odd numbers, $`H'(G(E_\omega))\le(1+\frac\varepsilon2)^{-1/2}\varrho(\omega)`$ for almost every $`\omega`$. So there is a measurable set $`\mathcal G`$ of positive probability such that both inequalities and $`\varrho(\omega)>0`$ hold for all $`\omega\in\mathcal G`$.

Let $`\omega`$ and $`T`$ be as in Lemma 7, and let $`E'=\{x(\omega,z):z\in Z^*(\omega)\setminus T\}`$. Every Borel set that contains $`E'`$ has $`\mu_\omega`$-measure at least $`\varrho(\omega)`$. By Lemma 6(3) and Lemma 2, $`H(E')\ge\mu_\omega^*(E')\ge\varrho(\omega)`$. On $`E'`$ we have $`g=G`$. Therefore

```math
\varrho(\omega)\le H(E')=H'(g(E'))=H'(G(E'))\le(1+\tfrac\varepsilon2)^{-1/2}\varrho(\omega)<\varrho(\omega),
```

a contradiction. ∎

**Corollary 10.** *Let $`0<\varepsilon<1`$ and $`\eta>0`$. There are $`n`$, $`L`$ and a Borel set $`X_1\subset X`$ with $`|X\setminus X_1|<\eta`$ and $`|G|\le L`$ on $`X_1`$ such that*

```math
|G^{-1}(S)\cap q\cap X_1|\le\tfrac\pi4(1+\varepsilon)|S|\qquad\text{for all }q\in\mathcal D_n\text{ and all Borel sets }S\subset\mathbb R.\tag{5.2}
```

*In particular (4.1) holds with $`C=2\cdot4^n`$.*

*Proof.* Take $`n`$ with $`|A_n|<\eta/2`$ and $`X_1=\{x\in X\setminus A_n:|G(x)|\le L\}`$ for large $`L`$. For $`q\in\mathcal D_n`$ the set on the left is contained in $`q\cap G^{-1}(S\setminus Y_q)`$. ∎

## 6. Small discs correspond to intervals

Let $`0<\varepsilon<\frac1{10}`$. A closed disc $`B\subset X`$ of diameter $`d`$ is called *good* if there is a closed interval $`U`$ with $`|U|\le(1+\varepsilon)d^2`$ and $`|B\setminus G^{-1}(U)|\le\varepsilon d^2`$. Let $`C_d`$ be the set of all centres of closed discs of diameter $`d`$ that are contained in $`X`$ and not good.

**Proposition 11.** *$`|C_d|\to0`$ for $`d\to0`$.*

*Proof.* Suppose that there is $`\eta_1\in(0,1)`$ such that $`|C_d|\ge\eta_1`$ for a sequence of numbers $`d`$ that tends to 0. Let $`\varepsilon_1=\varepsilon/20`$, and take $`n,L,X_1`$ from Corollary 10 for $`\varepsilon_1`$ and $`\eta=\varepsilon_1\eta_1/4`$. We use the construction of Section 4 with this set $`X_1`$ and $`C=2\cdot4^n`$. We choose $`n_1\ge n`$, and $`I`$ is the set of all $`i\ge i_0`$, where $`2^{1-i_0}\le\eta_1/16`$.

*The families for $`i\in I`$.* (For $`i<i_0`$ let $`\mathcal P_i`$ be any families that satisfy the conditions.) Let $`d`$ be a small number of our sequence. We remove from $`C_d`$ all centres of discs $`B`$ that are not contained in a square of $`\mathcal D_{n_{i-1}}`$, and all centres of discs $`B`$ with $`|B\setminus X_1|>\varepsilon_1d^2`$. The area of the first set tends to 0 with $`d`$. The integral of $`|B\setminus X_1|`$ over all centres is at most $`\frac\pi4d^2\eta`$, so the second set has area at most $`\frac\pi4\eta/\varepsilon_1\le\eta_1/4`$. The remaining set $`C'_d`$ has outer measure at least $`\eta_1/2`$ if $`d`$ is small. Take a maximal family of disjoint discs of diameter $`d`$ with centres in $`C'_d`$. It is finite, and the discs of radius $`d`$ around the same centres cover $`C'_d`$. So the family has area at least $`\frac14\cdot\frac{\eta_1}2`$. As in Section 5 we leave out some discs of total area at most $`2^{1-i}\le\eta_1/16`$ to get $`|R_q|\ge2^{-i}|q|`$. The remaining discs form $`\mathcal P_i`$. We have $`m_i=d`$ and $`|\bigcup\mathcal P_i|\ge\eta_1/16`$.

*Claim. For $`i\in I`$ with $`i\ge2`$ we have $`\Phi_i(P)\le1-\frac\varepsilon{20}`$ for $`P\in\mathcal P_i`$ and $`\Phi_i(R_q)\le2^{-i}`$ for $`q\in\mathcal D_{n_{i-1}}`$.* First let $`P=B`$ be a disc of diameter $`d=m_i\ge w_i`$, let $`U`$ be an interval and $`t=|U|^{1/2}`$. We may assume that $`U`$ is closed. Let $`A=|B\cap G^{-1}(U)\cap X_1|`$. We have to show

```math
\frac{4A}{\pi d\,t}\le1-\frac\varepsilon{20}.
```

Since $`B`$ lies in a square of $`\mathcal D_n`$, (5.2) gives $`A\le\frac\pi4(1+\varepsilon_1)t^2`$. If $`t\le(1-\frac\varepsilon{10})d`$, the quotient is at most $`(1+\frac\varepsilon{20})(1-\frac\varepsilon{10})\le1-\frac\varepsilon{20}`$. If $`t\ge(1+\frac\varepsilon{10})d`$, we use $`A\le\frac\pi4d^2`$, and the quotient is at most $`(1+\frac\varepsilon{10})^{-1}\le1-\frac\varepsilon{20}`$. In the remaining case $`|U|=t^2\le(1+\frac\varepsilon{10})^2d^2\le(1+\varepsilon)d^2`$. Since $`B`$ is not good, $`A\le(\frac\pi4-\varepsilon)d^2`$, and the quotient is at most $`(1-\frac{4\varepsilon}\pi)(1-\frac\varepsilon{10})^{-1}\le1-\varepsilon`$. For the rests we use $`|R_q|\ge2^{-i}4^{-n_{i-1}}`$ and $`w_i\le\delta_i`$. By (4.1) and the choice of $`\delta_i`$,

```math
\frac{\beta_{R_q}(G^{-1}(U)\cap X_1)}{|U|^{1/2}}\le\frac{w_i}{|U|^{1/2}}\min\Big(1,\frac{C|U|}{|R_q|}\Big)\le w_i\Big(\frac C{|R_q|}\Big)^{1/2}\le2^{-i}.
```

This proves the claim.

By (4.6) the mean of $`\varrho`$ is at least $`\eta_1/32`$. By Lemma 5(2) the probability of $`x(\omega,z)\notin X_1`$ is at most $`2\eta\le\eta_1/400`$. So the set $`\mathcal G_0`$ of all $`\omega`$ for which

```math
\varrho_1(\omega)=\zeta\{z\in Z^*(\omega):x(\omega,z)\in X_1\}
```

is positive has positive probability. By Lemma 8 with $`f=\mathrm{id}`$ and $`I'=I`$, $`H(E_\omega)\le\varrho(\omega)`$ for almost every $`\omega`$. Let $`\mathcal G\subset\mathcal G_0`$ be a measurable set of positive probability on which this holds. Let $`\omega`$ and $`T`$ be as in Lemma 7 and let

```math
E''=\{x(\omega,z):z\in Z^*(\omega)\setminus T\}\cap X_1.
```

*Upper bound for $`H(E'')`$.* As in Section 5, Lemma 6(3) and Lemma 2 give $`H(E_\omega\setminus X_1)\ge\mu_\omega^*(E_\omega\setminus X_1)\ge\varrho(\omega)-\varrho_1(\omega)`$. Since $`X_1`$ is a Borel set, $`H(E_\omega\cap X_1)=H(E_\omega)-H(E_\omega\setminus X_1)\le\varrho_1(\omega)`$. So $`H(E'')\le\varrho_1(\omega)`$.

*Lower bound for $`H'(G(E''))`$.* Let $`\mu'(S)=\mu_\omega(G^{-1}(S)\cap X_1)`$ for Borel sets $`S\subset\mathbb R`$. By Lemma 6(4) and the claim, for every $`y\in G(E'')`$ the upper limit of $`\mu'(U)/|U|^{1/2}`$ for closed intervals $`U\ni y`$ with $`|U|\to0`$ is at most $`1-\frac\varepsilon{20}`$. By Lemma 2, $`(1-\frac\varepsilon{20})H'(G(E''))\ge\mu'^*(G(E''))`$. If $`S`$ is a Borel set that contains $`G(E'')`$, then $`x(\omega,z)\in G^{-1}(S)\cap X_1`$ for almost all $`z\in Z^*(\omega)`$ with $`x(\omega,z)\in X_1`$. So $`\mu'^*(G(E''))\ge\varrho_1(\omega)`$.

Since $`g=G`$ on $`E''`$, we get

```math
\varrho_1(\omega)\ge H(E'')=H'(g(E''))=H'(G(E''))\ge\big(1-\tfrac\varepsilon{20}\big)^{-1}\varrho_1(\omega)>\varrho_1(\omega),
```

a contradiction. ∎

## 7. Three discs

Let $`\varepsilon=10^{-3}`$, and take $`n`$ and $`X_1`$ from Corollary 10 for this $`\varepsilon`$ and $`\eta=\varepsilon/10`$. Let $`c=\frac\pi4(1+\varepsilon)`$. For small $`d>0`$ consider a point $`c_1`$ that is uniformly distributed in $`X`$, and $`c_2=c_1+(\frac d2,0)`$, $`c_3=c_1+(\frac d4,\frac{\sqrt3d}4)`$. The three points are the vertices of an equilateral triangle of side $`d/2`$. Let $`B_j`$ be the closed disc of diameter $`d`$ with centre $`c_j`$. The set of all $`c_1`$ for which the three discs do not lie in one square of $`\mathcal D_n`$ has small area if $`d`$ is small. By Proposition 11 the same holds for the set of all $`c_1`$ for which one of the discs lies in $`X`$ and is not good. For each $`j`$, the set of all $`c_1`$ with $`B_j\subset X`$ and $`|B_j\setminus X_1|>\varepsilon d^2`$ has area at most $`\frac\pi4\eta/\varepsilon<0.08`$. So we can choose $`d`$ and $`c_1`$ such that all three discs lie in one square $`q\in\mathcal D_n`$, are good, and satisfy $`|B_j\setminus X_1|\le\varepsilon d^2`$. Let $`U_j`$ be closed intervals with $`|U_j|\le(1+\varepsilon)d^2`$ and $`|B_j\setminus G^{-1}(U_j)|\le\varepsilon d^2`$, and let $`S_j=B_j\cap X_1\cap G^{-1}(U_j)`$. Then

```math
|B_j\setminus S_j|\le2\varepsilon d^2 .
```

For $`j\ne k`$ the intersection $`B_j\cap B_k`$ has area $`\lambda_0d^2`$ with $`\lambda_0=\frac\pi6-\frac{\sqrt3}8`$. Let $`\theta=\frac4\pi\lambda_0=0.3910\ldots`$ We apply (5.2) to $`S=U_j`$, $`S=U_j\cap U_k`$ and $`S=U_j\cup U_k`$ and use $`\frac1c\ge\frac4\pi(1-\varepsilon)`$. This gives

```math
\begin{aligned}
|U_j|&\ge\tfrac1c|S_j|\ge\tfrac1c\big(\tfrac\pi4-2\varepsilon\big)d^2\ge(1-4\varepsilon)d^2,\\ |U_j\cap U_k|&\ge\tfrac1c|S_j\cap S_k|\ge\tfrac1c(\lambda_0-4\varepsilon)d^2\ge(\theta-6\varepsilon)d^2,\\ |U_j\cup U_k|&\ge\tfrac1c|S_j\cup S_k|\ge\tfrac1c\big(\tfrac\pi2-\lambda_0-4\varepsilon\big)d^2\ge(2-\theta-7\varepsilon)d^2 .
\end{aligned}
```

Since $`|U_j\cap U_k|=|U_j|+|U_k|-|U_j\cup U_k|`$, the third line gives $`|U_j\cap U_k|\le(\theta+9\varepsilon)d^2`$. This is less than $`(1-4\varepsilon)d^2`$, so none of the three intervals contains another one. Let $`h_j`$ be the midpoint of $`U_j`$. For two intervals that meet and do not contain each other, $`|h_j-h_k|=\frac12(|U_j|+|U_k|)-|U_j\cap U_k|`$. So all three distances $`|h_j-h_k|`$ lie between $`(1-\theta-13\varepsilon)d^2`$ and $`(1-\theta+7\varepsilon)d^2`$, that is, between $`0.59\,d^2`$ and $`0.62\,d^2`$. But for three real numbers the largest of the three distances is the sum of the other two, and $`0.59+0.59>0.62`$. This contradiction proves parts 2 and 3 of the theorem. ∎

## 8. Remarks

**Remark 1.** By [F2, 471Yj] there is a bijection of $`[0,1]^2`$ onto $`[0,1]`$ that changes the outer measures $`H`$ and $`H'`$ at most by constant factors. In particular, it maps the sets of $`H`$-measure 0 onto the sets of $`H'`$-measure 0. So part 2 cannot be proved by comparing cardinal invariants of the null ideals. For other pairs of measures this method does work. For example, it is consistent that the least cardinal of a set that is not null is larger for Lebesgue measure on the line than for the $`r`$-dimensional Hausdorff measure with $`0<r<1`$ [SS].

**Remark 2.** In parts 2 and 3 the proof uses only that $`g`$ preserves the outer measure of every set and that $`g^{-1}(O)\in\Sigma`$ for every Borel set $`O`$. So, under the hypothesis of part 2, there is also no isomorphism of $`(\mathbb R^2,\Sigma,H)`$ onto a subset of the line with the measure induced by $`H'`$. In ZFC there is no such isomorphism that is a Borel map.

**Remark 3.** Máthé [M1, M2] proved that Hausdorff measures of different dimensions on $`\mathbb R^n`$ are not Borel isomorphic, and that a Borel bijection of $`\mathbb R^n`$ that preserves an $`s`$-dimensional Hausdorff measure with $`0<s<n`$ preserves Lebesgue measure. His proofs also use random compact sets that are adapted to a Borel function. Proposition 9 is related to the second result.

## References

- [BJ] T. Bartoszyński, H. Judah, *Set Theory: On the Structure of the Real Line*, A K Peters, 1995.
- [D] R. O. Davies, Subsets of finite measure in analytic sets, *Indag. Math.* 14 (1952), 488–489.
- [E] M. Elekes, Hausdorff measures of different dimensions are isomorphic under the Continuum Hypothesis, *Real Anal. Exchange* 30 (2004/05), 605–616. [arXiv:1109.5310](https://arxiv.org/abs/1109.5310).
- [F1] D. H. Fremlin, [Problems](https://www1.essex.ac.uk/maths/people/fremlin/problems.pdf), version of 8 August 2025.
- [F2] D. H. Fremlin, *Measure Theory*, Volume 4, [Chapter 47](https://www1.essex.ac.uk/maths/people/fremlin/chap47.pdf).
- [K] A. S. Kechris, *Classical Descriptive Set Theory*, Springer, 1995.
- [M1] A. Máthé, Hausdorff measures of different dimensions are not Borel isomorphic, *Israel J. Math.* 164 (2008), 285–302. [doi:10.1007/s11856-008-0030-5](https://doi.org/10.1007/s11856-008-0030-5).
- [M2] A. Máthé, [The isomorphism problem of Hausdorff measures and Hölder restrictions of functions](https://teo.elte.hu/minosites/ertekezes2009/mathe_a.pdf), doctoral thesis, Eötvös Loránd University, 2009.
- [SS] S. Shelah, J. Steprāns, Comparing the uniformity invariants of null sets for different measures, *Adv. Math.* 192 (2005), 403–426. [doi:10.1016/j.aim.2004.04.010](https://doi.org/10.1016/j.aim.2004.04.010).
