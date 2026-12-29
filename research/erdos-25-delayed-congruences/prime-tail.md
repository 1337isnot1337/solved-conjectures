# First exclusions and the prime factors of the modulus

For [Erdős problem 25](https://www.erdosproblems.com/25), let $`D`$ be an arbitrary set of positive integers and fix one residue $`0\le a(q)\lt q`$ for each $`q\in D`$. The first exclusion of $`n`$ is by the least $`q\in D`$ such that $`q\le n`$ and $`n\equiv a(q)\pmod q`$. The question, in [Erdős's formulation, Section 4, p. 167](https://revistas.usp.br/resenhasimeusp/article/download/74798/78366/0#page=3), is whether the integers never excluded have logarithmic density.

**Partial theorem.** Suppose each residue is chosen from a fixed finite list of rules of the form

```math
 a(q) = \lfloor\alpha q+\beta\rfloor\bmod q
```

with arbitrary real constants. For every fixed $`K`$ the set of $`n`$ first excluded by some $`q\ge n/K`$ has logarithmic density zero. So does the set of moduli responsible for such first exclusions. The choice of rule can depend arbitrarily on $`q`$. In particular this treats all irrational slopes, including Liouville numbers.

More generally, a positive upper logarithmic density of these first exclusions forces the small-prime residues of the excluded integer to carry unbounded information about the large prime factors of the modulus. This holds across every sufficiently large cut in the primes. We give the quantitative condition below, then prove a second consequence allowing the residues to be specified separately at different primes.

**Unbounded quotients.** For both families the logarithmic conclusion for excluded integers still holds if each modulus has an arbitrary moving range of quotients with bounded reciprocal sum. The uniform estimate (7) allows independent choices after observing every first exclusion. It leaves the unrestricted survivor density open.

## 1. Two probability spaces

Let $`G=\widehat{\mathbb Z}=\prod_p\mathbb Z_p`$ with Haar probability $`\mu`$, and put

```math
 C_q = a(q)+qG,\qquad U=\bigcup_{q\in D} C_q,\qquad S=G\setminus U.
```

For a finite set $`A`$ of primes write $`q=sd`$ with $`s`$ the full part of $`q`$ on $`A`$ and $`d`$ coprime to every prime in $`A`$. Write $`x_A`$ for the corresponding coordinates of $`x\in G`$. Let $`U_A`$ use just the classes for which $`d=1`$ and put $`\tau_A=\mu(U\setminus U_A)`$. Then $`\tau_A\to0`$ along any increasing exhaustion.

Let $`V=(V_p)_p`$ have independent coordinates with $`\Pr(V_p\ge j)=p^{-j}`$ for $`j\ge0`$. Write $`m\mid V`$ when $`v_p(m)\le V_p`$ for all primes. Define the following event on the pair $`(x_A,V_{A^c})`$.

```math
 B_A=\left\{x\notin U_A,\quad
 \exists q=sd\in D:\quad x\equiv a(q)\pmod s,\quad d\mid V\right\}.
```

The occurrence of $`B_A`$ depends only on the displayed coordinates. If $`x`$ has law $`\mu`$ and is independent of $`V`$, then

```math
 \Pr(B_A)\le \tau_A. \tag{1}
```

Indeed, condition on $`x_A`$ outside $`U_A`$. On primes outside $`A`$, replace the remaining congruences by divisibility conditions. This can only decrease the measure of their union. For a finite family do this one prime at a time. Fixing all other coordinates leaves a union of balls in $`\mathbb Z_p`$. After centering at zero these balls are nested and the largest has measure at most that of the old union. Pass to the countable family by monotone convergence. This is the relative form of Rogers compression.

## 2. A necessary dependence across every cut

For a fixed integer $`k\ge1`$ let $`D_k`$ be the moduli $`q\in D`$ for which $`n(q)=kq+a(q)`$ is first excluded by $`q`$. This map is injective on $`D_k`$. It takes values between $`kq`$ and $`(k+1)q`$. Thus positive upper logarithmic density of either $`D_k`$ or its image implies the same for $`D_k`$.

Choose a random integer $`Q`$ with probability $`q^{-\sigma}/\zeta(\sigma)`$ at $`q`$, for real $`\sigma>1`$. If $`D_k`$ has positive upper logarithmic density then along a sequence $`\sigma\downarrow1`$ we have

```math
 \Pr(Q\in D_k)\longrightarrow\delta>0.
```

Indeed one can use $`\sigma=1+1/\log T`$ at harmonic sum peaks up to $`T`$. The weight on $`q\le T`$ is at least $`1/(eq(1+\log T))`$, by the elementary integral bound for $`\zeta`$.

Condition on $`Q\in D_k`$, put $`X=n(Q)`$, and take a weak limit $`\nu`$ of $`(X,Q)`$ in $`G^2`$ along a subsequence. Denote the valuations of the second coordinate by $`V`$. Then

```math
 \nu_X\le (k+1)\mu/\delta,\qquad
 \nu_Q\le \mu/\delta,\qquad
 \nu(X\in S)=1. \tag{2}
```

In fact the unconditioned law of $`Q`$ tends to Haar measure on each fixed residue ring, by summing in arithmetic progressions. For the first marginal use injectivity and $`q^{-\sigma}\le(k+1)^\sigma n(q)^{-\sigma}`$. The bounds on residue cylinders extend to Borel sets by regularity. For each fixed $`r\in D`$, when $`Q>r`$ the integer $`X`$ avoids $`C_r`$ by the first exclusion property. The conditioned probability of $`Q\le r`$ tends to zero. This gives the last assertion by countability.

The key passage to the limit is

```math
 \nu(B_A)=1\qquad\text{for every finite }A. \tag{3}
```

Mere weak convergence would allow the witness for this countable union to escape. Fix an $`A`$-smooth $`s`$ and a residue $`b\bmod s`$. Write

```math
 \mathcal D_{s,b}=\{d:sd\in D,\ p\nmid d\ (p\in A),
                              \ a(sd)\equiv b\pmod s\}.
```

Let $`M`$ be the event that some $`d`$ in this set divides $`V`$, and $`M_j`$ the same event with $`d\le j`$. For the unconditioned integer $`Q`$ its valuations are independent with tails $`p^{-\sigma h}`$ at level $`h`$, by the Euler product. They are stochastically dominated coordinate by coordinate by Haar valuations. Hence

```math
 \limsup_{\sigma\downarrow1}\Pr_Q(M\setminus M_j)
 \le \Pr_{\mathrm{Haar}}(M)-\Pr_{\mathrm{Haar}}(M_j)
 \longrightarrow 0. \tag{4}
```

Here we used domination for $`M`$ and convergence for $`M_j`$, which is clopen. In the conditioned sample, on the cell where the full $`A`$-part of $`Q`$ is $`s`$ and $`X\equiv b\pmod s`$, the integer $`Q/s`$ itself witnesses $`M`$. The cell and $`M_j`$ are clopen. By (4), its limiting mass off $`M_j`$ is bounded by the right side of (4) divided by $`\delta`$. Let $`j`$ increase and take the countable union over the cells. Infinite valuations have measure zero by (2). This proves (3) using $`X\in S`$.

In particular, using natural logarithms, the mutual information satisfies

```math
 I_\nu(X_A\,;V_{A^c})\ \ge
 \ \log\frac{\delta^2}{(k+1)\tau_A}. \tag{5}
```

Indeed the product of the two marginals gives $`B_A`$ probability at most $`(k+1)\tau_A/\delta^2`$ by (1) and (2). Relative entropy of a probability supported on an event of reference probability $`u`$ is at least $`\log(1/u)`$, by conditioning the reference measure on that event. If $`\tau_A=0`$, (1) alone only controls the independent law. In this case (3) is impossible because the witnessing union is countable and every term is a rectangle of product measure zero, so one of its two marginal probabilities is zero.

## 3. Real affine rules

Fix $`k`$. If $`D_k`$ has positive upper logarithmic density, one rule applies on a subset of $`D_k`$ with positive upper logarithmic density. In the preceding argument condition on this subset throughout, still using the full family in $`U`$ and $`B_A`$. A zero-density claim is unchanged by deleting finitely many moduli.

For the chosen rule first take $`\alpha`$ irrational. Replacing it by its fractional part, assume $`0\lt\alpha\lt1`$. For sufficiently large $`q`$ the indicated floor is already in $`[0,q)`$. In the unconditioned law of $`Q`$, consider

```math
 (kQ+\lfloor\alpha Q+\beta\rfloor,Q).
```

Its limit in $`G^2`$ is product Haar. Indeed, on every fixed progression $`q\equiv r\pmod m`$, the fractional parts of $`(\alpha q+\beta)/m`$ are equidistributed modulo one by the geometric series test for irrational rotations. Partitioning the circle into $`m`$ equal half-open intervals gives equal frequencies for the floor modulo $`m`$. Adding $`kq`$ only permutes these residues. The same frequencies hold for the power weights as $`\sigma\downarrow1`$, by partial summation. Joint residues modulo each $`m`$ determine the product law.

Consequently $`\nu`$ is dominated by product Haar divided by $`\delta`$. Taking the event $`B_A`$ in this domination contradicts (1) and (3) when $`\tau_A\lt\delta`$.

For rational $`\alpha`$ reduce again modulo one and put $`\alpha=h/l`$ with $`0\le h\lt l`$. If $`h=0`$ and $`\lfloor\beta\rfloor\lt0`$, the normalized residue wraps around and $`n(q)=(k+1)q+\lfloor\beta\rfloor`$ for large $`q`$. Apart from that case we have, for large $`q`$,

```math
 l n(q)=(lk+h)q+c_r,\qquad
 c_r=l\lfloor hr/l+\beta\rfloor-hr,\qquad r=q\bmod l.
```

Thus in either case the unconditioned limit of $`X_A`$ is determined by $`Q_A`$ whenever $`A`$ contains the prime factors of $`l`$. Indeed the formulas give continuous maps on the appropriate residue cells, since division by $`l`$ on its image is continuous. So $`X_A`$ is independent of $`V_{A^c}`$ in this unconditioned limit. Its marginal is bounded by $`(k+1)\mu_A`$, where $`\mu_A`$ is the Haar projection. This follows by the argument of (2), since on all sufficiently large $`q`$ the formula for a single slope is strictly increasing. Conditioning again bounds $`\nu(B_A)`$ by $`(k+1)\tau_A/\delta`$, a contradiction.

Finally $`q\ge n/K`$ allows just finitely many positive integers $`k`$. Taking their union proves the stated theorem.

## 4. Residues chosen separately at the primes

Here is a different family, in which the endpoint marginal in the unconditioned sample need not be bounded by any multiple of Haar measure.

**Theorem.** Let $`C\ge1`$ be fixed. For each prime power $`p^e`$ prescribe a rule for a residue modulo $`p^e`$ using $`q`$ modulo an arbitrary fixed integer depending on $`p^e`$, all of whose prime factors are at most $`p^C`$. Use this rule for $`a(q)\bmod p^e`$ whenever $`p^e`$ exactly divides $`q`$. The rules at different primes need not agree in any other way. One can allow a fixed finite list of such systems, with one system used for each $`q`$. Then the same two bounded-quotient sets have logarithmic density zero.

For example, the residue at $`p^e`$ can be an arbitrary function of $`q/p^e\bmod p^e`$ and of the divisibility of $`q`$ by primes up to $`p^C`$. The number of possible residues can be unbounded. More generally the proof permits dependence on the full vector of valuations at those primes, along with any fixed finite precision of their unit parts.

**Proof.** Pass to one system as before. Put $`A=\{p:p\le y\}`$, $`F=\{p:p\le y^C\}`$. Consider the event $`H_y`$ that the second coordinate has no prime divisors in $`F\setminus A`$. Then

```math
 \nu(H_y)\longrightarrow 1/C. \tag{6}
```

Indeed, under Haar measure this is Mertens's product formula. Under $`\nu_Q`$ use its integrable density from (2) and approximate that density in $`L^1`$ by functions of finitely many coordinates. Each such function is independent of $`H_y`$ for sufficiently large $`y`$ under Haar measure.

With $`s`$ now the full $`A`$-part of the second coordinate, $`(s,b)`$ for $`b=X\bmod s`$ is a function of $`Q_F`$ almost surely under $`\nu`$. This follows on fixing the finitely many valuations in $`F`$, by the residue rules and the Chinese remainder theorem. Each set of fixed finite valuations and finite unit digits is clopen, so the actual endpoint identities pass to the limit on these cells.

For each $`(s,b)`$ put

```math
 h(s,b)=\Pr_{\mathrm{Haar}}\big(\exists d\in\mathcal D_{s,b}:
                  d\text{ has all prime factors outside }F,\ d\mid V\big).
```

Let $`g_A(x_A)`$ be the probability of $`B_A`$ at this fixed $`x_A`$ with an independent Haar valuation vector. When $`x\in S`$ and $`x\equiv b\pmod s`$ we have $`h(s,b)\le g_A(x_A)`$. Thus (1) and (2) give, for $`\epsilon>0`$,

```math
 \delta\,\nu\big(h(s,b)>\epsilon\big)\le (k+1)\tau_A/\epsilon.
```

On $`H_y`$, the witness from the proof of (3) for the actual cell $`(s,b)`$ has all prime factors outside $`F`$. Under Haar measure on the second coordinate, $`Q_F`$ is independent of the valuations outside $`F`$. Hence on cells with $`h(s,b)\le\epsilon`$ the total Haar probability of having such a witness is at most $`\epsilon`$. Using (2) for the second marginal gives

```math
 \delta\,\nu(H_y)\le \epsilon+(k+1)\tau_A/\epsilon.
```

Let $`y`$ tend to infinity, then $`\epsilon`$ decrease to zero. This contradicts (6). The same proof works for any increasing exhaustion by finite prime sets $`A`$ with a larger finite set $`F`$ for each $`A`$, provided the rules for primes in $`A`$ use only primes in $`F`$ and the products $`\prod_{p\in F\setminus A}(1-1/p)`$ stay bounded away from zero.

## 5. Arbitrarily moving ranges of quotients

The bounded-quotient conclusion extends to an arbitrary set of quotients at each modulus, even a different set at each truncation, provided their reciprocal sum stays bounded. This is a statement about first exclusions with **unbounded** quotients.

Let $`\mathcal T(q)`$ consist of the positive integers $`t`$ for which $`n=tq+a(q)`$ is first excluded by $`q`$. Define

```math
 W_Y(q)=\sum_{\substack{t\in\mathcal T(q)\\ tq+a(q)\le Y}}\frac{q}{tq+a(q)}.
```

**Theorem.** For either family of rules in Sections 3 and 4 and every fixed $`B>0`$,

```math
 \lim_{Y\to\infty}\frac1{\log Y}
 \sum_{\substack{q\in D\\q\le Y}}\frac{\min(B,W_Y(q))}{q}=0. \tag{7}
```

For instance, even if an arbitrary positive $`T(q,Y)`$ is chosen *after* seeing all first exclusions, those with $`T(q,Y)\le t\le 2T(q,Y)`$ contribute $`o(\log Y)`$ in total to the harmonic sum over excluded integers. Indeed the reciprocal sum of the positive integers in any such interval is at most two. More generally (7) handles any choices with $`\sum 1/t\le B`$ at each modulus. The bound is uniform in all these choices.

**Proof.** For $`\sigma>1`$ let

```math
 W_\sigma^{\circ}(q)=\sum_{t\in\mathcal T(q)}
       \left(\frac q{tq+a(q)}\right)^{\sigma},\qquad
 Z_\sigma=\frac1{\zeta(\sigma)}\sum_{q\in D}
          q^{-\sigma}\min(B,W_\sigma^{\circ}(q)).
```

At $`\sigma=1+1/\log Y`$, each $`n\le Y`$ has $`n^{-\sigma}\ge e^{-1}/n`$ and $`q\le Y`$ has the same bound. Thus $`\zeta(\sigma) Z_\sigma`$ dominates $`e^{-1}`$ times the unnormalized sum in (7). It suffices to prove $`Z_\sigma\to0`$.

Give the pair $`(n,q)`$ at each first exclusion mass

```math
 \frac{n^{-\sigma}}{\zeta(\sigma)}
 \min\left(1,\frac{B}{W_\sigma^{\circ}(q)}\right).
```

There is no pair to assign when the denominator is zero. The total mass is $`Z_\sigma`$. The first marginal is bounded by the unconditioned power law of Section 2, since each integer occurs at most once. The second is bounded by $`B`$ times that law. If the mass fails to tend to zero, pass to a subsequence on which it tends to $`\delta>0`$ and normalize. We may restrict to one system from the finite list before taking the limit, since a positive fraction of the mass must use one of them. Retain all the original classes in the definition of first exclusion and use $`\delta`$ for the retained limiting mass.

For a subsequential weak limit $`\nu`$ of the normalized pairs one has

```math
 \delta\nu_X\le\mu,\qquad
 \delta\nu_Q\le B\mu,\qquad \nu(X\in S)=1.
```

The third assertion follows as before, since every fixed finite set of moduli has vanishing second-marginal mass. The witness on the actual cell $`(s,b)`$ survives by (4), with the bound multiplied by $`B/\delta`$. Consequently (3) still holds. This part works for arbitrary residues and gives the lower bound $`\log(\delta^2/(B\tau_A))`$ in place of (5).

To finish, use $`A,F,H_y,h,g_A`$ as in Section 4. The inequality $`h(s,b)\le g_A(X_A)`$ gives

```math
 \delta\nu(h(s,b)>\epsilon)\le\tau_A/\epsilon.
```

For the local rules the same argument on $`H_y`$ gives $`\delta\nu(H_y)\le B\epsilon+\tau_A/\epsilon`$. This works also for any rational affine rule. Take $`F=A`$ containing the primes of the denominator $`l`$, since $`a(q)\bmod s`$ then depends only on $`q\bmod sl`$. In particular the term $`tq`$ disappears modulo $`s`$, regardless of the quotient.

For an irrational affine rule take $`F=A`$. Although $`t`$ varies, the tag $`b=X\bmod s`$ still equals $`\lfloor\alpha Q+\beta\rfloor\bmod s`$ since $`s\mid Q`$. In the **unconditioned** power law the limit of this floor together with $`Q`$ is product Haar, as in Section 3. In particular, conditional on any fixed value of the full $`A`$-part $`s`$, the limiting tag is uniform modulo $`s`$ and independent of the outside valuations. The normalized limiting law of the triple $`(s,b,V_{A^c})`$ is dominated by $`B/\delta`$ times that unconditioned limit. To see this first test a fixed cell $`(s,b)`$ and finitely many valuation conditions, using the bound on the mass at each integer $`q`$ before taking limits. Then extend by the monotone class theorem. Therefore the probability of a witness with $`h(s,b)\le\epsilon`$ is at most $`B\epsilon/\delta`$ just as for the local rules. Here $`H_y`$ is certain.

In each case (6) gives the required contradiction by taking $`y\to\infty`$ and then $`\epsilon\downarrow0`$. This proves (7).

**Where a failure would have to occur.** For every fixed $`B>0`$ the moduli with $`W_Y(q)>B`$ have reciprocal sum $`o(\log Y)`$ by (7). At the same time they account for the entire harmonic sum of first exclusions up to $`Y`$, with an error of $`o(\log Y)`$. The estimate gives no upper bound on the excess over $`B`$ at those moduli. Even a single fixed class gives divergent $`W_Y(q)`$.

## 6. Context and checks

- [DotCSV’s four Lean developments](https://github.com/dotcsv/ErdosProblems/blob/efbf9a1aee8aa74fde1d88ffca8554f38b807448/problems/25/lean/README.md) treat compatible residues, boundedly many exceptional primes per modulus, rules with bounded palettes and continuations, and binary rules depending on larger primes. The [submission record](https://github.com/dotcsv/ErdosProblems/blob/efbf9a1aee8aa74fde1d88ffca8554f38b807448/problems/25/README.md) distinguishes the reported local checks from the verdicts on earlier written proofs and links an erratum for the exceptional-prime case. These are restricted results on problem 25.

- [Chojecki, *Truncated Congruence Sieves and Erdős Problem 25*](https://www.ulam.ai/research/erdos25.pdf) uses first exclusions. The Euler-product domination in (4) is the multiples argument of Davenport and Erdős. The new step here retains both the full small-prime part of the modulus and the excluded integer on each residue cell when passing to a limit.
- Plasma AI's [profinite endpoint analysis](https://erdosproblems.ai/wiki/research/erdos_25/profinite_residue_endpoints) gives diffuse limiting residues for an anomalous set, using relative compression. Its [irrational slope results](https://erdosproblems.ai/wiki/research/erdos_25/irrational_slope_endpoints) give the stronger conclusion of natural density zero for Brjuno slopes and exhibit a Liouville slope with positive upper natural density of private endpoints. The logarithmic conclusion in Section 3 includes that example. A natural-density proof by taking an arbitrary weak limit of interval samples in (3) would miss the domination in (4).
- The [finite rational congruence templates](AFFINE-RESIDUES.md) already give survivor density in the rational case. The argument in Section 3 includes those slopes to permit mixtures with irrational rules. For arbitrary residues the [earlier study of quotient resampling](RESAMPLING-LIMIT.md) explains a different obstruction. The [multiple-residue example for Erdős 486](https://github.com/ShouqiaoW/erdos/blob/main/486/paper.tex) does not have the one-endpoint-per-modulus bound in (2) for a fixed quotient.
- A bounded source and duplicate search on 12 December 2026 used the problem page, forum, statements on both repository branches, issue [#934](https://github.com/1337isnot1337/solved-conjectures/issues/934), earlier work linked there, arXiv, title and citation searches, AI and formal-proof catalogues, and variants of the slope and first-exclusion questions. No prior proof of the unrestricted conjecture or of the two precise endpoint extensions above was identified. Some citation searches were rate limited. This is no priority guarantee.

Written partial result by Codex for Cinna Davis's research project. Author checks only. The displayed estimates are analytic and use no numerical or formal verification.
