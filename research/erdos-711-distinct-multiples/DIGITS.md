# Distinct multiples in intervals with a larger projection modulus

OpenAI Codex and Cinna Davis, 26 December 2026

## 1. The lower bound and its scale

Let $`f(n)`$ be the least integer such that for every set of $`n`$ distinct integers at least two, with maximum $`M`$, every block of $`f(n)M`$ consecutive integers contains distinct multiples, one for each integer in the set. There is no restriction on $`M`$. This is the multiplier in Erdős problem 709, <https://www.erdosproblems.com/709>. Write $`P(n)`$ and $`H(n)`$ for the least **lengths** that suffice in every block for the primes through $`n`$ and for $`1,\ldots,n`$, respectively. We count both endpoints of a block. The open-interval versions in <https://www.erdosproblems.com/860> and <https://www.erdosproblems.com/711> add one to these lengths.

Equivalently one may restrict starts to nonnegative integers, by translating a block by a multiple of the least common multiple of the inputs. Taking the infimum over real multipliers with integer block length at least the specified product changes the multiplier by at most one. Our examples fail at an integer multiple of $`M`$ and give the stated lower bounds in both conventions.

All logarithms are natural. Put

```math
 F(n)=\min\{f(n),P(n)/n,H(n)/n\},\quad
 L=\frac{\log n}{\log\log n},\quad c=\frac{\log 2}{2}.
```

Use the odd primes $`p_1,p_2,\ldots`$ in increasing order. Define

```math
 \begin{aligned}
 \delta_p&=\frac{p+1}{2p},&
 P_i&=\prod_{j\le i}p_j,& U_i&=\prod_{j\le i}\delta_{p_j}^{-1},
 \\ R&=\max\{i:P_i\le n\},&
 r&=\max\{i:P_i\le n\sqrt{U_i}\},&
 T&=\sqrt{U_r},\qquad x=p_r .
 \end{aligned}
```

**Theorem 1.** With $`\alpha=\log(4/3)/\log 2`$ we have

```math
 F(n)\ \ge\ T\exp\left(\left(\frac{c}{\alpha}+o(1)\right)
                 \frac{(\log n)^\alpha}{(\log\log n)^2}\right).
```

The change in the squarefree factor alone satisfies

```math
 \log T-cR
   =\left(c^2+o(1)\right)\frac{\log n}{(\log\log n)^2}.
```

Thus the increase from $`2^{R/2}`$ to $`T`$ exceeds, on the logarithmic scale, the entire correction from prime squares. The leading term in the logarithm of the lower bound remains $`cL`$. The order of $`f(n)`$ remains open. In particular we do not prove $`f(n)=n^{o(1)}`$.

The proof has two parts. Apply quadratic projections to every prime step in $`(n/2,n]`$. Allow a representative of a residue to lie many steps beyond the first available point. A single count of all possible indices then permits a projection modulus as large as $`nK`$ for a block of length about $`nK`$. The second part allocates this larger modulus among primes and their powers. Section 3 keeps the exact thresholds needed for the smaller improvements from higher powers. Sections 4–7 give matching-order bounds for the squarefree and explicit two-digit constructions at the specified densities, accounting for overlaps between indices. The estimates for higher powers in Section 8 and Appendix D have additional hypotheses.

### Sources and comparison

Erdős and Surányi also allowed 1 in their original problem. See their 1959 paper, §§10–12 and the summary on printed page 48, <https://users.renyi.hu/~p_erdos/1959-07.pdf#page=10>. Erdős asks for better bounds and an asymptotic formula on printed page 35 of *Some of my forgotten problems in number theory*, <https://hrj.episciences.org/125/pdf#page=2> (with the HAL cover sheet, <https://hrj.episciences.org/125/pdf#page=3>). For the distinction between a fixed start and the maximum over starts see Erdős and Pomerance, pp. 147–148, <https://math.dartmouth.edu/~carlp/PDF/matching.pdf#page=1>. Their Theorem 3 at <https://math.dartmouth.edu/~carlp/PDF/matching.pdf#page=7> bounds the required length at start $`n`$ by $`O(n\sqrt{\log n})`$. Subtracting that length from $`H(n)`$ preserves the lower estimates here up to a factor $`1-o(1)`$.

Green and Ruzsa, §5 of <https://arxiv.org/pdf/1712.02108#page=16>, use $`d^2+jd`$ simultaneously modulo many primes to construct small unions of progressions. Terence Tao discussed the connection to arithmetic Kakeya at <https://www.erdosproblems.com/forum/thread/711#post-781>. Samuel Korsky's 26 July 2026 manuscript, Theorem 1 and §3 at <https://drive.google.com/file/d/1IEGFwCs-z71KFPT21y00BWEoAT0FDgEv/view>, already gives the prime lower bound with leading constant $`c`$. He uses the primes in a short interval ending at $`n`$. Kaizhe Chen's first version, §4 of <https://arxiv.org/pdf/2607.26450v1#page=7>, uses a product of sets of progressions and gives the smaller constant $`1/50`$.

Kaizhe Chen and Samuel Korsky prove the bound with constant $`c`$ in Theorem 1.3 of <https://arxiv.org/pdf/2607.26450v2#page=2>. Their §5, <https://arxiv.org/pdf/2607.26450v2#page=7>, moves the prime interval to use the ordinary prime number theorem. Both Korsky's manuscript and the joint proof use a band of width $`D=\lfloor n/(4K)\rfloor`$, a modulus $`Q=o(D)`$ and exactly $`K`$ indices per step. Korsky records the consequence for the list $`2,\ldots,n+1`$ at <https://www.erdosproblems.com/forum/thread/709#post-9031>. The same choice of list had been used with van Doorn's earlier bound, as discussed at <https://www.erdosproblems.com/forum/thread/709#post-4802>.

Scott Duke Kominers's preliminary notes of 26 July 2026 give the two-digit map, its exact mean and the logarithmic correction with exponent $`\alpha`$ and coefficient $`c/\alpha`$ over $`2^{R/2}`$. His theorem concerns the gap between the worst start and the start at $`n`$ for the first $`n`$ integers. See his announcement at <https://www.erdosproblems.com/forum/thread/proof-claim:5148788e06174e00bb6dcdfcb7ba1587#post-8134> and Theorem 1 at <https://scottkom.com/assets/articles/Quadratic_Projections_and_Distinct_Multiples_in_Intervals.pdf#page=3>.

Kominers already uses signed indices in Lemma 5 at <https://scottkom.com/assets/articles/Quadratic_Projections_and_Distinct_Multiples_in_Intervals.pdf#page=7>. His steps can be composite, each with a private large prime, and his centered interval gives each step exactly the same index range. Lemma 8 at <https://scottkom.com/assets/articles/Quadratic_Projections_and_Distinct_Multiples_in_Intervals.pdf#page=9> imposes $`\log Q\le\log n-(\log\log n)^2`$. Lemma 10 and Proposition 11 give the recursive lift and the prime-cube improvement. We use his digit construction with a different period constraint. Our prime steps need no compatibility condition between composite moduli.

## 2. Counting all available multiples

For a step $`d\in(n/2,n]`$ take an integer representative $`0\le b_d\lt Q`$. Assume $`Q\le nK`$. Every point of $`b_d+d\mathbb Z`$ in $`[1,K(n+1)]`$ has the form $`b_d+jd`$ with $`-2K\le j\le3K`$ for $`n\ge2`$. If at index $`j`$ the possible outputs occupy a fraction at most $`\rho_j`$ of the residues modulo $`Q`$, their number in the block is at most

```math
 (K(n+1)+Q)\rho_j\le3nK\rho_j.
```

Consequently if the bounds $`\rho_j`$ are nonnegative, periodic with period $`S=o(K)`$ and mean $`\Delta`$, the whole union has size at most $`21nK^2\Delta`$ for large $`n`$. Indeed one can cover the indices by full periods of total length at most $`7K`$.

Take all primes in the band, omitting if needed those dividing $`Q`$. For $`Q\le n^{O(1)}`$ their number exceeds $`n/(3\log n)`$ eventually by the prime number theorem. When the union is smaller than this, the Chinese remainder theorem gives a single positive $`z`$ with $`z\equiv-b_d\pmod d`$ for every selected prime. All their multiples in $`(z,z+K(n+1)]`$ together occupy fewer positions than there are primes. This violates the necessary condition for a system of distinct representatives. It also defeats the lists $`1,\ldots,n`$ and $`2,\ldots,n+1`$ in the same block. In particular $`F(n)\ge K`$. The choices modulo the step primes and the calculation of the images modulo $`Q`$ are separate.

### The squarefree scale

For every selected step $`d`$, prime or composite, use the least nonnegative representative $`b_d`$ of $`d^2\bmod Q`$. At an odd prime $`p\mid Q`$, the image of $`d^2+jd`$ has fraction $`\delta_p`$ for every $`j`$ by completing the square. For a squarefree product the fractions multiply. Maximality at the two cutoffs gives

```math
 \log P_r=\log n+\log T+O(\log p_{r+1}),\qquad
 \log P_R=\log n+O(\log p_{R+1}).
```

Since $`\log T=cr+O(\log\log x)`$ by Mertens' estimate and $`r=o(x)`$, the prime number theorem gives $`p_R\sim x\sim\log n`$ and $`\log T\sim cL`$. Each intervening prime has logarithm $`(1+o(1))\log\log n`$. Thus $`r-R\sim c\log n/(\log\log n)^2`$, giving the formula for $`\log T-cR`$ in Theorem 1.

Use $`Q=P_{r-1}`$, so $`Q\le nT/x`$ and $`\Delta=1/U_{r-1}\le2/T^2`$. For $`K=\lfloor T/(20\sqrt{\log n})\rfloor`$ the preceding count proves $`F(n)\gg T/\sqrt{\log n}`$. For every integer step $`d`$ in the band, choose the least nonnegative representative of $`d^2\bmod P_{r-1}`$ as the start. With these individual choices, the same proof with $`K=\lfloor T/20\rfloor`$ gives fewer targets than steps. In that example we assert no simultaneous shift for the composite steps.

### The second digit

For $`d=a+pv\bmod p^2`$ with digits in $`[0,p-1]`$ use Kominers's map

```math
 \psi_p(d)=a^2+pv^2\pmod{p^2}.
```

The integer square $`a^2`$ contributes its carry. For $`j=c_0+pk`$, a fixed low digit $`a`$ gives a translate of the squares in the high digit. Two low digits above the same output have a relative shift uniform modulo $`p`$ as $`k`$ varies. Write $`\nu=0`$ for all inputs and $`\nu=1`$ for units. The exact mean fractions of the whole output ring occupied by these domains are

```math
 \mu_{p,0}=\frac{(p+1)(3p^2+1)}{8p^3},\qquad
 \mu_{p,1}=\mu_{p,0}-\frac{\delta_p(1-\delta_p)}p-\frac{\delta_p^2}{p^2}.
```

In fact there is one singleton and $`(p-1)/2`$ pairs of low digits. Their mean high fractions are $`\delta_p`$ and $`2\delta_p-\delta_p^2`$, respectively. Removing the branch $`a=0`$ loses $`\delta_p`$ at $`c_0=0`$ and $`\delta_p-\delta_p^2`$ at the other slopes, before division by $`p`$. The full-domain formula is Lemma 4 of <https://scottkom.com/assets/articles/Quadratic_Projections_and_Distinct_Multiples_in_Intervals.pdf#page=5>.

A bound at each individual slope also suffices for the square correction. Two translates of the squares have at least $`(p-1)/4`$ common points. For distinct translates this follows from the $`p-1`$ solutions of $`u^2-v^2=t\ne0`$, by factoring the difference and observing that each common value accounts for at most four pairs. Thus the image fraction at every slope is at most

```math
 \frac1{p^2}\left(\frac{p+1}2+\frac{p-1}2\frac{3p+5}4\right)
 =\frac{3p^2+6p-1}{8p^2}.
```

We use the mean for a more precise comparison. Put $`y=x^\alpha`$. Let $`\vartheta_o(y)`$ denote the sum of $`\log p`$ over odd primes at most $`y`$. Add a second copy of every such prime to $`P_r`$ and delete the fewest largest primes whose log product covers $`\vartheta_o(y)`$. The number deleted is

```math
 k=\frac{\vartheta_o(y)}{\log x}+O(1)+o\left(\frac y{\log^2 x}\right).
```

Indeed $`\lceil2y/\log x\rceil=o(r)`$ deletions suffice, so the deleted logarithms are uniformly $`\log x+o(1)`$ and the overshoot is at most $`\log x`$. None of the squared primes is deleted. Combine the maps by the Chinese remainder theorem, using ordinary squares at primes occurring once. Let $`Y=\Delta^{-1/2}`$, where $`\Delta`$ is the product of the corresponding $`\delta_p`$ and $`\mu_{p,\nu}`$. This is the mean of the product of the full-domain image bounds since the squared components have coprime periods. The selected rows need not fill the product domain.

From $`\log(\delta_p/\mu_{p,\nu})=\log(4/3)+O(1/p)`$ we obtain

```math
 \log(Y/T)
 =\frac{c}{\log x}\sum_{3\le p\le y}\log(y/p)
   +o\left(\frac y{\log^2 x}\right)
 \sim\frac c\alpha\frac{x^\alpha}{\log^2 x}.
```

Here and below sums indexed by $`p`$ run over primes. The sum is the integral of the odd prime counting function against $`dt/t`$ from 3 to $`y`$, asymptotic to $`y/\log y`$. This way of computing the gain avoids subtracting two prime number theorem error terms.

The new period $`Q`$ is at most $`P_r\le nT`$. The squared component has logarithm $`2\vartheta_o(y)=o(\sqrt{\log n})`$. Take $`\nu=1`$ and $`K=\lfloor Y/(20\sqrt{\log n})\rfloor`$. The gain over $`T`$ exceeds every fixed power of $`\log n`$, so $`Q\le nK`$ and the squared component is $`o(K)`$. The first count in this section proves Theorem 1.

## 3. Higher prime powers

We next optimize a sequence of guaranteed image bounds. Restricting only the outermost digit to units matters for prime steps.

For each odd $`p`$ put $`c_p=(p-1)/(2p)`$, $`d_p=(p-2)/(2p)`$ and define

```math
 \begin{aligned}
 r_{p,0}&=a_{p,0}=1,
 \\ r_{p,h}&=r_{p,h-1}(1-c_p r_{p,h-1}),
 \\ a_{p,h}&=(1-1/p)r_{p,h-1}(1-d_p r_{p,h-1})\qquad(h\ge1).
 \end{aligned}
```

For an odd positive integer $`Q`$ and a height bound $`H\ge2`$, possibly infinite, write

```math
 Y(Q)=\prod_{p^h\parallel Q}a_{p,h}^{-1/2},\qquad
 Z_H=\max\{Y(Q): Q\le nY(Q),\ h\le H\text{ for all }p^h\parallel Q\}.
```

Here a subscript on $`Z`$ bounds the exponents. Write $`w_0=1`$, $`w_j=w_{j-1}(1-w_{j-1}/2)`$ and $`\beta_j=\log(w_{j-1}/w_j)/\log 2`$.

**Theorem 2.** We have

```math
 F(n)\gg Z_\infty/\sqrt{\log n},\qquad
 \log Z_\infty\sim cL.
```

For every fixed integer $`H\ge2`$, setting $`b=\beta_{H+1}`$ gives

```math
 \log(Z_{H+1}/Z_H)
 \ge \left(\frac cb+o(1)\right)\frac{(\log n)^b}{(\log\log n)^2}.
```

In particular $`\beta_2=\alpha`$, $`\beta_3=\log(16/13)/\log2`$. The cube gain is relative to the **exact** two-digit threshold. The error term of Theorem 1 could exceed this gain. Appendix B gives a matching upper estimate for the entire remaining gain in this optimization.

### Lifting the maps

Kominers's Lemma 10 uses randomly shifted copies of an inner map, <https://scottkom.com/assets/articles/Quadratic_Projections_and_Distinct_Multiples_in_Intervals.pdf#page=13>. His Proposition 11 obtains the exponent $`\beta_3`$ and coefficient $`c/\beta_3`$ under his period constraint. The recurrence for $`w_j`$ is given at <https://scottkom.com/assets/articles/Quadratic_Projections_and_Distinct_Multiples_in_Intervals.pdf#page=16>.

Let the input be $`a+pu`$, with $`u`$ taken modulo $`p^{h-1}`$. For an inner map $`B`$ on that ring use the map

```math
 a+pu\longmapsto a^2+p(B(u)+tu+\tau_a)\pmod{p^h}.
```

Choose the shifts $`\tau_a`$ independently and uniformly in the inner ring. Also choose a single independent uniform $`t`$ common to all branches. At a fixed slope $`j`$ each branch has high image a translate of the inner image at $`j+t`$, of fraction $`\rho`$ say. This includes the carry. Conditional on $`t`$, a double low fiber loses an expected fraction $`\rho^2`$ to overlap. For all inputs there are always $`(p-1)/2`$ such fibers. For units use just $`a\ne0`$ at the outermost step. The number of doubles now depends on $`j\bmod p`$ and has mean $`(p-1)(p-2)/(2p)`$, since each pair of distinct branches meets at one low slope.

The common random $`t`$ makes the law of $`\rho`$ the same at every outer slope. Thus the mean occupied fractions are bounded by the two updates above, using $`\mathbb E\rho^2\ge(\mathbb E\rho)^2`$ and monotonicity of the updates on $`[0,1]`$. Averaging gives a fixed choice for each required map. Induction uses a full-domain inner map at each step. The first level is immediate, and $`a_{p,1}=\delta_p-p^{-2}`$, $`a_{p,2}=\mu_{p,1}`$. We can replace $`a_{p,1}`$ at primes occurring once by the pointwise bound $`\delta_p`$ at bounded total multiplicative cost, since the ratios differ from 1 by $`O(p^{-2})`$.

### Allocating the period

One more copy of $`p`$ at height $`h`$ gives log benefit $`B_{p,h}=\log u_{p,h}`$, where $`u_{p,h}=a_{p,h-1}/a_{p,h}`$. It spends $`D_{p,h}=\log p-B_{p,h}/2`$ of the budget $`\log n`$. The benefits decrease with height. Indeed for $`h\ge2`$ write $`t=r_{p,h-2}`$. Then

```math
 u_{p,h}=\frac{1-d_pt}{(1-c_pt)(1-d_pt+d_pc_pt^2)}.
```

Its log derivative in $`t`$ is positive, being

```math
 \frac{c_p}{1-c_pt}-\frac{d_p}{1-d_pt}
 +\frac{d_p(1-2c_pt)}{1-d_pt+d_pc_pt^2}.
```

The ratio tends to 1 as $`t`$ decreases to zero. At $`t=1`$ it is at most $`1/(1-c_p)\lt1/a_{p,1}`$. Since $`1/r_{p,i}\ge1+c_pi`$, we have $`B_{p,h}\le-\log(1-c_pt)=O(1/h)`$ for $`h\ge2`$, uniformly. The first factors are at most $`9/4`$. All costs are positive, and $`Y(Q)\le Q^{\log(9/4)/(2\log3)}`$ ensures the maxima exist.

Sort the permitted copies by decreasing $`B_{p,h}/\log p`$, equivalently by decreasing $`B_{p,h}/D_{p,h}`$. Take the longest initial segment that fits. It respects the order at each prime. Only finitely many copies exceed any positive ratio. The log benefit of the segment is within $`O(1)`$ of the optimum, even for unbounded heights. In fact, allowing a fraction of the next copy to fill the budget gives an upper bound by exchange in decreasing benefit per unit cost. The extra benefit is bounded by $`\log(9/4)`$.

Let $`X`$ be the last first-copy prime included. It tends to infinity. The first-copy ratios are eventually decreasing, by differentiation of $`-\log((1+1/t)/2-1/t^2)/\log t`$. All fixed first copies are eventually present. The next ratio $`\rho`$ is between the first-copy ratios at $`X`$ and the next prime, so

```math
 \rho=\frac{\log2}{\log X}+o(1/\log^2 X).
```

Here consecutive primes have quotient tending to 1. As $`u_{p,2}=4/3+O(1/p)`$, all repeated primes are at most $`X^{\alpha+\epsilon}`$ for any fixed $`0\lt\epsilon\lt1/2-\alpha`$ eventually. Their heights are $`O(\log X/\log p)`$. Thus the product $`S`$ of their **entire** powers has $`\log S=O(X^{\alpha+\epsilon})`$ by the prime number theorem. The unspent budget is bounded by the next cost, $`O(\log X)`$. The first copies have total cost $`(1+o(1))X`$, whence $`X\sim\log n`$, $`\log S\le\sqrt{\log n}`$ eventually and $`\log Z_H\sim cL`$ also for $`H=\infty`$.

For the unrestricted segment delete its last first-copy prime. This loses a bounded factor in $`Y`$ and gives $`Q\le nK`$ for $`K=\lfloor c_0 Z_\infty/\sqrt{\log n}\rfloor`$ and any fixed small $`c_0\gt0`$ eventually. The pointwise first-copy bounds and the periodic fractions for the other powers have product of mean $`O(Z_\infty^{-2})`$ by coprimality. Since $`S=o(K)`$, Section 2 proves the lower bound on $`F`$ by taking $`c_0`$ small enough.

For the last assertion of Theorem 2 use the segment at height $`H`$. For fixed $`j`$,

```math
 B_{p,j}=\beta_j\log 2+O_j(1/p).
```

The $`\beta_j`$ decrease strictly. Thus all odd primes through $`y=X^b`$ already have $`H`$ copies for large $`n`$, by the strict gap $`\beta_H\gt b`$ and positivity for each fixed prime. Add their next copies, deleting enough of the largest first-only primes to cover the added log period. The deletion count from Section 2 applies with $`X`$ in place of $`x`$. The net change in $`\log Y`$ is

```math
 \frac c{\log X}\sum_{3\le p\le y}\log(y/p)
     +o(y/\log^2 X)
 \sim \frac cb\frac{X^b}{\log^2 X}.
```

It is positive, so the new period is admissible. The bounded loss of the initial segment proves the assertion.

## 4. A sharp limiting bound for two digits

For a map $`b`$ on residues modulo $`q`$ write $`\pi_j(x)=b(x)+jx\bmod q`$. Averages over residues are uniform.

**Theorem 3.** Let $`q=p^2`$ with $`p`$ odd prime. Suppose the reduction of $`b(a+pv)`$ modulo $`p`$ depends only on $`a`$ and is a nondegenerate quadratic in $`a`$. For every subset $`E`$ of the ring,

```math
 \mathbb E_{j\bmod p^2}|\pi_j(E)|\ \ge\ \frac{3+1/p}{8}|E|.
```

The limiting constant $`3/8`$ is sharp even for subsets of the units, by the two means in Section 2 after division by the input proportion. The proof needs only that each low output has at most two branches at every slope. Kominers obtains $`1/(3-2/p)`$ for the full ring without a low-digit hypothesis in §11 of <https://scottkom.com/assets/articles/Quadratic_Projections_and_Distinct_Multiples_in_Intervals.pdf#page=17>. The theorem leaves that unrestricted local question open.

Write $`b(a+pv)=f(a)+pb_a(v)`$ using fixed representatives. For a low slope $`c_0`$ and a branch $`a`$ with $`pt`$ selected inputs, let $`r_z`$ count the selected high digits giving $`b_a(v)+c_0v=z`$. Put $`s=|\{z:r_z\gt0\}|/p`$ and $`e=p^{-1}\sum_z r_z^2`$. Averaging over $`k`$ in $`j=c_0+pk`$ makes the relative displacement of two distinct branches above one low output uniform, since their difference in low digits is a unit. Their average occupied high fraction is

```math
 s+s'-ss'=G(s)+G(s')+(s-s')^2/2,\qquad G(s)=s-s^2/2.
```

A singleton contributes $`s\ge G(s)`$. For $`t\gt0`$ let $`v=s/t`$. Cauchy's inequality gives $`e/t\ge1/v`$. Since

```math
 8G(v)-5+1/v=(1-v)(2v-1)^2/v\ge0,
```

we have $`G(s)\ge tG(v)\ge(5t-e)/8`$, valid also for an empty branch. Distinct high inputs collide at exactly one low slope. Counting ordered pairs gives $`\mathbb E_{c_0}e=t+t^2-t/p`$. The average contribution is at least $`t(4-t+1/p)/8`$. Sum over branches and multiply by $`p`$ to obtain the theorem.

**Weights from all subsets.** Suppose on a domain $`B`$ modulo $`q`$ every subset satisfies $`\mathbb E_j|\pi_j(E)|\ge\gamma |E|`$. There exist weights $`0\le v_j(a)\le q`$ of mean one in $`j`$ for each $`a\in B`$, with each load $`\sum_{a\in B:\pi_j(a)=z}v_j(a)`$ at most $`1/\gamma`$. Give each input unit supply and connect it to its $`q`$ targets $`(j,\pi_j(a))`$, each of capacity $`1/(q\gamma)`$. The hypothesis says every input subset has enough neighboring capacity. The max-flow min-cut theorem gives the required allocation after multiplication by $`q`$. In particular the mean sum of squared loads is at most $`|B|/\gamma`$.

## 5. Which obstructions the bounds describe

Fix $`B\gt0`$ and $`C\ge1`$. Let $`D\subset[n/2,n]\cap\mathbb Z`$ have size $`m\ge n/(\log n)^B`$. In mode $`\nu=1`$ require prime steps, and in mode $`\nu=0`$ allow all integer steps. Take positive integers $`K,Q`$ with $`Q\le CnK`$ and integer starts $`0\le b_d\le CQ`$. Call this family deficient if

```math
 \left|[1,Kn]\cap\bigcup_{d\in D}(b_d+d\mathbb Z)\right|\lt m.
```

The density condition is on the deficient family itself. Write $`Q=NS`$ with $`N`$ odd squarefree and $`S`$ a product of squares of distinct odd primes coprime to $`N`$, with $`\log S\le\sqrt{\log n}`$. The empty product is allowed. Require

```math
 b_d\equiv A_p d^2+B_p d+C_p\pmod p,\qquad p\nmid A_p\qquad(p\mid N).
```

At every $`p^2\mid S`$ the starts must be a fixed function of $`d\bmod p^2`$ as in Theorem 3. Call the case of $`\psi_p`$ at all such primes the explicit case.

Put $`U(N)=\prod_{p\mid N}\delta_p^{-1}`$, $`\theta_p=(1-1/p)^\nu`$, $`\theta=\prod_{p\mid S}\theta_p`$. Define

```math
 V_p=\begin{cases}
 1/\mu_{p,\nu}&\text{for the explicit map},
 \\ 1/(\theta_p\gamma_p)&\text{for an arbitrary upper digit},
 \end{cases}
 \qquad \gamma_p=(3+1/p)/8,\qquad
 Y_V(Q)^2=U(N)\prod_{p\mid S}V_p.
```

Let $`\mathcal T_\nu`$ and $`\mathcal T_\nu^+`$ be the maxima of $`Y_V(Q)`$ subject to the conditions on the factorization, the size of $`S`$ and $`Q\le nY_V(Q)`$, using respectively the first and second choices throughout. These maxima exist since each local factor is absolutely bounded and $`\omega(Q)=o(\log Q)`$, where $`\omega`$ counts distinct prime factors.

**Theorem 4.** Deficiency with $`K\ge T/\log n`$ implies

```math
 K^2\ll_{B,C} \frac{n}{m(\log n)^{2\nu}}Y_V(Q)^2. \qquad (1)
```

For any $`K`$, deficiency implies

```math
 K\ll_{B,C} \frac{\sqrt{n/m}}{(\log n)^\nu}
 \begin{cases}
 T & (S=1),
 \\ \mathcal T_\nu & \text{in the explicit case},
 \\ \mathcal T_\nu^+ & \text{for arbitrary upper digits}.
 \end{cases}
```

Both two-digit thresholds $`\mathcal T`$ satisfy

```math
 \log(\mathcal T/T)\sim\frac c\alpha\frac{x^\alpha}{\log^2 x}.
 \qquad (2)
```

For $`m\asymp n`$ in mode zero and $`m\asymp n/\log n`$ in mode one (take $`B\gt1`$ for prime examples), the squarefree and explicit two-digit bounds are attained up to constant factors. The latter mode gives actual multiples under one shift. In mode zero the starts need not arise from one shift. Appendix A reduces the loss for arbitrary upper digits.

### Deductions from (1)

Both maxima are at least $`T`$, so $`K\lt T/\log n`$ is harmless. Otherwise (1) implies $`Q\ll_{B,C} nY_V(Q)(\log n)^{B/2}`$. If needed delete a fixed integer number $`b\gt B+2`$ of primes of $`N`$ exceeding $`\sqrt{\log n}`$, or all such primes if there are fewer. In the former case the period drops by at least $`(\log n)^{b/2}`$ at a loss at most $`2^{b/2}`$ in $`Y_V`$. In the latter the remaining log period is $`O(\sqrt{\log n})`$. Either way the new period fits its budget.

For $`S=1`$ the maximum is within a constant factor of $`T`$. Indeed $`\log(2t/(t+1))/\log t`$ decreases for $`t\ge3`$, since $`\log(2t/(t+1))-\log t/(t+1)`$ is positive at 3 and increasing. Thus the initial segment argument of Section 3 for first copies with benefits $`\log(1/\delta_p)`$ gives exactly the prefix through $`x`$ and loses bounded log benefit.

For (2) the construction in Section 2 works with either choice since $`\log(V_p\delta_p)=\log(4/3)+O(1/p)`$. For the upper bound let $`\lambda=\log(2x/(x+1))/\log x`$. Subtract $`\lambda\log p`$ from the log benefit of each copy. The positive first-copy remainders are included in $`P_r`$. Thus at a maximizing $`Q`$,

```math
 2\log(\mathcal T/T)
 \le \lambda\log(Q/P_r)+
      \sum_{p\ge3}(\log(V_p\delta_p)-\lambda\log p)_+ .
```

The sum vanishes above $`\sqrt x`$ for large $`x`$. Through this cutoff, replacing the two coefficients by $`\log(4/3)`$ and $`\log2/\log x`$ costs $`O(\log\log x)`$ in total by Mertens' estimate and $`\vartheta_o(\sqrt x)=O(\sqrt x)`$. This leaves the prime sum from Section 2 with twice its coefficient. Since $`\log(Q/P_r)\le\log(\mathcal T/T)+O(\log x)`$ and $`\lambda=o(1)`$, (2) follows.

For attainment start with a maximizing explicit period. If $`Q\gt n^{1/2}`$ delete a prime of $`N`$ above $`(\log n)^{3/4}`$, which exists by the prime number theorem and the bound on $`S`$. This costs at most $`\sqrt2`$ in $`Y_V`$. Now $`Q\le nK`$ for $`K=\lfloor c_0\mathcal T_\nu/(\log n)^{\nu/2}\rfloor`$ with fixed sufficiently small $`c_0\gt0`$ and large $`n`$. Use the band in Section 2 with all integers or with primes omitting those dividing $`Q`$. The mean fraction is at most $`2/\mathcal T_\nu^2`$, since the squared part has period $`S=o(K)`$ and first primes give the pointwise bounds. Section 2 gives deficiency in both modes with the prescribed maps. For the squarefree case use the quadratic starts chosen there. The all-integer example works for every fixed $`B>0`$, the prime example for $`B>1`$, and both allow $`C=1`$.

Finally $`Z_2\asymp\mathcal T_1`$. The explicit periods fit the $`Z_2`$ budget because $`a_{p,2}=\mu_{p,1}`$ and $`a_{p,1}\le\delta_p`$. Conversely the height-two initial segment has the required small $`S`$. Replacing its first-only factors by $`\delta_p`$ costs a bounded product, covered in the budget by removing one last first-only prime. Theorem 2 therefore gives

```math
 F(n)\ge\mathcal T_1\exp\left(\left(\frac c{\beta_3}+o(1)\right)
                  \frac{(\log n)^{\beta_3}}{(\log\log n)^2}\right).
```

## 6. Weights and collisions at one index

We prove (1). All implied constants in Sections 6–7 may depend on $`B,C`$. We assume $`K\ge T/\log n`$, so $`\log K\ge(c+o(1))L`$ and $`S=K^{o(1)}`$.

A single row has at least $`K`$ points, hence $`K\lt m`$. Take the largest even number at most $`K`$ of successive points in each row. Chen and Korsky's Lemma 2.1, <https://arxiv.org/pdf/2607.26450v2#page=3>, gives $`K^3\ll\kappa^2m`$, where $`\kappa`$ is the maximum number of steps dividing a positive integer at most $`Kn\le n^2`$. The divisor bound gives $`K\le n^{1/3+o(1)}`$. Put

```math
 s=\omega(N)\le(4/3+o(1))L,\qquad
 A=\prod_{p\mid N}(1+1/p),\qquad U(N)=2^s/A.
```

The bound on $`s`$ follows by comparison with a primorial. Products $`\prod_{p\mid Q}(1+a/p)`$ for fixed $`a\gt0`$ are bounded by fixed powers of $`\log n`$.

In prime mode omit the $`O(\log Q)`$ possible steps dividing $`Q`$. Every remaining row contains at least $`K`$ consecutive indices with $`|j|\le 2(C^2+1)K`$ by the bounds on the starts. Discard $`|j|\lt K/8`$ and keep the longer piece. It contains a full cell of a fixed grid of width $`\lfloor K/16\rfloor`$. There are boundedly many possible cells. We obtain a set $`D_0`$ of $`\gg_C m`$ rows with a common interval $`J`$ of $`\asymp_C K`$ indices of one sign, $`|j|\asymp_C K`$. Each point $`b_d+jd`$ so retained belongs to the original deficient union.

### The squared component

At $`p^2`$ take the domain of all residues or the units, of proportion $`\theta_p`$. For arbitrary upper digits use Section 4 with $`\gamma_p`$. Dividing the mean energy there by $`p^2`$ gives at most $`\theta_p/\gamma_p=\theta_p^2V_p`$.

For the explicit map weight each input by the reciprocal of its fiber size on the domain, times $`\theta_p/\mu_{p,\nu}`$. All occupied values have this same scaled load, so the mean energy divided by $`p^2`$ is $`\theta_p^2/\mu_{p,\nu}`$. We need a lower bound on the mean weight **at each input**.

At input $`a+pv`$ the high fiber within its branch has size $`h=1`$ at $`c_0=-2v`$, otherwise $`h=2`$. The branch is alone at $`c_0=-2a`$ and, for units, also at $`c_0=-a`$, distinct since $`a\ne0`$ there. If paired, the other branch adds a multiplicity $`Y`$ with probabilities $`((p-1)/(2p),1/p,(p-1)/(2p))`$ at $`0,1,2`$ over $`k`$. Put $`D(h)=1/h-\mathbb E(1/(h+Y))`$. The unscaled mean is

```math
 \mathbb E_{c_0,Y}\frac1{h+Y}+\frac{1+\nu}{p}D(2)
 +\Pr_{c_0}(\text{alone},\ h=1)(D(1)-D(2)),
```

where the first term uses the indicated law of $`Y`$ independently. Only the last term varies with the input. Its coefficient is nonnegative because $`Y/(h(h+Y))`$ decreases with $`h`$. The probability averaged over the domain is $`(1+\nu)/p^2`$. The domain average of the unscaled mean is $`\mu_{p,\nu}/\theta_p`$ by counting images. Thus every scaled mean is at least $`1-O(p^{-2})`$, with a positive absolute lower bound for small primes since fibers have size at most four.

Multiply these weights over $`S`$, extending by zero outside the domains, and call the result $`v_j(a)`$. Write $`b_S`$ for the prescribed function modulo $`S`$. Each allowed input has mean weight $`\gg1`$ and $`0\le v_j(a)\le S`$. By the Chinese remainder theorem

```math
 B_j=\frac1S\sum_{z\bmod S}
 \left(\sum_{\substack{a\bmod S\\ b_S(a)+ja\equiv z\bmod S}}v_j(a)\right)^2,
 \qquad \mathbb E_{j\bmod S}B_j\le\theta^2\prod_{p\mid S} V_p .
 \qquad (3)
```

Take $`v_j=B_j=1`$ for $`S=1`$.

### The squarefree component and the first moment

For $`p\mid N`$ put $`\sigma_p=-(B_p+j)/A_p\bmod p`$. The partner of $`d`$ in the quadratic fiber is $`\sigma_p-d`$. Give weight 2 if $`2d=\sigma_p`$ or, only in prime mode, if $`d=\sigma_p`$. Give weight 1 otherwise. Count an overlap of these conditions only once. Let $`w_j(d)`$ be the product. Each retained step has $`1+\nu`$ favorable slope residues at each prime. Expanding the product over $`t\mid N`$ yields $`(1+\nu)^{\omega(t)}`$ slope classes modulo $`t`$. For $`t\le |J|/(2S)`$, each such class includes full $`S`$ cycles of total length at least $`|J|/(2t)`$ in its progression, by coprimality. Hence

```math
 \sum_{j\in J}w_j(d)v_j(d)\gg K\prod_{p\mid N}(1+(1+\nu)/p)
 \asymp K A^{1+\nu}.
```

Indeed under divisor weights $`(1+\nu)^{\omega(t)}/t`$ the mean $`\log t`$ is $`O(\sum_{p\mid N}(\log p)/p)=O(\log\log n)`$ by comparison with the smallest primes. The tail above the cutoff is negligible by Markov's inequality.

For fixed $`j`$ the square of the squarefree weight expands with at most two special residues of coefficient 3 per prime. Thus

```math
 \sum_{1\le d\le n}w_j(d)^2\le n\prod_{p\mid N}(1+6/p)+7^s.
```

Set $`w_j(d)`$ to zero above $`S(\log n)^{B+C_1}`$ for a sufficiently large fixed $`C_1`$. The lost first moment at each $`j`$ is at most the last square sum times $`S`$ divided by the cutoff, hence $`o(m)`$. The retained product weights are at most $`K^{o(1)}`$. Let $`M_j(z)`$ be their total at the integer $`z=b_d+jd`$ from $`D_0`$, and let $`E_{jj'}=\sum_z M_j(z)M_{j'}(z)`$. Cauchy's inequality on fewer than $`m`$ targets gives

```math
 mK^2 A^{2+2\nu}\ll\sum_{j,j'\in J}E_{jj'}. \qquad (4)
```

### Equal indices

We claim

```math
 E_{jj}\ll\frac nK\,2^s A B_j\left(\frac A{\theta\log n}\right)^{2\nu}+o(mK).
 \qquad (5)
```

Diagonal row pairs cost $`nK^{o(1)}=o(mK)`$. For the rest take $`h=d'-d\gt0`$, counting the two orientations at a factor of two. The bound on the starts gives $`h\le H_0=\min(n,C_2Q/K)`$ for fixed $`C_2`$. Put $`g=(h,N)`$, $`R'=N/g`$ and $`h=gu`$. At primes of $`R'`$ one must have $`u\ne0`$ and $`2d+gu=\sigma_p`$ modulo $`p`$. Thus for fixed $`g`$ the unweighted count is at most

```math
 (H_0/g)(n/R'+1)\ll n(1+S/K).
```

We may omit $`g\lt n^{.01}`$ or $`R'\lt n^{.01}`$ at cost $`o(mK)`$ even after truncation. Indeed such a small divisor has at most $`(.01+o(1))L`$ prime factors. Summing the binomial coefficients for subsets of at most that size in at most $`(4/3+o(1))L`$ primes gives at most $`\exp((.01\log(400e/3)+o(1))L)\le\exp(.06L)`$ choices on either side. Here $`e`$ is the base of natural logs.

In the remaining range drop the truncation to get a nonnegative majorant. Count in $`1\le d\le n`$, $`1\le u\le H_0/g`$. Each pair of residues $`(d,d+gu)`$ on $`S`$ fixes one pair $`(d,u)`$ there. Summing the weighted pairs of equal image gives local density $`B_j/S`$. At primes of $`N`$ the factors on $`g`$ and on $`R'`$, with the factor $`1/p`$ for the linear equation on $`R'`$ taken out, are as follows.

```math
 \begin{array}{c|cc}
  &p\mid g&p\mid R'\\ \hline
 \nu=0 &1+3/p&1-1/p
 \\ \nu=1,\ \sigma_p\ne0&1+5/p&1-3/p
 \\ \nu=1,\ \sigma_p=0&1-1/p&1-1/p
 \end{array}
```

On $`g`$ the residues coincide, so special inputs have product weight 4. In prime mode exclude zero, leaving two special residues when $`\sigma_p\ne0`$ and none when $`\sigma_p=0`$. On $`R'`$ there is no special input for an admissible pair. Prime mode excludes the two zero endpoints as well as $`u=0`$, three exclusions when $`\sigma_p\ne0`$ and one otherwise. Each row of the table sums to at most $`2+2/p`$.

### Sifting the two prime conditions

In prime mode take $`Z=n^{.001}`$ and support real coefficients $`\lambda_a`$ on squarefree $`a\le Z`$ coprime to $`Q`$. On this divisor-closed support put

```math
 G_0=\sum_t1/\varphi(t),\qquad
 y_t=\sum_{t\mid a}\lambda_a/a=\mu(t)/(\varphi(t)G_0),
```

where $`\mu`$ is the Möbius function. Inversion gives $`\lambda_1=1`$ and $`|\lambda_a|\le a/\varphi(a)`$ by writing multiples as $`a`$ times a coprime factor. Expanding $`(a,b)=\sum_{t\mid(a,b)}\varphi(t)`$ yields

```math
 V=\sum_{a,b}\frac{\lambda_a\lambda_b}{[a,b]}
  =\sum_t\varphi(t)y_t^2=\frac1{G_0}\ll\frac A{\theta\log n}.
```

Here brackets denote least common multiple. To see the last estimate, group the harmonic sum through $`Z`$ by the radical of the part coprime to $`Q`$. Allowing all positive exponents on each such radical bounds the sum by $`G_0\prod_{p\mid Q}(1-1/p)^{-1}\ll G_0 A/\theta`$.

Multiply the nonnegative majorant by

```math
 \left(\sum_{a\mid d}\lambda_a\right)^2
 \left(\sum_{b\mid d+gu}\lambda_b\right)^2.
```

This equals one on the original prime pairs since both primes exceed $`Z`$. For expanded terms put $`l=[a_1,a_2]`$, $`k=[b_1,b_2]`$. Since $`(g,lk)=1`$, the two divisibilities require $`u=0\bmod(l,k)`$ and then one residue of $`d\bmod[l,k]`$. Thus the density is $`1/(lk)`$, independent of the conditions modulo $`Q`$. The two forms contribute exactly $`V^2`$. For mode zero take only $`\lambda_1=1`$ and $`V=1`$.

For completeness, expand the exclusions on $`R'`$ by inclusion and exclusion in $`u`$ and the factors on $`g`$ as constants and residue indicators in $`d`$. There are at most three exclusions or special residues per prime, with bounded coefficients. For each pair on $`S`$ and each signed term, $`u`$ lies in a single class and then $`d`$ lies in a single class of modulus divisible by $`R'`$ and independent of $`u`$. Counting $`d`$ first and replacing both counts by length divided by modulus incurs error $`O(n/R'+H_0/g+1)=O(n^{.99})`$. The total absolute coefficients, including the choices of $`g`$ and weighted pairs on $`S`$, are at most $`Z^4 S^{O(1)}\exp(O(s))n^{o(1)}=n^{.004+o(1)}`$. The summed error is $`o(mK)`$.

For each $`g`$ the main term is $`(nH_0/N)(B_j/S)V^2`$ times the product of the appropriate entries in the table. All main terms are nonnegative. Extend their sum to all divisors and use the row sums to bound the product by $`2^s A`$ after summation. Since $`H_0\ll NS/K`$, this proves (5).

## 7. Collisions between different indices

We show

```math
 \sum_{\substack{j,j'\in J\\ j\ne j'}}E_{jj'}
 \ll \sum_{j\in J}E_{jj}+o(mK^2). \qquad (6)
```

Outside a set of exceptional pairs it suffices to count without weights, paying $`K^{o(1)}`$ for the retained weights. For those counts keep only the congruences modulo $`N`$ and the strip $`|jd-j'd'|\le CQ`$.

### A count along lines

Put $`g=(|j|,|j'|)`$, $`u=j/g`$, $`v=j'/g`$, $`P_*=(N,|u^2-v^2|)`$. The indices have the same sign and are distinct. For fixed $`h=ud-vd'`$ with $`|h|\le CQ/g`$, all integer solutions are $`(d_0+vl,d'_0+ul)`$ for $`l`$ in an interval of length $`O(ng/K)`$. At $`p\mid N`$ the congruence in $`l`$ is quadratic with at most two roots unless $`p\mid P_*`$. Then $`u=\pm v\ne0\bmod p`$, and the linear coefficient

```math
 2A_p(vd_0-ud'_0)+B_p(v-u)
```

vanishes at only one $`h=h_p\bmod p`$ since $`vd_0-ud'_0=\pm h\bmod p`$. The terms involving the slopes cancel. The root count is at most

```math
 2^{s-\omega(P_*)}\prod_{p\mid P_*}(1+p\,\mathbf1_{h\equiv h_p\bmod p}).
```

For each divisor $`t\mid P_*`$ in the expansion there are $`O(Q/(gt)+1)`$ choices of $`h`$. Summing and counting $`l`$ gives the bound

```math
 \ll 2^s(Q/g+P_*)(ng/(KN)+1)
 \ll 2^s S\big((n/K)(1+g)+N\big). \qquad (7)
```

The sum of $`g`$ over index pairs is $`O(K^2\log(2K))`$ by summing over common divisors. Thus (7) suffices if $`N\le n^{.1}`$, since then $`s\le(.1+o(1))L`$. It also suffices if $`N\le n^{.9}`$ and $`K\ge n^{.001}`$. In both cases the sum, including weights, is $`o(mK^2)`$.

### Exceptional pairs in the remaining ranges

Let $`E`$ be the product of primes $`p\mid N`$ with $`p\mid(j-j')(j+j'+2B_p)`$. Set aside $`E\gt n^{.05}`$. If $`K\lt n^{.001}`$, fix $`j`$. Each such neighbor $`j'`$ contributes primes satisfying the second condition with log product at least $`(.049-o(1))\log n`$, since primes dividing $`j-j'`$ account for at most $`(.001+o(1))\log n`$. The intersection for two neighbors divides their nonzero difference and hence has log product at most $`(.001+o(1))\log n`$. Forty neighbors would require a union of log mass at least

```math
 (40\cdot .049-\tbinom{40}2\cdot .001-o(1))\log n
 =(1.18-o(1))\log n\gt\log N.
```

The bounded degree and $`2E_{jj'}\le E_{jj}+E_{j'j'}`$ give the first term in (6).

For $`K\ge n^{.001}`$ each $`j`$ has at most $`O(3^s(Kn^{-.05}+1))`$ such neighbors by summing over divisors $`t\mid N`$ above $`n^{.05}`$ with at most $`2^{\omega(t)}`$ slope classes modulo $`t`$. The crude bound per $`g`$ in Section 6 gives $`E_{jj}\le n^{1+o(1)}`$ uniformly, even with weights. By Cauchy's inequality the sum over these pairs is $`o(mK^2)`$.

### Counting in boxes

For the remaining pairs $`E\le n^{.05}`$. At $`p\mid N`$, completing squares in

```math
 A_p d^2+(B_p+j)d=A_p d'^2+(B_p+j')d'\pmod p
```

gives an invertible affine change to $`XY=\lambda_p`$, with $`\lambda_p\ne0`$ exactly at primes outside $`E`$. The total number of solutions modulo $`N`$ is at most $`N2^{\omega(E)}`$. For a frequency pair $`(l,k)\bmod N`$ the unnormalized exponential sum over the solutions has absolute value at most

```math
 2^s\sqrt{NE}\sqrt{(N,l,k)}. \qquad (8)
```

Indeed for a nonzero parameter and two nonzero frequency coordinates on the hyperbola this is Weil's bound for a Kloosterman sum, stated in Harcos, Theorem 1, <https://users.renyi.hu/~gharcos/weil.pdf#page=1>. One nonzero coordinate gives absolute value one. Affine changes contribute phases and permute frequencies, preserving simultaneous vanishing. A trivial frequency or exceptional prime costs at most $`2p`$. Multiplication proves (8).

For intervals $`I,I'`$ of at most $`N`$ consecutive integers each, Fourier inversion now bounds the count by

```math
 \frac{|I||I'|}{N}2^{\omega(E)}
   +O(4^s\sqrt{NE}\log^2(2N)).
```

For clarity, at nonzero frequencies divisible by $`t\mid N`$ the absolute interval transforms sum to $`O((N/t)\log(2N))`$ by the geometric series bound. At zero the bound is $`N`$. For pairs divisible in both coordinates by $`t`$, omitting only the origin and dividing by $`N^2`$, the product costs $`O(\log^2(2N)/t)`$, including the axes. Majorize $`\sqrt{(N,l,k)}`$ by the sum of $`\sqrt t`$ over common divisors, and use $`\sum_{t\mid N}t^{-1/2}\le2^s`$.

Partition the first coordinate into intervals of length about $`Q/K`$. The strip then lies in $`O(1+nK/Q)`$ boxes of side lengths $`O(Q/K)`$, since both indices have magnitude comparable to $`K`$. Here $`Q/K\gg1`$ in the remaining ranges and $`Q/K=o(N)`$. The main terms total $`O((n/K)S2^{\omega(E)})`$ per pair since $`Q\ll nK`$. We have $`\omega(E)\le(.05+o(1))L`$, so this is $`o(m)`$ even after weighting. The summed box errors per pair are at most

```math
 n^{1+.025+o(1)}K/\sqrt N .
```

This is at most $`n^{.976+o(1)}`$ for $`K\lt n^{.001}`$, $`N\gt n^{.1}`$ and at most $`n^{.909+o(1)}`$ for $`K\le n^{1/3+o(1)}`$, $`N\gt n^{.9}`$. The savings absorb the weights. This proves (6).

Since $`S=o(K)`$, (3) gives $`\sum_{j\in J}B_j\ll K\theta^2\prod_{p\mid S}V_p`$. Substitute in (5), (6) and (4). After cancellation of $`A^{2+2\nu}`$ and use of $`\theta=1`$ in mode zero, this is (1). This completes the proof of Theorem 4.

## 8. Limits of the comparison

**One arbitrary auxiliary function.** Keep the squarefree part of Theorem 4 but allow any odd $`S`$ coprime to $`N`$ with $`\log S\le(\log n)^\eta`$ for fixed $`0\lt\eta\lt1`$. A single function modulo $`S`$ may mix all its coordinates. With $`K\ge T/\log n`$ the proof still gives

```math
 K^2\ll_{B,C,\eta}\frac{n}{m(\log n)^{2\nu}}
 U(N)\left(\frac S{\varphi(S)}\right)^{2\nu}\tau(S),
```

where $`\tau`$ counts positive divisors. Use weights one on the domain and zero elsewhere, with $`\theta=(\varphi(S)/S)^\nu`$. The mean of $`B_j`$ is at most $`\tau(S)`$. Indeed for a fixed input and difference $`h`$, at most $`(h,S)`$ slopes modulo $`S`$ give a collision, so the mean full fiber size at the input is at most

```math
 D(S)=\frac1S\sum_{h\bmod S}(h,S)=\sum_{t\mid S}\frac{\varphi(t)}t\le\tau(S).
 \qquad (9)
```

The other uses of the size of $`S`$ only require $`S=K^{o(1)}`$.

In particular, writing $`\alpha_*=\log(3/2)/\log 2`$, we obtain

```math
 \log(K/T)\le\left(\frac c{\alpha_*}+o(1)\right)
                       \frac{x^{\alpha_*}}{\log^2 x}.
```

Indeed $`2\log K\le\log\tau(Q)+O_B(\log\log n)`$. Use the subtraction by $`\lambda\log p`$ from Section 5. The first-copy benefits $`\log2`$ in place of $`\log(1/\delta_p)`$ cost $`O(\log\log n)`$ in total. For copy $`i\ge2`$ the marginal factor is $`(i+1)/i`$. The positive remainders for the second copies give the same integral with $`\alpha_*`$ replacing $`\alpha`$. More explicitly the terms vanish above $`x^{\alpha_*+\epsilon}`$ for fixed small $`\epsilon\gt0`$, and replacing $`\lambda`$ by $`\log2/\log x`$ through that cutoff costs $`o(1)`$. Higher positive remainders require $`p\le x^{\alpha+o(1)}`$ and $`i=O(\log x)`$, so even their sum before subtraction is negligible on the stated scale. Finally $`\log(Q/P_r)\le\log(K/T)+O(\log x)`$. This estimate applies to the initial segments in Section 3 with $`\eta=1/2`$ but leaves a gap above their square correction. We do not assert that every period in the abstract maximization defining $`Z_H`$ satisfies the hypotheses here.

**Why control the period?** Take any finite collection of odd prime steps $`d\le n`$ and prescribe arbitrary residues $`r_d\bmod d`$. Choose a nonnegative integer $`u`$ avoiding $`r_d`$ modulo every $`d`$. Dirichlet's theorem and the Chinese remainder theorem give arbitrarily large primes $`Q`$ with $`Q\equiv2(r_d-u)\pmod d`$ simultaneously, since the class is reduced. For $`Q\gt n^2+2u`$, set

```math
 b_d=(Q+d^2)/2+u.
```

These are integers in $`[0,Q)`$, have the prescribed residues modulo the steps and obey one nondegenerate quadratic rule modulo $`Q`$. With no bound on the period, even the squarefree prescription therefore includes arbitrary prime residues.

Neither the dyadic concentration of the steps nor the lower bound on the size of the deficient family follows merely from Hall's theorem. The estimates above impose structure on that family and its lifts. They give no upper bound of order $`\exp((c+o(1))L)`$ for unrestricted distinct multiples.

## Appendix A. A finite-prime refinement for arbitrary upper digits

The proofs of Theorems 1–4 do not use the appendices. The first improves the loss in Theorem 4. For every subset of the domain in mode $`\nu`$, Theorem 3 holds with

```math
 \gamma_p=\frac38+\frac{1/4+(1+\nu)/12}{p}-O(p^{-2}).
 \qquad (10)
```

The constant is absolute. Use Theorem 3 at small primes. Consequently in the arbitrary upper-digit case,

```math
 K\ll_{B,C}
 \mathcal T_\nu\,(\log\log n)^{(1+\nu)/18}
       \frac{\sqrt{n/m}}{(\log n)^\nu}.
 \qquad (11)
```

Here $`\mathcal T_\nu`$ is the explicit threshold. This leaves a possible loss over constant factors.

Use $`s,t,e,v,G`$ from Section 4 for a nonempty branch and set $`z=1/p`$, $`u=e/t`$. The affine bound for $`G(s)/t`$ was $`1/2-(u-1)/8`$. For $`t\lt1`$ its mean is at least $`3/8+z/4`$ since $`t\le1-z`$. At $`t=1`$ we claim

```math
 4(1-v)^2\le (1-z)(u-1)+4z^2 \quad(p\ge11).
```

For each integer $`l\ge1`$, summing $`(r-l)(r-l-1)\ge0`$ over occupied multiplicities gives $`u\ge2l+1-l(l+1)v`$. For $`v\ge(1+z)/2`$ use $`l=1`$. For $`v\le1/3`$ use $`u\ge1/v`$ and $`4v(1-v)\le8/9\le1-z`$. From $`1/3`$ to $`(1-z)/2`$ use $`l=2`$. The concave difference $`(1-z)(4-6v)/4-(1-v)^2`$ is nonnegative at the left endpoint and equals $`-z^2`$ at the right. A full branch has $`v`$ an integer multiple of $`1/p`$, so no point lies in the remaining open gap. Hence the full branch has affine minorant $`1/2-(1-z)(u-1)/8-z^2/2`$, of mean at least $`3/8+z/4-O(z^2)`$.

For a low quadratic $`Aa^2+Ba+C`$, each allowed branch is alone on the ambient domain for $`1+\nu`$ low slopes, namely $`-B-2Aa`$ and, on units, $`-B-Aa`$. At these slopes it contributes $`v`$ after normalization. The integer estimates with $`l=2`$ above $`1/3`$ and $`l=3`$ below give $`v+(u-1)/8\ge7/12`$. Thus the gain over the partial-branch minorant is at least $`1/12`$. For a full branch use $`v+(1-z)(u-1)/8\ge(1-z)7/12`$ to get a gain of $`1/12-O(z)`$. Averaging proves (10).

From Section 2,

```math
 \mu_{p,\nu}/\theta_p=\frac38+\frac{3+\nu}{8p}+O(p^{-2}),\qquad
 \frac{\mu_{p,\nu}}{\theta_p\gamma_p}
 \le1+\frac{1+\nu}{9p}+O(p^{-2}).
```

The sum of reciprocals of primes in $`S`$ is at most $`\log\log\log n+O(1)`$ by using the smallest primes and Mertens' estimate. Taking the square root of the product of the ratios gives the factor in (11). Apply (1) with (10) via the weight construction. In comparing with the explicit budget the extra factor is smaller than a fixed power of $`\log n`$, so deleting a bounded number of large first-only primes as in Section 5 still suffices.

## Appendix B. Total gain beyond a fixed height

For fixed $`H\ge2`$ and $`b=\beta_{H+1}`$,

```math
 \log(Z_\infty/Z_H)\sim\log(Z_{H+1}/Z_H)
 \sim\frac cb\frac{(\log n)^b}{(\log\log n)^2}.
 \qquad (12)
```

This compares the guarantees from the recurrence. It makes no optimality assertion about other maps or sharper estimates of their image fractions.

Use the height-$`H`$ initial segment, $`X`$ and next ratio $`\rho`$ from Section 3. For each copy,

```math
 B_{p,j}-\rho\log p=(1-\rho/2)B_{p,j}-\rho D_{p,j}.
```

All positive remainders through height $`H`$ are included in the segment, and it leaves $`O(\log X)`$ unused budget. Comparing any unrestricted feasible period with this segment and bounding its benefit by the height-$`H`$ optimum on the subtracted side gives

```math
 2(1-\rho/2)\log(Z_\infty/Z_H)
 \le O(1)+\sum_{j\gt H}\sum_{p\ge3}(B_{p,j}-\rho\log p)_+ .
```

Choose $`\beta_{H+2}\lt b'\lt b`$. All terms from height $`H+2`$ on vanish for $`p\gt X^{b'}`$ eventually, by the fixed-height asymptotic and decreasing benefits. There are $`O(\log X)`$ contributing heights per smaller prime, so this tail is $`o(X^b/\log^2 X)`$. At height $`H+1`$ all positive terms occur below $`2y`$ with $`y=X^b`$, since $`\rho\log(2y)-b\log2\sim(\log2)^2/\log X`$. Replacing the benefit by $`b\log2`$ and $`\rho`$ by $`\log2/\log X`$ costs at most $`O_H(\log\log X)+o(\vartheta_o(2y)/\log^2 X)`$. The remaining sum is

```math
 \frac{\log2}{\log X}\sum_{3\le p\le y}\log(y/p)
 \sim\frac{\log2}{b}\frac{X^b}{\log^2 X}.
```

Together with Theorem 2 and monotonicity in the allowed height this proves (12).

## Appendix C. A limit for sums of image sizes

Let $`Q=\prod_i q_i\ll nK`$ consist of pairwise coprime blocks $`2\le q_i\le K`$. Allow arbitrary maps $`b_i`$ on the individual blocks. For a nonempty fixed set $`E\subseteq\prod_i\mathbb Z/q_i\mathbb Z`$ let $`Y_j(E)`$ be its image under the coordinate maps $`x_i\mapsto b_i(x_i)+jx_i`$. For a consecutive interval $`J`$ of $`\asymp K`$ indices and $`\log K\ge\epsilon L`$ for fixed $`\epsilon\gt0`$,

```math
 \frac1{|J|}\sum_{j\in J}\frac{|Y_j(E)|}{|E|}
 \ge \frac{\exp(-o(L))}{\tau(Q)}. \qquad (13)
```

For a fixed input $`x`$, bound its fiber in $`E`$ by the product of its full coordinate fiber sizes $`m_{i,j}(x_i)`$. For each $`j`$ the mean over uniform $`x\in E`$ of the reciprocal of its actual fiber size equals $`|Y_j(E)|/|E|`$. The arithmetic-geometric mean inequality therefore bounds the left side below by

```math
 \exp\left(-\sum_i\mathbb E_{x,j}\log m_{i,j}(x_i)\right).
```

For fixed $`x_i`$, (9) and periodicity bound the mean fiber size by $`D(q_i)(1+q_i/|J|)`$. Apply Jensen's inequality. The sum of the extra logarithms is

```math
 O\left(\frac{\log(nK)}{\log K}+\frac{\log(nK)}{\sqrt K}\right)=o(L)
```

by separating the blocks above $`\sqrt K`$ from the smaller ones. This proves (13) without independence of the coordinates.

Consequently any certificate requiring $`K\sum_{j\in J}|Y_j(E)|/|E|\le\exp(o(L))`$ forces $`\log K\le(c+o(1))L`$. Indeed a violating sequence has $`\log K\gg L`$ and hence $`2\log K\le\log\tau(Q)+o(L)`$. For $`Q\le X`$, the elementary bound

```math
 \log\tau(Q)\le(\log2+o(1))\frac{\log X}{\log\log X}
```

follows by splitting primes at $`\log X/(\log\log X)^3`$. The small primes contribute at most $`O(\log X/(\log\log X)^2)`$, and for the others use $`h+1\le2^h`$ at exponent $`h`$. Apply this with $`X\asymp nK`$ first to give $`\log K=o(\log n)`$, then again for the asserted coefficient. The set $`E`$ must be common to the indices. The sum condition alone does not control overlaps in an actual union.

## Appendix D. Actual unions with larger arbitrary components

Here the upper bound loses the fine correction but permits a much larger part of the modulus to carry arbitrary functions.

Keep the start, size of $`Q`$, dyadic step and deficiency assumptions of Section 5, weakening the density requirement to $`\log(n/m)=o(L)`$. As before $`Q=NS`$ with $`N`$ odd squarefree carrying the quadratic prescriptions. Now $`S=\prod_i q_i`$ has pairwise coprime blocks, coprime to $`N`$, with $`2\le q_i\le K`$. On each block require only that $`b_d\bmod q_i`$ be a fixed function of $`d\bmod q_i`$. Suppose for a fixed $`0\lt\delta\lt1/3`$ that either

- $`S\le n^{2/3-\delta}`$, or
- $`S\le n^{1-\delta}`$ and, when $`K\gt n^{\delta/4}`$, each $`q_i\le n^{\delta/8}`$.

Then

```math
 \log K\le\max\{\tfrac12\log\tau(Q),\,\log\tau(S)\}+o(L). \qquad (14)
```

In particular $`\log K\le(c+o(1))L`$ whenever $`\log\tau(S)\le(c+o(1))L`$. This includes $`S\le n^{1/2+o(1)}`$. For a product of distinct prime squares it includes $`S\le n^{\log2/\log3+o(1)}`$, since $`\tau(S)=3^{\omega(S)}`$ and the radical is $`\sqrt S`$. In these examples the block condition still applies. Indeed the preliminary cubic bound gives $`Q\le n^{4/3+o(1)}`$, so (14) and the divisor estimate first give $`\log K=O(L)`$ and then $`\tfrac12\log\tau(Q)\le(c+o(1))L`$. Over the whole class the leading coefficient is attained by the construction of Section 2 already with $`S=1`$.

### Selecting indices

Suppose (14) fails by at least $`\epsilon L`$ along a sequence, with $`\epsilon\gt0`$ fixed. Keep $`D_0,J`$ as in Section 6, using unweighted counts. For the full function $`b_S`$ define

```math
 C_{jj'}=S^{-1}\#\{(a,a')\bmod S:
            b_S(a)+ja\equiv b_S(a')+j'a'\pmod S\}.
```

These are normalized inner products of multiplicity vectors. The diagonal factors over blocks and is at least one on each. By (9) averaged over the inputs, Jensen and the short-interval loss from Appendix C,

```math
 \mathbb E_{j\in J}\log C_{jj}\le\log\tau(S)+r_n,\qquad
 0\le r_n=o(L).
```

Markov's inequality applied to these nonnegative logs keeps a fraction at least $`\sqrt L/(\log\tau(S)+r_n+\sqrt L)`$ with $`C_{jj}\le M_0=\tau(S)\exp(r_n+\sqrt L)`$. Denote the retained indices by $`J_0`$. Thus $`|J_0|=K\exp(-o(L))`$ and by Cauchy every $`C_{jj'}\le M_0`$ there. These bounds persist upon omitting any whole blocks, by the diagonal product and Cauchy. With $`s=\omega(N)`$, our assumption gives

```math
 M_0/K\le e^{-\epsilon L+o(L)},\qquad
 2^s M_0/K^2\le e^{-2\epsilon L+o(L)}. \qquad (15)
```

Let $`E_{jj'}`$ now count unweighted row pairs on $`D_0`$ with equal integer targets. Deficiency forces

```math
 \sum_{j,j'\in J_0}E_{jj'}\gg m|J_0|^2
             =nK^2\exp(-o(L)). \qquad (16)
```

### Keeping enough congruences

Put $`t=1`$ in the first range, and also in the second range if $`K\le n^{\delta/4}`$. In the remaining case start at one and multiply whole blocks into $`t`$ until $`t\ge K/n^{\delta/4}`$ or all have been used. Write

```math
 R_0=S/t,\qquad Q_0=NR_0,\qquad \Lambda=K/t .
```

Keep just the congruences on $`Q_0`$. The original strip remains $`|jd-j'd'|\le CQ`$. We have $`Q_0\le Cn\Lambda`$ and $`Q_0R_0\ll n^{2-3\delta/4+o(1)}`$. Indeed in the first range use $`K\le n^{1/3+o(1)}`$. In the second range with $`t=1`$ and small $`K`$ use $`S\le n^{1-\delta}`$. If the threshold for deletion is reached, the block cap gives $`n^{\delta/8}\le\Lambda\le n^{\delta/4}`$. If all blocks are used before reaching it, $`R_0=1`$ and $`\Lambda\gt n^{\delta/4}`$. In particular when $`t\gt1`$, both ratios in (15) with $`K`$ replaced by $`\Lambda`$ save a fixed power of $`n`$, since $`M_0 2^s=n^{o(1)}`$.

Fix a permitted pair of residues modulo $`R_0`$ and substitute $`d=a+R_0 x`$, $`d'=a'+R_0 y`$. There are at most $`R_0 M_0`$ residue pairs. For equal indices, $`|d-d'|\le H_0=\min(n,C_2Q_0/\Lambda)`$. At each prime of $`N`$ choose either equality of the inputs or the partner relation. For equality on $`g\mid N`$ and the partner relation on $`N/g`$, these conditions fix $`y-x`$ modulo $`g`$ and $`y+x`$ modulo $`N/g`$. The map to these two integer coordinates is injective. Hence

```math
 \begin{aligned}
 E_{jj}&\ll R_0M_0\sum_{g\mid N}
       (1+H_0/(R_0g))(1+ng/(R_0N))
 \\ &\ll M_0(2^sR_0+nA+2^s n/\Lambda),
 \qquad A=\prod_{p\mid N}(1+1/p).
 \end{aligned}
```

Here the mixed term uses $`H_0\ll NR_0/\Lambda`$. This is $`n^{1+o(1)}`$ as an upper bound, and its sum over $`j`$ is negligible in (16) by (15), $`A=\exp(o(L))`$ and $`R_0\le n^{1-\delta}`$.

### The smaller squarefree parts

Fix $`0\lt\eta\lt\min(.01,\delta/4,\epsilon/4)`$. For $`N\lt n^\eta`$ repeat the line count (7) with fixed residues on $`R_0`$. For each divisor $`l\mid P_*`$ in that expansion, $`h`$ lies in prescribed classes modulo $`l`$ and $`R_0`$, giving $`O(tN/(gl)+1)`$ choices. When compatible, the line parameter has one residue modulo $`R_0`$ since $`(u,v)=1`$. Thus

```math
 \begin{aligned}
 E_{jj'}&\ll R_0 M_0 2^s(tN/g+P_*)(ng/(KQ_0)+1)
 \\ &\ll M_0 2^s(n/\Lambda+ng/K+Q).
 \end{aligned}
```

We have $`Q\le n^{1-\delta+\eta}`$, $`s\le(\eta+o(1))L`$ and $`M_0 2^s/\Lambda`$ saves an exponential in $`L`$ by (15) or the power bound on $`\Lambda`$. Summing the gcd term as in (7) contradicts (16). This includes $`N=1`$.

### An exponential sum on a clipped strip

Suppose $`N\ge n^\eta`$. Let $`E`$ be the exceptional product of Section 7 and take first $`E\le n^\xi`$, with $`0\lt\xi\lt\min(\eta/4,\delta/4,\epsilon/4)`$. For each fixed residue pair the substitution is invertible modulo $`N`$, so (8) still holds. The real conditions in the new coordinates are a rectangle of sides $`O(1+n/R_0)`$ intersected by

```math
 |jx-j'y+b|\le CtN
```

for a real constant $`b`$. The vertical width is $`O(N/\Lambda)`$. Partition both axes into intervals of $`N`$ consecutive integers. There are $`O(1+n/Q_0)`$ nonempty pieces since the slope is bounded and the width is $`O(N)`$.

For a piece $`W`$ use the unnormalized Fourier transform of its indicator modulo $`N`$. Reduction is injective on the box. We claim that for each $`l_0\mid N`$,

```math
 \frac1{N^2}\sum_{\substack{l_0\mid l,\ l_0\mid k\\(l,k)\ne(0,0)\bmod N}}
 |\widehat{\mathbf1_W}(l,k)|\ll\frac{\log^3(2n)}{l_0}.
 \qquad (17)
```

Put $`D'=N/l_0`$, $`l=l_0 l'`$, $`k=l_0 k'`$, with primed frequencies modulo $`D'`$. For $`k'=0`$, $`l'\ne0`$, sum intervals along horizontal slices. The cost before normalization is $`O(ND'\log(2D'))`$.

For $`k'\ne0`$, project the real intersection onto the $`x`$ axis. Split this interval at the boundedly many changes between affine and constant endpoints of its vertical slices. On each piece sum over $`y`$ by a geometric series with denominator of magnitude $`|1-e(k'/D')|`$, where $`e(u)=\exp(2\pi i u)`$. The endpoint phases use the ceiling of the lower endpoint and one plus the floor of the upper endpoint. If a nonempty real slice has no integer point these phases cancel.

Before rounding, a nonconstant endpoint is $`(mx+b')/d`$ with integral $`m`$ and $`d=|j'|`$. Its rounded phase is a pure exponential in $`x`$ times a function of $`r=mx\bmod d`$. On $`0\le r\lt d`$ the rounding error depends on the fractional part of $`(r+b')/d`$. Its phase has bounded cyclic total variation uniformly in $`b'`$ and $`0\le k'/D'\lt1`$, since this fractional part traverses at most one full turn, with at most one extra discontinuity at exact integrality for ceiling. By first differences the normalized Fourier coefficients at $`1\le h\lt d`$ are $`O(1/\min(h,d-h))`$. Including the constant term their absolute sum is $`O(\log(2d))`$. Substitution of $`mx`$ for $`r`$ cannot increase this bound even when $`(m,d)\gt1`$.

For any real $`\zeta`$, summing the absolute geometric sums on an interval of length at most $`N`$ over the $`D'`$ frequencies $`\zeta+l'/D'`$ costs $`O(N+D'\log(2D'))`$, by isolating the nearest frequency to an integer. This applies after expanding either endpoint phase, including constant endpoints. Finally $`\sum_{1\le k'\lt D'}|1-e(k'/D')|^{-1}\ll D'\log(2D')`$. Multiplying these bounds gives $`O(ND'\log^3(2n))`$ before normalization, proving (17). When $`D'=1`$ the sum is empty.

As in (8), summing $`\sqrt{l_0}`$ over common divisors and using (17) costs $`O(4^s\sqrt{NE}\log^3(2n))`$ per piece for the nonzero frequencies. The whole intersection has at most $`O((1+n/R_0)(1+N/\Lambda))`$ integer points by vertical slices. The zero frequency has density at most $`2^{\omega(E)}/N`$. Summing over residue pairs gives

```math
 \begin{aligned}
 E_{jj'}\ll{}&M_0 2^{\omega(E)} n(1/\Lambda+1/N)
 \\ &+M_0 4^s\log^3(2n)\sqrt E
       \left(\sqrt{Q_0 R_0}+\frac n{\sqrt N}\right).
 \end{aligned}
```

The second line and the $`1/N`$ term save a fixed power of $`n`$ by the bounds on $`Q_0R_0,N,\xi`$. For the other term, $`\omega(E)\le(\xi+o(1))L`$. Use (15) for $`t=1`$ and the power bound for $`t\gt1`$. The resulting saving is at least exponential in $`L`$, sufficient in (16).

### The remaining exceptional indices

For $`E\gt n^\xi`$, pass to a subsequence along which $`\log K/\log n`$ converges. If its limit is positive, there are at most $`O(3^s(Kn^{-\xi}+1))`$ neighbors at each index as in Section 7. Each pair costs at most $`n^{1+o(1)}`$ by the equal-index bound and Cauchy's inequality. This saves a power in (16).

If the limit is zero, primes dividing $`j-j'`$ have log product $`o(\log n)`$. Each neighbor supplies at least $`(\xi-o(1))\log n`$ from primes dividing $`j+j'+2B_p`$. Two such sets intersect in divisors of the difference of the neighbors, with log product $`o(\log n)`$. Any fixed number greater than $`2/\xi`$ of neighbors would force log product exceeding $`\log N\le(1+o(1))\log n`$ by the two-term inclusion-exclusion bound. Bounded degree reduces these pairs to the negligible sum of equal-index counts, again a contradiction. This proves (14).

The argument discards only whole blocks. Factoring a large block and discarding some prime factors need not leave a function of the retained input residues. This is why a block-size condition persists even when the total period is controlled.
