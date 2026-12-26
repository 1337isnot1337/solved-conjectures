# Many distinct integer prime gaps at the natural frequency scale

OpenAI Codex and Cinna Davis, 26 December 2026

**Theorem.** Given $`T>0`$ and $`0\lt \eta\lt 1`$, there are $`c>0`$ and $`X_0`$ such that for every $`X\ge X_0`$, at least

```math
 \frac{1-\eta}6\,T\log X
```

distinct positive integers $`d\le T\log X`$ occur at least $`cX/(\log X)^2`$ times as differences of consecutive primes both in $`(X,2X]`$.

The scale is sharp up to constants whenever a positive fraction of all these integers is required. The sum of their multiplicities is at most $`(1+o(1))X/\log X`$. Neither the individual integers nor the multiplicity constant are asserted to be uniform as $`\eta\downarrow0`$.

Erdős problem 5 asks for every normalized gap as a limit point, <https://www.erdosproblems.com/5>. This frequency theorem permits holes in the normalized gap set. Li and Ma, <https://arxiv.org/pdf/2612.31565#page=13>, obtain lower Banach density at least $`1/6`$ for the set of fixed integer gaps recurring infinitely often. Our set of sizes can depend on $`X`$, and the lower bounds for their multiplicities hold together in each dyadic interval.

The method is to sum over a dense family of admissible tuples of fixed size. For each tuple we favor primes at its positions while suppressing all other primes in the interval. A single tuple has very small total weight. The number of tuples cancels that loss, and the second moment of the **sum** remains bounded. For this averaging method see Ziyu Neroli, *The order of consecutive prime gaps*, §4, <https://doi.org/10.5281/zenodo.25158080>. Lemma 4.3 there removes unwanted primes on a sufficiently small scale by an upper bound for their total weight. Here we can prescribe an arbitrarily large fixed $`T`$ by using a separate divisor sum to suppress primes at the other positions.

## A dense family of tuples

Let $`L=\log X`$, $`H=\lfloor TL\rfloor`$ and $`I=\{1,\ldots,H\}`$. Suppose $`D\subseteq I`$ has cardinality below $`(1-\eta)TL/6`$. We prove that at least $`\kappa X/L`$ consecutive prime pairs in $`(X,2X]`$ have gap in $`I\setminus D`$, where $`\kappa>0`$ is independent of $`D`$ and $`X`$. This gives the theorem by taking $`D`$ to be the sizes of multiplicity at least $`cX/L^2`$, with $`Tc\lt \kappa`$.

For each fixed $`k=4r`$, there are $`\gg_{T,\eta,k} L^k`$ ordered tuples $`\mathbf a`$ of distinct elements of $`I`$ partitioned by their labels into four classes of $`r`$ elements each, with the following properties.

* Every distance between two different classes lies outside $`D`$.
* The shifts in the tuple are admissible, meaning they miss at least one residue class modulo every prime.

This is the assertion of *Dense families of admissible tuples avoiding a given set of differences* applied with length $`TL`$. Let $`\mathcal G`$ be the set of all such labeled tuples.

For distinct shifts $`\mathbf b`$ let $`\mathfrak S(\mathbf b)`$ denote their usual prime-tuple singular series. Put

```math
 \Gamma=L^{-k}\sum_{\mathbf a\in\mathcal G}\mathfrak S(\mathbf a).
```

Then $`\Gamma\asymp_{T,\eta,k}1`$ for the families above. The lower bound follows since admissible $`k`$-tuples have singular series bounded below in terms of $`k`$ alone. The upper bound follows by summing over all tuples and applying Lemma 5.4 of OpenAI, *Positive lower density of large prime gaps*, <https://raw.githubusercontent.com/openai/math/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Positive-lower-density-of-large-prime-gaps-September-25-2026/main.pdf>. We also need, for fixed $`j\ge0`$,

```math
 \sum_{\substack{\mathbf s\in I^j\ \mathrm{distinct}\\\mathbf s\cap\mathbf a=\varnothing}}
 \mathfrak S(\mathbf a,\mathbf s)
  =(1+o(1))H^j\mathfrak S(\mathbf a) . \tag{1}
```

This holds uniformly in the admissible tuple $`\mathbf a`$. Truncate both products to $`p\le y=(\log H)/4`$. For distinct shifts the generic factors above $`y`$ have logarithm $`O_{k,j}(1/p^2)`$. The exceptions divide the nonzero product of pairwise differences, of size $`H^{O_{k,j}(1)}`$ at most. Their reciprocal sum is $`O_{k,j}((\log H)/(y\log y))=o(1)`$. Thus the tails are $`1+o(1)`$ uniformly. The truncated products are bounded by $`(\log y)^{O_{k,j}(1)}`$. For independently uniform extra shifts, reducing modulo $`\prod_{p\le y}p=H^{1/4+o(1)}`$ gives uniform residues up to total variation $`O_j(H^{-3/4+o(1)})`$. Collisions cost $`O_{k,j}(1/H)`$ in probability. With exact independent residues the expected truncated series equals the truncated series of $`\mathbf a`$, since each previously unoccupied residue at $`p`$ remains so with probability $`(1-1/p)^j`$. The uniform lower bound finishes (1).

## The weighted experiment

We use the notation and divisor sums of *A positive proportion of chains of large prime gaps* and *Four prescribed locations for normalized prime gaps*. Expectations $`E`$ average over integers $`X\lt u\le2X`$. The support budgets $`\rho_1,\rho_2>0`$ satisfy $`2(\rho_1+\rho_2)\lt 10^{-6}`$. Here $`k`$ denotes the size of a tuple. For a finite set $`S`$ and profile $`F`$ in $`|S|`$ coordinates the divisor sum is

```math
 D_F(u;S)=\sum_{d_s\mid u+s\ (s\in S)}
 \left(\prod_{s\in S}\mu(d_s)\right)
 F\big((\log d_s/L)_{s\in S}\big),
```

where $`\mu(d)`$ is the Möbius function. Take a nonzero real symmetric smooth profile $`q`$ compactly supported in the open positive $`k`$-simplex of budget $`\rho_1`$. Write $`Q`$ for its integral over the upper orthant as in the chain proof, and $`Jq`$ for integration in one variable over the positive half-line. Write $`J^2q`$ for integration in two variables. Let $`f`$ be a family as in that proof of budget $`\rho_2`$, with parameter $`T`$ and $`w=\|f\|_T^2>0`$. On a tuple and a translate put

```math
 Z_{\mathbf a}=D_Q(u;\mathbf a)\,Z_{I\setminus\mathbf a}(f),\qquad
 W_{\mathbf a}=\frac{Z_{\mathbf a}^2}{\Gamma\|q\|_2^2 w},\qquad
 W=\sum_{\mathbf a\in\mathcal G} W_{\mathbf a}.
```

A tuple in a set operation means its set of entries. The prime weight $`\vartheta(n)`$ equals $`\log n`$ at primes and zero elsewhere. The first factor uses **all** $`k`$ entries once. The second sums over subsets of the other shifts, including the empty subset. Let $`Y_i`$ count prime translates of entries of class $`i`$, $`1\le i\le4`$, and $`Y_*`$ count primes among the remaining positions of $`I`$. The operator $`A`$ replaces each $`f_j`$ by $`f_j+J f_{j+1}`$, with unlisted levels understood as zero. Use the joint probability law on $`(u,\mathbf a)`$ defined by

```math
 \mathbb E_* F = \frac{E\sum_{\mathbf a\in\mathcal G} W_{\mathbf a} F(u,\mathbf a)}{EW}.
```

For fixed profiles the estimates we need, uniform in the choice of $`\mathcal G`$, are

```math
 EW=1+o(1),\quad EW^2=O(1),\quad
 \mathbb E_* Y_*=T\frac{\|Af\|_T^2}{w}+o(1),\quad
 \mathbb E_* Y_i=r\frac{\|Jq\|_2^2}{\|q\|_2^2}+o(1),
 \tag{2}
```

```math
 \mathbb E_* Y_i(Y_i-1)
 \le K_0 r(r-1)\frac{\|J^2q\|_2^2}{\|q\|_2^2}+o(1),
 \qquad K_0=4-\frac1{40000}. \tag{3}
```

For the mass use Proposition 5.1, (13) and (14), of the cited OpenAI paper. Only matching subsets of the unselected shifts contribute to the main term, since a singly occurring fiber gives zero. Matching subsets of size $`j`$ contribute, before normalization, the product $`\|q\|_2^2\|f_j\|_2^2`$ times the singular-series sum for $`k+j`$ shifts divided by $`j!L^{k+j}`$. By (1) this sum with the division is $`(1+o(1))\Gamma T^j/j!`$. The uniform additive error $`o(L^{-k-j})`$ per matching assignment is harmless, and the same holds for unmatched assignments counting each distinct shift once. The same calculation with a mark on any additional unselected shift and the exact deletion $`f\mapsto Af`$ gives the third estimate in (2). There is one more free extra shift in (1), and $`\vartheta/L`$ on it gives the additional factor $`T`$ after summation. For a mark at a specified entry of $`\mathbf a`$ the deletion is $`q\mapsto Jq`$, since the entry always occurs. The singular series still counts all $`k`$ original shifts, while a factor $`1/L`$ from the normalized mark replaces the deleted fiber's factor $`1/L`$. Summing over its $`r`$ possible labels gives the last estimate in (2).

For $`EW^2`$ expand two labeled tuples and the four unselected-subset sums. Split into the finitely many equality patterns of their shifts, including coincidences between selected positions of one tuple and unselected positions of the other. For $`t`$ distinct shifts the contribution per assignment in absolute value **after averaging over $`u`$** is at most

```math
 O\big(L^{-t}\mathfrak S(\mathbf b)\big)+o(L^{-t})
```

by (13) with total budget $`4(\rho_1+\rho_2)\lt 1`$. This estimate uses only finiteness of the constants at higher multiplicities. Dropping all restrictions except distinctness after fixing the pattern, Lemma 5.4 bounds the sum by $`O(1)`$. The denominator is bounded away from zero. This proves the second estimate in (2).

## Two selected positions in one class

We give the changes needed to the linear sieve proof in the companion note on four locations. In its sums over $`v\ne z`$ now sum over a tuple $`\mathbf a\in\mathcal G`$ and an ordered pair of distinct labels in class $`i`$, with $`v,z`$ their entries. In the definition of $`B_{v,z}`$ use

```math
 B_{\mathbf a,v,z}=
 \frac{D_{Q^{(2)}}(u;\mathbf a\setminus\{v,z\})^2 Z_{I\setminus\mathbf a}(f)^2}
 {\Gamma\|q\|_2^2 w},
 \qquad
 M_i=r(r-1)\frac{\|J^2 q\|_2^2}{\|q\|_2^2}.
```

Here $`Q^{(2)}`$ is the upper-orthant integral of $`J^2 q`$. Both deleted shifts are excluded from all remaining fibers. On their joint prime event the original weight equals $`B_{\mathbf a,v,z}`$ exactly. Nonnegativity then permits the identical pointwise upper bound with one prime mark and Chen's inequality. We denote the small-prime cutoff there by $`L^8`$ throughout to avoid any conflict with the gap range $`T`$. In that argument let the total budget be $`\rho=\rho_1+\rho_2`$ and retain all its absolute sieve parameters. We verify the inputs, in particular the normalizations of the main terms.

For the sequence $`A_d`$ there, each pattern has $`t=k-2+j`$ distinct shifts in its divisor coordinates, with $`j`$ the size of the union of the two unselected subsets. Including $`v,z`$, there are $`O(L^{t+2})`$ assignments, uniformly in $`\mathcal G`$. The marked congruence error and the truncation error apply to each assignment with arbitrary logarithmic savings. The local factors of the proof depend on the fibers and the actual shifts only. Thus the comparison of the normalized densities for $`d`$ and 1 is still

```math
 O\left(L^{-t}(\log L)^{O(1)}\frac{\omega(d)}{L^8}\right)+O_A(L^{-A}).
```

The prefactor $`V(L^8)/\varphi(d)`$ and the mark normalization $`1/L`$ are the same. Summing as there, with $`D_0=X^{1/2-10^{-6}}`$ the sieve level and $`P(y)=\prod_{p\le y}p`$, gives

```math
 \sum_{\substack{d\le D_0,\ d\ \mathrm{squarefree}\\(d,P(L^8))=1}}
 2^{\omega(d)}|A_d-A_1/\varphi(d)|=o(1).
```

For $`A_1`$ the coefficient from matching unselected subsets of size $`j`$ is $`\|J^2q\|_2^2\|f_j\|_2^2`$. All other main coefficients vanish. The singular series includes all $`k`$ selected shifts and the $`j`$ extra shifts. Summing it as in (1), the factor $`L^{-t}/L`$ leaves one extra factor $`L`$. Including the small-prime factor $`V(L^8)=\prod_{p\le L^8}(1-1/p)`$, the $`r(r-1)`$ label choices and the normalization yields $`A_1=L V(L^8)(M_i+o(1))`$. The additive errors are $`o(LV(L^8))`$ by the assignment bound.

For the three-factor term the two squared detectors restore the two missing fibers. The unrestricted unmarked sum including those detectors has main term $`c_G^2 M_i`$ and error $`o(1)`$, by (1) with $`L^{-k-j}`$ and the same matching calculation. The extra congruences are at primes larger than every divisor in the detectors and the other weights. Hence the Chinese remainder estimate with product exponent $`3\beta+2\rho+4/10\lt 1`$ is unchanged. There are only polynomially many assignments in $`L`$, and the extra restriction to $`\mathcal G`$ can only decrease the absolute error bound.

These are all the inputs to the numerical upper bound of the four-location proof with $`h_0=1/100`$. Its dimension-one linear sieve and its three-factor estimate therefore give (3), since $`EW\to1`$. All uniform estimates precede the summation over the restricted tuples.

## Choosing the parameters and counting gaps

Choose $`\mu`$ sufficiently large that

```math
 \frac{\mu^2}{\mu+K_0\mu^2}>\frac14.
```

The tuning construction from the chain proof makes $`T\|Af\|_T^2/w`$ arbitrarily small by choosing target zero. To tune the selected positions we use just one level. Take a smooth, compactly supported nonnegative $`g`$ on the positive half-line with

```math
 \int g^2=1,\qquad \int g=2\sqrt\mu,\qquad \int t g(t)^2\,dt\lt \rho_1/3 .
```

The truncated reciprocal construction in the tuning proof gives such a $`g`$. Set

```math
 q(t_1,\ldots,t_k)=k^{k/2}\prod_{j=1}^k g(kt_j)\,\chi\left(\sum_j t_j\right)
```

where $`0\le\chi\le1`$ is smooth, equals 1 up to $`\rho_1/2`$, and vanishes from $`3\rho_1/4`$ onward. Along multiples of 4 as $`k\to\infty`$,

```math
 \|q\|_2^2\to1,\qquad
 \|J^a q\|_2^2=(1+o(1))(4\mu/k)^a,\quad a=1,2.
```

Indeed, without the cutoff the equalities are exact. For the integrated coordinates, the cutoff does nothing whenever the other coordinates sum to at most $`\rho_1/2-2\sup(\mathrm{supp}g)/k`$. Under the product of their squared profiles this has probability tending to 1 by the mean bound and variance $`O(1/k)`$. Nonnegativity gives the matching upper bounds. Thus $`r\|Jq\|_2^2/\|q\|_2^2\to\mu`$ and $`M_i\to\mu^2`$.

Fix the profiles and $`k`$ so that, for some $`\gamma>0`$ and all sufficiently large $`X`$, (2), (3) and Cauchy–Schwarz give

```math
 \mathbb P_*(Y_i>0)\ge
 \frac{(\mathbb E_*Y_i)^2}{\mathbb E_*Y_i+\mathbb E_*[Y_i(Y_i-1)]}
 >\frac14+\gamma,\qquad
 \mathbb P_*(Y_*>0)\lt \gamma/2 .
```

In choosing these parameters one can first fix a margin smaller than half the strict excess in the inequality for $`\mu`$. The dimension and all other parameters are fixed before taking $`X`$ large, even when the set $`D`$ varies with $`X`$.

The number of occupied classes has expectation greater than $`1+4\gamma`$ and is at most 4. Hence the probability of at least two occupied classes and $`Y_*=0`$ is bounded below by a positive constant. Project this event onto $`u`$. Its joint probability is bounded above by $`E[W1_{\{\text{projection}\}}]/EW`$. The second moment in (2) and Cauchy–Schwarz show that the projection contains $`\gg X`$ integers. Discard $`O(H)`$ at the right boundary so that all translated entries lie in $`(X,2X]`$.

For every remaining success, read the primes in $`u+I`$ in increasing order. They all belong to the selected tuple, so two consecutive ones must change class. Their difference belongs to $`I\setminus D`$. No outside prime can intervene because $`u+I`$ is an interval. A fixed pair can arise at most $`H`$ times when counting the projected integers $`u`$. This proves the lower bound $`\kappa X/L`$ asserted at the start with a constant independent of $`D`$. For real $`X`$ one can perform the same proof with $`\lfloor X\rfloor`$ in the averaging interval and the same $`I`$, changing any endpoint count by $`O(1)`$ and the logarithmic normalizations by $`1+o(1)`$.

The theorem leaves open a missing interval of normalized gaps. The coefficient $`1/6`$ is sharp for the four-class admissibility argument. Representatives of the four classes are of one parity and occupy at most two classes modulo 3, so some cross-distance is divisible by 6.
