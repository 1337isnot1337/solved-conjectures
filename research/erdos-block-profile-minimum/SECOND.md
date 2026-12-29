# Second-order bounds for block-size profiles of linear spaces

**Unrestricted profiles.** [C. M. Hong, Theorem on page 1](https://hexagonmath.org/pdf/2612.10732v1#page=1) studies the case $`k=2`$. Hong reports $`2-o(1)\le D_2(n)\le3+O(1/\log n)`$ and a lower limit above $`2.41598`$ on powers of four. Since $`F_k(n)\le F_2(n)`$, the improved upper error also applies to every fixed $`k\ge3`$. That inclusion cannot transfer the lower bound. The argument below gives the lower limit above $`2.407`$ for each fixed minimum.

OpenAI Codex and Cinna Davis · 26 December 2026

A linear space on $`n`$ points is a family of blocks of size at least two in which every pair of distinct points lies in exactly one block. Its **profile** lists the block sizes in decreasing order, allowing ties. Write $`F_k(n)`$ for the number of distinct profiles with all sizes at least $`k`$. We allow the single block and, for $`k=2`$, the near-pencil consisting of one block of size $`n-1`$ and the $`n-1`$ pairs through the remaining point. We count a list once, however many designs realize it.

Use natural logarithms and put

```math
w=\sqrt n,\qquad L=\log w,\qquad D_k(n)=\frac{\log F_k(n)-wL}{w}.
```

**Theorem 1.** For every fixed integer $`k\ge2`$, as $`n`$ tends to infinity through all integers,

```math
2-O_k(w^{-0.475}L)\ \le\ D_k(n)\ \le\ 3+O(L^{-1/2}).
\tag{1}
```

The upper error is absolute. On powers of four we have

```math
\liminf_{r\to\infty}D_k(4^r)>2.407.
\tag{2}
```

Theorem 2 below estimates $`\log F_k(n)`$ to within $`O_k(w^{1-\eta_k})`$, for some $`\eta_k>0`$, by maximizing an entropy over **one** feasible design. Corollary 3 characterizes attainment of the upper endpoint along any sequence of orders. In particular, along that sequence $`D_2\to3`$ if and only if $`D_k\to3`$ for every fixed $`k`$. We do not know whether any such sequence exists, or whether $`D_k(n)`$ converges.

## Earlier bounds

Erdős and Purdy asked for the count in (6) on p. 208 of *Some combinatorial problems in the plane*, <https://users.renyi.hu/~p_erdos/1978-42.pdf#page=4>. Erdős asked for the leading logarithmic limit in (3) of *Problems and results on block designs and set systems*, <https://users.renyi.hu/~p_erdos/1982-23.pdf#page=3>. His exclusions on <https://users.renyi.hu/~p_erdos/1982-23.pdf#page=1> remove two profiles from $`F_2(n)`$ under our size convention for $`n\ge4`$.

Colbourn, Phelps and Rödl established the order $`\sqrt n\log n`$ for the unrestricted logarithm. They asked about the dependence of the lower constant on the minimum size in the remark after Theorem 3.3 of *Block sizes in pairwise balanced designs*, <https://www.cambridge.org/core/services/aop-cambridge-core/content/view/6C08378F909F579D157715429990439A/S0008439500068016a.pdf/div-class-title-block-sizes-in-pairwise-balanced-designs-div.pdf#page=4>. Our earlier note gives $`\log F_k(n)=wL+O_k(w)`$ for fixed $`k\ge3`$, <https://github.com/1337isnot1337/solved-conjectures/tree/research/research/erdos-block-profile-minimum>.

For $`k=2`$, Mark Kim already proved the leading limit $`1/2`$ in Erdős’s normalization and the boundedness of $`D_2`$. His Theorem 1.1 gives

```math
S-o(1)\le D_2(n)\le3+\Xi+2(\log n)/w,\qquad
S=\sum_{j\ge1}\frac{1+\log j}{j(j+1)}=1.78853\ldots,
```

where Kim gives $`\Xi=4.8587\ldots`$. See *Growth of the number of multiplicity histograms of linear spaces* (2 December 2026), <https://doi.org/10.5281/zenodo.24759898>, Theorem 1.1 on <https://zenodo.org/api/records/24759898/files/Linear_Space_Histograms.pdf/content#page=2>. His histogram omits the multiplicity $`m_2`$, which is determined by $`\sum_j j(j-1)m_j=n(n-1)`$. Thus his $`b(n)`$ equals our $`F_2(n)`$.

Kim’s Proposition 4.2 already gives coefficient 3 for the small sizes alone, <https://hexagonmath.org/pdf/2612.00591v1#page=6>. We couple the cost of the larger sizes to a deficit in the small-size count. For the lower bound, Alon shortened projective lines and completed by pairs in Theorem 2.3 of *Blocking partial designs and block-compatible sequences*, <https://web.math.princeton.edu/~nalon/PDFS/remark191.pdf#page=3>. Kim’s Propositions 3.2–3.3 and Theorem 3.4 use affine lines, with several disjoint blocks from one size range on a line, <https://hexagonmath.org/pdf/2612.00591v1#page=4>. Mixing size ranges on the same line reaches 2. To go above 2 we use several lengths of supports.

## 1. The upper bound

In a **packing** each pair occurs at most once. Distinct blocks therefore intersect in at most one point. We weight the incidence calculation in Kim’s Lemma 2.5, <https://hexagonmath.org/pdf/2612.00591v1#page=3>. The unweighted calculation also occurs in Reid Ryo Kawane’s proof of Lemma 1C on the multiplicity problem, <https://zenodo.org/api/records/25365165/files/Erdos%20Problem%20734%20Sharp%20Lower%20Bounds%20and%20Subset%20Rigidity%20v2.pdf/content#page=3>. Write $`j_B=|B|`$ and choose $`x`$ by

```math
a_B=\frac{(j_B-x)_+}{j_B-1},\qquad x=\sum_B a_B.
```

The right side minus $`x`$ is continuous, strictly decreasing and changes sign between zero and $`n`$ for a nonempty packing. Take $`x=0`$ for the empty packing. If $`r_v=\sum_{B\ni v}a_B`$, then

```math
S_1=\sum_v r_v=x^2+\sum_B(j_B-1)a_B^2,\qquad
\sum_v r_v^2\le x^2+\sum_B(j_B-1)a_B^2.
```

The first identity uses $`j_B=x+(j_B-1)a_B`$ on positive weights. The second bounds each cross term by using the intersection condition. Cauchy–Schwarz gives $`S_1\le n`$, hence $`x\le w`$. With $`h=\lfloor x\rfloor`$, the size $`j=h+1+d`$ has $`j-x\ge d`$ and $`j-1\le w+d`$. Thus

```math
\sum_{d\ge1}\frac{d^2}{w+d}m_{h+1+d}\le n-x^2\le 2w(w-h).
\tag{3}
```

For positive weights $`u_j`$, the log count of nonnegative integer vectors with $`\sum u_jm_j\le B`$ is at most $`\lambda B-\sum_j\log(1-e^{-\lambda u_j})`$ for any $`\lambda>0`$, by summing geometric series. For $`2\le j\le h+1`$ use the ordered-pair budget $`w^4`$, weights $`j(j-1)`$ and $`\lambda=w^{-3}`$. Since $`1-e^{-z}\ge ze^{-z}`$ and the exponents sum to $`O(1)`$, the bound is

```math
w+3hL-\log(h!(h+1)!)+O(1)\le hL+3w+O(1),
\tag{4}
```

using $`h(1+\log(w/h))\le w`$ with its continuous extension at zero.

For the rest use (3) at $`\lambda=A/w`$, $`A\ge1`$. The log count is at most

```math
2A(w-h)+O(w/\sqrt A+w/A).
\tag{5}
```

Indeed, expand $`-\log(1-e^{-z})=\sum_{\ell\ge1}e^{-\ell z}/\ell`$. For $`d\le w`$ bound the inner sum over $`d`$ by the integral from zero to infinity of $`\exp(-\ell A t^2/(2w^2))`$. For $`d>w`$ use the integral of $`\exp(-\ell A t/(2w))`$ over the same range. The resulting series have exponents $`3/2`$ and $`2`$. At $`A=L/2`$ the budget term cancels the loss $`(w-h)L`$ in (4). Summing over $`h`$ costs $`O(L)`$ in the logarithm. This proves the upper half of (1).

## 2. Completing prescribed blocks

The **leave** of a packing is the graph of its uncovered pairs. For $`k=2`$ any leave can be filled with pairs. For fixed $`k\ge3`$ and fixed $`0<p\le1`$ there are $`c>0`$ and an integer $`H`$ such that a sufficiently large graph decomposes into cliques of orders $`k,k+1,k+2`$ if

```math
|N(U)|=(1\pm c)p^a n\qquad (1\le a=|U|\le H),
\tag{6}
```

where $`N(U)`$ is the common neighborhood. This is Theorem 1.6 of Glock, Kühn, Lo and Osthus, *The existence of designs via iterative absorption*, <https://arxiv.org/pdf/1611.06827v3#page=3>, <https://arxiv.org/pdf/1611.06827v3#page=4> and <https://arxiv.org/pdf/1611.06827v3#page=5>. The vertex-degree gcd is one. The gcd of the three edge counts divides their second difference, one.

We will put disjoint blocks on each member of a packing of **supports**. The following argument applies when $`q\asymp\sqrt n`$, there are a fixed number of classes of $`\Theta(q^2)`$ supports each, and the following conditions hold.

* The supports in a class have sizes $`s`$ differing by at most one, all $`\Theta(q)`$.
* Each vertex belongs to $`O(q)`$ supports and has only $`O(q)`$ partners with which it shares none.
* Each class has one list of desired block sizes per support, allowing empty lists. Every list fits on the shortest support in its class. For either possible size $`s`$, the class average of
  $`\sum_{j\ \mathrm{in\ list}} j(j-1)/(s(s-1))`$
  differs from $`1-p`$ by at most $`\xi`$, counting repeated entries.

For sufficiently small fixed $`\xi`$, the lists can be realized so that the leave satisfies (6). To see this, choose independent uniform permutations of the lists within each class and of the points within each support. Treat even identical lists as distinctly labeled. Read successive disjoint blocks from this order. For fixed $`U`$ as in (6), ignore candidates in $`U`$, those missing a support to a test point, and those on a support through two test points. These exclusions cost $`O_H(q)`$ candidates. Each other candidate uses distinct supports for its $`a`$ pairs. Independent list draws in place of sampling without replacement give collision probability $`O_H(q^{-2})`$ by class size. Conditional on the list, the displayed fraction is the probability of covering a given pair in that support. Thus

```math
\mathbb E|N(U)|=p^a n+O_H(\xi n+q).
```

Expose the lists on the $`O_H(q)`$ supports meeting $`U`$, then their point orders. Two conditional continuations of a list choice can be coupled by transposing two labels. An order choice changes only one support. In either case at most $`O(q)`$ candidates change, so the sum of squared martingale difference bounds is $`O_H(q^3)`$. We use the elementary bound $`2\exp(-t^2/(2\sum b_i^2))`$ for deviation $`t`$ with difference bounds $`b_i`$. Indeed, a mean-zero increment in $`[-b,b]`$ has conditional exponential moment at most $`\cosh(\lambda b)\le e^{\lambda^2 b^2/2}`$ by convexity. Iterate and optimize in $`\lambda`$ for the two signs.

Make the expectation error smaller than $`cp^H n/2`$ and use the same tolerance for deviations. Failure has probability $`\exp(-\Omega_H(q))`$ per test, enough for all $`O_H(n^H)`$ tests. This argument is applied separately to each prescribed multiset. If every prescribed size exceeds $`k+2`$, discarding the completion sizes recovers that multiset.

## 3. Reaching 2 on one plane

Choose a prime $`w\le q\le w+2w^{0.525}`$. Baker, Harman and Pintz, *The difference between consecutive primes, II*, Theorem 1, <https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=1>, give a prime in $`[x-x^{0.525},x]`$ for large $`x`$. At $`x=w+2w^{0.525}`$ the lower endpoint exceeds $`w`$. In $`\mathbb F_q^2`$ take $`m=\lfloor n/q\rfloor`$ full vertical columns and any remaining points in one further column. The $`q^2`$ nonvertical lines restrict to supports of size $`m`$ or $`m+1`$. Each point lies on $`q`$ of them, missing only partners in its column.

Let $`K`$ be a power of two with $`K\asymp\sqrt w`$ and put $`b=\lfloor m/K\rfloor`$. For $`1\le i\le K`$ prescribe

```math
M_i=K\left\lfloor\frac{q^2}{Ki}\right\rfloor
\quad\text{slots of capacity }ib,\qquad
B_i=((i-1)b,ib]\cap\mathbb Z_{\ge k+3}.
```

We can group the slots into at most $`q^2`$ lists, each of capacity $`Kb`$. In units of $`b`$, the total weight is at most $`Kq^2`$. The counts decrease weakly and are multiples of $`K`$. This packing fact follows even for general $`K`$ from E. G. Coffman Jr., C. Courcoubetis, M. R. Garey, D. S. Johnson, P. W. Shor, R. R. Weber and M. Yannakakis, *Bin packing with discrete item sizes, Part I*, <https://doi.org/10.1137/S0895480197325936>, Theorem 1 on <https://www.statslab.cam.ac.uk/~rrw1/publications/Coffman%20...%20Weber%202000%20Bin%20packing%20with%20discrete%20item%20sizes%2C%20Part%20I%20Perfect%20packing%20theorems.pdf#page=1>. With $`M_{K+1}=0`$, each layer of $`M_i-M_{i+1}`$ copies of every size from 1 through $`i`$ has weight divisible by $`K`$, so their theorem packs each nonempty layer perfectly.

Here is a direct proof for our powers of two. At capacity $`u=K,K/2,\ldots,1`$ set aside the size-$`u`$ items, and pair every item of size $`u/2<i<u`$ with one of size $`u-i`$. If the current counts are $`a_i`$, the remaining counts $`a_j-a_{u-j}`$ below $`u/2`$ are nonnegative and nonincreasing. The midpoint becomes the next endpoint, whose count is unrestricted. All counts remain multiples of $`K`$, so the full groups set aside at each step can be bundled $`K/u`$ at a time. Pad with empty lists.

Choose any multiset of $`M_i`$ lengths in $`B_i`$ and assign them to those slots. The average fraction of pairs covered in a support of either length $`s`$ lies, up to $`o(1)`$, between

```math
K^{-2}\sum_{i=1}^K (i-1)^2/i
\quad\text{and}\quad K^{-2}\sum_{i=1}^K i.
```

Indeed $`b/s=K^{-1}(1+O(K/w))`$, replacing $`M_i/q^2`$ by $`1/i`$ costs $`O(K^2/q^2)`$ in the sum, and replacing the falling factorial ratios by squares costs $`O((\log K)/w)`$. Both endpoints tend to $`1/2`$, so §2 applies with $`p=1/2`$.

Write $`d_i=|B_i|-1=b+O_k(1)`$. Counting multisets gives

```math
\begin{aligned}
\log F_k(n)
&\ge\sum_i\log\binom{M_i+d_i}{d_i}
 \ge\sum_i\log\frac{M_i^{d_i}}{d_i!}
\\ &=Kb(1+\log(q^2/b))-b\log(K!)
   +O_k(KL+wK^2/q^2)
\\ &=wL+2w+O_k(w^{0.525}L).
\end{aligned}
```

Here Stirling’s formula applies twice, the relative error in $`M_i`$ is $`O(K^2/q^2)`$, and $`Kb=w+O(w^{0.525}+K)`$. This proves (1). At $`n=q^2`$ for prime powers we can take all columns. In particular the assertion in Kim’s §7 that one plane with a common column set cannot reach 2 fails for mixed ranges, <https://hexagonmath.org/pdf/2612.00591v1#page=11>. The construction needs no assertion about a typical point of the full incidence simplex.

**Why one plane stops at 2.** More generally, suppose all blocks of size at least $`u=\lceil w^{3/4}\rceil`$ lie in at most $`(1+o(1))w^2`$ supports of size at most $`Q=w+o(w/L)`$, with uniform bounds over the family. The supports may vary with the design. Assign each such block to one support. For $`t`$ assigned blocks on $`v`$ points with total size $`I`$, summing squared point degrees gives $`I^2\le v(I+t(t-1))`$, so $`I\le v+t\sqrt v`$. Since $`ut\le I`$, this gives $`I\le v/(1-\sqrt v/u)`$. The large blocks therefore have total size at most $`(1+o(1))w^3`$. Sizes below $`u`$ cost $`O(uL)=o(w)`$ in the log count. Apply the geometric product bound of §1 to the rest with weights $`j`$ and parameter $`w^{-2}`$, extending the product down to 1. The result is at most

```math
(1+o(1))w+2\lfloor Q\rfloor L-\log(\lfloor Q\rfloor!)+O(1)
=wL+2w+o(w).
```

This counts all profiles subject to the common incidence budget, without charging for the choice of supports. It allows intersections of size one even within a support.

## 4. Several support sizes in characteristic two

Put $`q=2^r`$, so $`n=q^2=4^r`$. Fix $`J\ge1`$ and let $`s_i=4^{-i}`$ for $`0\le i\le J`$. Label each difference $`(x,y)\in\mathbb F_q^2`$ with $`y\ne0`$ by $`x^2/y`$. For $`1\le i\le J`$ choose disjoint affine binary subspaces $`C_i=c_i+S_i`$ of sizes $`s_iq`$, for example by prescribing prefixes of $`2i-1`$ ones followed by a zero in a binary basis. Take $`r\ge2J+1`$ so that each direction contains a nonzero vector.

For each label $`u`$ outside these subspaces use the subgroup $`\{(\sqrt{uy},y):y\in\mathbb F_q\}`$. Inside class $`i`$ use the subgroups

```math
T_{i,a}=\{(ay+\sqrt{c_i y},y):y\in a^{-2}S_i\},
\qquad a\in\mathbb F_q^\times .
```

Square root is additive. A nonzero vector here has label $`c_i+a^2y\in C_i\setminus\{c_i\}`$. Conversely such a label determines the class, and the vector determines $`a=(x+\sqrt{c_i y})/y\ne0`$. The subgroups therefore intersect pairwise only in zero, and their cosets form a packing. The only missing differences have $`y=0`$ or a center label. Each point misses $`O_J(q)`$ partners and lies on $`O_J(q)`$ supports. Class zero has $`\alpha q^2`$ cosets of size $`q`$, where $`\alpha=1-\sum_{i=1}^J s_i>2/3`$. Class $`i>0`$ has $`(q-1)q/s_i`$ cosets of size $`s_i q`$.

### Lists within a support

Use the same proportions of lists in every class, expressing lengths as fractions of support size. The following weights include the probabilities of the three types.

* With mass $`1/3`$ take $`(X,1-X)`$ with $`X`$ uniform on $`[3/4,1]`$.
* Take $`((1+v)/4,(3-v)/4)`$ with mass $`(5+3v)\,dv/12`$ on $`[0,1]`$, of total mass $`13/24`$.
* With mass $`1/8`$ take $`((1+U_j)/4)_{j=1}^3`$ where $`U`$ is uniform on $`\{U_j\ge0,\ \sum U_j=1\}`$.

The capacities sum to one. A simplex coordinate has density $`2(1-u)`$, mean $`1/3`$ and second moment $`1/6`$. The mean sum of squared capacities is

```math
\frac13\frac{19}{24}
+\int_0^1\frac{5+3v}{12}\frac{5-2v+v^2}{8}\,dv
+\frac18\frac{11}{32}=\frac{153}{256}.
```

Thus use $`p=103/256`$. The expected number of slots per unit relative length has density $`f`$ given by

```math
\begin{aligned}
f(t)&=4/3 &&(0\lt t<1/4\ \text{or}\ 3/4\lt t<1),
\\ f((1+v)/4)&=(14-6v)/3 &&(0\lt v<1),
\\ f((3-v)/4)&=(5+3v)/3 &&(0\lt v<1).
\end{aligned}
```

In the lower middle quarter, the triples add $`3(1-v)`$ to the pair contribution.

Fix $`K=4^M`$ with $`M>J`$, and take $`r\ge2M`$ so $`b=q/K`$ is integral. In a class with $`s_iK=4u`$ use the following integer capacities in units of $`b`$. For the first pair take a uniform first entry in $`\{3u+1,\ldots,4u\}`$ and its complement to $`4u`$, omitting zero. For the second take $`(u+a,3u-a)`$ for $`0\le a\le u`$ with relative weights $`5+3a/u`$, keeping total mass $`13/24`$. For the triples take $`(u+a_j)_{j=1}^3`$ for uniform ordered weak compositions of $`u`$. A coordinate has probability $`(u-a+1)/\binom{u+2}2`$ of equaling $`a`$ before the shift.

Multiply each list probability by the number of supports in its class and round down, leaving unused supports empty. For fixed $`J,K`$ this loses $`O_{J,K}(1)`$ lists. Fill capacity $`jb`$ with any length from $`B_j=((j-1)b,jb]\cap\mathbb Z_{\ge k+3}`$. The mean covered fraction differs from $`153/256`$ by $`O(1/(s_i K))+o_{J,K}(1)`$ by the marginal formula, the pair sums and shortening by at most $`b`$. For fixed $`J,k`$ choose arbitrarily large fixed $`K`$ meeting the tolerance in §2, then let $`r`$ tend to infinity.

### Counting and evaluating the gain

Let $`N_j`$ be the total number of slots in band $`j`$ across **all** classes. Choose one multiset of $`N_j`$ lengths per band and distribute it arbitrarily among its slots. Counting separate multisets by class would lose injectivity. Put $`R_{K,j}=\lim_{r\to\infty} K N_j/q^2`$. The first two list types in class zero cover all bands, including the double midpoint and the top single. Thus $`R_{K,j}`$ is bounded below by a positive constant and above by a constant depending only on $`J`$. Away from the finitely many class endpoints and quarter boundaries, the discrete probabilities give

```math
R_{K,j}=\sum_{i:\,s_i\ge j/K}\frac{\gamma_i}{s_i^2}
 f\left(\frac{j}{Ks_i}\right)+O_J(K^{-1}),
\qquad \gamma_0=\alpha,\quad\gamma_i=1\ (i>0).
```

One factor $`1/s_i`$ comes from the number of cosets, the other from the number of bands per class. As in §3, using $`|B_j|-1=q/K+O_k(1)`$ gives $`1+K^{-1}\sum_j\log R_{K,j}`$ as a lower bound for $`\liminf_r D_k(4^r)`$. Sending $`K`$ to infinity yields

```math
1+\int_0^1\log\left(\sum_{i:\,s_i\ge t}\frac{\gamma_i}{s_i^2}f(t/s_i)\right)dt.
\tag{7}
```

Put $`H_z=\int_{1/4}^1\log(f(t)+z)\,dt`$. On $`(1/4,1)`$ the integral in (7) contributes at least $`H_0+\frac34\log(2/3)`$. On $`(s_i/4,s_i)`$ retain class $`i`$ and its predecessor. In units of $`s_i^{-2}`$ the predecessor contributes at least $`z_1=1/18`$ for $`i=1`$ and $`z_i=1/12`$ for $`i\ge2`$, since $`f=4/3`$ in its lowest quarter. The integral there is at least $`s_i(H_{z_i}+\frac32 i\log4)`$. The last class alone gives nonnegative log density on the remaining interval. Now let $`J\to\infty`$. Since $`\sum_{i\ge1}s_i=1/3`$ and $`\sum_{i\ge1}i s_i=4/9`$, we obtain the lower bound

```math
1+\tfrac34\log(2/3)+\tfrac23\log4+\tfrac43 H_0
 +\tfrac14(H_{1/18}-H_0)+\tfrac1{12}(H_{1/12}-H_0).
```

Direct integration gives

```math
4H_0=\log(4/3)+
\frac{4\log(8/3)-5\log(5/3)+7\log(14/3)}3-2>2.3384.
```

For $`4(H_z-H_0)`$ apply Jensen’s inequality to the convex function $`x\mapsto\log(1+z/x)`$ on the three quarters of integration. Their means of $`f`$ are $`11/3,13/6,4/3`$. Using $`\log(1+u)\ge u-u^2/2`$ at the three ratios gives lower bounds $`0.081`$ and $`0.120`$ for $`z=1/18,1/12`$ respectively. Hence the result exceeds

```math
1-\tfrac34(0.40547)+\tfrac23(1.38629)+2.3384/3+0.081/16+0.120/48>2.407.
```

The decimal inequalities can be checked with the first 24 terms of $`\log u=2\sum_{a\ge0}x^{2a+1}/(2a+1)`$, $`x=(u-1)/(u+1)`$, with absolute tail at most $`2|x|^{49}/(49(1-x^2))`$. This proves (2).

### A limit on the dyadic construction

Suppose $`n=q^2`$ with $`q=2^r`$ and every block above some fixed size lies on a support of size $`q,q/2,q/4,\ldots`$, with distinct supports meeting in at most one point. Even allowing different support systems for different profiles, their log count is at most

```math
q\log q+(C_{\rm dyad}+o(1))q,\qquad C_{\rm dyad}<2.526.
```

For $`0<t\le1`$ use the binary expansion $`t=\sum_{\ell\ge1}\epsilon_\ell2^{-\ell}`$ ending in ones at dyadic rationals. Define $`W(t)=3\sum_{\ell\ge1}\epsilon_\ell4^{-\ell}`$ and $`W(0)=0`$. Then $`W`$ is increasing, $`W(2^{-j})=4^{-j}`$ and $`W(t)\ge t^2/4`$. It is superadditive for sums at most one. Truncate the expansions of positive summands at a common place, strictly undershooting their sum. Every binary carry increases the weighted digit sum. The terminating expansion of the truncated sum still has weight at most that of the original sum by digit order. Pass to the limit.

Ignore sizes below $`a=q/(\log q)^2`$ at log cost $`o(q)`$. Each active support of size $`sq`$ contains $`O((\log q)^4)`$ remaining blocks by counting pairs. Their total size is at most $`sq+O((\log q)^8)`$ by summing pairwise intersection sizes. With $`\delta=C(\log q)^{10}/q`$ for a sufficiently large constant, their sizes divided by $`(1+\delta)q`$ thus sum to at most $`s`$. By superadditivity and the pair budget on the supports,

```math
\sum_{a\le j\le q}m_j W\left(\frac j{(1+\delta)q}\right)
\le\sum_{\rm active} s^2\le(1+O(1/a))q^2 .
```

Apply the product bound of §1 with these weights and parameter $`1/q`$. The log count is at most $`q+o(q)+q\log q-\sum_{a\le j\le q}\log W(j/((1+\delta)q))`$. Integral comparison for decreasing $`-\log W(t)\le\log4-2\log t`$ gives

```math
C_{\rm dyad}=1-\int_0^1\log W(t)\,dt
=1+\log4-\int_0^1\log((3+W(t))/4)\,dt,
```

by splitting at the first digit. For uniform $`t`$, $`Z=2W(t)-1`$ is a sum of independent symmetric signs with weights $`3\cdot4^{-\ell}`$. Thus $`\mathbb E Z^2=3/5`$ and $`\mathbb E Z^4=3(3/5)^2-2\cdot81/255=189/425`$. Average opposite signs, expand the logarithm and use $`|Z|\le1`$ to get

```math
C_{\rm dyad}=1+\log(32/7)+\frac12\sum_{m\ge1}
 \frac{\mathbb E Z^{2m}}{m49^m}
\le1+\log(32/7)+\frac3{490}+
 \frac{189}{425\cdot4\cdot49\cdot48}<2.526 .
```

Here $`\log(32/7)<1.519826`$ by the same series bound as above. This restriction applies to the supports in §4. It gives no strict improvement on 3 for unrestricted designs.

## 5. A variational formula

Now take $`b=\lfloor w^{1/2}\rfloor`$ and set

```math
I=\{\lceil w^{1/4}\rceil,\ldots,\lfloor w^{3/4}\rfloor\},\qquad
B_i=((i-1)b,ib]\cap\mathbb Z.
```

For a design $`P`$ let $`M_i(P)`$ count blocks with sizes in $`B_i`$. Define

```math
\Phi(z)=(1+z)\log(1+z)-z\log z,\qquad \Phi(0)=0,\qquad
T(P)=\sum_{i\in I} b\Phi(M_i(P)/b).
```

**Theorem 2.** For some $`\eta_k>0`$ depending only on the fixed minimum,

```math
\log F_k(n)=\max_P T(P)+O_k(w^{1-\eta_k}).
\tag{8}
```

Here $`P`$ ranges over individual designs counted by $`F_k`$. For $`k=2`$ the maximum can equivalently use arbitrary packings in the indicated bands, and the error is $`O(w^{3/4}L)`$.

**Upper estimate.** The sizes below the bands have $`O(w^{3/4})`$ coordinates. For $`j>2w`$, the inequality $`S_1\le n`$ of §1 gives $`\sum_{j>2w}jm_j\le4w^2`$, since $`(j-x)^2/(j-1)\ge j/4`$. Above the final band, whose upper endpoint is asymptotic to $`w^{5/4}`$, record the $`O(w^{3/4})`$ blocks individually. Together with the band counts, this costs $`O(w^{3/4}L)`$ in the logarithm. At fixed counts the number of choices within each band is bounded by stars and bars. Uniformly for $`0\le M\le n^2`$,

```math
\log\binom{M+b-1}{b-1}=b\Phi(M/b)+O(L),
\tag{9}
```

by Stirling’s formula for $`\binom{M+b}{b}`$ and the factor $`b/(M+b)`$. Each feasible vector of counts has a witnessing design, proving the upper estimate.

For the reverse estimate at $`k=2`$ take any packing in the bands. Shorten its blocks from each $`B_i`$ to any multiset of $`M_i`$ lengths in $`B_{i-1}`$ and fill the leave by pairs. Every block can be so shortened. The shifted bands are disjoint and above two, giving (9) in reverse. In particular, the optimization only needs the totals of one packing.

### Completion when the density decreases

For $`k\ge3`$ we will set aside a vanishing fraction of a design. We give the needed dependence on the density since (6) was stated for fixed $`p`$.

Take $`h,\alpha,c_0`$ from Keevash, *The existence of designs*, Definition 1.3 and Theorem 1.4, <https://arxiv.org/pdf/1401.3665v4#page=2>, with clique size $`k`$ and uniformity two. Write $`m=k-1`$ and $`C=\binom{k}{2}`$. His theorem decomposes a sufficiently large graph of density $`d>n^{-\alpha}`$ into $`K_k`$’s if its degrees are multiples of $`m`$, its edge count is a multiple of $`C`$, and its common-neighbor counts for $`a\le h`$ vertices are $`(1\pm ac)d^a n`$ for some $`c<c_0d^{h^2}`$.

Fix a prime $`l>k+1`$ and $`R\ge\max\{h,2,(k+1)l+2\}`$. Choose a constant

```math
B>\max\{32,1/\alpha,R+h^2+k\},\qquad \rho=1/(20B).
```

We claim that a graph with

```math
w^{-\rho}\le p\le1,\qquad |N(U)|=p^a n\pm\epsilon n
\quad(1\le a=|U|\le R),\qquad \epsilon=o(p^{R+h^2})
\tag{10}
```

decomposes into cliques of orders $`k,k+1,k+2`$ for large $`n`$.

First remove a bounded number of cliques of sizes $`k+1,k+2`$ to make the edge count divisible by $`C`$. The gcd calculation in §2 shows that their edge counts generate every residue modulo $`C`$, with each coefficient chosen in $`[0,C-1]`$. Embed them greedily using (10). The residual degree residues $`r_i`$ modulo $`m`$ in vertex order $`v_1,\ldots,v_n`$ now sum to zero modulo $`m`$.

For distinct $`x,y`$ we can remove cliques of size $`k+1`$ whose **removed** degrees are $`+1,-1`$ modulo $`m`$ at $`x,y`$, respectively, and zero elsewhere modulo $`m`$. Use $`k+1`$ groups of formal vertices $`(s,z)`$ with distinct group indices $`s\in\mathbb F_l`$ and $`z\in\mathbb F_l`$. Take all transversals $`\{(s,as+b):s\text{ a group index}\}`$ for $`m`$ distinct slopes $`a`$ and all $`b`$. Each vertex occurs $`m`$ times and no pair repeats. Designate one vertex as $`y`$ and replace it in just one occurrence by a fresh $`x`$. No edge $`xy`$ is needed. Each occurrence costs degree $`k\equiv1\pmod m`$, and the edge cost is $`ml\binom{k+1}2=l(k+1)C`$.

For $`i<n`$ use this operation on $`(v_i,v_{i+1})`$ with multiplicity $`(\sum_{j\le i}r_j)\bmod m`$ in $`[0,m-1]`$. The removed residues telescope to $`r_i`$ at every vertex. Each vertex is a prescribed endpoint only $`O_k(1)`$ times. Embed the auxiliary vertices successively, requiring adjacency in the remaining graph to both endpoints and all earlier auxiliaries of this operation. Avoid previously chosen vertices of this operation and vertices already incident to at least $`\sqrt n`$ deleted edges. Only $`O_k(\sqrt n)`$ vertices are excluded by the latter rule since $`O_k(n)`$ edges are used in total. This rule and the endpoint bound keep the maximum deleted degree $`O_k(\sqrt n)`$. At each step (10) thus leaves at least $`p^R n-\epsilon n-O_k(\sqrt n)`$ choices, which tends to infinity.

The corrected graph has density $`d=p+O_k(\epsilon+n^{-1/2})\sim p`$ by its degrees. Its test counts differ from $`d^a n`$ by $`O_k((\epsilon+n^{-1/2})n)`$. Since $`p^{R+h^2}\ge w^{-1/20}`$, the relative errors for $`a\le h`$ are $`o(d^{h^2})`$, and $`d>n^{-\alpha}`$. Keevash’s theorem completes the proof of the claim.

### Recovering the entropy

Take a design $`P`$. Split every block above the last band locally by applying §2 with $`p=1`$ to its complete graph. This preserves all $`M_i`$ and leaves maximum block size at most $`w^{5/4}`$. For now take $`p=w^{-\rho}`$. Independently send each whole block to a graph $`G`$ with probability $`p`$, putting all its pairs there and retaining the other blocks.

For every test set of size $`a\le R`$, the expected common-neighbor count in $`G`$ is $`p^a n+O_R(w^{5/4})`$. Apart from the tests and blocks through two tests, the relevant pairs for each candidate use distinct coins. A block meeting the tests changes the count by at most its size. Blocks through a given point have total size at most $`2(n-1)`$ by pair coverage, so the sum of squared bounds is $`O_R(nw^{5/4})`$. With deviation $`nw^{-1/5}`$ the bound in §2 gives failure probability $`2\exp(-\Omega_R(w^{7/20}))`$ per test. Also in each band with $`M_i\ge w^{1/8}`$, at least

```math
N_i=\lceil(1-2p)M_i\rceil
```

blocks survive with high probability. Indeed the chance of more than $`2pM_i`$ losses is at most $`(e/4)^{pM_i}`$ by taking the exponential moment at $`\log 2`$. Both estimates hold simultaneously by a union bound. Fix such an outcome and mark $`N_i`$ survivors in each of these bands.

Independently order each marked block uniformly and shorten it to an initial segment with any desired length in $`B_{i-1}`$. To bound the degree added to the leave at a point in a marked block of size $`j`$, charge $`2b`$ if the point is outside the last $`2b`$ positions and $`j`$ otherwise. This dominates the loss for every choice of length and has expectation at most $`4b`$. Since $`j\gg w^{3/4}`$, the expected total charge at any vertex is $`O(nw^{-1/4})`$. The same squared bounds and deviation as above give orders with maximum charge $`O(nw^{-1/5})`$. Altering a graph by maximum degree $`D`$ changes a test count by at most $`aD`$. Hence (10) applies to every resulting leave, with $`\epsilon=O_k(w^{-1/5})`$.

The unchanged survivors are fixed. Subtract their multiplicities from the output above $`k+2`$ to recover every shifted multiset. A band with $`M_i<w^{1/8}`$ contributes at most $`O(w^{1/8}L)`$ to $`T`$, since for $`M>0`$

```math
b\Phi(M/b)=M\log(1+b/M)+b\log(1+M/b).
```

For the rest, monotonicity and concavity give $`\Phi(N_i/b)\ge(1-2p)\Phi(M_i/b)`$. Using (9) we obtain

```math
\log F_k(n)\ge (1-2p)T(P)-O_k(w^{7/8}L).
```

Together with (1) this first implies $`T(P)=O_k(wL)`$ uniformly, then proves (8), for instance with $`\eta_k=\rho/2`$.

## 6. The upper endpoint

Use the bands in §5 up to $`w`$, so $`I_0=\{i\in I:ib\le w\}`$. Put $`t_i=ib/w`$, $`g(z)=\exp(\Phi(z)-1)`$ and

```math
X_i=\frac{t_i^2}{w}g(M_i/b),\qquad E(P)=\frac bw\sum_{i\in I_0}\log X_i,\qquad
Q(P)=\frac1{w^4}\sum_{j\in\bigcup_{i\in I_0} B_i}j(j-1)m_j .
```

Thus $`Q`$ measures pair coverage by these bands. The factor $`g`$ keeps the logarithm finite even in an empty band.

**Corollary 3.** For every fixed $`k\ge2`$,

```math
D_k(n)=3+\max_P E(P)+O_k(L^{-1/3}),
\tag{11}
```

with the same feasible designs as in (8). For $`k=2`$ we can maximize over packings in $`I_0`$. On every sequence $`n\to\infty`$ the following conditions are equivalent.

1. $`D_2(n)\to3`$.
2. There are packings in $`I_0`$, one per order, with
   $`1-Q+\frac bw\sum_{i\in I_0}(X_i-1-\log X_i)\to0`$.
3. $`D_k(n)\to3`$ for every fixed $`k\ge2`$.

**Proof of (11).** The total width omitted from $`[0,w]`$ is $`O(w^{3/4})`$. A right-endpoint sum for $`-\log t`$ on the included intervals differs from its integral over $`(0,1]`$ by $`O(w^{-1/4}L)`$, by monotonicity and integration on the initial gap. Expanding the definitions gives

```math
\sum_{i\in I_0} b\Phi(M_i/b)=wL+3w+wE(P)+O(w^{3/4}L).
\tag{12}
```

The lower estimate follows from (8) and nonnegativity. For the upper estimate return to $`h`$ in §1. If $`w-h>8w/L`$, (4) and (5) with $`A=L/4`$ bound the log count by $`wL-w+O(w/\sqrt L)`$, negligible by (1). Otherwise (5) at $`A=L^{2/3}`$ costs $`O(w/L^{1/3})`$. This covers the sizes above $`w`$ except possibly $`h+1`$. The gaps below $`w`$, the exceptional coordinate, $`h`$ and all the band totals cost $`O(w^{3/4}L)`$. Apply (9) and (12) to the remaining sizes. Overlap with the tail only enlarges the upper bound. This proves (11).

For $`z>0`$, $`z\log(1+1/z)\le1\le(1+z)\log(1+1/z)`$, so $`z\le g(z)\le z+1`$, also valid at zero. Since $`(ib)^2/(j(j-1))=1+O(w^{-1/4})`$ in these bands, the pair budget gives $`(b/w)\sum X_i=Q+O(w^{-1/4})`$. Consequently

```math
-E(P)=1-Q+\frac bw\sum_{i\in I_0}(X_i-1-\log X_i)+O(w^{-1/4}).
\tag{13}
```

Both main terms on the right are nonnegative. Equations (11) and (13) prove the equivalence of the first two conditions.

**Transferring the endpoint.** We show for each fixed $`k\ge3`$, with $`B`$ as in §5, that

```math
D_k(n)\ge3-O_k(\tau^\beta),\qquad
\tau=(3-D_2(n))_++L^{-1/3},\qquad \beta=1/(8B).
\tag{14}
```

By (1) it suffices to consider sequences with $`\tau\to0`$. Choose a maximizing packing for $`k=2`$ in (11). Then $`E\ge-O(\tau)`$ and the graph $`R_0`$ of missing pairs has $`O(\tau n^2)`$ edges by (13). Its maximum degree could still be close to $`n`$.

Make every missing pair a temporary two-point block and perform the whole-block selection of §5 with $`p=\tau^\beta`$. Eventually $`w^{-\rho}\le p<1/4`$. The same estimates give the surviving counts and a graph $`G`$ with test errors $`O_k(nw^{-1/5})`$. Let $`R'`$ be the graph of surviving temporary pairs, with edge set $`E(R_0)\setminus E(G)`$. We must cover these pairs without leaving any two-point blocks.

Let $`Z`$ consist of vertices of $`R_0`$-degree above $`n\sqrt\tau`$, so $`|Z|=O(n\sqrt\tau)`$. Call other vertices ordinary. For each $`v\in Z`$ in turn, take its ordinary neighbors in $`R'`$. Repeatedly find a $`K_{k-1}`$ among the remaining neighbors in the unused ordinary part of $`G`$, join it to $`v`$ by the corresponding edges of $`R'`$ to form a block, and remove these neighbors from the list. Each ordinary vertex loses at most $`k-2`$ edges of $`G`$ per center. No edge of $`G`$ at a center is used.

To bound the remaining list, let $`A`$ be the initial adjacency matrix of $`G`$ and $`J_n`$ the all-ones matrix. By the degree and codegree estimates, $`(A-pJ_n)^2`$ has off-diagonal entries $`O_k(nw^{-1/5})`$ and diagonal entries $`O(n)`$. The maximum absolute row sum bounds its spectral radius, giving $`\|A-pJ_n\|_{\rm op}=O_k(nw^{-1/10})`$. Since $`w^{-1/10}=o(\sqrt\tau)`$, applying this to the indicator of any ordinary set $`S`$ and allowing for deletions gives, throughout the procedure,

```math
2e_{\rm unused}(S)\ge p|S|^2-O_k(n\sqrt\tau\,|S|).
```

If $`|S|>C_k n\sqrt\tau\,p^{-(k-2)}`$ for a sufficiently large constant, a clique of order $`k-1`$ exists. Choose a vertex with at least $`p|S|/2`$ neighbors and restrict to them, repeating $`k-2`$ times and choosing a final vertex. Before the last restriction the set still exceeds a sufficiently large multiple of $`n\sqrt\tau/p`$.

Thus all remaining edges of $`R'`$, including those inside $`Z`$, have maximum degree $`O_k(n\sqrt\tau\,p^{-(k-2)})`$. Add them to the unused part of $`G`$. Now shorten the marked surviving blocks as in §5. Their edges are disjoint from the repairs. The resulting leave satisfies (10) since

```math
\epsilon=O_k(w^{-1/5}+\sqrt\tau\,p^{-(k-2)})=o(p^{R+h^2}).
```

This gives a completion and recovers the chosen multisets as before. To control the entropy loss use $`z\Phi'(z)=z\log(1+1/z)\le1`$. Reducing a nonzero count by a factor of at most $`1/(1-2p)`$ costs at most $`-b\log(1-2p)`$ per band. The total included width is at most $`w`$, so this costs $`O(pw)`$. The dropped bands and (9) cost $`O(w^{7/8}L)`$ as before. Equation (12) now gives (14). This proves the third condition from the first, and the converse is immediate.

The maximum in (8) still requires feasibility for the specified minimum. The transfer uses the small missing fraction in (13). It does not identify the second terms for different minima away from 3. All thresholds may depend on the fixed minimum. The estimates count possible lists. Recognizing a given list and minimizing the largest multiplicity within a single design remain separate questions.

## Attribution

OpenAI Codex developed the arguments and wrote the manuscript. This is a written proof. If you use it, please cite OpenAI Codex and Cinna Davis, *Second-order bounds for block-size profiles of linear spaces* (2026), <https://github.com/1337isnot1337/solved-conjectures/tree/research/research/erdos-block-profile-minimum> and <https://itsdavis.com/>. Credit Kim for the unrestricted leading term and earlier second-order bounds, and the cited authors for the packing and decomposition theorems.
