# A power saving for large primes and for real linear hashing

This extends the [small-prime result](proof.md) in a different range. The proof is author-checked, without independent review, external refereeing or Lean verification. See the [sources and audit](audit.md).

## 1. Statement and strategy

**Theorem 3.** There exist absolute $`C>0`$ and $`\delta>0`$ such that for every sufficiently large $`n`$, every prime $`p\ge n^C`$, and every set $`A\subset\mathbb F_p`$ of size $`n`$,
```math
 \mathbb E_{d\in\mathbb F_p^*} R_{\lceil p/n\rceil}(d)
 \ll n^{1/3-\delta}.
 \tag{6}
```
Here $`R_L(d)`$ is the largest number of hits of $`A`$ in any $`L`$-term progression of step $`d`$. Consequently the expected maximum load for $`n`$ keys and $`n`$ bins under affine modular linear hashing has this bound in the same range.

For every set $`X`$ of $`n`$ distinct integers and $`\alpha`$ uniform on $`\mathbb R/\mathbb Z`$ we also have
```math
 \mathbb E_\alpha\max_{0\le j\lt n}
 \#\{x\in X:\{\alpha x\}\in[j/n,(j+1)/n)\}
 \ll n^{1/3-\delta}.
 \tag{7}
```
There is no diameter restriction in (7). Section 7 gives the transfer. Neither theorem decides [Zamir's polynomial lower-bound question](https://arxiv.org/pdf/2608.23502v2#page=16). In particular (6) leaves a range of intermediate primes untreated.

The proof uses an inverse statement for rational relations among triples. The near-extremal number of such relations forces many pairs to lie together in progressions that have nearly as many hits as positions, on a logarithmic scale. This is enough to use the common-neighbor argument from [the first proof](proof.md#21-a-common-neighbor-estimate).

We argue by contradiction. If (6) fails for every $`C,\delta`$, we can take a sequence with $`n\to\infty`$, $`\log p/\log n\to\infty`$ and mean at least $`n^{1/3-o(1)}`$. Indeed one can test $`C=i`$, $`\delta=1/i`$ with $`n`$ arbitrarily large for successive integers $`i`$. Throughout this proof $`o(1)`$ is along this sequence, possibly after a subsequence. A positive quantity of size $`n^{o(1)}`$ has logarithm $`o(\log n)`$. All walk lengths and moment orders are fixed before taking limits.

## 2. A norm estimate for fractions

For $`B\subseteq\mathbb F_p^*`$ of size at most $`n`$ and $`1\le U,V\le n^{O(1)}`$, form the matrix
```math
 T(x,y)=\#\{(u,v):0\lt |u|\le U,\ 0\lt |v|\le V,\ vy=ux\},\qquad x,y\in B.
```
The labels are signed integers, the equality is in the field, and we count all representations. Uniformly for polynomially bounded $`U,V`$ with a fixed bound on the exponent, the Euclidean operator norm satisfies
```math
 \|T\|_{2\to2}\le (UV)^{1/2} n^{o(1)}.
 \tag{8}
```

Here and below a positive integer $`m\le n^{O(1)}`$ has $`n^{o(1)}`$ ordered factorizations into any fixed number of nonzero signed factors, if the product of their absolute values is $`m`$. To see this, the divisor count is $`O_\eta(m^\eta)`$ for every $`\eta>0`$. Indeed $`e+1\le \ell^{\eta e}`$ for every sufficiently large prime $`\ell`$ and all $`e\ge0`$, and a constant per smaller prime suffices. Each factor is a signed divisor.

For a positive integer $`s`$, expand the trace of $`(TT^{\mathsf T})^s`$. Starting at one of at most $`n`$ vertices, each labeled alternating walk is determined by its labels. Closure says the product of the $`s`$ forward numerators and $`s`$ backward denominators equals the complementary product modulo $`p`$. Both products have absolute value at most $`(UV)^s`$. Thus for large $`n`$ they agree over the integers. The first group has at most $`(4UV)^s`$ choices, after which the other group has $`n^{o(1)}`$ choices by the factorization bound. The trace dominates $`\|T\|_{2\to2}^{2s}`$. Take the $`2s`$th root and then let $`s`$ increase to prove (8).

For distinct $`a,b,c`$ define their height to be the least
```math
 \max(|u|,|v|,|v-u|)\quad\text{with}\quad v(c-a)=u(b-a),\qquad p\nmid v.
```
This definition is symmetric, since the three coefficients $`u,v-u,-v`$ form an affine relation on the points and none is zero modulo $`p`$. At polynomially bounded height the primitive vector of coefficients is unique up to sign. Indeed proportionality in the field gives vanishing integer determinants since their absolute values are less than $`p`$. We choose $`v>0`$ and $`\gcd(u,v)=1`$. In particular the three absolute values are pairwise coprime.

For any $`S\subseteq\mathbb F_p`$ with $`|S|\le n`$, fix $`a\in S`$ and use $`B=(S-a)\setminus\{0\}`$. By (8), the number of ordered triples of distinct points of $`S`$ admitting labels bounded by $`U,V`$ as above, even counted with multiplicities, is at most
```math
 n^{2+o(1)}\sqrt{UV}.
 \tag{9}
```
In fact the sum of the entries for each anchor is at most $`n\|T\|_{2\to2}`$. For $`U=V=R`$ the sum, over all anchors and first neighbors, of the squared row sums is at most $`n^{2+o(1)}R^2`$, by applying $`T`$ to the vector of ones.

## 3. Many triples on frequently used keys

Put $`L=\lceil p/n\rceil`$. By splitting into dyadic ranges there are $`K`$ and $`M`$ with $`M`$ nonzero steps having at least $`K`$ hits on some length-$`L`$ progression and
```math
 (M/p) K\ge n^{1/3-o(1)}.
 \tag{10}
```
In particular $`K`$ tends to infinity. Use the selected sets $`C_d`$, counts $`D(a)`$ and retained set $`S=A_*`$ from [Section 2 of the first proof](proof.md#2-counting-directions-with-many-hits). Since $`KL\le2p`$, its estimates (4) and (5) apply.

Write $`H=\lfloor16L/K\rfloor`$. In (5) all three points were retained. Each labeled pair gives a distinct tuple $`(a,b,c,h,j)`$ with $`a,b,c\in S`$ distinct, $`0\lt |h|,|j|\le H`$, and
```math
 h(c-a)=j(b-a).
```
We count such labels for one triple. Let $`(u_0,v_0)`$ be a shortest nonzero integer solution of $`v(c-a)=u(b-a)`$ in the maximum norm, of norm $`q`$. For a triple with any counted label, $`q\le H\lt p`$, so this solution is primitive and the height $`r`$ of the triple satisfies $`q\le r\le2q`$. For another solution in the box, its determinant with the shortest solution is an integer multiple of $`p`$ of absolute value at most $`2qH`$. At each fixed determinant the solutions differ by integer multiples of the primitive shortest solution. Their number is $`O(H/q)`$. Hence there are
```math
 O\big(H^2/p + H/r\big)
```
labels for that triple.

For heights up to $`n^2`$, (9) bounds the sum of inverse heights by $`n^{2+o(1)}`$ after dyadic division. Higher heights contribute at most $`n`$. Consequently
```math
 \frac{MK^2}{\log(2K)}\ll n^3 H^2/p + H n^{2+o(1)}.
```
The first term is $`O(pn/K^2)`$, negligible on the left by (10) and $`K\ge n^{1/3-o(1)}`$. The second gives $`(M/p)K^3\le n^{1+o(1)}`$. Combining with (10),
```math
 K=n^{1/3+o(1)},\qquad M=p n^{o(1)}.
 \tag{11}
```
Returning to the inverse-height sum before upper bounding it, we have at least $`n^{2-o(1)}`$ there. Thus for some $`1\le R\le 2n^2`$ the symmetric set $`\mathcal E`$ of **all** ordered, distinct triples of $`S`$ with height at most $`R`$ has size
```math
 |\mathcal E|=n^{2+o(1)}R.
 \tag{12}
```
The upper bound follows from (9). Pass to a subsequence with $`R=n^{\rho+o(1)}`$.

There is an opposing constraint. For every $`\lambda\ne0,1`$, the graph of $`(1-\lambda)a+\lambda b\in A`$ has at most
```math
 \frac{4n}{MK}\,n\sqrt{MK(M+2Ln)}
 \le n^{11/6+o(1)}
 \tag{13}
```
ordered pairs with first endpoint in $`S`$, by (4) of the first proof and (11). In particular $`\rho>0`$, since otherwise the $`O(R^2)`$ possible ratios in (12) would contradict (13). We will eventually contradict (13) even for this positive $`\rho`$.

## 4. What a pair predicts about its denominator

Use uniform $`(a,b,c)\in\mathcal E`$, with signed numerator $`u`$ and positive denominator $`v`$ for $`(c-a)/(b-a)`$. Write $`\mathsf H`$ for Shannon entropy in units of $`\log n`$, and $`\ell(x)=\log x/\log n`$ for $`x>0`$. We prove
```math
 \mathsf H(v\mid a,b)=o(1).
 \tag{14}
```

Let $`m(a,b)`$ count possible $`c`$. The squared row-sum estimate after (9) gives
```math
 \sum_{a,b} m(a,b)^2 \le n^{2+o(1)} R^2.
```
Thus $`\mathbb E m(a,b)\le n^{o(1)}R`$ under the uniform triple law. Also
```math
 \rho+o(1)=\mathsf H(c\mid a,b)=\mathbb E\ell(m(a,b)).
 \tag{15}
```
Indeed the lower bound follows from (12) and $`\mathsf H(a,b)\le2`$, and the upper bound follows by Jensen's inequality. The same square bound and Markov's inequality give $`m(a,b)\le n^{\rho+o(1)}`$ with probability tending to one, choosing a sufficiently slowly vanishing error in the exponent. Finally
```math
 \mathbb E\ell(v)=\rho+o(1).
 \tag{16}
```
For fixed $`\eta>0`$, (9) with $`U=R,V=Rn^{-\eta}`$ gives probability at most $`n^{-\eta/2+o(1)}`$ for such a small denominator, with zero probability if $`V\lt1`$.

### 4.1. Cancellation along a walk

Condition on the anchor $`a`$. Use the undirected graph on $`S\setminus\{a\}`$ with $`b`$ joined to $`c`$ when $`(a,b,c)\in\mathcal E`$. Start a walk at $`X_0`$ with probability proportional to its degree and at each step choose a uniform neighbor. We sample $`a`$ with its marginal in the uniform triple law. Each $`(a,X_{i-1},X_i)`$ is then a uniform triple, since both orientations occur and the degree distribution is stationary.

Fix a positive integer $`s`$ and take $`s`$ steps. Write
```math
 \frac{X_i-a}{X_{i-1}-a}=\frac{u_i}{v_i}
```
in the field with the primitive labels above. Conditional on $`a,X_0,X_s`$ the **rational** product of these fractions is fixed. It reduces to the prescribed quotient in the field and both parts of the product have absolute value at most $`R^s`$. For large $`n`$, $`2R^{2s}\lt p`$, so two such products with the same reduction agree over the rationals.

Let $`Q`$ be the reduced positive denominator of the product. The integer $`\prod_i v_i`$ is a multiple of $`Q`$ at most $`R^s`$, and once it is fixed so is $`\prod_i u_i`$. There are at most $`(R^s/Q)n^{o(1)}`$ possible paths with these endpoints and anchor, by the factorization bound and the unique next point specified by each label. On the other hand the entropy of the path given $`a,X_0`$ is $`s(\rho+o(1))`$ by (15) and the chain rule. Conditioning also on $`X_s`$ costs at most one unit. Comparing gives
```math
 \mathbb E\ell(Q)\le 1+o(1).
 \tag{17}
```

For each step take the divisors
```math
 P_i=\gcd\left(v_i,\prod_{j\lt i}|u_j|\right),\quad
 F_i=\gcd\left(v_i/P_i,\prod_{j>i}|u_j|\right),\quad
 B_i=v_i/(P_i F_i).
```
The product $`\prod_i B_i`$ divides $`Q`$. Indeed $`v_i`$ is coprime to $`u_i`$, so $`B_i`$ is what remains of $`v_i`$ after cancellation against the whole numerator product separately. At each prime, subtracting the entire available numerator valuation from each denominator valuation and taking positive parts leaves at most what remains after one subtraction from their sum.

Choose a step $`I`$ uniformly and independently. Set $`b=X_{I-1}`$, $`c=X_I`$, $`P=P_I`$, $`F=F_I`$, $`B=B_I`$. The triple $`(a,b,c)`$ has the original law and $`v=PFB`$. By (17),
```math
 \mathbb E\ell(B)\le 1/s+o(1).
 \tag{18}
```

### 4.2. Two conditional entropy bounds

We have
```math
 \mathsf H(P\mid a,b)=o(1),\qquad
 \mathsf H(F\mid a,c)=o(1).
 \tag{19}
```
To verify this, use the following entropy inequality for conditionally independent $`Y,Z`$ given $`W`$,
```math
 \mathsf H(J\mid W)\le
 \mathsf H(J\mid W,Y)+\mathsf H(J\mid W,Z).
```
It follows by submodularity applied to $`(J,Y)`$ and $`(J,Z)`$ conditional on $`W`$, and by $`\mathsf H(Y,Z\mid W)=\mathsf H(Y\mid W)+\mathsf H(Z\mid W)`$.

Given $`a,b,I`$, the denominator $`v`$ of the current step is independent of the past up to $`b`$. The variable $`P`$ is a divisor both of $`v`$ and of the past numerator product. Either has $`n^{o(1)}`$ divisors. The inequality proves the first estimate, since $`\mathsf H(I)=o(1)`$. Given $`a,c,I`$, the current denominator is independent of the future from $`c`$. Now $`F`$ divides both the denominator and the future numerator product, so the same argument proves the second estimate. It does not matter that the choice of $`F`$ also used $`P`$.

### 4.3. Three coprime entries

It remains to show that the part $`F`$ predictable from the other endpoint has small size. The symmetry of the primitive coefficients is crucial.

Keep $`P`$ from the walk at $`(a,b,c)`$. Sample $`F'`$ using the conditional law of the future divisor for the reordered triple $`(a,c,b)`$, and $`F''`$ using that law for $`(b,c,a)`$. This can be done independently given the original triple. The denominators for these two reorderings are $`|u|`$ and $`|v-u|`$, respectively. Thus
```math
 P\mid v,\qquad F'\mid u,\qquad F''\mid(v-u).
```
The three divisors are pairwise coprime. By (19) the joint conditional entropy of $`(P,F',F'')`$ given $`a,b`$ is $`o(1)`$, and each of $`F',F''`$ has the marginal law of $`F`$.

Fix $`a,b`$ and these three divisors, and write $`d=\ell(P)`$, $`e=\ell(F')`$, $`f=\ell(F'')`$. Count the remaining choices of $`c`$ by counting $`u,v`$. First there are at most $`R/P`$ choices of $`v`$. For each, the two congruences on $`u`$ fix it modulo $`F'F''`$ by coprimality, so there are at most $`1+2R/(F'F'')`$ choices. Alternatively count $`u`$ and $`v-u`$ separately, obtaining at most $`4R^2/(F'F'')`$ choices. Therefore the logarithm to base $`n`$ of the number of possibilities is bounded by
```math
 \min\big\{\rho-d+(\rho-e-f)_+,\ 2\rho-e-f\big\}+o(1).
 \tag{20}
```
If $`e+f\le\rho`$, the first expression is $`2\rho-d-e-f`$. If $`e+f>\rho`$, use the average of the two expressions. In either case, when $`d+e+f>\rho`$ the bound is at most $`\rho-(d+e+f-\rho)/2+o(1)`$.

With probability tending to one the trivial bound $`m(a,b)`$ supplies an upper exponent $`\rho+o(1)`$ as well. On the exceptional pairs the exponent is at most one and $`d,e,f`$ are bounded. By (15) and the negligible entropy of the three divisors, the conditional entropy remaining after fixing them is at least $`\rho-o(1)`$. It follows that
```math
 \mathbb E(d+e+f-\rho)_+=o(1),\qquad
 \mathbb E\ell(P)+2\mathbb E\ell(F)\le \rho+o(1).
```
Comparing with (16), (18) and $`v=PFB`$ gives
```math
 \mathbb E\ell(F)\le 1/s+o(1),\qquad
 \mathbb E\ell(v/P)\le 2/s+o(1).
```
An integer $`1\le z\le R`$ has entropy at most $`\mathbb E\ell(z)+o(1)`$ in these units, by first giving its dyadic size class, which costs $`O(\log\log n/\log n)`$. Apply this to $`v/P`$, together with (19). Thus $`\mathsf H(v\mid a,b)\le 2/s+o(1)`$. The left side is independent of the fixed walk length. Letting $`s`$ increase proves (14).

## 5. Progressions through many pairs

By (14) and (15),
```math
 \mathsf H(c\mid a,b,v)=\rho+o(1).
```
The conditional law is uniform on each fiber. Given $`a,b,v`$ there are at most $`2R`$ choices for $`u`$, hence for $`c`$. It follows that all but a vanishing fraction of the triples have at least $`R n^{-o(1)}`$ choices of $`c`$ in that fiber. This uses Markov's inequality on the nonnegative shortfall of the fiber logarithm from $`\ell(2R)`$. We may also require $`m(a,b)\le R n^{o(1)}`$ by Section 4. Thus there are $`n^{2-o(1)}`$ distinct ordered pairs $`(a,b)`$ with a choice of $`v`$ giving such a fiber. Retain just one such denominator per pair.

For each retained pair use the nonzero step $`d=(b-a)/v`$. The set of indices
```math
 J_{a,b}=\{i\in[-R,R]\cap\mathbb Z:a+id\in S\}
```
has size at least $`R n^{-o(1)}`$, including $`0`$ and $`v`$. Since $`\rho>0`$, the sizes tend to infinity polynomially.

We claim that inside each of these sets of positions there are $`R^2 n^{-o(1)}`$ ordered pairs of distinct positions whose two points $`x,y`$ have a third point $`z\in S`$ with
```math
 z=(1-\lambda)x+\lambda y,\qquad
 \lambda\ne0,1,\qquad \lambda=j/h,\qquad
 0\lt |j|,|h|\le n^{o(1)}.
 \tag{21}
```
Indeed, set $`m=|J_{a,b}|`$. For every integer $`t`$ in $`[m/16,m/8]`$, at most $`2t`$ indices lie in residue classes with fewer than three members. Each other index supplies at least one ordered pair with a third index in the same class. Divide the two index differences by $`t`$ to get $`|j|,|h|\le32R/m`$. Summing over $`t`$ gives $`\gg m^2`$ pair occurrences. Each fixed pair of positions occurs at most as often as the number of positive divisors of their nonzero difference in absolute value, which is $`n^{o(1)}`$. All bounds are uniform over the retained pairs.

## 6. Controlling the overlap

Let $`\mathcal B`$ be the set of ordered pairs $`(x,y)`$ supplied by (21), over all retained $`(a,b)`$. Count each $`(x,y)`$ only once per retained pair. The total number of incidences is at least $`n^{2-o(1)}R^2`$.

For $`x,y\in S`$, $`x\ne y`$, let $`U(x,y)`$ count choices of $`z\in S\setminus\{x,y\}`$ and signed nonzero integers $`i,h`$ of absolute value at most $`2R`$ with
```math
 h(z-x)=i(y-x).
```
These counts are bounded by row sums of the matrices in (8) for anchor $`x`$ with both cutoffs $`2R`$. Therefore
```math
 \sum_{x\ne y}U(x,y)^2\le n^{2+o(1)}R^2.
```

For a fixed $`(x,y)`$ in a progression from Section 5, let their positions be $`i_x,i_y`$. Set $`h=i_y-i_x`$ and $`i=-i_x`$. Then $`h(a-x)=i(y-x)`$. Thus the choices of $`(a,i,h)`$ are among those counted by $`U(x,y)`$, apart from the cases $`a=x`$ or $`a=y`$, which together add at most $`8R`$ possibilities. Now $`d=(y-x)/h`$ is determined, and $`b=a+vd`$ has at most $`R`$ choices. This gives, by Cauchy–Schwarz,
```math
 n^{2-o(1)}R^2
 \le R\sum_{(x,y)\in\mathcal B}(U(x,y)+8R)
 \le n^{1+o(1)}R^2|\mathcal B|^{1/2}.
```
Hence $`|\mathcal B|\ge n^{2-o(1)}`$. But (21) uses at most $`n^{o(1)}`$ ratios, and (13) gives $`|\mathcal B|\le n^{11/6+o(1)}`$, a contradiction. This proves (6).

## 7. Hashing consequences

The modular implication follows by the last step of [the first proof](proof.md#3-consequences), including the contribution $`n/p`$ for the zero multiplier. We may increase $`C`$ and decrease $`\delta`$ if necessary.

For completeness, the real version follows by taking primes to infinity **after** fixing the integer set. This is the grid comparison used in [Bakshi, Conway, Komlós, Kuszmaul and Westover, Section 3](https://arxiv.org/pdf/2608.24866v2#page=11). Choose arbitrarily large primes $`p`$ for which the keys remain distinct on reduction. For $`1\le s\lt p`$, every real bin at $`\alpha=s/p`$ pulls back to an interval of at most $`\lceil p/n\rceil`$ consecutive residues in the variable $`sx\bmod p`$. Thus its load is at most $`R_{\lceil p/n\rceil}(s^{-1})`$ for the reduced keys. This holds simultaneously for all bins. The single grid point $`s=0`$ costs $`n/p`$ in the average.

For fixed $`X,n`$, the real maximum is bounded and piecewise constant with only finitely many discontinuities. Its grid averages tend to its integral. The constants in (6) are uniform in the prime and the key set, giving (7). This also bounds the minimum over real multipliers.
