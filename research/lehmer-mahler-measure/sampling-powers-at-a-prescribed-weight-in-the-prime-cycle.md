# Sampling powers at a prescribed weight in the prime cycle

Let $`n=\lceil\log_2 p\rceil`$. Fix a nontorsion algebraic unit $`\alpha`$ whose minimal polynomial of degree $`d\le\sqrt{\ln p}`$ vanishes at $`x`$ modulo the prime $`p`$. Write $`H=\ln M(\alpha)`$, $`B=nH`$ and $`L=\ln(1/H)`$. Consider sequences with $`p\to\infty`$ and $`H\to0`$. These are hypothetical sequences. The conclusions apply at every such reduction. In particular they apply to small-measure sources lifted from the binary prefix and order tests. [Prefix lifting](the-scaled-punctured-spectrum-in-the-small-measure-limit.md)

Choose an $`s`$-subset of the first $`n`$ positions uniformly and let $`Y`$ be the sum of its powers of $`x`$. By complementation we may take $`1\le s\le n/2`$. We also consider $`s`$ independent uniform choices of positions with replacement, for $`s\le n^C`$ and fixed $`C`$. Write $`H_1(Y)`$ for Shannon entropy, $`H_\infty(Y)=-\ln\max_y\Pr(Y=y)`$ and $`H_a(Y)=(1-a)^{-1}\ln\sum_y\Pr(Y=y)^a`$ for $`1<a<\infty`$. In particular $`H_2`$ is minus the log probability that two independent draws agree.

For both sampling rules and every signature,

```math
 \begin{aligned}
 s/B\longrightarrow\infty
 &\quad\Longrightarrow\quad
 H_\infty(Y)\sim\ln|\mathrm{supp}(Y)|\sim B,
 \\ s/B\longrightarrow0
 &\quad\Longrightarrow\quad H_a(Y)=o(B)\quad(1\lt a\le\infty).
 \end{aligned}
```

For a positive Salem number $`\alpha=e^H`$ the peak can be evaluated throughout the sparse range, for either rule. For sampling without replacement one can also locate the Shannon entropy and the size of an exact layer.

```math
 \begin{aligned}
 s=o(B) &\quad\Longrightarrow\quad H_\infty(Y)\sim s\ln(B/s),
 \\ s=o(B/L) &\quad\Longrightarrow\quad H_1(Y)\sim\ln\binom ns,
 \\ s\sim B/L &\quad\Longrightarrow\quad \ln|\mathrm{supp}(Y)|\sim B,
 \\ B/L=o(s),\quad s=o(B) &\quad\Longrightarrow\quad H_1(Y)\sim B .
 \end{aligned}
```

Thus in the last range a sampled endpoint typically has probability $`\exp[-(1+o(1))B]`$, while two independent endpoints agree with probability $`\exp[-o(B)]`$. The first comparison is in probability. The sparse construction also gives a larger empty annulus for the punctured affine graph whenever one conjugate accounts for a fixed fraction of $`H`$. An absolute positive lower bound on $`H`$ remains open.

## Transferring the probabilities and bounding all fibers

The difference of two allowed sums has coefficient one-norm at most $`2s`$. Its nonzero native norm has absolute value at most $`(2s)^d e^{(n-1)H}<p`$ for all sufficiently large primes under the hypotheses. A difference zero at $`x`$ has norm divisible by $`p`$, so every endpoint probability agrees exactly with its value at $`\alpha`$. At width $`m\le n`$, the native sums of $`s`$ powers have at most $`(C_0(s+1))^d e^{mH}`$ values. At a conjugate $`z`$ they lie in a disk of radius $`s\max(1,|z|)^{m-1}`$. Partition the real intervals and complex disks into boxes of diameter less than one. Two distinct algebraic integers in the same product box would have difference of absolute norm below one. Throughout, $`d\ln n=o(B)`$ and $`B/L\gg\sqrt n`$, since Dobrowolski's lower bound gives $`H\gg(\ln(2n))^{-3}`$. [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401)

On the dual torus of the additive group $`\mathbb Z[\alpha]`$, let $`y_i`$ be the phase of $`\alpha^i`$ in turns, sampled using normalized Haar measure. For $`t/H`$ sufficiently large the finite Gaussian estimate gives, with absolute constants,

```math
 \int\exp\!\left[-t\sum_{i\lt n}(1-\cos(2\pi y_i))\right]
 \le \exp\!\left[-nH\big(1-C_1 e^{-c_1t/H}\big)\right].
```

Indeed $`1-\cos(2\pi y)\ge8\|y\|^2`$ for distance to the nearest integer. Apply the finite theta quotient with stride parameter nearest to $`1/(2H)`$ and Gaussian parameter $`8t/\pi^2`$. Poisson summation gives the displayed error. This finite estimate includes incomplete strides. [Finite Gaussian bound, equation (3)](the-scaled-punctured-spectrum-in-the-small-measure-limit.md#fourier-contraction-just-after-the-native-saturation-time)

For exact subsets use independent Bernoulli digits of mean $`q=s/n`$ and condition their total to be $`s`$. Their unconditioned characteristic function has modulus bounded by the integrand above with $`t=q(1-q)`$, by squaring each factor. For sampling with replacement use independent Poisson digits of mean $`s/n`$ and condition their total to be $`s`$. The unconditioned modulus is exactly the integrand with $`t=s/n`$. Fourier inversion bounds every unconditioned point probability by the integral. The probability of each conditioning event is at least $`c/\sqrt{1+s}`$ by Stirling's estimates. When $`s/B\to\infty`$, in either case $`t/H\to\infty`$. These inequalities and the upper bound for the support prove the first assertion.

Suppose $`1\le s<B`$, set $`m=\lceil s/H\rceil`$ and retain only outcomes whose choices all lie in the first $`m`$ positions. For draws with replacement this has probability $`(m/n)^s`$. For subsets its probability is at least $`((m-s+1)/n)^s`$. Either rule puts probability at least $`\exp[-s\ln(B/s)-O(sH)]`$ on at most $`\exp[s+O(d\ln(2+s))]`$ values. If a set of size $`K`$ has probability $`w`$, Hölder gives $`H_a(Y)\le\ln K+[a/(a-1)]\ln(1/w)`$, with coefficient one at infinity. Thus, for either rule,

```math
 H_a(Y)\le s+\frac{a}{a-1}s\ln(B/s)
             +O_a\big(d\ln(2+s)+sH+1\big).
```

This proves the second assertion and gives an explicit upper bound on the peak entropy even at $`s/B`$ bounded below one.

## The largest fiber for positive real powers

Let $`\lambda=e^H>1`$. For real $`y\ge0`$ let $`N_j(y,V)`$ count nonincreasing lists of $`j`$ allowed powers of $`\lambda`$, all at most $`V`$, summing to $`y`$. Then

```math
 N_j(y,V)\le\left(\frac{\mathrm e}{1-e^{-H}}\right)^j e^{-y/V}.
```

For $`j=0`$ only $`y=0`$ contributes. For $`j>0`$ let $`v`$ be the leading power, with $`v\le\min(y,V)`$. Apply the induction hypothesis to $`N_{j-1}(y-v,v)`$. Writing the possible values as $`v_0 e^{-iH}`$, the inequality $`(y/v_0)e^{iH}\ge y/V+iH`$ follows from $`y/v_0\ge1`$. Sum the resulting geometric series. Empty lists of possible leading powers contribute zero.

With repetitions, one sorted list has at most $`s!`$ orderings. Without repetitions divide the sorted count by $`\binom ns`$. Either normalization yields $`H_\infty(Y)\ge s\ln(B/s)-O(s)`$ for $`s=o(B)`$, since $`1-e^{-H}\sim H`$. For the matching upper bound when $`s\ge n^{3/4}`$, the preceding prefix estimate has $`d\ln n=o(s)`$. For $`s<n^{3/4}`$, either support has size at most $`\binom{n+s-1}{s}`$. Here $`|\ln H|=O(\ln\ln n)`$, so $`\ln(n/s)\sim\ln(B/s)`$. This proves the asserted equivalent, including fixed $`s`$.

## Exact layers with many endpoints and high Shannon entropy

First suppose $`s\sim B/L`$. Take $`w=\lceil1/H\rceil`$ and $`D=\lceil(L+3)/H\rceil+w`$. Reserve the last $`s`$ positions and put $`k=\min(s,\lfloor(n-s)/D\rfloor)`$. Choose one exponent in each of the intervals $`[jD,jD+w)`$ for $`0\le j<k`$, and append the same $`s-k`$ reserved positions. In the highest differing block the numerical difference is at least $`H\lambda^{jD}`$. The contributions of all earlier blocks to the absolute difference sum to at most $`\lambda^{(j-1)D+w}/(1-\lambda^{-D})<H\lambda^{jD}/2`$ for small $`H`$. The $`w^k`$ endpoints are distinct, $`k/s\to1`$ and $`\ln w\sim L`$. This proves the exact-layer support assertion. The sorted-list estimate gives peak entropy asymptotic to $`B\ln L/L`$ at the same weight.

For the Shannon assertions take $`D=\lceil-\ln(1-e^{-H})/H\rceil\sim L/H`$. Words with successive chosen exponents at least $`D`$ apart have distinct sums. At a highest disagreement $`i`$ the opposing finite tail is strictly smaller than $`\lambda^{i-1}/(1-\lambda^{-D})\le\lambda^i`$. Given a uniform $`s`$-subset $`I`$, take its earliest available position repeatedly, skipping the next $`D-1`$ sites each time. The resulting set $`G`$ has maximum possible cardinality by replacing the first member of any optimal solution with the earliest available position and iterating. The endpoint and $`J=I\setminus G`$ determine $`I`$ by the spacing bound. Let $`h(u)=-u\ln u-(1-u)\ln(1-u)`$ with the usual endpoint convention. Entropy subadditivity on the indicators of $`J`$ and concavity give

```math
 H_1(Y)\ge \ln\binom ns-nh(\mathbb E|J|/n)
 \ge \mathbb E|G|\ln((n-s)/s)-O(\ln(2+s)).
```

The second inequality uses the tangent line to $`h`$ at $`s/n`$ and Stirling's bounds. Every deleted position participates in a pair at distance less than $`D`$, so $`\mathbb E|J|\le (D-1)s(s-1)/(n-1)`$. At $`s=o(B/L)`$ this is $`o(s)`$, and the first inequality gives the claimed full input entropy since $`h(o(s/n))=o(h(s/n))`$ here.

For independent Bernoulli sites of mean $`q=s/n`$, each accepted site can prevent at most $`q(D-1)`$ later selections in expectation, by independence of the future. Hence the expected greedy cardinality is at least $`s/(1+q(D-1))`$. Couple a Bernoulli set and a uniform exact layer by cutting one random permutation at an independent binomial count and at $`s`$. Changing one position changes the maximum packing cardinality by at most one. Thus the same lower bound holds for the exact layer with subtraction of $`\sqrt{s}`$. When $`B/L=o(s)`$ and $`s=o(B)`$, it gives $`\mathbb E|G|\ge(1-o(1))n/D`$, while $`\ln((n-s)/s)\sim L`$. The support bound provides the reverse entropy inequality. Finally, with $`Z=-\ln p_Y(Y)`$ and $`p_Y`$ the endpoint probability mass function and $`K`$ the support size, $`\Pr(Z>\ln K+t)\le e^{-t}`$. Thus $`\mathbb E(Z-\ln K)_+\le1`$ and $`\mathbb E(\ln K-Z)_+=\ln K-H_1(Y)+O(1)=o(B)`$. Markov's inequality yields $`Z/B\to1`$ in probability in this range.

At the boundary $`s\sim cB/L`$ with fixed $`c>0`$, a descending decoder gives the stronger lower bound $`H_1(Y)\ge(1-e^{-c}-o(1))B`$. Write the chosen indices in decreasing order as $`i_1,\ldots,i_s`$, the remaining positive real sum as $`y_j=\sum_{a\ge j}\lambda^{i_a}`$, and its excess over its leading term as $`W_j=y_j/\lambda^{i_j}-1`$. Knowing the endpoint and the nonnegative integers $`h_j=\lfloor\log_\lambda y_j\rfloor-i_j`$ recovers every index successively. Each $`h_j`$ costs at most $`\ln(1+h_j)+2\ln(2+\ln(1+h_j))+O(1)`$ nats in entropy, by comparison with the normalized integer distribution proportional to $`[(1+h)(2+\ln(1+h))^2]^{-1}`$. For the gap $`g_j=i_j-i_{j+1}`$ one has $`h_j\le W_j/H`$ and $`W_j=e^{-Hg_j}(1+W_{j+1})`$. Therefore
```math
 \ln(1+h_j)\le (L-Hg_j)_++\ln 2+\ln(1+W_{j+1}).
```
The last code integer is zero. Summing $`\mathbb EW_j`$ counts ordered pairs of occupied sites with weight $`e^{-H(i_a-i_b)}`$ for $`a<b`$, and costs $`O(s^2/B)`$. The second logarithm in the coding bound contributes $`O(s\ln(2+L))`$ by Jensen. Both errors are $`o(B)`$. Each internal gap has tail $`\Pr(g_j>k)=\binom{n-k}{s}/\binom ns`$ at nonnegative integer $`k`$, by the uniform composition of the $`n-s`$ unused positions into $`s+1`$ gaps. At $`k=\lfloor tL/H\rfloor`$ this tends to $`e^{-ct}`$ for $`0\le t\le1`$, by expanding the logarithm of the ratio. Thus the total expected first-term coding cost is $`(c-1+e^{-c}+o(1))B`$, by integrating the gap tail. Subtract this from $`\ln\binom ns=(c+o(1))B`$ to get the bound.

## An empty outer annulus for the punctured affine graph

Write $`Q=\ln p`$. Let $`D_x`$ take $`z`$ to $`xz+B_0-B_1`$, where $`B_0,B_1`$ are independent fair bits, and form $`K_x`$ by deleting the row and column of zero. Suppose some conjugate $`z_*`$ of the marked unit or its inverse has $`h=\ln|z_*|\ge\theta H`$ for a fixed $`\theta>0`$. Along the sequences above there is $`c_\theta>0`$ such that $`K_x`$ has exactly one eigenvalue, counted with algebraic multiplicity, satisfying

```math
              |\lambda|\ge\exp[-c_\theta\ln(1/H)/\ln p].
```

It is the Perron eigenvalue. This applies in particular to every near-one Salem sequence and to every sequence with a bounded number of expanding conjugates. The preceding all-prime bound had $`1/\ln p`$ in the exponent for general marked units. [General annulus and cofactor proof](how-many-frequencies-preserve-a-slow-binary-fourier-product.md#the-non-perron-spectrum-at-every-passing-prime)

Set $`m=\lfloor(1-\epsilon)Q/H\rfloor`$ with $`\epsilon>0`$ small in terms of $`\theta`$. Use $`w=\lceil1/h\rceil`$, $`D=\lceil(\ln(1/h)+4)/h\rceil+w`$ and $`k=\lfloor m/D\rfloor`$. Choose one of $`w`$ exponents independently in each of the $`k`$ consecutive blocks as above and let $`U`$ be their sum. At a highest differing block $`j`$, the reverse triangle inequality at $`z_*`$ gives a difference of magnitude at least $`h|z_*|^{jD}`$. The sum of the earlier absolute differences is bounded by $`2|z_*|^{(j-1)D+w}/(1-|z_*|^{-D})`$, strictly smaller than this. For the inverse unit reverse the exponents by multiplying the code by $`\alpha^{m-1}`$. Every difference transfers under reduction since $`(2k)^d e^{mH}<p`$. Thus $`U`$ is uniform on $`w^k`$ residues and $`k\ln w=(1+o(1))mh\ge (\theta-o(1))(1-\epsilon)Q`$.

For $`l\ne0`$ write $`A_j(l)=\pi^2\sum_{i<j}\|lx^i/p\|^2`$. Take an independent copy $`U'`$ and put $`W=l(U-U')`$. Every atom has mass at most $`w^{-k}`$. For each phase coordinate choose centered real representatives of the contributions before summing. On subtracting the independent copy, each block contributes twice its variance in expected squared magnitude. Distinct blocks are independent. Summing over coordinates $`i<m`$ and bounding each variance by its second moment gives

```math
                         \mathbb E A_m(W)\le2k A_{2m}(l).
```

Indeed for each exponent $`j<m`$ in a block, its contribution summed over the output positions is $`A_m(lx^j)\le A_{2m}(l)`$. The centered distance of a sum is at most the magnitude of any representative. By the general annulus proof, for $`\epsilon`$ sufficiently small there is $`a_\theta>0`$ with $`\#\{y:A_m(y)\le a_\theta m\}\le e^{\theta Q/2}`$. To see this choose $`\epsilon<\theta/16`$, then the fixed Gaussian constant in its equation (6), then $`a_\theta`$ small. For large $`p`$ this set has probability less than one half under $`W`$. Markov's inequality therefore gives $`A_{2m}(l)\ge a_\theta m/(4k)\gg_\theta L/H`$ for every nonzero $`l`$.

For completeness the radial extension in the cofactor argument also works at the larger radius. The nonconstant Fourier weights of $`D_x^{2m}`$ are bounded in modulus by $`e^{-a L/H}`$ for some $`a>0`$ depending on $`\theta`$, by the squared-cosine product bound. Through $`m`$ the native binary collision bound gives $`v_j=D_x^j(0,0)-1/p\le e^{-cHj}`$. At $`j=m+2mb+t`$ with $`0\le t<2m`$ one has $`0\le v_j\le v_m e^{-abL/H}`$. At radius $`R=e^{c_\theta L/Q}`$ take $`c_\theta`$ sufficiently small. The ratio $`e^{-aL/H}R^{2m}`$ is then at most $`e^{-aL/(2H)}`$, and $`v_m R^{3m}\le e^{-c'Q+O_\theta(L/H)}`$. Consequently $`V(z)=\sum_{j\ge0}v_jz^j`$ satisfies $`\sup_{|z|\le R}|V'(z)|=O(H^{-2})`$ as in the general proof. The nonprincipal determinant of $`I-zD_x`$ has no zero there by the same power norm estimate. Since $`(R-1)H^{-2}=o(1)`$, the renewal lower bound for $`|V|`$ on the unit circle extends to $`|V|\ge1/3`$ on $`1\le|z|\le R`$. Every zero of $`1/p+(1-z)V(z)`$ there lies within $`3/p`$ of one, and comparison with $`1/p+(1-z)V(1)`$ on that circle counts a single simple zero. The cofactor identity gives the claimed annulus.
