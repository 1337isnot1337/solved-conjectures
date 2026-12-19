# Using powers of a congruence ideal to bound every binary atom

Let $`\alpha`$ be any nontorsion algebraic unit of degree $`d`$. Let $`A_n(\alpha)`$ be minus the log of the largest atom of the sum of independent fair bits on $`1,\alpha,\ldots,\alpha^{n-1}`$. There are absolute $`c>0`$ and $`L_0`$ such that, whenever $`L=\ln(n/d)\ge L_0`$,

```math
          A_n(\alpha)\ge c d\,\frac{L^{3/2}}{\sqrt{\ln L}}.             \tag{1}
```

The estimate holds when powers of the unit have smaller degrees. The extra divisibility comes from repeated factors in a congruence ideal.

## The restrictions on the successive coefficient blocks

Use a fixed coefficient width $`w`$. For a monic integral polynomial $`C`$ with constant coefficient $`\pm1`$, let $`\Lambda_C`$ be its lattice of multiples of degree below $`w`$. Write

```math
 \Theta_C(s)=\sum_{u\in\Lambda_C}e^{-\|u\|^2/(2s^2)},\qquad
 D_C(s)=w\ln(\sqrt{2\pi}s)-\ln\Theta_C(s).
```

Let $`C_0,C_1`$ be coprime polynomials of this kind. Suppose both belong to $`I^t`$, where $`I=(q,G)\subset\mathbb Z[X]`$, $`q\ge2`$ is an integer, $`G`$ is monic of degree $`D`$ with constant coefficient $`\pm1`$, and $`tD\le w`$. Then for $`s\ge1`$, with absolute constants,

```math
 D_{C_0}(s)+D_{C_1}(s)\ge D_{C_0C_1}(s/\sqrt2)
       + D\sum_{j=1}^t\ln\min(q^j,s)-O(tD+w e^{-c s^2}).             \tag{2}
```

The case $`t=0`$ imposes no congruence. Draw independent lattice Gaussians of width $`s`$ on the two return lattices. By Poisson summation, pairing opposite dual vectors shows that the normalized characteristic function of each lattice Gaussian at $`z`$ is real and at least $`e^{-2\pi^2s^2\|z\|^2}`$: in the dual span the paired shift supplies a hyperbolic cosine at least one, and orthogonal projection only reduces the norm. Fourier inversion on the coordinate torus and this Gaussian lower bound give probability at least $`(\mathrm{erf}(\pi s)/(2\sqrt\pi s))^{w-tD}`$ that their first $`w-tD`$ coordinates agree. Their difference is then $`X^{w-tD}h`$, where $`\deg h\lt tD`$. The class of $`X`$ is invertible modulo $`I`$, since $`G(0)=\pm1`$. It remains invertible modulo $`I^t`$ by the finite geometric series for an error in $`I`$. Hence $`h\in I^t`$.

Divide repeatedly by monic $`G`$ to write $`h=\sum_{r\lt t}G^r h_r`$, $`\deg h_r\lt D`$. Membership in $`I^t`$ gives $`q^{t-r}\mid h_r`$ coefficientwise. Indeed the generators $`q^{t-j}G^j`$ for $`0\le j\le t`$ have this divisibility in every block after expanding their multipliers in powers of $`G`$. Reveal the ordinary coefficients of $`h`$ from high to low. At the block of degrees $`rD,\ldots,(r+1)D-1`$, the contribution from the already recovered $`h_{r+1},\ldots,h_{t-1}`$ is fixed. Each coefficient therefore ranges in a single class modulo $`q^{t-r}`$. The high-to-low recovery uses the leading coefficient one of $`G`$.

For each allowed difference, completing squares bounds the common Gaussian sum by $`\Theta_{C_0C_1}(s/\sqrt2)`$ times $`e^{-\|h\|^2/(4s^2)}`$. A shifted one-dimensional Gaussian sum on a residue class modulo $`Q`$ never exceeds its centered value, which is at most $`1+2\sqrt\pi s/Q`$. Summing the revealed coefficient blocks from the innermost conditional sums outward and canceling the Gaussian normalization gives at least $`\ln\min(Q,s)-O(1)`$ per restricted coordinate. The error-function loss on the matched coordinates is $`O(w e^{-cs^2})`$. This proves (2), including $`t=0`$ by matching all coordinates.

## Choosing the exponents and their field degrees

Choose $`b=\lfloor c_0\sqrt{L/\ln L}\rfloor`$ for a sufficiently small absolute $`c_0>0`$. By the prime number theorem we can select $`b`$ odd primes in one interval $`[x,2x)`$ with $`x\asymp b\ln(2b)`$. Denote their set by $`\mathcal P`$ and put $`F=\mathbb Q(\zeta_{\prod_{p\in\mathcal P}p})`$. No $`p\in\mathcal P`$ divides $`[F:\mathbb Q]=\prod_{q\in\mathcal P}(q-1)`$. Indeed $`q-1\lt2p`$, and $`q-1=p`$ is impossible for odd primes.

At a vector of nonnegative indices $`i=(i_p)`$ write $`B=\prod_p p^{i_p}`$, $`K=\mathbb Q(\alpha)`$, $`K_i=\mathbb Q(\alpha^B)`$, $`e_i=[K:K_i]`$ and $`e'_i=[KF:K_iF]`$. Since $`F/\mathbb Q`$ is Galois,

```math
      e_i=e'_i c_i,\qquad
      c_i=[K\cap F:K_i\cap F],\qquad 1\le c_i\le [F:\mathbb Q].
```

In particular $`c_i`$ divides $`[F:\mathbb Q]`$. Over $`F`$ a $`p`$-step has degree one or $`p`$, since adjoining one root of $`X^p-a`$ supplies all its roots when the base contains the $`p`$th roots of unity. Thus $`v_p(e'_i)=u_p(i_p)`$ depends only on $`i_p`$ and also equals $`v_p(e_i)`$. The bounded sequence $`u_p(j)`$ starts at zero and increases by zero or one at each step. Therefore $`T_p(j)=p^{j-u_p(j)}`$ takes every successive nonnegative power of $`p`$ in order.

Put $`v=L/(3b)`$ and take a power of two $`32b\le M\lt64b`$. On each axis choose one representative index for each of $`M`$ successive distinct values of $`T_p`$, beginning with the first at least $`e^v`$. Use all $`k=M^b`$ resulting leaves. Then $`\ln k=o(L)`$. Decreasing $`c_0`$ ensures $`M\sum_{p\in\mathcal P}\ln p\le L/6`$. Consequently

```math
 \frac L3-o(L)\le \ln(B/e_i)
    =\sum_p\ln T_p(i_p)-\ln c_i\le\frac L2.                            \tag{3}
```

Here $`\ln[F:\mathbb Q]=O(b\ln b)=o(L)`$. Set $`w=kd`$ and $`r=\lfloor e^{L/4}\rfloor`$. At every leaf $`2re_i\le B`$ and $`wB/e_i\le n`$ for all sufficiently large $`L`$.

## Testing the original bits and finding a common congruence

Let $`P_i`$ denote the minimal polynomial of $`\alpha^B`$ and set $`U_i(X)=P_i(X^{e_i})`$, of degree $`d`$. Each root of this polynomial has logarithmic Weil height $`(B/e_i)h(\alpha)`$, with $`h(\alpha)>0`$. Since $`v_p(B/e_i)=\log_p T_p(i_p)`$ for every selected prime, distinct leaves have distinct heights. Their polynomials are pairwise coprime.

The same physical word tests every leaf. Use the exponents $`le_i+a+Bj`$, $`0\le l\lt2r`$, $`0\le a\lt e_i`$, $`0\le j\lt w/e_i`$. They are distinct by $`2re_i\le B`$ and lie below $`n`$ by (3). Also $`e_i\mid d`$. In the Fourier bound for any binary atom, drop unused cosine factors, then apply Hölder across the $`2r`$ groups indexed by $`l`$. In each group the $`e_i`$ remaining power-basis lanes are independent as characters on their direct sum over $`\mathbb Q(\alpha^B)`$. The result is the return integral for $`w`$ independent signed binomial digits of parameter $`r`$ modulo $`U_i`$. Indeed Haar characters restrict independently to the direct sum of the lattices $`\alpha^{le_i+a}\mathbb Z[\alpha^B]`$ for fixed $`l`$, and the separate residue classes modulo $`e_i`$ give precisely the divisibility condition modulo $`U_i`$. The signed binomial law $`p_r(z)=4^{-r}\binom{2r}{r+z}`$ satisfies $`p_r(z)\le p_r(0)e^{-z^2/(r+1/2)}`$ by the consecutive probability ratios. Stirling gives $`p_r(0)\sqrt{\pi(r+1/2)}\le1+C/r`$. At $`s^2=(r+1/2)/2`$, this yields $`A_n(\alpha)\ge D_{U_i}(s)-O(w/r)`$. The physical exponents allow the rational number $`B/e_i`$ to be nonintegral.

On a fixed $`p`$-line a degree-$`p`$ field step leaves $`U_i`$ unchanged. A degree-one step identifies consecutive $`U_i`$ modulo $`p^{i_p+1-v_p(e_i)}\ge T_p(i_p)`$. Indeed the degree-$`d`$ characteristic polynomials of the adjacent powers agree modulo $`p^{i_p+1}`$ by the cyclic trace-word congruences in exterior powers. Taking out the common multiplicity $`e_i`$ at this step costs at most $`v_p(e_i)`$ in precision. This trace argument holds for every prime. A step of degree $`a`$ strictly between one and $`p`$ can occur at most once on the whole line. If $`z^p=u`$ and $`z`$ has relative degree $`a`$, then $`\mathrm N(z)^p=u^a`$. Bézout with $`\gcd(a,p)=1`$ gives a $`p`$th root of $`u`$ in the smaller field. The ratio of $`z`$ to this root is a primitive $`p`$th root of unity contained in the larger field and absent from the smaller one. All later fields are subfields of the smaller field. Thus the selected sequence has at most two intervals of constancy modulo $`q=T_p(i_p^{\mathrm{first}})\ge e^v`$, also across any omitted indices of the grid.

For an integral matrix $`V`$, expanding $`\mathrm{tr}(V^{p^h})`$ into cyclic index words proves $`\mathrm{tr}(V^{p^{h+1}})\equiv\mathrm{tr}(V^{p^h})\pmod{p^{h+1}}`$. An orbit of primitive length $`p^s`$ contributes its length times a $`p^{h-s}`$th power of an integer weight. Use $`v^{p^{a+1}}\equiv v^{p^a}\pmod{p^{a+1}}`$ for each integer weight. The longest orbits at the next stage already have length $`p^{h+1}`$. Apply this trace formula after including the prime-to-$`p`$ part of the starting exponent in $`V`$.

At a same-degree step the two characteristic polynomials are $`P^e,(P')^e`$ with the same $`e=e_i`$. The factor $`(P^e-(P')^e)/(P-P')`$ has leading coefficient $`e`$ when $`P\ne P'`$. Its minimum coefficient valuation is at most $`v_p(e)`$. Minimum coefficient valuations add for polynomial products, which gives the asserted precision after the substitution $`X\mapsto X^e`$.

## Paying for one merge in each prime direction

Merge along the axes in any fixed order, with a balanced binary tree in each axis. For the last merge on a particular axis split the even and odd positions in its ordered list of $`M`$ chosen values. The two children can each be built by arbitrary balanced trees. Let $`k_0`$ be the product of the sizes of all the earlier axes. Fix all the later indices. For any one assignment $`I`$ of the earlier indices, the longer of the two congruence intervals on this prime line has at least $`M/2`$ sites. The even and odd halves each contain at least $`t=M/4`$ sites in that interval, with the same polynomial residue. Choose one corresponding monic polynomial $`R_I`$, and set $`G=\prod_I R_I`$, of degree $`D=k_0 d`$. In each child choose $`t`$ of the matching sites for each $`I`$. Group one chosen site from each $`I`$ into each of $`t`$ products congruent to $`G`$ modulo $`q`$. Both child polynomials are therefore multiples of products of $`t`$ elements of $`(q,G)`$. This proves the hypotheses of (2) at this merge.

At binary level $`l`$ the scale is $`s_l=s/2^{l/2}`$. At the root $`s_{\mathrm{root}}=s/\sqrt k`$, and $`\ln s_{\mathrm{root}}=L/8-o(L)`$. For $`b\le j\le t`$, $`\ln(q^j)\ge jL/(3b)\ge L/3`$. Each credited merge thus gains at least $`cDM L`$, apart from the error $`O(w e^{-cs_{\mathrm{root}}^2})`$. There are $`k/(Mk_0)`$ such merges on each axis. Apply (2) with $`t=0`$ at all other nodes. The root has degree $`w`$ and positive $`D_{\mathrm{root}}(s_{\mathrm{root}})`$. Sum the inequalities and divide by $`k`$. After including the leaf error, this gives

```math
 \frac{A_n(\alpha)}{d}\ge c bL
               -O(k/r+k e^{-c s_{\mathrm{root}}^2}).
```

Both errors tend to zero. The choice of $`b`$ proves (1).
