# Merging congruent power relations on one original binary word

Let $`\alpha`$ be a nontorsion algebraic unit of degree $`d`$, let $`E_n`$ be minus the logarithm of the collision probability of its fair binary word on the first $`n`$ powers, and put $`L=\ln(n/d)`$. Uniformly over all such units as $`L\to\infty`$,

```math
 \frac{E_n}{d}\ge\frac{L}{4\ln 2}\big(\ln L-\ln\ln L-O(1)\big).       \tag{1}
```

The necessary collision entropy exceeds $`d\ln(n/d)`$ by an unbounded factor. The proof uses finite-width native word probabilities. The full plateau comparison at the original prime then bounds the degree of each nontorsion irreducible factor of the lifted relation.

## Matching two coefficient blocks and retaining the common kernel

For a monic integral polynomial $`A`$ with constant coefficient $`\pm1`$ and a width $`w`$, let $`L_A\subset\mathbb Z^w`$ consist of the coefficient vectors of its multiples of degree below $`w`$. Write $`\Theta_A(\sigma)=\sum_{v\in L_A}\exp[-\|v\|^2/(2\sigma^2)]`$ and $`D_A(\sigma)=w\ln\sigma-\ln\Theta_A(\sigma)`$, using this same width throughout. Let $`A,B`$ be coprime polynomials of this kind with common degree $`a\le w`$, and suppose $`A\equiv B\pmod q`$ for an integer $`q\ge2`$. There is an absolute $`C`$ such that

```math
 \begin{aligned}
 \Theta_A(\sigma)\Theta_B(\sigma)
 &\le[C(1+\sigma)]^{w-a}
       \left[\sum_{z\in\mathbb Z}e^{-q^2z^2/(4\sigma^2)}\right]^a
       \Theta_{AB}(\sigma/\sqrt2) &&(\sigma>0),
 \\ D_A(\sigma)+D_B(\sigma)
 &\ge D_{AB}(\sigma/\sqrt2)+a\ln\sigma-Cw &&(1\le\sigma\le q).
 \end{aligned}                                                         \tag{2}
```

Draw independent normalized lattice Gaussians $`v\in L_A`$ and $`v'\in L_B`$ at scale $`\sigma`$. The probability that their first $`w-a`$ coordinates agree exactly is at least $`[c/(1+\sigma)]^{w-a}`$. Indeed, for any lattice with real span $`V`$, Poisson summation on $`V`$ gives its Gaussian characteristic function at an ambient vector $`t`$ as the ratio of dual Gaussian sums with centers $`\mathrm{proj}_V(t)`$ and zero and exponent $`-2\pi^2\sigma^2\|\cdot\|^2`$. Pairing opposite dual vectors and using $`\cosh\ge1`$ bounds the characteristic function below by $`\exp(-2\pi^2\sigma^2\|t\|^2)`$. Character orthogonality on the tested coordinates gives an integral of the product of two such positive functions. Restricting to $`|t_j|\le1/[4\pi(1+\sigma)]`$ yields the probability bound.

On this matching event, $`v-v'\in\{0\}^{w-a}\times q\mathbb Z^a`$. In fact, for $`v=Af`$ and $`v'=Bg`$, both cofactors have degree below $`w-a`$. When $`w>a`$ the common reduction of $`A,B`$ is a unit in $`(\mathbb Z/q\mathbb Z)[T]/(T^{w-a})`$. Thus $`f\equiv g\pmod q`$ coefficientwise. When $`w=a`$ both vectors are zero. For each fixed difference $`u`$ the possible $`v'`$ form either an empty set or a translate of $`L_A\cap L_B=L_{AB}`$, by coprimality and monicity. Completing squares gives the factor $`\exp(-\|u\|^2/(4\sigma^2))`$ times a Gaussian sum on a translate of that intersection at scale $`\sigma/\sqrt2`$. Orthogonal projection and Poisson summation bound the translated mass by $`\Theta_{AB}(\sigma/\sqrt2)`$, including for the zero lattice. Summing over $`u`$ and using the lower probability proves the first inequality in (2). For $`1\le\sigma\le q`$ the one-dimensional sum is bounded absolutely and $`1+\sigma\le2\sigma`$. Taking logarithms gives the second inequality.

## Testing the same physical word with several power polynomials

Fix dyadic integers $`k=2^m\ge2`$ and $`r\ge2k`$. We need $`k`$ pairwise coprime monic polynomials $`F_0,\ldots,F_{k-1}`$ of degree $`d`$, all with unit constant term and all congruent modulo $`q=2r`$. Write $`\beta_j=\alpha^{2^j}`$, $`e_j=[\mathbb Q(\alpha):\mathbb Q(\beta_j)]`$, $`P_j`$ for the minimal polynomial of $`\beta_j`$, and $`s_j=2^j/e_j`$. Put $`G_j(T)=P_j(T^{e_j})`$. At a field-degree drop $`P_j(T)=P_{j+1}(T^2)`$, so $`G_j=G_{j+1}`$ exactly.

At a same-degree step $`P_j\equiv P_{j+1}\pmod{2s_j}`$. Indeed their $`e_j`$th powers are the full characteristic polynomials and agree modulo $`2^{j+1}`$. Each coefficient, up to sign, is the trace of a power of an integral exterior-power matrix. In the trace expansion group the cyclic index words by their least period $`2^b`$. For an integral primitive weight $`u`$, use $`u^{2^a}\equiv u^{2^{a-1}}\pmod{2^a}`$ for $`a\ge1`$. The longest words have orbit size $`2^{j+1}`$. Frobenius injectivity modulo two gives $`P_j\equiv P_{j+1}\pmod2`$. Each sum $`P_j^{2^b}+P_{j+1}^{2^b}`$ in the difference of their $`e_j`$th powers has even coefficients and leading coefficient two. Minimum coefficient valuations add under multiplication, so removing the common exponent leaves the modulus $`2^{j+1}/e_j=2s_j`$. Substitution preserves this congruence for $`G_j,G_{j+1}`$. [Power congruence after degree loss](which-power-relations-can-approach-the-degree-ceiling-at-a-slow-prime.md#a-dyadic-stride-retaining-the-determinant-after-degree-loss).

The $`s_j`$ attain every dyadic integer. Take $`F_i=G_j`$ at the last occurrence of $`s_j=t_i=2^i r`$, for $`0\le i\lt k`$. All $`F_i`$ agree modulo $`2r`$. Every root of $`F_i`$ has absolute logarithmic Weil height $`h_{\mathrm W}(\beta_j)/e_j=t_i h_{\mathrm W}(\alpha)`$, strictly increasing with $`i`$ since $`\alpha`$ is nontorsion. Thus the $`F_i`$ have disjoint root sets even if reducible.

Set $`w=kd`$. Let $`U_{t,w}(F)`$ be the probability that $`F`$ divides a polynomial of $`w`$ independent signed binomial digits of law $`p_t(z)=4^{-t}\binom{2t}{t+z}`$. For $`n\ge w t_{k-1}`$ the original word satisfies $`E_n\ge-\ln U_{t_i,w}(F_i)`$ for every $`i`$. Indeed, for $`e=e_j`$ and $`t=t_i`$, index the physical prefix of length $`wt`$ by $`le+c+bte`$ with $`0\le l\lt t`$, $`0\le c\lt e`$ and $`0\le b\lt w/e`$. In the fair collision integral of squared cosines on the native character torus, Hölder across $`l`$ raises each group's factors to exponent $`t`$. The $`e`$ lattices $`\alpha^{le+c}\mathbb Z[\beta_j]`$ for varying $`c`$ are in direct sum since $`1,\alpha,\ldots,\alpha^{e-1}`$ are independent over $`\mathbb Q(\beta_j)`$. Restricting Haar characters gives independent Haar characters of these lattices. Each powered integral equals $`U_{t,w/e}(P_j)^e=U_{t,w}(F_i)`$, the last equality by splitting the input coefficients into residue classes modulo $`e`$. Extending the prefix only increases $`E_n`$. Also $`U_{t_i,w}(F_i)\le U_{r,w}(F_i)`$ since its Fourier integrand raises factors in $`[0,1]`$ to the larger exponent. [Independent lanes on the original sites](which-power-relations-can-approach-the-degree-ceiling-at-a-slow-prime.md#independent-lanes-inside-the-original-word).

Take $`\sigma^2=(r+1/2)/2`$. The binomial ratios give $`p_r(z)\le p_r(0)\exp[-z^2/(r+1/2)]`$ by summing $`2\tanh^{-1}((a-1/2)/(r+1/2))`$ over $`1\le a\le |z|\le r`$. The central binomial estimate gives $`-\ln p_r(0)\ge\ln\sigma-C`$. Consequently $`E_n\ge D_{F_i}(\sigma)-Cw`$ for every $`i`$. The same $`E_n`$ dominates the average of these bounds.

## Adding the estimates over all levels

At level $`l=0,\ldots,m`$ group consecutive blocks of $`2^l`$ leaves and take their polynomial products. Each product has degree $`2^l d`$ and agrees with $`F_0^{2^l}`$ modulo $`q`$. Products on disjoint blocks are coprime. Put $`\sigma_l=\sigma/2^{l/2}`$, so $`1\le\sigma_m\le\sigma_l\le q`$ since $`r\ge2k`$. Apply (2) to every sibling pair. The polynomial at the root has degree $`kd=w`$, so its only return vector below $`w`$ is zero, and its $`D`$ value is $`w\ln\sigma_m`$. At level $`l\lt m`$ there are $`k/2^{l+1}`$ pairs, each adding $`2^l d\ln\sigma_l`$ up to $`Cw`$. Summing gives

```math
 \frac{E_n}{d}\ge\ln\sigma_m+\frac12\sum_{l=0}^{m-1}\ln\sigma_l-Ck
       \ge\left(\frac12+\frac m4\right)\ln r-C(k+m^2).                 \tag{3}
```

The term $`Ck`$ includes the leaf error $`Cw`$ per test and all $`k-1`$ merger errors before dividing by $`kd`$. Every merger acts within the same coefficient width. For large $`L`$, take $`k`$ the largest dyadic integer at most $`L/\ln L`$ and $`r`$ the largest dyadic integer at most $`e^L/(k2^{k-1})`$. Then $`r\ge2k`$, $`\ln r\ge L-O(k+\ln k)`$, $`m=(\ln L-\ln\ln L)/\ln 2+O(1)`$ and $`mk=O(L)`$. Substitution in (3) proves (1).

At a sufficiently large prime $`p`$ take a multiplier $`x`$ of order greater than $`\sqrt p`$, put $`N=\lceil\log_2 p\rceil`$, $`E=E_N(x)`$ and $`h=E/N`$. For sufficiently small $`h`$, the full plateau polynomial $`D`$ satisfies $`E^*=E+C\deg(D)\epsilon(h)\ge E_N(\alpha)`$ for each nontorsion irreducible factor with root $`\alpha`$. Here $`\epsilon(h)=\exp[-c\exp(c'/h)]`$ and $`\deg(D)\ll E/\ln(2+1/h)`$. In particular $`L=\ln(N/d)\ge\ln(1/h)+\ln\ln(1/h)-O(1)`$ and $`E^*/E=1+O(\epsilon(h)/\ln(2+1/h))`$. The right-hand side of (1) with an absolute negative constant inside the parentheses eventually increases with $`L`$. Consequently, uniformly as $`h\to0`$,

```math
 d\le (4\ln2+o(1))\,\frac{E}{\ln(1/h)\,\ln\ln(1/h)}.                   \tag{4}
```

The degree bound applies separately to every nontorsion irreducible factor. A bound for the degree of the remaining factor extends (4) to the full plateau along slow marks with $`h\ln N\to0`$. The lower bound in (1) is sublinear in the physical width as $`n/d\to\infty`$. [Full plateau comparison on the original prime word](how-much-an-added-block-reduces-collision-at-a-slow-prime-multiplier.md#paying-for-the-degree-of-the-selected-polynomial). [The degree of the full plateau and stabilization at a fixed source](when-the-canonical-prime-plateau-is-the-marked-minimal-polynomial.md).
