# Compressing the shortest binary return in a prime cycle

Let $`S_n(x)`$ consist of the binary subset sums of $`1,x,\ldots,x^{n-1}`$ in $`\mathbb F_p`$, where $`x\ne0`$. A signed return has coefficients in $`\{-1,0,1\}`$ and evaluates to zero. Its span is the distance between its extreme occupied sites. If there is no nonempty return on the first $`n`$ sites, then $`|S_n(x)|=2^n`$. Otherwise set

- $`s`$ equal to the shortest span of such a return,
- $`g`$ equal to the gcd of the within-support spacings in all such returns that have no proper nonempty vanishing subsum with the given signs,
- $`u=s/g`$ and $`\theta=n^{-1}\log |S_n(x)|`$.

The integer $`u`$ measures the shortest return after removing the common stride. Put $`y=x^g`$. At **every prime**, compression gives
```math
 |S_n(y)|\le |S_n(x)|,\qquad
 \frac{\log|S_{2n}(y)|}{2n}\le\theta.                                \tag{1}
```
At width $`2n`$ the minimal signed returns at $`y`$ connect all positions. If $`g\ge2`$ they do so already at width $`n`$.

Fix $`C>0`$. Suppose $`n\le C\log p`$ and $`\varphi(\mathrm{ord}(y))>u`$. For sufficiently large $`p`$ there is a constant $`c_C>0`$ such that
```math
             \theta\log(2u)\le c_Cg.                                 \qquad (2)
```
guarantees a unique irreducible marked factor $`P`$ of a compressed shortest return. It is the same for every choice of that return. It is a nontorsion unit polynomial of degree at most $`u`$, and its positive exponents have gcd one. For **every** signed difference $`W`$ on the full original interval,
```math
                  W(x)=0\quad\Longleftrightarrow\quad
                  P(T^g)\mid W(T)\quad\text{in }\mathbb Z[T].            \tag{3}
```
In particular $`g\ge A_C\log(2u)`$ suffices at any support size. Even without (2) there is the uniform bound
```math
             \theta\ \gg_C
             \left(\frac{\log\log(3u)}{\log(3u)}\right)^3 .            \tag{4}
```
The original eligibility condition $`\mathrm{ord}(x)>\sqrt p`$ implies the stated order condition for all sufficiently large primes. More generally $`\varphi(\mathrm{ord}(x))>n`$ suffices. Indeed $`\mathrm{ord}(y)=\mathrm{ord}(x)/(\mathrm{ord}(x),g)`$ and $`\varphi(\mathrm{ord}(y))\ge\varphi(\mathrm{ord}(x))/g`$. The elementary bound $`\varphi(v)\ge\sqrt{v/2}`$ follows prime power by prime power.

## Compression preserves the support bound at the original width

Write $`n=ga+r`$, $`0\le r<g`$, and $`m=\lceil n/g\rceil`$. Every return splits by residue classes modulo $`g`$ into returns. To see this, repeatedly remove a minimal signed zero subsum. Each removed subsum lies in a single residue class by the definition of $`g`$. Therefore addition on the separate class values is injective and
```math
              |S_n(x)|=|S_a(y)|^{g-r}|S_{a+1}(y)|^r.                 \tag{5}
```
At $`y`$ concatenate $`g`$ ordinary intervals with the same list of lengths. Their product maps onto $`S_n(y)`$, giving (1) by submultiplicativity. The shortest return at $`x`$ can be chosen minimal under subsums. Its compressed span is $`u`$, and any shorter return at $`y`$ would dilate to a shorter one at $`x`$. In particular $`u`$ is an integer and $`1\le u\le a`$.

The compressed minimal returns have spacing gcd one at width $`m`$. Indeed each minimal return at $`x`$ translates and compresses to a minimal one at $`y`$, and the gcd of their divided spacings is one. Join two sites when they occur in a common minimal return. At every width $`w\ge m+u-1`$ translates of a shortest return connect all sites in each residue class modulo $`u`$ using its two extreme sites. Every compressed return of width at most $`m`$ has at least $`u`$ consecutive translates within $`w`$. Its spacings thus join every pair of residue classes differing by any one of those spacings. Their gcd is one, so the graph is connected. We have $`m+u-1\le 2n`$ always and $`m+u-1\le n`$ when $`g\ge2`$. The connectivity statement retains the individual multiplier and prime after passing to $`x^g`$, whose order loses at most a factor $`g`$.

For example $`x=5`$ has order $`299`$ modulo $`599`$. At width eight the shortest span is four, witnessed by $`T^4-T^2-1`$. Iterating $`S_{j+1}(z)=S_j(z)\cup(z^j+S_j(z))`$ gives $`|S_4(25)|=12`$, $`|S_8(5)|=144`$ and $`|S_8(25)|=88`$. Equality $`144=12^2`$ proves parity separation, and the witness gives $`g=2`$. At width nine the signed return $`1-T^2+T^4-T^5+T^6+T^8`$ has nonzero odd part, so the gcd drops to one. The finite stride depends on the measured interval.

## The shortest return provides the full polynomial test

Choose a shortest return at $`y`$, translate and change its sign to give a monic $`F\in\mathbb Z[T]`$ of degree $`u`$ with constant term $`\pm1`$. Let $`w`$ be its number of terms. A marked factor is an irreducible rational factor whose monic normalization vanishes modulo $`p`$ at $`y`$. Choose one, $`P`$, and write $`d=\deg P`$ and $`H=\log M(P)`$. The degree bound $`d\le u`$ and the totient hypothesis exclude cyclotomic factors at the mark. In particular $`H>0`$, $`3\le w\le u+1`$ and $`H\le\log M(F)\le\frac12\log w`$ by the coefficient Euclidean norm bound. Put $`b=\lceil\log_2(w-1)\rceil`$.

The following two inequalities already suffice for (3) for this particular factor:
```math
        d\log(2m)\le\tfrac14\log p,\qquad
        8C\theta b\lt g.                                               \tag{6}
```
Let $`\alpha`$ be a root of $`P`$ and put $`q=w-2\ge1`$. We first show $`|qS_j(\alpha)|\ge e^{jH}`$ for every $`j`$. Choose integers $`v\to\infty`$ for which all unit-circle roots of $`F`$ raised to the $`v`$th power tend to one, by simultaneous approximation. In the coefficient basis of $`\mathbb Z[T]/(T^v+1)`$, multiplication by $`F`$ is then invertible over the reals. Its integer image is contained in the image of multiplication by $`P`$. The latter has index $`|\mathrm{Res}(P,T^v+1)|=\exp(vH+o(v))`$ by the product over the roots. We take $`v>u`$.

For any integer vector $`z`$ solve $`z-(q/2)\mathbf{1}=F t`$ in real coordinates and round each coordinate of $`t`$ to a nearest integer, obtaining $`t'`$. Every coordinate of $`z-Ft'`$ is integral and lies in $`[-1,q+1]`$. In each row with index at least $`u`$ there is no reduction using $`T^v=-1`$. We can ensure the rounding error in every such row has modulus strictly below $`w/2`$. This already holds if any used input coordinate is not a half-integer. If $`F`$ has coefficients of both signs, round every tie upward, so on a row using only ties the signed errors cannot all add with the same sign. If the nonzero coefficients of $`F`$ have one sign, take $`a_0`$ to be the gcd of its positive occupied exponents. Resolve the tie at input site $`k`$ with error of sign $`(-1)^{\lfloor k/a_0\rfloor}`$. The constant term is occupied and some occupied exponent divided by $`a_0`$ is odd, so each such row uses errors of both signs.

Consequently the coordinates at indices at least $`u`$ are in $`\{0,\ldots,q\}`$. The first $`u`$ coordinates use integers in $`[-1,q+1]`$, covered by the two translates $`[-1,q-1]`$ and $`[1,q+1]`$. Thus at most $`2^u`$ translates of the $`q`$-digit cube cover every coset of the image of $`P`$. Native equality at $`\alpha`$ forces equality in this quotient, so $`|qS_v(\alpha)|\ge2^{-u}\exp(vH+o(v))`$. By subadditivity its normalized logarithmic limit is its infimum over all widths. This proves the bound at $`j`$. Since the digits $`0,\ldots,q`$ are binary sums of $`1,2,\ldots,2^{b-1}`$, it follows that
```math
                         b\log |S_j(\alpha)|\ge jH .
```

Suppose $`mH>\frac12\log p`$. Take $`j=\lfloor\log p/(4H)\rfloor`$. Since $`H\le\frac12\log(n+1)=o(\log p)`$ uniformly, for large $`p`$ we have $`1\le j\le a`$ and $`jH\ge\frac18\log p`$. At this prefix every nonzero native difference has absolute log norm bounded above by $`d\log(2m)+(j-1)H<\log p`$. It cannot reduce to zero at the mark, so the binary partitions at $`\alpha`$ and $`y`$ coincide there. Formula (5) now gives $`n\theta\ge g\log |S_j(y)|\ge gjH/b\ge g\log p/(8b)`$, contradicting (6). Thus $`mH\le\frac12\log p`$. The same norm estimate transfers every binary difference through width $`m`$. For a signed $`W(T)=\sum_{v<g}T^v W_v(T^g)`$ of width $`n`$, its residue at $`x`$ vanishes exactly when every $`W_v(y)`$ vanishes, by the minimal-subsums decomposition. This is equivalent to $`P\mid W_v`$ for every $`v`$, which is exactly (3) by monic division in each exponent class. Every rational factor of $`P(T^g)`$ actually marked at $`x`$ also has the same signed partition, since its integral multiples vanish there.

The compressed graph has spacing gcd one by the finite argument above. If $`P(T)=P_0(T^e)`$ with $`e>1`$, every polynomial multiple of $`P`$ splits into separate multiples on each residue class modulo $`e`$. Exact transfer would then force every minimal compressed return to have all its sites in one such class. This proves the primitivity assertion.

It remains to check (6) and uniqueness under (2). The first $`s`$ bits at $`x`$ have distinct sums, so $`s\log2\le n\theta`$. Put $`t=gu/n\in(0,1]`$, whence $`t\le\theta/\log2`$ and $`m\le2u/t`$. In particular
```math
 \frac{u\log(2m)}{\log p}
 \le \frac{C}{g}\{t\log(4u)+t\log(1/t)\}.
```
Under (2) the first term is $`O_C(c_C)`$, and the second is $`O_C(\sqrt{c_C})`$ since $`t\log(1/t)\le 2\sqrt t`$ and $`g\ge1`$. Choose $`c_C`$ small enough that this is below $`1/8`$ and $`8C\theta b<g`$. For the monic squarefree part $`F_0`$ of $`F`$ the Vandermonde bound gives $`|\mathrm{disc}(F_0)|\le u^u M(F)^{2u}\le (2u)^{2u}<p`$. Indeed the row at each root in the Vandermonde matrix has Euclidean norm at most $`\sqrt{u}\max(1,|\alpha_i|)^{u-1}`$. Thus distinct rational factors cannot share the mark, including when $`F`$ has repeated factors. For a second shortest return, (3) at the compressed width shows divisibility by this same marked $`P`$.

## The loss depends on the primitive span

When (2) holds, (5) and exact transfer give $`\theta\ge I(H)`$, where $`I(H)=v\,\mathrm{arctanh}(v)-H`$, $`v=\sqrt{1-e^{-2H}}`$. Indeed at every width $`j`$ the largest fair-word atom at $`\alpha`$ is at most $`e^{-jI(H)}`$, so its support has size at least $`e^{jI(H)}`$. In particular $`I(H)\gg\min(1,H)`$. Dobrowolski's bound for a nontorsion unit of degree at most $`u`$ gives (4), with bounded degrees absorbed in the constant. If (2) fails then $`\theta> c_Cg/\log(2u)`$, which also implies (4). Thus inflating exponents by an arbitrary exact stride never weakens the lower bound through the inflated span. In particular, along any sequence with $`\theta\to0`$ one must have $`u\ge\exp(c_C\theta^{-1/3}\log(1/\theta))`$ for sufficiently small $`\theta`$. The bound still tends to zero as the primitive span tends to infinity. [Native binary atom estimate](the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#a-bound-on-the-largest-binary-word-fiber) · [Dobrowolski's degree bound](https://doi.org/10.4064/aa-34-4-391-401)

## One heavy fair-word fiber suffices

Put $`\rho_n(z)=\max_t\Pr(\sum_{i<n}\epsilon_i z^i=t)`$ for independent uniform bits, and $`\theta_\infty=-n^{-1}\log\rho_n(x)`$. All of (2)–(4) hold with $`\theta_\infty`$ replacing $`\theta`$, after a change of the constant in (2). This detects a single heavy fiber even when many other sums occur. The usual collision exponent $`-n^{-1}\log\sum_t\Pr(\sum_{i<n}\epsilon_i x^i=t)^2`$ lies between $`\theta_\infty`$ and $`\theta`$, so it also works in both conclusions.

The original outcome uniquely determines the tuple of class values in (5), whose entries are independent. After a fixed permutation of the input bits, a sum at $`y`$ is a function of that same tuple, by concatenation. Thus $`\rho_n(y)\ge\rho_n(x)`$, and the probability of collision for two independent words can only increase as well. At twice the width take a most likely value in each of the two independent compressed halves, giving $`\rho_{2n}(y)\ge\rho_n(y)^2\ge\rho_n(x)^2`$. Adding an independent summand never increases a largest atom. The first $`s`$ independent bits therefore give $`s\log2\le n\theta_\infty`$. In particular the degree and discriminant budgets proven above apply under $`\theta_\infty\log(2u)\le c_Cg`$.

Here is an elementary native estimate sufficient for the polynomial conclusion. For any root $`\alpha`$ of the marked $`P`$ and any positive integer $`b`$,
```math
 -\frac1j\log\rho_j(\alpha)\ \ge
 \frac{H-\log(1+(w-1)/2^b)}{b}
 \qquad (j\ge1).                                                       \tag{7}
```
Take digits uniform on $`0,\ldots,D`$ with $`D=2^b-1`$. Choose widths $`v\to\infty`$ at which every unit-circle root of $`F`$, raised to $`v`$, tends to one; simultaneous approximation on a finite-dimensional torus gives these widths. In the coefficient space of $`\mathbb Z[T]/(T^v+1)`$ the multiplication lattices $`\Lambda_F\subseteq\Lambda_P`$ have full rank for these $`v`$ sufficiently large. Multiplication by $`F`$ has maximum absolute row sum at most $`w`$. Rounding a real inverse image to the nearest integer vector proves that $`\Lambda_P`$ has covering radius at most $`w/2`$ in the maximum norm. Its fundamental region formed by taking nearest representatives, breaking ties by lexicographic order, consequently lies in $`[-w/2,w/2]^v`$ and has volume $`\det\Lambda_P`$.

Each coset of $`\Lambda_P`$ contains at most $`(D+w)^v/\det\Lambda_P`$ digit words. Indeed translates of this fundamental region around its digit words are disjoint and lie in a cube of side $`D+w`$. Equality of two native words implies membership of their difference in $`\Lambda_P`$. Also
```math
 \det(\Lambda_P)=|\mathrm{Res}(P,T^v+1)|=\exp(vH+o(v))
```
along the chosen sequence, by multiplying $`|1+\sigma(\alpha)^v|`$ over the embeddings. Divide the coset bound by $`(D+1)^v`$. The negative logarithm of the maximum native mass for these digits is subadditive in the width: one may add two most likely block values after shifting the second. Its normalized limit is therefore its infimum. The subsequence bound gives $`H-\log((D+w)/(D+1))`$ as a lower bound on this normalized quantity at every width. A uniform $`D`$-digit sum is a sum of $`b`$ independent binary words with weights $`1,2,\ldots,2^{b-1}`$. Choosing the most likely value of each gives a joint atom of mass $`\rho_j(\alpha)^b`$, proving (7).

If $`mH>\frac12\log p`$ then $`H>g/(4C)\ge1/(4C)`$, since $`m\le2n/g`$. Take the least positive $`b`$ with $`2^b\ge8Cw`$, so $`b\ll_C\log(2u)`$ and the right side of (7) is at least $`H/(2b)`$. At the same short width $`j=\lfloor\log p/(4H)\rfloor`$ as before all native binary probabilities transfer. Independence of the $`g`$ classes, each of length at least $`j`$, then implies $`n\theta_\infty\ge gjH/(2b)\ge g\log p/(16b)`$. Taking $`c_C`$ sufficiently small contradicts the hypothesis. Thus $`mH\le\frac12\log p`$ and the entire divisibility test (3) follows. After full transfer the native Gaussian bound gives $`\theta_\infty\ge I(H)`$ by the class product, proving (4) for atoms. Only this last sharpening of the degree dependence uses Gaussian domination.
