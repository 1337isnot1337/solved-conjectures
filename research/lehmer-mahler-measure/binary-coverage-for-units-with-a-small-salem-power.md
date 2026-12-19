# Binary coverage for units with a small Salem power

Let $`\alpha`$ be an algebraic unit such that $`\beta=\alpha^t`$, for an integer $`t\ge1`$, has a Salem conjugate $`1\lt b\lt\sqrt2`$. Put $`K=\mathbb Q(\alpha)`$, $`F=\mathbb Q(\beta)`$, $`j=[K:F]`$, $`d=[F:\mathbb Q]`$ and $`u=d-2`$. Of the $`jd`$ embeddings of $`K`$, exactly $`j`$ expand $`\alpha`$, another $`j`$ contract it and $`ju`$ send it to the unit circle. Thus $`H=\ln M(\alpha)=(j/t)\ln b`$. Write $`O=\mathbb Z[\alpha]`$. For a finite-index ideal $`I\subset O`$ let $`N_\alpha(I)`$ be the least width $`n`$ at which the sums $`\sum_{h=0}^{n-1}c_h\alpha^h`$, $`c_h\in\{0,1\}`$, represent every class modulo $`I`$. For $`q=[O:I]\ge2`$,
```math
             N_\alpha(I)=\frac{\ln q-ju\ln\ln q}{H}+O_{\alpha,t}(1).
                                                                        \tag{1}
```
The error is uniform in the ideal. The result includes powers of ideals and simultaneous prescriptions in pairwise comaximal quotients by taking their product. The case $`j=t=1`$ is the binary covering theorem for a small Salem number. [Native Salem box and finite-ideal coverage](a-single-binary-window-covers-every-small-salem-reduction-at-the-volume-threshold.md#completing-an-arbitrary-residue-class)

## Independent sets of exponents

Let $`O'=\mathbb Z[\beta]`$. The additive group $`O_0=\bigoplus_{i=0}^{j-1}\alpha^i O'`$ has finite index in $`O`$, since the indicated powers form an $`F`$-basis of $`K`$. Both $`\beta`$ and $`\beta^{-1}`$ act on $`O_0`$. Also $`j\le t`$ since $`\alpha`$ is a root of $`T^t-\beta`$ over $`F`$.

At all sufficiently large $`m`$, the binary sums on the powers $`\beta^{-m},\ldots,\beta^m`$ represent every point of $`O'`$ in a particular translated embedding box. Its radii at the two real places are comparable to $`b^m`$ and its radii at the neutral places are comparable to $`m`$, counting each complex pair twice. At the neutral places one may inscribe a product of discs in the given ball. Identifying $`F`$ with its conjugate containing $`b`$ gives this statement for $`\beta`$. Apply it independently in each of the $`j`$ coordinates of $`O_0`$. The resulting translated product has volume comparable to $`V_m=b^{2jm}m^{ju}`$. Each order point in it is a binary sum of $`\alpha^{i+th}`$, $`0\le i\lt j`$, $`-m\le h\le m`$. For different $`i`$ these positions lie in distinct classes modulo $`t`$. [Native interior, equation (5)](a-single-binary-window-covers-every-small-salem-reduction-at-the-volume-threshold.md#completing-an-arbitrary-residue-class)

The product contains a representative of every class in $`O_0/(I\cap O_0)`$ once $`V_m\ge C_{\alpha,t}q`$. Divide each embedding coordinate by its box radius $`R_\sigma`$ at the corresponding place $`\sigma`$ of $`F`$. The scaled lattice $`I\cap O_0`$ has covolume at most $`C_{\alpha,t}q/V_m`$, because $`[O_0:I\cap O_0]\le q`$. For a nonzero $`a=\sum_{i\lt j}\alpha^i a_i\in I\cap O_0`$, let $`r`$ denote its scaled Euclidean length. Each embedding $`\eta`$ of $`K`$ extending $`\sigma`$ satisfies
```math
          |\eta(a)|\le\sum_{i\lt j}|\eta(\alpha)|^i|\sigma(a_i)|
                         \le C_{\alpha,t}R_\sigma r.
```
There are $`j`$ extensions per embedding of $`F`$. Multiplying these bounds and using $`aO\subseteq I`$ gives $`q\le|N_{K/\mathbb Q}(a)|\le C_{\alpha,t}V_m r^{jd}`$. Hence the shortest vector has length at least $`c_{\alpha,t}(q/V_m)^{1/(jd)}`$. Minkowski's second theorem for the Euclidean ball bounds the last successive minimum by $`C'_{\alpha,t}(q/V_m)^{1/(jd)}`$. Rounding in a basis of the real space consisting of lattice vectors of this size bounds the covering radius by the same order. Taking $`V_m/q`$ sufficiently large makes every coset meet the translated product.

Multiplication by $`\beta^m`$ permutes $`O_0/(I\cap O_0)`$ and shifts the exponents into $`[0,n_0-1]`$, where $`n_0=t(2m+1)`$. There is a fixed width $`k_0`$ whose ordinary binary words cover the additive group $`O/O_0`$. Indeed some power $`\beta^s`$ acts as the identity on this finite group. Thus the powers of $`\alpha`$ modulo $`O_0`$ repeat with period $`ts`$. They span the quotient additively, and repeated occurrences of each generator realize all its nonnegative multiples up to its order. Since $`\alpha^{n_0}=\beta^{2m+1}`$ acts invertibly on the quotient, a terminal block of length $`k_0`$ starting at $`n_0`$ still covers it. From any desired representative in $`O`$ subtract a terminal word to enter $`O_0`$, then use the first block modulo $`I\cap O_0`$.

For the least sufficiently large $`m`$ with $`V_m\ge C_{\alpha,t}q`$, one has $`2jm\ln b+ju\ln m=\ln q+O_{\alpha,t}(1)`$ since consecutive volumes have bounded ratio. Thus $`m\asymp_{\alpha,t}\ln q`$ as $`q`$ grows and $`n_0+k_0=(\ln q-ju\ln\ln q)/H+O_{\alpha,t}(1)`$. Conversely every native word of length $`n`$ lies in an embedding box with radii $`O_\alpha(|\eta(\alpha)|^n)`$ at expanding places, $`O_\alpha(1)`$ at contracting places and $`O(n)`$ at neutral places. Adding a fixed fundamental cell of $`O`$ about each order point bounds the number of native values by $`C_\alpha e^{nH}n^{ju}`$. A complete width must have at least $`q`$ values. This gives the opposite bound in (1).

## Dyadic roots of Lehmer's number

Let $`\tau`$ be Lehmer's Salem number of degree ten. Its minimal polynomial $`P(T)=T^{10}+T^9-T^7-T^6-T^5-T^4-T^3+T+1`$ has $`1\lt\tau\lt19/16\lt2^{1/4}`$. Both $`\tau`$ and $`-\tau`$ are nonsquares in $`F_0=\mathbb Q(\tau)`$. The negative sign follows at the real place with $`\tau>1`$. For the positive sign, $`P(17)\equiv0`$, $`P'(17)\equiv3`$ and $`17^{11}\equiv-1\pmod{23}`$. Hensel's lemma embeds $`F_0`$ into $`\mathbb Q_{23}`$ with $`\tau`$ reducing to the nonsquare $`17`$, ruling out a square in $`F_0`$. [Bound on Lehmer's real root](the-first-complete-binary-window-at-the-reductions-of-a-small-salem-number.md)

For $`r=2^k`$, $`k\ge1`$, choose $`\gamma^r=\varepsilon\tau`$ with $`\varepsilon=\pm1`$. Then $`T^r-\varepsilon\tau`$ is irreducible over $`F_0`$. The two nonsquare tests start the induction at $`r=2`$. At an irreducible even degree $`r`$, the norm of $`\gamma`$ down to $`F_0`$ is $`-\varepsilon\tau`$, so $`\gamma`$ cannot be a square in $`F_0(\gamma)`$. Adjoining its square root doubles the degree and proves the next case. Consequently $`\gamma`$ has precisely $`r`$ expanding embeddings, all of modulus $`\tau^{1/r}`$, and $`M(\gamma)=\tau`$. With the negative sign all the expanding embeddings are nonreal. For this sign (1) applies using $`\gamma^{2r}=\tau^2\lt\sqrt2`$ with $`\mathbb Q(\tau^2)=F_0`$, since the unique expanding conjugate of $`\tau`$ rules out any coincidence of conjugate squares. With the positive sign one can take $`\gamma^r=\tau`$ directly.

For extended ideals the width identity is exact, including its dependence on $`r`$. Put $`O_\tau=\mathbb Z[\tau]`$, $`O_\gamma=\mathbb Z[\gamma]`$. For every proper finite-index ideal $`J`$ of $`O_\tau`$,
```math
                        N_\gamma(JO_\gamma)=r N_\tau(J).               \tag{2}
```
Indeed $`O_\gamma=\bigoplus_{i\lt r}\gamma^iO_\tau`$ by the polynomial relation and degree, so the quotient has $`r`$ independent coordinates in $`O_\tau/J`$. Digits at positions congruent to $`i`$ modulo $`r`$ contribute only to coordinate $`i`$, in base $`\varepsilon\tau`$. At any width the binary support at $`-\tau`$ is a translate of that at $`\tau`$ by complementing the odd-indexed bits. Thus each coordinate needs at least $`N_\tau(J)`$ digits and that number suffices. The shortest coordinate at width $`n`$ has $`\lfloor n/r\rfloor`$ digits, proving (2).

## Discounted binary coverage as the degree grows

Write $`S_n`$ for the binary support in $`O/I`$, take $`S_0=\{0\}`$, and let $`L_y`$ be the first width reaching the residue $`y`$. For $`y`$ chosen uniformly put $`B_q=(\ln q-ju\ln\ln q)/H`$. The supports are nested, so $`\Pr(L_y\le n)=|S_n|/q`$. The native upper bound gives $`\Pr(L_y\le B_q-k)\ll_{\alpha,t} e^{-Hk}`$ for $`k\ge0`$ and large $`q`$. Indeed at $`n=\lfloor B_q-k\rfloor\ge0`$ use $`|S_n|\ll_\alpha e^{nH}(1+n)^{ju}`$ and $`e^{B_qH}(1+B_q)^{ju}\ll_{\alpha,t}q`$. When $`n\lt0`$ the event is empty. By (1) every target has $`L_y\le B_q+O_{\alpha,t}(1)`$. Integrating the tails gives $`\mathbb E|L_y-B_q|=O_{\alpha,t}(1)`$.

For $`r_q=e^{-1/\ln q}`$ the positive Abel sum is $`\mathbb E[r_q^{L_y}]/((1-r_q)\ln q)`$, by summing from the first arrival of each target. Since $`|d(r_q^v)/dv|\le1/\ln q`$ for $`v\ge0`$, its limit is
```math
 \lim_{q\to\infty}\frac1{\ln q}\sum_{n\ge0} e^{-n/\ln q}\frac{|S_n|}{q}
                   =e^{-1/H}.                                        \tag{3}
```
This applies in particular to every prime reduction with $`q=p`$. In the two dyadic towers, first fix the level and then let the reducing primes grow. At each level the limit is exactly $`e^{-1/\ln\tau}\approx0.00211385`$. Thus these limits have a common positive value as the degrees grow, even though each expanding modulus $`\tau^{1/2^k}`$ tends to one. The error estimates above depend on the chosen level. [First-arrival interpretation of the Abel sum](first-arrival-times-and-discounted-transmission-at-salem-reductions.md)

There is also a joint limit for the extended ideals in (2). Let $`q_0=[O_\tau:J]`$, $`N_0=N_\tau(J)`$, $`f_h=|S_h(\tau\bmod J)|/q_0`$ and $`Q=\ln[O_\gamma:JO_\gamma]=r\ln q_0`$. At width $`n=rh+s`$, $`0\le s\lt r`$, the quotient support fraction is exactly $`f_h^{r-s}f_{h+1}^s`$ by the independent coordinates in (2). For $`n\lt rN_0`$ it is at most $`f_h`$. The width formula and native upper bound for $`\tau`$ give $`f_h\ll_\tau \tau^{h-N_0}`$ for $`0\le h\le N_0`$, since $`\tau^{N_0}(1+N_0)^8\asymp_\tau q_0`$. Thus the sum of the support fractions before $`rN_0`$ is $`O_\tau(r)`$. All subsequent fractions equal one, so the normalized Abel sum is
```math
 \frac1Q\sum_{n\ge0}e^{-n/Q}\frac{|S_n(\gamma\bmod JO_\gamma)|}{q_0^r}
 =\frac{e^{-N_0/\ln q_0}}{Q(1-e^{-1/Q})}+O_\tau\!\left(\frac1{\ln q_0}\right)
 =e^{-N_0/\ln q_0}+O_\tau\!\left(\frac1{\ln q_0}\right).              \tag{4}
```
It tends to $`e^{-1/\ln\tau}`$ as $`q_0\to\infty`$, uniformly over all dyadic $`r`$ and both signs. The following estimate treats prime reductions when the level grows with the prime.

## Growing levels at arbitrary ideals

Fix $`\beta`$ with Salem conjugate $`1\lt b\lt\sqrt2`$. Suppose $`T^t-\varepsilon\beta`$ is irreducible over $`F`$, where $`\varepsilon=\pm1`$, and let $`\alpha`$ be a root. Put $`H=\ln b`$ and $`Q=\ln q`$. Uniformly for all ideals of index $`q`$ in $`\mathbb Z[\alpha]`$ as $`t\ln(2t)=o(Q)`$,

```math
 H N_\alpha(I)=Q-ut\ln(Q/t)+O_\beta(t\ln(2t)).                         \tag{5}
```

In this regime the normalized Abel sum in (3) also tends to $`e^{-1/H}`$. Both conclusions apply to ordinary prime-field reductions at moving levels, including both dyadic towers above.

The order is the direct sum of $`t`$ lanes $`\alpha^iO'`$ by the full relative degree. In each lane use the translated native box on $`[-m,m]`$, inscribing a product of real intervals and complex discs. For the negative sign, complementing the odd bits translates its chart. Divide the embedding coordinates in each lane by their respective radii $`R_\sigma`$, comparable to $`b^m,b^m,m,\ldots,m`$ with constants depending only on the base. Measure length by the maximum of the normalized real absolute values and complex moduli over all lanes. Write $`D=dt`$ and $`V=(b^{2m}m^u)^t`$. The scaled ideal has covolume at most $`C_\beta^t q/V`$ since the unscaled power order is a product of $`t`$ fixed lattices in these coordinates. The volume of the normalized unit ball is likewise a fixed base-dependent volume raised to the $`t`$th power. Minkowski's first theorem gives a nonzero $`v\in I`$ of scaled length at most $`C'_\beta(q/V)^{1/D}`$.

The $`D`$ elements $`v,\alpha v,\ldots,\alpha^{D-1}v`$ are rationally independent by the absolute degree of $`\alpha`$. Multiplying by $`\alpha^h`$ for $`0\le h\lt D`$ permutes the lanes, multiplying each coefficient by a power $`(\varepsilon\beta)^k`$ with $`0\le k\le d`$. The scales $`R_\sigma`$ are the same in every lane, so these vectors all have scaled length at most $`b^d`$ times that of $`v`$. Rounding the real coefficients in this basis bounds the covering radius by $`C''_\beta t(q/V)^{1/D}`$. Hence every ideal coset meets the native product box once $`V\ge q(C_\beta t)^D`$. The resulting words fit in a single interval of width $`t(2m+1)`$ after multiplication by the unit $`\alpha^{tm}`$.

The least sufficiently large $`m`$ meeting this volume cutoff has $`2tmH+ut\ln m=Q+O_\beta(t\ln(2t))`$, since consecutive log volumes differ by $`O_\beta(t)`$. Thus $`m\asymp_\beta Q/t`$ in the stated range, giving the upper bound in (5). At width $`n`$ the native support splits into lanes of lengths differing by at most one. Their individual upper bounds give at most $`C_\beta^t e^{Hn}(1+n/t)^{ut}`$ values. A complete window must have at least $`q`$ values, proving the opposite bound using $`n=O_\beta(Q)`$ from the upper estimate.

For fixed $`\eta>0`$ the same support bound gives $`o(q)`$ values at $`n\le(1-\eta)Q/H`$ because $`(t/Q)\ln(1+Q/t)\to0`$. Equation (5) gives all residues by $`n\ge(1+\eta)Q/H`$ for large $`q`$. The first time to a uniform target, divided by $`Q`$, therefore tends in probability to $`1/H`$. Taking its bounded negative exponential in the first-arrival identity proves the joint Abel limit.
