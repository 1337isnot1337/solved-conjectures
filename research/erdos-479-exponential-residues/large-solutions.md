# Many actual solutions above a power of the target

For any positive integer $`h`$ and $`1<\beta<12/7`$ there is a constant $`C`$ such that for every sufficiently large $`K`$ at least $`\gg K/(\log K)^C`$ odd $`k`$ in $`[K,2K]`$ have $`h`$ distinct solutions $`n>|k|^\beta`$ to Graham's congruence. The same estimate holds in $`[-2K,-K]`$. These are integer targets with an odd prime divisor. Here the lower bound on the sizes of the solutions is superlinear in the size of the target. Infinitude for an individual target is still open.

The construction seeks primes in several short intervals near different powers of two. The small prime factors of the cores are chosen before the intervals so that all the old congruences hold at every prime hit.

**Choosing cores with compatible periods.** Fix $`\beta<\gamma_1<\gamma_2<12/7`$. Choose a small $`\epsilon>0`$ with $`\gamma_1(1+\epsilon)^2<\gamma_2`$. The number $`R`$ of candidate prime forms will be a sufficiently large constant depending on $`h,\gamma_1,\gamma_2`$. For any such $`R`$, take an integer $`Y>\max(R,5)`$ sufficiently large, and put $`W=2^{\lfloor\log_2 Y\rfloor}`$, where this logarithm is to base two. There exist $`R`$ distinct squarefree numbers $`b_i`$, all composed of primes between $`\max(R,5)`$ and $`Y`$, all congruent in one class modulo $`W`$, and with maximum divided by minimum at most $`1+\epsilon`$. Indeed, the squarefree products give $`2^{\pi(Y)-\pi(\max(R,5))}`$ choices. The number of residue classes times the number of multiplicative bins of ratio $`1+\epsilon`$ is only $`O_\epsilon(Y^2\log Y)`$, since each product has logarithm at most $`Y\log Y`$.

Let $`E_0`$ be the odd part of $`Y!`$, and take $`E=E_0 3^u5^v`$ with nonnegative $`u,v`$. Write $`m_i=Eb_i`$ and $`D=E\,\mathrm{lcm}(b_1,\ldots,b_R)`$. Choose $`u,v`$ so that
```math
K^{\gamma_1}\le 2^{m_i}\le K^{\gamma_2}\qquad(1\le i\le R).
```
For all large $`z`$ the interval $`[z,(1+\epsilon)z]`$ contains some $`3^u5^v`$: finitely many nonnegative multiples of $`\log3`$ form an arbitrarily fine net modulo $`\log5`$ by irrationality, and the remaining power of five is nonnegative for large $`z`$. Apply this with $`z=\gamma_1\log K/(E_0\min_i b_i\log2)`$. In particular $`D\asymp\log K`$ and $`m_i/D`$ are fixed positive constants.

The Carmichael exponent $`\lambda(D)`$ divides $`EW`$. At each odd prime power $`p^a\parallel D`$ the exponent divides $`p^{a-1}(p-1)`$. The first factor divides $`E`$ since the extra lcm is squarefree. The odd part of $`p-1`$ divides $`E_0`$, and its 2-part divides $`W`$. The same conclusion holds for $`\lambda(D\ell)`$ for each odd prime $`\ell\le R`$ since $`\ell`$ does not divide any $`b_i`$. Consequently $`2^{m_i}`$ all have one residue modulo $`D`$, and have one residue modulo $`D\ell`$ for each such $`\ell`$, by $`W\mid b_i-b_j`$.

**Turning the prime hits into solutions.** Choose $`k`$ in the common progression
```math
k\equiv2^{m_1}\pmod D,\qquad k\equiv-D\pmod W.
```
Then all $`p_i=(2^{m_i}-k)/D`$ are integers congruent to one modulo $`W`$. For a prime value $`p_i`$, we have $`2^{m_i}\equiv k\pmod{p_i}`$ and hence $`2^{m_i p_i}\equiv k\pmod{p_i}`$. At $`m_i`$, the order divides $`EW`$ for the base two, while $`EW\mid m_i(p_i-1)`$. Thus $`2^{m_i p_i}\equiv2^{m_i}\equiv k\pmod{m_i}`$. For large $`K`$ the prime exceeds all the cores. The resulting $`n_i=m_i p_i`$ are distinct because their largest prime factors $`p_i`$ are distinct. Their sizes satisfy
```math
n_i=\frac{m_i}{D}(2^{m_i}-k)\gg K^{\gamma_1}>|k|^\beta .
```

**Prime distribution on the common parameter interval.** Take $`x=\lfloor K/(4DW)\rfloor`$ and write $`k=c-DWt`$ for $`x\le t<2x`$. Take $`c`$ from the progression just specified within $`DW`$ of $`7K/4`$ for positive targets or of $`-K`$ for negative targets. In either case all $`k`$ are in the desired interval for sufficiently large $`K`$. The $`R`$ forms
```math
P_i(t)=Wt+(2^{m_i}-c)/D
```
have positive coefficients bounded by $`x^2`$ for large $`K`$. They are admissible. All values are odd. At an odd prime $`\ell\le R`$ their shifts agree modulo $`\ell`$ by the common residue modulo $`D\ell`$, and their slope is a unit. At a prime above $`R`$ there are fewer forbidden classes than available classes.

Apply [Maynard's dense clusters theorem, Theorem 3.1 and equation (6.26) in the published version](https://doi.org/10.1112/S0010437X16007296). Here the short intervals for the different forms have different centers, so we give the hypotheses on the original parameter interval. For each form the center $`z_i\asymp 2^{m_i}/D`$ has logarithm between $`(\gamma_1+o(1))\log x`$ and $`(\gamma_2+o(1))\log x`$. Its interval has length $`Wx\ge z_i^{7/12+\delta}`$ for a fixed $`\delta>0`$. The short-interval Bombieri–Vinogradov estimate (also [equation (6.28) in the preprint](https://arxiv.org/html/1405.2593#S6.E28)), due to Timofeev, therefore gives a common positive level $`x^\theta`$ with arbitrarily large fixed logarithmic savings, using the moduli $`Wq`$ for $`q\le x^\theta`$. Take $`\theta`$ small enough in terms of the margins above, independently of $`R`$; $`W`$ is a fixed number once $`R`$ is selected. On $`t\equiv a\pmod q`$ the prime values are precisely one class modulo $`Wq`$ in this interval. For a reduced image class the expected fraction relative to all prime values is $`\varphi(W)/\varphi(Wq)`$, as in Hypothesis 1 of that theorem. Replacing the total prime count divided by the totient by the actual total uses the same estimate at the fixed modulus $`W`$, summed with weights $`\varphi(W)/\varphi(Wq)\ll_W 1/\varphi(q)`$. The other two distribution conditions count all integers $`t`$ in an interval and follow directly.

The prime number theorem in short intervals in this same range gives the total prime count. In particular the number of prime values for each form is asymptotic to $`Wx/(\varphi(W)\log z_i)`$. After multiplying by $`\varphi(W)/W`$, its mean is at least $`x/(3\log x)`$ for large $`K`$. Maynard's theorem with this fixed mean, coefficient exponent two and the fixed level $`\theta`$ gives at least $`h`$ simultaneous primes for $`\gg x/(\log x)^R`$ parameters once $`R`$ is sufficiently large. This order of choices is valid since the margins and $`\theta`$ were independent of $`R`$. Distinct parameters give distinct $`k`$, and $`D\asymp\log K`$ yields the asserted count with $`C=R+1`$.
