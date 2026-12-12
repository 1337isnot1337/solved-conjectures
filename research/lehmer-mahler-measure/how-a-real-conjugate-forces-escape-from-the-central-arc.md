# How a real conjugate forces escape from the central arc

Suppose a nontorsion algebraic unit $`\alpha`$ has a real conjugate of absolute value $`r>1`$. Fix an arc of length $`a<1`$ at each of $`m`$ successive sites. The arcs may have different centers. For a Haar character $`y`$ of the additive group $`O=\mathbb Z[\alpha]`$, let $`R_{\mathrm{Haar}}`$ be the probability that $`y(\alpha^i)`$ belongs to its arc for every $`0\le i<m`$. Then
```math
 R_{\mathrm{Haar}}\le
 \begin{cases}
 a r^{1-m}, & ar<1-a,
 \\ a\,[a+(1-a)/r]^{m-1}, & 0\lt a<1 .
 \end{cases}                                                            \tag{1}
```
Both bounds are independent of the degree. In the first range the stronger rate $`\ln r`$ holds even if the integer recurrence for the centered phases has nonzero carries. For example, the fixed aperture $`\rho=1/5`$, of length $`a=2/5`$, is in this range at every real $`1<r<3/2`$.

For a fixed Salem or Pisot unit $`1<\alpha<3/2`$, at every sufficiently large prime reducing $`\alpha`$ to $`x`$, the longest run of nonzero residues satisfying $`\|hx^i/p\|\le1/5`$ has length
```math
                   \frac{\ln p}{\ln\alpha}+O_\alpha(1).                 \tag{2}
```
This includes the Coxeter–Salem family and the plastic number. At the original binary width $`n=\lceil\log_2p\rceil`$, five windows are necessary and sufficient to eliminate every nonzero start at Lehmer's Salem number, and three at the plastic number. These counts hold at the aperture $`1/5`$ used in the binary growth criterion. The dimension-dependent prime estimates below also apply to varying sources.

## Intervals on a real line of characters

Let $`\sigma\alpha=\lambda`$ with $`|\lambda|=r`$. For fixed $`y`$ and any real $`t`$, the map $`b\mapsto y(b)+t\sigma(b)\bmod1`$ is another character. Haar measure is invariant under each such translation. Average $`t`$ on $`[0,T]`$ and fix $`y`$. At time zero the permitted $`t`$ form at most $`T+2`$ intervals of length at most $`a`$. At site $`i`$ express each surviving interval in the coordinate $`\lambda^i t`$. Each has length at most $`a`$. Passing to the next site dilates by $`\lambda`$ and intersects with a periodic union of intervals of length $`a`$ separated by gaps $`1-a`$. When $`ra<1-a`$, each parent gives at most one child. The permitted $`t`$ at time $`m-1`$ therefore have total length at most $`(T+2)a/r^{m-1}`$. Divide by $`T`$, average over $`y`$ and let $`T\to\infty`$.

For the second bound, give a component of current-coordinate length $`l`$ the weight $`1-a+l`$. A parent with $`k\ge1`$ children of lengths $`l_j`$ satisfies $`\sum_j l_j\le rl-(k-1)(1-a)`$. Its children's total weight is at most
```math
     1-a+rl\le [1+a(r-1)](1-a+l),
```
since $`l\le a`$. The same weight bound holds if there are no children. The initial intervals have weight at most one apiece, and $`l\le a(1-a+l)`$ converts final weight back to length. Division by $`r^{m-1}`$ and the same translation average give (1). Endpoints do not change any length integral. For a real conjugate of absolute value below one, apply (1) to the inverse unit with the order of the sites reversed. Multiplication by $`\alpha^{m-1}`$ is an automorphism of $`O`$.

## A finite estimate without a lower bound on the observation time

Let $`d=[\mathbb Q(\alpha):\mathbb Q]`$, $`H=\ln M(\alpha)`$ and $`Q=\ln p`$. Write $`R_p(a)`$ for the fraction of all $`p`$ starting residues, including zero, satisfying the chosen arcs of length $`a`$. Set
```math
        e_m=\frac d2\left(\frac{\exp((m-1)H)}p\right)^{1/d}.
                                                                         \tag{3}
```
Whenever $`a+2e_m<1`$, either bound in (1) applies to $`R_p(a)`$ with $`a`$ replaced by $`a+2e_m`$ and its stated aperture condition. In particular, fix $`\rho,\eta>0`$ with $`2(\rho+2\eta)(1+r)<1`$. If $`e_m\le\eta`$ then
```math
                  R_p(2\rho)\le 2(\rho+\eta)r^{1-m}.                   \tag{4}
```
This holds for arbitrary centers and at every reducing prime; the degree and time occur in the single inequality $`Q-(m-1)H\ge d\ln(d/(2\eta))`$. In particular there is no requirement that $`d\ln m=o(mH)`$ for this upper bound.

Use the canonical real embedding space with inner product $`\langle z,w\rangle=\sum_\sigma z_\sigma\overline{w_\sigma}`$, counting both members of each complex pair. Its coordinates obey conjugate symmetry, so this is real. Let $`I=\ker(O\to\mathbb F_p)`$ and write $`I^\vee`$ for its trace dual. The $`p`$ characters of $`O/I`$ are the points of $`I^\vee/O^\vee`$ in the native torus. Multiply dual coordinates by $`D_\sigma=\max(1,|\sigma\alpha|^{m-1})`$. The Euclidean dual lattice of $`D I^\vee`$ is $`D^{-1}\overline I`$ since the arithmetic pairing is $`\mathrm{Tr}(uv)`$. Every nonzero $`b\in I`$ has integral norm divisible by $`p`$: multiplication by $`b`$ on $`O/pO`$ is singular since it acts by zero on the evaluation quotient. The arithmetic-geometric mean inequality thus gives
```math
 \lambda_1(D^{-1}\overline I)\ge
       \sqrt d\,\big(p\,e^{-(m-1)H}\big)^{1/d}.
```
The Euclidean covering radius times the dual first minimum is at most $`d/2`$. For two trace parameters a scaled distance $`s`$ apart, all $`m`$ phases differ by at most $`\sqrt d\,s`$ by Cauchy–Schwarz, since $`|\sigma\alpha^i|\le D_\sigma`$. Thus every scaled Voronoi cell about a modular character stays within $`e_m`$ of that character at every observed site. The cells modulo $`D O^\vee`$ partition the torus into $`p`$ sets of equal Haar mass, up to their boundaries. The union of the cells about successful starts is contained in the enlarged arcs. This proves (3)–(4) also at index or ramified primes. [Euclidean lattice transference, equation (1)](https://arxiv.org/pdf/1907.09020#page=1)

For $`m\ge d`$ the same bound controls a law $`\nu`$ with additive bias $`\Delta=\max_{v\ne0}|\mathbb E_\nu e^{2\pi i v h/p}|`$. Keep $`e_m\le\eta<1/4`$ and $`2(\rho+2\eta)(1+r)<1`$. Then for arbitrary centers,
```math
 R_\nu(2\rho)\le U+
       \Delta\sqrt{U\, (Cd/\eta)^d e^{(m-1)H}},
 \qquad U=2(\rho+2\eta)r^{1-m},                                        \tag{5}
```
with $`C`$ absolute. For a Salem or Pisot unit with $`r=e^H`$ the exponential factors in the square root cancel. Thus on every multiplicative coset or segment of at least $`p^\gamma`$ distinct powers the upper bound is $`O(r^{1-m})`$ whenever $`\kappa Q-(m-1)H\ge d\ln(Cd/\eta)`$ for its additive-bias exponent $`\kappa=\kappa(\gamma)>0`$, taking $`\kappa\le1`$. At the original width $`m=\lceil\log_2p\rceil`$ and aperture $`1/5`$, this includes small Salem sources with $`d\ln(Cd/\eta)\le\kappa Q/2`$ once $`H`$ is sufficiently small. The matching lower exponent $`mH+o(mH)`$ on these cosets is known under the stronger volume condition $`d\ln(2dm)=o(mH)`$. [Bias on prescribed multiplicative segments](multiplicative-windows-and-products-of-small-prime-cycle-frequencies.md#heat-averages-on-multiplicative-windows) · [Moving-source hard-arc count](when-a-small-mahler-measure-determines-escape-from-a-fixed-arc.md)

Let $`C_\eta`$ be the finite set of starts whose $`m`$ phases are within $`\eta`$ of zero. Its normalized size is at least $`(c\eta/d)^d e^{-(m-1)H}`$. Indeed take in $`I^\vee`$ the archimedean box of radii $`\eta/(2dD_\sigma)`$. Its first $`m`$ traces are within $`\eta/2`$ of zero. Two of its points giving the same field character differ by an element of $`O^\vee`$ with all first $`d`$ traces integral and of modulus below one, hence coincide. A translate of the half-sized box contains at least its volume divided by the covolume many lattice points. Subtracting one of these points puts as many in the stated box. In ordinary real and complex coordinates the covolume is $`2^{-d_2}/(p\sqrt{|\mathrm{disc}\,O|})\le1/p`$, where $`d_2`$ counts the complex pairs. This proves the size bound with an absolute $`c`$.

Let $`A_+`$ be the prescribed event with radii increased to $`\rho+\eta`$. Normalized additive convolution of $`\mathbf1_{A_+}`$ with $`\mathbf1_{C_\eta}/\mu(C_\eta)`$, where $`\mu`$ is uniform field measure, is one on the original event. Its mean is $`\mu(A_+)\le U`$ by the cell estimate. By Parseval and Cauchy–Schwarz the sum of the absolute Fourier coefficients is at most $`\sqrt{\mu(A_+)/\mu(C_\eta)}`$. This proves (5).

## Longest runs and the required number of windows

Fix a unit with one real expanding conjugate of modulus $`r=e^H`$ and all other conjugates of modulus at most one. Take the central arc with $`2\rho(1+r)<1`$. Uniformly over all widths $`m\ge d`$ and large reducing primes, the number of starts including zero is
```math
               |A_m| \asymp_{\alpha,\rho} 1+p\,e^{-mH}.                 \tag{6}
```
The central trace box above gives the lower bound, together with the zero start. Choose a fixed $`\eta>0`$ in the margin, and $`m_0=\lfloor Q/H\rfloor-C_{\alpha,\rho}`$ with a fixed integer $`C_{\alpha,\rho}`$ large enough for $`e_{m_0}\le\eta`$. For $`m\le m_0`$ use (4). For greater $`m`$ use $`A_m\subseteq A_{m_0}`$ and $`p e^{-m_0H}=O_{\alpha,\rho}(1)`$. This proves (6).

The lower bound supplies a nonzero start at $`\lfloor Q/H\rfloor-C'_{\alpha,\rho}`$, choosing the constant large enough to make the total greater than one. At $`m_0`$ there are at most $`C''_{\alpha,\rho}`$ surviving starts. The order of $`x`$ tends to infinity over reducing primes, since for each fixed $`j\ge1`$ the primes with $`x^j=1`$ divide the fixed nonzero integer $`N(\alpha^j-1)`$. A whole nonzero cycle staying in the arc would give too many starts at $`m_0`$. In a run of length $`m_0+k`$, the first $`k+1`$ starts of the shorter window are distinct because the run is shorter than its cycle. Hence $`k`$ is bounded. This gives (2) and its counterpart at every aperture in the stated range.

At $`n=\lceil\log_2p\rceil`$ and for nonintegral $`(\ln2)/H`$, the minimum number of length-$`n`$ windows with no common nonzero start is $`\lceil(\ln2)/H\rceil`$, both for arbitrary nonzero scalars and for powers of $`x`$. For the lower bound let $`f`$ be the additive autocorrelation of the central half-aperture set, divided by its value at zero. It is at most the central full-aperture indicator and has nonnegative Fourier coefficients, with constant coefficient $`\gg_{\alpha,\rho}e^{-nH}`$ by the trace box. The mean of a product of $`k`$ dilations of $`f`$ is at least the $`k`$th power of that coefficient. When $`k<(\ln2)/H`$ the count of common field starts therefore exceeds one eventually, leaving a nonzero start. For the upper bound use consecutive windows at exponents $`0,n,\ldots,(k-1)n`$ with $`k=\lceil(\ln2)/H\rceil`$. Their total length exceeds the longest run by a diverging margin. Lehmer's Salem number and the plastic number both satisfy $`r<3/2`$, with $`(\ln2)/H`$ between four and five and between two and three, respectively. [Covering by simultaneous windows](multiplicative-correlations-of-long-runs-in-a-prime-cycle.md#the-exact-number-of-windows-for-two-fixed-sources) · [Coxeter–Salem roots below the plastic number](the-critical-delay-mass-in-growing-salem-degree.md)

At fixed source this also identifies the abscissa for the length-biased orbit gap $`G`$. Let $`R_*(m)`$ be the nonzero-start survival fraction pooled over all cycles and $`N=\lfloor Q/H\rfloor`$. Equation (6) gives $`R_*(m)\asymp_{\alpha,\rho}e^{-mH}`$ through $`N-O_{\alpha,\rho}(1)`$ and the same upper bound through the longest run. The gap-count identity expresses $`\mathbb E e^{sG}`$ as $`e^s`$ plus the sum of $`e^{sm}[(2\cosh s-2)m+2\sinh s]R_*(m)`$ over $`m\ge1`$. Thus for fixed $`s<H`$ the moments stay bounded, while at $`s=H`$ they have order $`(\ln p)^2`$. This gives the order at criticality without asserting a leading coefficient. [Gap-count identity and Abel moments](the-time-delays-of-a-multiplicative-orbit-leaving-the-central-arc.md)

## Integer carries in the middle of a long run

Keep the fixed one-exterior source and $`2\rho(1+r)<1`$. Write $`P(T)=\sum_{i=0}^d p_iT^i`$ for its minimal polynomial and $`s_i`$ for the centered real lift of a surviving phase. Its integer carries are $`c_i=\sum_{j=0}^d p_j s_{i+j}`$. There is a constant $`C_{\alpha,\rho}`$ such that, at every length, at most this many distinct carry words occur on the entire native torus. There is also a fixed finite set of periodic integer sequences and a fixed $`D_{\alpha,\rho}`$ such that the middle of every sufficiently long carry word agrees with one of them after deleting the first and last $`D_{\alpha,\rho}`$ carries. Both conclusions pass to every reducing prime.

Represent the native characters in a fixed compact fundamental parallelepiped of the trace dual. Write the real unwrapped trajectory as $`t\lambda^i+b_i`$, where $`t`$ is the coordinate of the unique expanding place and $`b_i`$ is the contribution of the other places. Partition those other coordinates into finitely many cells so that their contributions anywhere in a cell differ by at most $`\eta`$ at every site. This is possible since their conjugate moduli are at most one. At each cell center use the widened aperture $`\rho+\eta`$, taking $`2(\rho+\eta)(1+r)<1`$. Every actual survivor has the same nearest integers as its comparison trajectory with the same $`t`$ at this cell center. The initial $`t`$ range is bounded, so there are a bounded number of possible initial integers. Each initial integer and cell determine at most one winding-index word at any length, by the interval argument for (1). The real unwrapped trajectory is annihilated by $`P`$, so its carry word is minus $`P`$ applied by shifts to its winding-index word. This proves the uniform count.

The finite carry language is closed under taking consecutive subwords because multiplication by $`\alpha`$ acts on the native torus. Its alphabet is finite. There are at most $`C_{\alpha,\rho}`$ two-sided sequences all of whose finite factors occur in this language. Otherwise some common finite centered window would distinguish more sequences than this. Translation permutes these two-sided sequences, so they are periodic. Choose $`b`$ so that a $`(b-1)`$-letter prefix distinguishes every distinct phase of these periodic words. There is a fixed depth $`D_{\alpha,\rho}`$ such that every $`b`$-letter block at least that far from the ends of a surviving word occurs in the two-sided language: otherwise a fixed bad block would admit arbitrarily long extensions on both sides, and compactness would give a two-sided sequence containing it. The overlaps of successive interior blocks now force a single periodic phase throughout the middle.

These periodic carries can equally be defined using the periodic rational torus points contained in the closed arc. For a periodic carry $`c`$ of period $`q_0`$ in the two-sided language, compactness of the native torus and closedness of the arc give a two-sided surviving trajectory $`s`$ with that carry (take limits of longer centered windows). There is a unique $`q_0`$-periodic rational solution $`b`$ to $`P(S)b=c`$, where $`S`$ is the shift, since $`P`$ has no root of unity. The bounded two-sided solution $`s-b`$ of the homogeneous recurrence uses only the unit-circle roots of $`P`$. None becomes one at the power $`q_0`$, so its Cesàro averages on each residue class modulo $`q_0`$ vanish. Thus $`b_i`$ itself belongs to the closed arc. Since $`P(S)b`$ is integral, the initial $`d`$ values of $`b`$ modulo one specify a periodic rational point of the native torus with the same carry. Conversely each such point supplies a periodic carry.
