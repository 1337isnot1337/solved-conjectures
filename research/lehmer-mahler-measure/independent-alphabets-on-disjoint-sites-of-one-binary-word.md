# Independent alphabets on disjoint sites of one binary word

At the original prime-field width there are two disjoint sets of sites whose binary words contain alphabets $`A`$ and $`B`$ with injective addition on $`A\times B`$. The same $`A`$ can be used with every letter of $`B`$. Let $`p`$ be prime, $`m=\lceil\log_2p\rceil`$ and $`\mathop{\mathrm{ord}}_p(x)>\sqrt p`$. Write $`E=-\ln u`$ for the fair collision cost at these sites, $`h=E/m`$ and $`S(K)`$ for the subset sums of powers at the sites in $`K`$. Let $`V`$ be the whitened $`d`$-row remainder matrix of the full double-width plateau, so $`VV^{\mathsf T}=I_d`$. Its columns are $`v_i`$, indexed from zero. Write $`T`$ for the sum of the absolute $`d`$-minors of $`V`$. [Construction and original-width volume estimate](biased-packets-inside-the-support-of-one-original-binary-word.md).

For all sufficiently large $`p`$ and sufficiently small $`h`$ there is a partition into $`J`$ and its complement $`K`$, and sets $`B\subseteq S(J)`$ and $`A\subseteq S(K)`$ with this injectivity property and
```math
 |J|\le 16d/h,\qquad \ln|A|\ge E-Cd,\qquad
 \ln|B|\ge\ln T-d\ln(E/d)-Cd .                                      \tag{1}
```
The constants are absolute. One may keep a singleton $`B`$ if its bound is negative. The packet estimate gives $`\ln T\ge(d/2)\ln(1/h)-O(d)`$, so the last bound in (1) is at least $`(d/2)\ln[d^2/(hE^2)]-O(d)`$. Counting the whole support by biased packets pays only half as much in $`d\ln(E/d)`$.

## Choosing the reserved sites

Take $`\theta=d/E\le1/8`$, by the plateau degree bound. Start by including each site in $`J`$ independently with probability $`\theta`$. The reserve volume $`T_J`$, the sum of the absolute $`d`$-minors on $`J`$, has mean $`\theta^d T`$. Weight each mask by $`T_J/(\theta^d T)`$. Equivalently, plant a basis $`I`$ with probability $`|\det V_I|/T`$, reserve every site in $`I`$, and include each other site independently with probability $`\theta`$. This follows by expanding $`T_J`$ and conditioning the ordinary Bernoulli mask on containing $`I`$.

The weighted probability of $`T_J<\theta^d T/8`$ is at most $`1/8`$, and the expected $`|J|`$ is at most $`d+\theta m`$. Let $`u(K)`$ be the fair collision probability on sites $`K`$. Deleting any one site can at most double $`u(K)`$, since the two bits at that site match with probability $`1/2`$ independently of the other sites. Given $`I`$, take an ordinary independent Bernoulli-$`\theta`$ mask $`J_0`$ and reserve $`J=I\cup J_0`$. Then $`u(J^{\mathrm c})\le2^d u(J_0^{\mathrm c})`$. The unplanted average of $`u(J_0^{\mathrm c})`$ is exactly the probability that two fair words of Boolean noise correlation $`\theta`$ have equal endpoints. Keep the first word's bit at every deleted site and resample it elsewhere. Bonami–Beckner on each fiber and interpolation of the first and second probability moments give
```math
 \mathbb{E}_{\mathrm{mask}}u(J^{\mathrm c})
 \le 2^d u^{(1-\theta)/(1+\theta)}\le 2^d\exp(-E+2d).                \tag{2}
```
Markov's inequality with factor eight, separately for $`|J|`$ and $`u(J^{\mathrm c})`$, leaves a common mask satisfying all three bounds. In particular $`|J|\le8(d+\theta m)\le 16d/h`$ and $`-\ln u(K)\ge E-O(d)`$.

## Packing and independent addition

Center each restricted word by subtracting half of the sum of the columns on its own mask. A fair word on $`K`$ has expected squared centered norm at most $`d/4`$, so at least $`3/4`$ of its mass lies in the radius-$`\sqrt d`$ ball. Take the modular endpoints of words in this ball as $`A`$ and fix one such representative for each. Cauchy–Schwarz gives $`|A|\ge(9/16)/u(K)`$.

Let $`Z_J=\sum_{i\in J}[-v_i/2,v_i/2]`$, of volume $`T_J`$. Each $`z\in Z_J`$ is the centered mean of independent reserve digits of suitable biases. Their expected squared deviation is at most $`d/4`$, so one binary reserve word lies within $`\sqrt d`$ of $`z`$. All $`z`$ have norm at most $`\sqrt{|J|}/2`$ by contraction of $`V`$.

Put $`\Gamma=V\{a\in\mathbb{Z}^m:\sum_i a_i x^i=0\bmod p\}`$. Take a maximal family of centers from $`Z_J`$ separated by more than $`4\sqrt d`$ in the quotient metric modulo $`\Gamma`$. The balls of radius $`4\sqrt d`$ around the centers and their $`\Gamma`$-translates cover $`Z_J`$. Only translates of norm at most $`\sqrt{|J|}+4\sqrt d\le8\sqrt{d/h}`$ can intersect $`Z_J`$. Every rank-$`j`$ sublattice of $`\Gamma`$ has determinant at least $`e^{wj}`$ for $`w\ge a_0/h`$, by padded plateau stability. The weakly stable Gaussian estimate, with Gaussian parameter squared $`64\pi/h`$, bounds the number of translates by $`e^d[1-\exp(-e^{2w}h/(128\pi\mathrm e))]^{-d}\le(2\mathrm e)^d`$ for sufficiently small $`h`$. Each covering ball has volume at most $`(4\sqrt{2\pi\mathrm e})^d`$. Hence the number of centers is at least $`T_J\exp(-Cd)`$. [Packing modulo the projected relation lattice](biased-packets-inside-the-support-of-one-original-binary-word.md#packing-centers-without-identifying-modular-residues).

Round each center to one reserve word as above and use its modular endpoint as a $`B`$ letter. A field collision between different centers would make the two combined centered word vectors differ by an element of $`\Gamma`$. Each combined word lies within $`2\sqrt d`$ of its center, contradicting their quotient separation. Thus all $`B`$ letters are distinct and the translates of $`A`$ are disjoint. Within any translate the $`A`$ endpoints themselves were distinct. The lower bound for $`T_J`$ proves (1).

Under independent uniform choices of the two letters, the collision entropy is exactly $`\ln|A|+\ln|B|`$. The fair law on all original bits can assign different masses to those endpoints. An improvement of the fair collision entropy at the same width remains open.

## Independent binary contrasts on disjoint parts of one word

Let $`a_1,\ldots,a_m`$ be any list in an abelian group. Let $`\mu`$ be the law of the sum of a fair binary word, $`S`$ its support, $`u=\sum_z\mu(z)^2`$, and $`E=-\ln u`$. Suppose $`E\ge4`$ and put $`r=\lfloor E/4\rfloor`$. Assign each original site an independent uniform color in $`[r]`$ and draw two independent fair words. For each color $`i`$ let $`z_i`$ be the difference of the two sums on its sites. With probability at least
```math
 1-\exp[-(1/3-(\ln3)/4)E]                                      \tag{3}
```
there is a dissociated sublist of more than $`r/2`$ of these contrasts. Here dissociation means that a vanishing combination with coefficients in $`\{-1,0,1\}`$ must have all coefficients zero. Each selected contrast connects two ordinary binary options on its own set of sites. Choosing either option on each color independently gives a translate of its full Boolean cube in $`S`$, using the original $`m`$ positions. More than $`r/4`$ of the independent choices can each be made on at most $`4m/r`$ positions. For $`0<E<4`$, a single nonzero original entry already gives one independent choice.

For $`0\le\theta\le1`$ denote by $`U_\theta`$ the collision probability for two fair words obtained by keeping each bit of the first with probability $`1-\theta`$ and otherwise resampling it independently. For an endpoint fiber indicator $`f_z`$ and Boolean noise operator $`T_\rho`$ of correlation $`\rho`$, the noise semigroup, the Bonami–Beckner inequality and interpolation give
```math
 U_\theta=\sum_z\|T_{\sqrt{1-\theta}}f_z\|_2^2
 \le\sum_z\mu(z)^{2/(2-\theta)}
 \le u^{\theta/(2-\theta)}.                                    \tag{4}
```
The last inequality is Hölder applied between the first and second powers of $`\mu`$. At $`\theta=0`$ it reads $`1\le1`$. This estimate also appears in the erasure calculation for a slow prime multiplier and holds for any partition of the Boolean cube. [Bonami's hypercontractive inequality](https://doi.org/10.5802/aif.357) · [The erasure calculation](what-random-thinning-retains-at-one-slow-prime-multiplier.md)

Fix a signed relation candidate with $`s`$ nonzero coefficients. Average over both colors and fair words. Independently at each original position its contribution is zero if its color was omitted, and otherwise is a fair bit difference times $`a_j`$. The sign of the candidate leaves this symmetric law unchanged. Consequently the probability that the candidate vanishes is exactly $`U_{s/r}`$. For $`s\ge r/2`$ this is at most $`e^{-E/3}`$ by (4). There are at most $`3^r`$ candidates, giving (3).

On the event that every nonzero relation has support smaller than $`r/2`$, choose a maximal family of relations with pairwise disjoint supports. Their sum is a signed relation with support exactly their union, which therefore has size less than $`r/2`$ (the empty family uses no sites). The complement is dissociated by maximality. Since at most $`r/4`$ colors can have more than $`4m/r`$ original positions, deleting the large colors proves the size-controlled assertion. Converting back to ordinary words consists simply of fixing one option on the unused colors.

In particular the conclusion holds for the actual list $`a_j=x^{j-1}`$ at every prime and every multiplier at $`m=\lceil\log_2 p\rceil`$. It extracts a number of independent choices proportional to the observed collision entropy, also when that entropy is sublinear in $`m`$. A positive rate proportional to $`m`$ still requires an arithmetic lower bound or amplification beyond $`E`$.
