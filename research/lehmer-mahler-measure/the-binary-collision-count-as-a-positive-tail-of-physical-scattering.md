# The binary collision count as a positive tail of physical scattering

At an odd prime $`p`$, let $`B`$ be the transition matrix of the fair binary walk $`b\mapsto xb+d`$, with $`x\in\mathbb F_p^\times`$ and $`d\in\{0,1\}`$. Delete the physical vertex zero to obtain $`K`$. Let $`u_m`$ be the probability that two independent binary words of length $`m`$ agree at $`x`$. Complete $`B`$ to a unitary by adjoining its loss ports, and take the hole and all loss ports as external. Write the scattering matrix as $`S(z)=A+\sum_{j\ge1}S_j z^j`$ and let $`I_j=\mathop{\mathrm{Tr}}(S_j^*S_j)`$. Thus $`I_j`$ is the total outgoing intensity at time $`j`$ summed over individual unit input pulses at all ports. For every integer $`m\ge1`$,

```math
 (p-2m)u_m\ \le\ \sum_{j=m+1}^\infty(j-m)I_j
         =\mathop{\mathrm{Tr}}((K^m)^*K^m)\ \le\ (p-1)u_m.                 \tag{1}
```

In particular, for $`n=\lceil\log_2p\rceil`$ the positive scattering measurement divided by $`p`$ recovers $`u_n`$ with relative error at most $`2n/p`$. One can insert $`r^{j-m-1}`$ in the sum in (1) and let $`r\uparrow1`$ by monotone convergence. The collision law also equals the origin return of the walk with digit the *difference* of two fair bits. Formula (1) uses the physical scattering matrix of the walk with a single fair bit. [The two affine transitions and the closed binary Hilbert–Schmidt norm](isospectral-binary-affine-walks-with-different-logarithmic-growth.md)

## The intensity and the two paths

Put $`Y_t=\mathop{\mathrm{Tr}}((K^t)^*K^t)`$, with $`Y_0=p-1`$. In internal and external blocks write the unitary as $`\left(\begin{smallmatrix}K&C\\L&A\end{smallmatrix}\right)`$. Then $`S_{t+1}=LK^tC`$, $`CC^*=I-KK^*`$ and $`L^*L=I-K^*K`$. Multiplication and cyclicity of the trace give

```math
                         I_{t+1}=Y_t-2Y_{t+1}+Y_{t+2}.                    \tag{2}
```

Thus $`d_t=Y_t-Y_{t+1}`$ is nonnegative and decreasing. At fixed $`p`$ these sequences decay exponentially. Indeed the noiseless dilation permutes the characters, and the binary digit multiplies their Fourier coefficients by $`(1+e^{2\pi i h/p})/2`$. The norm of $`B`$ on the space perpendicular to constants is at most $`\cos(\pi/p)`$. A unit vector extended by zero at the hole has squared distance at least $`1/p`$ from the constants. Consequently $`\|K\|^2\le 1-p^{-1}\sin^2(\pi/p)<1`$. Summing the second differences in (2) with weights $`j-m`$ gives the equality in (1).

For the inequalities, sum over the starting state the probability that two independent binary paths meet at time $`m`$ and neither touches zero at times $`0,\ldots,m`$. This sum is $`Y_m`$. Fix a pair of digit words before choosing the common start. Their difference at time $`m`$ is independent of that start, so a colliding pair meets for all $`p`$ starts. At any time on either path, the state is an affine permutation of the start, hence excludes exactly one start by the hole condition. The two paths share the initial and final positions. Their combined list therefore excludes between one and $`2m`$ starts. Averaging over word pairs proves (1).

## A finite window at the first binary width

Let $`v_j=u_j-1/p`$. For integers $`k\ge2`$, put $`M=2kn`$ and define the finite observation

```math
                        W_{n,M}=1+\sum_{j=n+1}^M(j-n)I_j .              \tag{3}
```

The constant one restores the equilibrium contribution. At every multiplier,

```math
             |W_{n,M}-p u_n|\le 2n u_n+2M/p+2p v_{kn}.                  \tag{4}
```

For the lower bound $`Y_M\ge1-2M/p`$, use (1) and $`u_M\ge1/p`$ when $`2M\le p`$, and positivity otherwise. Also $`Y_{kn}\le1+pv_{kn}`$. Summing (2) through time $`M`$ gives $`W_{n,M}=1+Y_n-Y_M-(M-n)d_M`$. Monotonicity gives $`(M-n)d_M\le 2(Y_{kn}-Y_M)`$, as the difference on the right is the sum of $`kn`$ differences before time $`M`$, multiplied by two. These inequalities and (1) imply (4).

At all sufficiently large primes and all $`x`$ of order greater than $`\sqrt p`$, the centered return bound at multiples of $`n`$ gives absolute $`c,C>0`$ such that

```math
 \left|\frac{W_{n,2kn}}{p u_n}-1\right|
 \le\frac{(4k+2)n}{p}
       +C\exp\!\left(-\frac{c\sqrt k}{(\ln(2k))^{3/2}}\right).          \tag{5}
```

Indeed $`v_n\le u_n`$ and $`p u_n\ge1`$. Thus any prescribed relative error $`\epsilon>0`$ requires only $`O_\epsilon(\ln p)`$ time samples for large $`p`$, uniformly in the multiplier. Taking $`k\to\infty`$ with $`kn=o(p)`$ gives relative error tending to zero. At any fixed $`k`$ making the exponential term less than $`1/4`$, a fixed power saving on $`u_n`$ is equivalent to the corresponding fixed power saving on $`W_{n,2kn}/p`$. The comparison also retains its stated relative accuracy if $`u_n`$ approaches $`1/p`$. [The centered return bound, (1)](how-fast-centered-binary-returns-fall-at-multiples-of-the-original-width.md)

## Indistinguishable short echoes at the zero port

The zero port alone gives different data. Take Lehmer's Salem number $`\tau=1.1762808\ldots`$, its log measure $`H=\ln\tau`$, and a prime-field reduction $`x`$. Compare the ordinary binary walks at $`x`$ and $`x^2`$. Fix $`0<\epsilon<1`$ and put $`J=\lfloor(1-\epsilon)\ln p/(2H)\rfloor`$. For all sufficiently large such primes the two ordinary returns to zero at every $`j\le J`$ are both exactly $`2^{-j}`$. In particular their zero-port first-return probability is $`1/2`$ at time one and zero at times $`2,\ldots,J`$. If $`\mathop{\mathrm{ord}}_p(x)>2J`$, all their hard-hole spectral moments also agree through that horizon:

```math
                 \mathop{\mathrm{Tr}}(K_x^j)=\mathop{\mathrm{Tr}}(K_{x^2}^j)
                                    =1-2^{-j}\qquad(1\le j\le J).        \tag{6}
```

In contrast, $`E_n(x)=-\ln u_n(x)\le Hn+O(\ln n)`$ and $`E_n(x^2)>1.97Hn`$. High-order reductions occur on a positive proportion of primes in each sufficiently large dyadic interval. Since $`\ln2/(2H)>2`$, one can take $`J>2n`$. [Collision rates at the actual multipliers, (7)](what-a-short-relation-at-a-power-proves-at-the-original-multiplier.md#a-numerical-obstruction-at-high-multiplicative-order)

For any nonzero binary polynomial $`G`$ of width $`j`$, positivity at the real embedding gives $`G(\tau^a)\ne0`$ for $`a=1,2`$. Its algebraic norm has absolute value at most $`j^{10}\exp(ajH)<p`$ throughout this range for large $`p`$. Such a word cannot return to zero modulo $`p`$. The all-zero word is the only return, and it has already returned after one step. For either base $`w`$ and $`j\le J`$ under the order condition, every word's affine permutation has exactly one fixed point. Thus $`\mathop{\mathrm{Tr}}B_w^j=1`$. The cofactor identity $`\det(I-zK_w)/\det(I-zB_w)=((I-zB_w)^{-1})_{00}`$ and the ordinary returns just computed give (6) by taking formal logarithms. In the same unitary completion the elastic amplitude $`S_{00}(z)`$ is the first-return generating function divided by $`z`$. Since the total first-return mass after time one is at most $`1/2`$, throughout any passive disk $`|z|\le r<1`$ one has $`|S_{00}(z)-1/2|\le r^J/2`$ for each walk. The differing collision rates thus coexist with identical finite prefixes of both one-port echoes and hard-hole trace moments. Formula (3) distinguishes them using intensities across all ports.
