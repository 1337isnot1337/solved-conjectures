# The doubling map counts the slow modes at moving roots of two

Let $`p`$ be an odd prime, $`n=\lceil\log_2p\rceil`$, and suppose $`x^a=b`$ or $`x^{-a}=b`$ in $`\mathbb F_p`$ with $`b\in\{-2,2\}`$ and $`1\le a\le n`$. For the additive Cayley graph with signed jumps $`\pm x^i`$, $`0\le i<n`$, let $`N_{p,x}(\eta)`$ count the **nonprincipal** characters whose eigenvalue for the nonlazy normalized Laplacian is at most $`\eta`$. On every sequence with $`p\to\infty`$ and $`a=o(n)`$, for each fixed $`0<\eta<1`$,

```math
       \ln\frac{N_{p,x}(\eta)}p
            =-n I_2(1-\eta)+O_\eta(a+\sqrt n).                          \qquad (1)
```

Here $`I_2`$ is the rate function for the cosine along the real doubling map with a uniform starting point. The constants are uniform in the prime, the root and the exponent. In particular the number of slow modes is $`p^{1-I_2(1-\eta)/\ln2+o(1)}`$. The real rate and its pressure are given in Theorem B and Proposition 3.4 of Aistleitner, Gantert, Kabluchko, Prochno and Ramanan. [Large deviation principles for lacunary sums](https://doi.org/10.1090/tran/8788)

## Coupling the phases

Use circular distance $`\|u-v\|_{\mathbb R/\mathbb Z}`$ and the associated Wasserstein distance $`W_1`$ on probability measures. One can couple a uniform $`h\in\mathbb F_p`$ to a uniform $`U\in\mathbb R/\mathbb Z`$ so that, almost surely,

```math
 W_1\!\left(\frac1n\sum_{i=0}^{n-1}\delta_{hx^i/p},
             \frac1n\sum_{i=0}^{n-1}\delta_{b^iU}\right)
                      \le \frac{C a}{n}                                 \qquad (2)
```

for an absolute $`C`$. This bounds the error simultaneously for every Lipschitz test function by its Lipschitz constant times $`Ca/n`$. For the cosine the reference sums at $`b=-2`$ and $`b=2`$ are identical, term by term. For arbitrary observables (2) uses the indicated signed map.

Suppose first that $`x^a=b`$. Let $`m_j`$ count the sites congruent to $`j`$ modulo $`a`$, $`0\le j<a`$, and put $`L=\mathrm{diag}(2^{j/a})`$. Let $`\Lambda=L\{v\in\mathbb Z^a:\sum_jv_j x^j=0\bmod p\}`$. The moving-radix slope estimate shows that $`p^{-1/a}\Lambda`$ is weakly stable, meaning that every nonzero sublattice has determinant at least one. The dual lattice is $`\Lambda^*=L^{-1}(\mathbb Z^a+p^{-1}(1,x,\ldots,x^{a-1})\mathbb Z)`$, using integer lifts in this formula. The dual of $`p^{1/a}\Lambda^*`$ is weakly stable, so Theorem 1.2 of Letwin, Reis and Rothvoss, applied to the Euclidean unit ball, bounds the Euclidean covering radius of $`\Lambda^*`$ by $`\sqrt{2e/\pi}\,p^{-1/a}\sqrt a`$. [The radix slope estimate (2)](binary-growth-at-moving-roots-of-two-in-a-prime-cycle.md#counting-and-covering-the-digit-box) · [The covering theorem](https://arxiv.org/html/2610.29238v2)

Start with independent uniform circle coordinates $`u_j`$. Round $`L^{-1}u`$ to its nearest point in $`\Lambda^*`$, modulo $`L^{-1}\mathbb Z^a`$. Ties have probability zero. The nearest-point rule commutes with translations by $`\Lambda^*`$, so its output is uniform on the $`p`$ lattice cosets, represented by a uniform $`h`$. For compatible real lifts write $`e=L^{-1}(u-(hx^j/p)_j)`$. The covering bound controls $`\|e\|_2`$. Since $`2^{m_j+j/a}<2^{1+n/a}`$, the total distance between matched phases over all lanes is bounded by

```math
 \sum_j\sum_{i=0}^{m_j-1}
       \|b^i(u_j-hx^j/p)\|_{\mathbb R/\mathbb Z}
    \le \sum_j (2^{m_j}-1)2^{j/a}|e_j|
    \le 2^{1+n/a}\sqrt a\,\|e\|_2
    \le 4\sqrt{2e/\pi}\,a .                                            \qquad (3)
```

For the last step, $`2^n<2p`$. To concatenate the continuous lanes, code a single uniform orbit of $`u\mapsto bu\bmod1`$ by its two inverse branches on $`[0,1]`$. Their images are the two half intervals, their contraction factors are $`1/2`$, and the branch labels of a uniform orbit are independent fair bits. Split its first $`n`$ labels into successive blocks of lengths $`m_j`$. Give each block an independent uniform terminal point and apply its inverse branches backward to obtain $`u_j`$. The $`u_j`$ are independent uniform points. After $`i`$ steps the corresponding phase in the original orbit and in the new lane shares $`m_j-i`$ inverse branches, so the distance is at most $`2^{i-m_j}`$. Summing these errors costs at most $`a`$. Combining this matching with (3) proves (2). If $`x^{-a}=b`$, reverse the original sites and replace $`h`$ by $`hx^{n-1}`$, which preserves its uniform law.

## From the pressure to counts

Write $`Z_m(U)=\sum_{i<m}\cos(2\pi 2^i U)`$ and $`A_m(t)=\ln\mathbb E e^{tZ_m}`$. The real pressure $`\Lambda_2(t)=\lim_m A_m(t)/m`$ is real analytic and convex, and $`I_2`$ is its Legendre transform. The real theorem starts its powers at $`2^1`$, which gives the same law by invariance of Haar measure. Concatenating two blocks by replacing only the terminal continuation of the first with an independent uniform point costs at most $`2\pi`$ in the cosine sum. Iterating and taking the pressure limit gives

```math
                |A_m(t)-m\Lambda_2(t)|\le 2\pi |t|
                    \quad(t\in\mathbb R).                                \qquad (4)
```

At zero $`\Lambda_2'(0)=0`$ by the mean-zero cosine and the analytic pressure formula. The cylinder $`0\le U<2^{-m}`$ has $`Z_m\ge m-2\pi`$, whence $`t-\ln2\le\Lambda_2(t)\le t`$ for $`t\ge0`$. Convexity therefore gives $`\Lambda_2'(t)\to1`$ as $`t\to\infty`$. Analyticity and nonlinearity exclude an interval of constant derivative. Every $`z\in(0,1)`$ is consequently $`\Lambda_2'(t_z)`$ at a unique positive $`t_z`$. The tilts are bounded on compact subintervals, on which $`I_2`$ is Lipschitz.

For clarity, uniformly for $`z`$ in such a compact subinterval,

```math
         \ln\Pr\{Z_n\ge nz\}=-n I_2(z)+O(\sqrt n).                       \qquad (5)
```

The upper bound follows from (4) at $`t_z`$. For the lower bound tilt Haar measure by $`e^{tZ_n-A_n(t)}`$. Applying (4) at $`t`$ and $`t\pm1/\sqrt n`$ and Taylor expanding $`\Lambda_2`$ on a compact neighborhood gives, under the tilted law, probability at least $`1/2`$ that $`|Z_n-n\Lambda_2'(t)|\le B\sqrt n`$, with $`B`$ uniform for these tilts. Indeed each tail is at most $`e^{-B+O(1)}`$. Choose $`t=t_{z+2B/\sqrt n}`$. On that event $`nz\le Z_n\le nz+3B\sqrt n`$, and reversing the tilt yields the lower bound using (4) and $`tz-\Lambda_2(t)\le I_2(z)`$.

A graph eigenvalue at $`h`$ equals one minus the empirical mean of the cosine. Equation (2) places its positive-tail probability between the two real probabilities in (5) at thresholds $`1-\eta\pm 2\pi Ca/n`$. Both stay in a compact subinterval of $`(0,1)`$ when $`a=o(n)`$, so the logarithmic error is $`O_\eta(a+\sqrt n)`$. Finally $`I_2(0)=0`$ and $`I_2(1)\le\ln2`$ by the cylinder bound (negative $`t`$ cannot increase the endpoint supremum). Convexity gives $`I_2(1-\eta)\le(1-\eta)\ln2<\ln2`$. The count including $`h=0`$ thus grows exponentially in $`n`$, and removing that one character proves (1).
