# Where the two original walks travel on a first-meeting bridge

Start two independent fair binary walks at zero in $`\mathbb F_p`$. Each step sends $`z`$ to $`xz+B`$, with $`x\ne0`$ and $`B\in\{0,1\}`$. Write $`W_t,W'_t`$ for their positions, $`u_n=\Pr(W_n=W'_n)`$ and $`f_n`$ for the probability that their first meeting after time zero occurs at $`n`$. A rare meeting can force both individual walks to spend their entire histories in small sets of residues. A stopping time gives a bound at every layer without paying a factor of $`n`$ in the error probability. [First meetings at the original logarithmic width](when-two-binary-affine-walks-first-meet-again.md#what-a-slow-bridge-contains-at-the-same-multiplier)

## Concentration of the original vertex labels

Let $`E`$ be any event contained in $`\{W_n=W'_n\}`$, including first meeting at $`n`$, and put $`a=\Pr(E)>0`$. For every $`0<\epsilon<1/2`$ there are deterministic subsets $`A_0,\ldots,A_n`$ such that

```math
 \max_t |A_t|\le\frac1{\epsilon a},\qquad
 \Pr\big(W_t,W'_t\in A_t\text{ for every }t\le n\mid E\big)
       \ge1-2\epsilon.                                                   \tag{1}
```

For $`t\le n`$ define $`h_t(z)=\Pr(x^{n-t}z+V_{n-t}=V'_n)`$ using fresh independent walks from zero. The sum of $`h_t(z)`$ over all $`z`$ equals one, since multiplication by $`x^{n-t}`$ permutes the residues. Take $`A_t=\{z:h_t(z)\ge\epsilon a\}`$. Reveal only the first walk up to its first exit from these sets. Conditional on that history, the probability of terminal equality is exactly $`h_t(W_t)<\epsilon a`$. Thus the unconditioned probability of exiting and satisfying $`E`$ is at most $`\epsilon a`$. The same argument revealing only the second walk proves (1).

The same bound applies when the binary digits are revealed in any prescribed order. For sites $`S\subseteq\{0,\ldots,n-1\}`$ let $`X_S=\sum_{i\in S} B_i x^i`$, and put $`h_S(z)=\Pr(z+X_{S^c}=W'_n)`$ using independent complementary digits. Again $`\sum_z h_S(z)=1`$. At a fixed set of sites the conditional atom at $`z`$ is at most $`\Pr(X_S=z)h_S(z)/a`$, so Cauchy–Schwarz gives

```math
 \sum_z \sqrt{\Pr(X_S=z\mid E)}\le a^{-1/2}.                            \tag{2}
```

This controls the Rényi entropy of order one half by $`-\ln a`$. Thresholding $`h_S`$ along the nested revealed subsets proves the simultaneous form (1) for their partial sums as well.

## A trap in the directed two-edge graph

Let $`P_A`$ be the binary transition matrix killed when the walk leaves a nonempty set $`A`$, and let $`M_n=\max_y\Pr(W_n=y)`$. If $`x^n\ne1`$, then at this same mark and width

```math
 -\ln M_n\le \inf_{A\ne\varnothing}
          \{\ln |A|-n\ln\rho(P_A)\}
          \le -2\ln M_n+\ln(4n+2).                                      \tag{3}
```

For the lower bound every entry of $`P_A^n`$ is at most $`M_n`$, giving $`\rho(P_A)^n\le |A|M_n`$. For the upper bound choose a peak endpoint $`y`$ and set $`c=y/(1-x^n)`$. Starting at $`c`$ makes each word with endpoint $`y`$ from zero a closed walk to $`c`$. At each strict intermediate time $`t`$ retain the states from which the chance of reaching $`c`$ at time $`n`$ is at least $`M_n/2`$. The column sum is one. Stopping at the first discarded state loses at most $`M_n/2`$ of the total mass. The retained paths lie in the union $`A`$ of the layers and $`\{c\}`$. Thus $`|A|\le1+2(n-1)/M_n`$ and $`(P_A^n)_{cc}\ge M_n/2`$. Concatenating closed paths gives $`\rho(P_A)^n\ge M_n/2`$, proving (3).

The construction can retain the first-meeting constraint. Fix a reference word for which the independent walk first meets that reference at $`n`$ with probability $`a_v\ge f_n>0`$. Such a reference exists by averaging. Recenter at $`c`$ using its endpoint as $`y`$. In the backward completion probabilities disallow a meeting with the reference at every strict intermediate time. Their column sums are at most one, so pruning below $`\epsilon a_v`$ retains at least $`(1-\epsilon)a_v 2^n`$ actual words, all in one strongly connected component containing $`c`$. Its size is at most $`1+(n-1)/(\epsilon a_v)`$ and its radius is at least $`((1-\epsilon)a_v)^{1/n}`$. If desired the entire reference loop may be included by adding at most $`n-1`$ vertices.

## The necessary size at base two

For the difference process at a single time $`t`$ the estimate in the opposite direction is
```math
 \Pr(W_t-W'_t=z\mid E)\le \frac{u_t u_{n-t}}{a}.                        \tag{4}
```
Indeed each unrestricted difference transition of length $`j`$ is at most $`u_j`$ by Cauchy–Schwarz on the two ordinary endpoint laws. The corresponding bound for a single original vertex is $`M_tM_{n-t}/a`$: the variable $`V'_n-V_{n-t}`$ in the first section has peak at most $`M_{n-t}`$.

Take $`x=2`$ and $`n=\lceil(2+\eta)\log_2p\rceil`$ for fixed $`\eta>0`$. Then $`f_n=(1+o(1))/(4p)`$. Consequently any set capturing a fixed positive fraction of the conditional midpoint positions of even one original walk needs $`\gg_\eta p`$ vertices, with the implicit constant also depending on that fraction. The same conclusion holds for the midpoint difference. This example tests the physical size bound at a fixed logarithmic aspect.

To compute $`f_n`$, put $`L=\lceil\log_2p\rceil`$. The ordinary word is uniform on the consecutive integers from zero through $`2^j-1`$ before reduction. Thus $`u_j=2^{-j}`$ for $`j<L`$, while for $`j\ge L`$ we have $`M_j\le p^{-1}+2^{-j}`$ and $`u_j=p^{-1}+O(p4^{-j})`$ by the two possible residue multiplicities. In formal power series write $`R(z)=\sum_{j\ge0}(u_j-2^{-j})z^j`$. Renewal gives
```math
 \sum_{j\ge1}f_j z^j=\frac z2+
            \frac{(1-z/2)^2R(z)}{1+(1-z/2)R(z)}.                       \tag{5}
```
Each coefficient of $`R`$ is $`O(1/p)`$ and its first $`L`$ coefficients vanish. At degree $`n=O_\eta(L)`$ the expansion in powers of $`R`$ uses only boundedly many terms; all terms of order at least two contribute $`O_\eta(n/p^2)`$ in total by convolution. The linear term is $`u_n-u_{n-1}+u_{n-2}/4=(1+o(1))/(4p)`$. Both halves now have ordinary peak and collision probability $`(1+o(1))/p`$. Substituting in (4) and its single-walk analogue bounds every conditional midpoint atom by $`(4+o(1))/p`$.
