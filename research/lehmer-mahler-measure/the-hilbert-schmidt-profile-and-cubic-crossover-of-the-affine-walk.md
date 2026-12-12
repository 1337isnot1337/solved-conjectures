# The finite-time Hilbert–Schmidt profile of the affine walk

Let $`p`$ be a prime and $`x\ne0`$ in its prime field. At each step choose a fair bit $`e`$ and use $`z\mapsto xz+e`$ with probability $`(1+v)/2`$ or its inverse otherwise. Write $`P_v`$ for the full transition matrix, $`s=\mathop{\mathrm{arctanh}}|v|`$, $`C_t(v;z)`$ for the collision probability of two independent walks started at $`z`$, and

```math
 B_t(v)=\frac1p\|P_v^t\|_{\mathrm{HS}}^2=\frac1p\sum_z C_t(v;z).
```

Fix a nontorsion algebraic unit $`\alpha`$, with minimal polynomial $`F`$, degree $`d`$ and log Mahler measure $`H=\log M(F)>0`$. Let $`p`$ tend to infinity through primes at which $`F`$ has a root $`x`$, and put $`Q=\log p`$. All estimates below hold uniformly over these roots at every such prime.

**The weak-drift cubic profile.** Suppose $`tH^2/Q^3\to c>0`$ and $`sQ/H\to b\ge0`$. Define

```math
 K=\frac32(2\pi^2)^{1/3},\qquad
 J(c)=\min_{0\lt u\le1}\left(u+\frac{\pi^2c}{u^2}\right)
 =\begin{cases}Kc^{1/3},&c\le1/(2\pi^2),
 \\1+\pi^2c,&c\ge1/(2\pi^2).\end{cases}
```

The normalized trace above stationarity and the actual collisions at every starting vertex satisfy

```math
 \frac{-\log(B_t(v)-1/p)}{Q}\longrightarrow b^2c+J(c),\qquad
 \frac{-\log C_t(v;z)}{Q}\longrightarrow \min(1,b^2c+Kc^{1/3}).       \tag{1}
```

The second limit also holds for $`B_t(v)`$. At zero drift the collision exponent reaches one at $`c=4/(27\pi^2)`$. The stationary contribution remains exactly $`1/p`$, and the first limit continues to measure the excess after that point. The proof works at every fixed measure $`H>0`$. For a different regime, the final section gives the logarithmic-time profile at a fixed nonzero bias as $`H\to0`$.

## A finite comparison with the forward singular values

Let $`D_j=p^{-1}\|P_1^j\|_{\mathrm{HS}}^2`$, with $`D_0=1`$. This is the ordinary fair binary collision probability at width $`j`$. Let $`\pi_k`$ be the probability that after $`t`$ direction choices the forward count minus the backward count equals $`k`$. Write $`q`$ for the order of $`x`$, and let $`w`$ be the largest number of attainable heights in one residue class modulo $`q`$. At every multiplier,

```math
 B_t(v)-1/p\ \le\ w\sum_k\pi_k^2(D_{|k|}-1/p),\qquad
 w\le1+\lfloor 2t/q\rfloor .                                           \tag{2}
```

On a nonzero Fourier orbit let $`m_i=|1+\exp(2\pi i h x^i/p)|/2`$. A direction path from index $`i`$ to the integer lift $`i+k`$ must cross all intervening edges. Its coefficient modulus is at most the product of their $`m_j`$, including multiplicity on complete windings. That product is a singular value of the forward shift to power $`|k|`$. For negative $`k`$ the starting index is shifted by $`k`$. Different endpoint classes occupy distinct matrix diagonals. Cauchy–Schwarz on heights in the same class gives the factor $`w`$. Squaring and summing over nonzero inputs proves (2), with both stationary terms omitted before summing. This argument applies also to orders one and two.

## The symmetric trace on a fixed algebraic source

We give the estimates on Fourier orbits needed at the edge of the symmetric spectrum. The constants in this section may depend on $`F`$. Write $`S=P_0`$. For $`n=\lfloor uQ/H\rfloor`$, $`u>0`$ fixed, let $`N_n`$ count nonconstant eigenvalues of $`S`$ with absolute value at least $`\cos(\pi/(n+1))`$. Then

```math
 N_n\le C_F p e^{-nH},\qquad
 N_n\ge\exp(Q-nH-O_F(\log n))\quad(0\lt u\lt1).                            \tag{3}
```

In particular $`N_n=0`$ eventually for $`u>1`$. Here is a direct proof. On an arc of $`L`$ successive edges with $`m_i>1-\delta`$, choose a fixed $`\delta=\delta_F>0`$ so small that the centered representatives $`z_j`$ of the frequencies satisfy $`|z_j|<p/\|F\|_1`$. Every available marked recurrence with coefficients $`F`$ then holds exactly in the integers. Let $`T`$ be the integral matrix shifting the vector of $`d`$ consecutive entries left and appending the next entry of this monic recurrence. Set $`w_0=(z_0,\ldots,z_{d-1})/p`$ and write $`w_0=Va`$ in the Vandermonde eigenbasis with columns $`(1,\alpha_i,\ldots,\alpha_i^{d-1})^{\mathrm t}`$. The first and last $`d`$ entries give $`|a_i|\le C_F\min(1,|\alpha_i|^{-L})`$. These bounds hold with twice the constant for differences. For a nonzero difference of two starts, or for a nonzero start compared with zero, the integral columns $`p w_0,pTw_0,\ldots,pT^{d-1}w_0`$ reduce to a single line modulo $`p`$. Their determinant is divisible by $`p^{d-1}`$ and is nonzero because $`T`$ has irreducible characteristic polynomial over the rationals. Diagonalizing gives $`|\det V|^2\prod_i|a_i|\ge1/p`$. After scaling out the displayed bounds, distinct starts are separated in the maximum coordinate norm by at least $`c_F(e^{LH}/p)^{1/d}`$. Packing in real dimension $`d`$ bounds the number of nonzero starts by $`C_F p e^{-LH}`$ whenever there are any, and gives none for $`LH>Q+C_F`$. This proof includes arcs that wind around their orbit.

For the upper bound in (3), cut at edges with $`m_i\le1-\delta`$. For either sign of $`S`$, the contribution of an internal edge to the form of $`I\pm S`$ dominates half the squared difference of the two endpoint moduli. A cut edge contributes at least $`\delta/2`$ times the sum of their squared moduli. Impose zero at every start of $`L=n-2\lceil1/\delta\rceil-1`$ strong edges. The remaining intervals have at most $`L`$ free vertices. Edges leading to a prescribed zero pay the endpoint penalty too. Extend the endpoint moduli linearly to zero over $`a=\lceil1/\delta\rceil`$ edges on either side. The penalties pay the energy of both extensions. The Dirichlet path inequality bounds the form on an interval of $`j`$ vertices from below by $`1-\cos(\pi/(j-1+2a))`$ times the squared norm, strictly above the threshold. There is no entirely strong cycle, by the long-arc bound just proved. The codimension and min–max prove the upper bound for each sign.

For the lower bound choose $`L=n+2`$, $`\eta=n^{-2}`$, and the lattice $`\Lambda=\mathbb Z^d+\mathbb Z(1,x,\ldots,x^{d-1})/p`$ in the initial coordinate space, interpreting entries as integers. Its covolume is $`1/p`$. Take the symmetric body of real vectors $`Va`$ with conjugate complex coordinates and $`|a_i|\le(\eta/d)\min(1,|\alpha_i|^{-L})`$. Its volume is $`c_F\eta^d e^{-LH}`$, and the recurrence coordinates through time $`L-1`$ have absolute value at most $`\eta`$. A translate of half this body contains at least its volume times $`p/2^d`$ lattice points, by averaging on a fundamental domain. Subtract one such point from the others. The resulting points give distinct frequency classes, since differences in the original translate have first $`d`$ coordinates of modulus less than one. They yield at least $`c'_Fp\eta^d e^{-LH}-1`$ nonzero starts of good arcs. Also $`p\le|N(\alpha^q-1)|\le2^d e^{qH}`$, so $`q>n+4`$ eventually when $`u<1`$. Retain separated paths of $`n+2`$ vertices, losing a factor of at most $`2n+5`$ in their count. On each, a phase change and the first Dirichlet sine vector give Rayleigh quotient at least $`\cos(\pi\eta)\cos(\pi/(n+3))>\cos(\pi/(n+1))`$. Their supports are pairwise nonadjacent. This proves (3).

It follows that $`-\log(B_t(0)-1/p)/Q\to J(c)`$ under the time scaling of (1). Indeed the trace above stationarity is $`p^{-1}\sum_{\lambda\ne1}|\lambda|^{2t}`$. Above the cutoff at $`n\sim uQ/H`$ the lower count gives exponential cost at most $`u+\pi^2c/u^2`$ for each $`0<u<1`$. For the other direction partition $`[\epsilon,1+\epsilon]`$ into fixed mesh intervals $`[u,u']`$. Their contributions cost at least $`u+\pi^2c/(u')^2-o(1)`$ by (3). Eigenvalues below the first threshold cost at least $`\pi^2c/\epsilon^2-o(1)`$, and there are none beyond the last. Taking the mesh and then $`\epsilon`$ to zero proves the limit. Sampling $`u\uparrow1`$ accounts for the endpoint in $`J`$.

## Why a drift of order one over log p has an exact cost

For large $`p`$ each nonzero real-frequency block, up to a global sign and a unitary phase change, is $`(\cosh s)^{-1}J_s`$ with forward edge weights $`e^s m_i/2`$ and reverse edge weights $`e^{-s}m_i/2`$. Indeed the phase product is real; for even periods it is positive by pairing opposite frequencies, and for odd periods a global sign can remove a negative product. Write $`Z_t(s)=p^{-1}\sum_O\|J_s^t|_O\|_{\mathrm{HS}}^2`$ over nonzero orbits. It is even by transposition and log convex by Hölder: its path-pair expansion has positive coefficients multiplying $`e^{s(k+k')}`$. Thus $`Z_t(s)\ge Z_t(0)`$. [The finite Fourier block and the collision comparison (6)](the-eigenvalue-gap-and-finite-time-norm-of-the-biased-affine-walk.md#the-singular-values-that-detect-binary-growth)

Put $`L=\lceil 2Q/H\rceil`$. Every $`L`$ consecutive edges contain one with $`m_i\le1-\delta_F`$, by the recurrence proof above. Regard $`J_0`$ as a symmetric nearest-neighbor walk on the integers that survives each attempted crossing with probability $`m_i`$. Its probability of traversing any fixed slab of length $`2L`$ before being killed is at most $`C_F/L`$. To cross to the right, choose a weak edge $`\{a,a+1\}`$ in the first $`L`$ positions. Starting just to its right, the chance of hitting the far endpoint $`b`$ before $`a`$ for the ordinary walk is $`1/(b-a)`$. Each unsuccessful excursion followed by another attempt crosses the weak edge twice. Summing the resulting geometric series gives the upper bound $`1/[1+(b-a-1)(1-m_a^2)]`$. The leftward argument is identical. By the strong Markov property, a terminal displacement $`k`$ has surviving mass at most $`(C_F/L)^{\lfloor|k|/(2L)\rfloor}`$. Consequently for $`|s'|\le\log L/(4L)`$ every row sum of $`J_{s'}^t`$ is at most a fixed power of $`L`$, uniformly in the time and including all wraparounds. Squaring row sums gives $`Z_t(s')\le L^{O_F(1)}`$.

Take $`\theta=1/\sqrt{\log L}`$. The hypothesis on drift ensures $`|s|/\theta\le\log L/(4L)`$ eventually. Interpolation gives

```math
 Z_t(0)\le Z_t(s)\le Z_t(0)^{1-\theta}L^{O_F(\theta)}.
```

Since $`\log Z_t(0)=-QJ(c)+o(Q)`$, the same exponent holds for $`Z_t(s)`$. Restoring $`(\cosh s)^{-2t}`$ contributes $`b^2cQ+o(Q)`$. This proves the excess formula in (1). The full trace includes the stationary mass, and the collision from every start differs from its average by at most a factor of $`t+1`$: condition on the terminal height and sum its translated subprobabilities in squared norm. The factor costs $`o(Q)`$ here. Minimization of $`J`$ gives the stated expression.

## Fixed nonzero bias at every width

Let $`h_2=\inf_{j\ge1}-j^{-1}\log D_j^{\mathrm{nat}}`$ denote the order-two entropy rate of ordinary fair sums at $`\alpha`$; the native collision probabilities are supermultiplicative by independent agreement. Set

```math
 F_v(a)=2\log\frac{\cosh s}{\cosh((s-a/2)_+)}.
```

For fixed $`0<|v|<1`$, uniformly in all integer times $`t\ge0`$ and all starting states, the following inequalities hold as $`p\to\infty`$:

```math
 \min\{tF_v(h_2),\,Qh_2/H\}-o_{\alpha,v}(Q)
 \le-\log C_t(v;z)\le\min\{tF_v(H),Q\}+o_{\alpha,v}(Q).               \tag{4}
```

They also hold for $`B_t(v)`$. For each fixed bias, the common small-measure profile is therefore $`\min(tF_v(H)/Q,1)`$ up to an additive error tending uniformly to zero, first as $`p\to\infty`$ at the fixed source and then as $`H\to0`$. Indeed $`h_2/H\to1`$ by the native maximal-atom estimate; $`F_v`$ is increasing and concave with $`F_v(0)=0`$. [Native entropy deficit for independent fair digits (5)](total-variation-cutoff-at-degree-one-primes-of-a-fixed-algebraic-unit.md)

For the first inequality, all binary equalities transfer at widths up to $`R=\lfloor[Q-(d+2)\log Q]/H\rfloor`$ for large $`p`$. Every nonzero difference of width $`R`$ has absolute norm at most $`R^d e^{(R-1)H}<p`$. Condition on each walk's direction path of height range $`r`$. One independent fair bit from every crossed edge up to a consecutive length $`\min(r,R)`$ gives a translated and scaled ordinary binary law, even after complementing bits on backward crossings. Further convolution cannot increase its squared norm. Cauchy–Schwarz on two conditional laws bounds the collision by the square of the expected conditional norm. The range dominates the absolute terminal height $`|k|`$, so the square root of the collision is at most $`\mathbb E_v e^{-h_2|k|/2}+e^{-h_2R/2}`$. Changing to the centered direction law bounds the first term by $`2[\cosh((s-h_2/2)_+)/\cosh s]^t`$. This proves the claim uniformly in $`t`$.

For the opposite inequality it suffices to treat $`t\le Q/F_v(H)`$, in view of the stationary lower bound on collisions. Change the drift to mean $`\vartheta=\tanh((s-H/2)_+)`$ in the direction of the original bias and restrict all heights to within $`2\sqrt t`$ of their new means. Kolmogorov's inequality gives tilted probability at least $`3/4`$. The original mass on this event is at least
$`\exp[-tF_v(H)/2+\min(s,H/2)\vartheta t-O(H\sqrt t)]`$.
Choose a single terminal height retaining at least a $`1/(t+1)`$ fraction of this mass. All possible Laurent translations now lie in one fixed interval of exponents of length at most $`\vartheta t+4\sqrt t+2`$, with integer coefficients of total absolute value at most $`t`$. The starting term is common. After a monomial shift the embeddings lie in intervals or disks of radii at most $`t\max(1,|\alpha_i|^{\vartheta t+4\sqrt t+2})`$. Counting the fixed order lattice in this box bounds the number of translations by $`(C_\alpha(1+t))^d e^{H(\vartheta t+4\sqrt t+2)}`$. Reduction can only decrease the count. Cauchy–Schwarz proves (4), since $`(2\min(s,H/2)-H)\vartheta=0`$ and $`d\log(2+t)+H\sqrt t=o_{\alpha,v}(Q)`$ in this time range.
