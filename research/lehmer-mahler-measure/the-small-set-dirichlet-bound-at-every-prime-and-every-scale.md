# The small-set Dirichlet bound at every prime and every scale

On $`\mathbb F_p`$ give the two permutations $`g_0(z)=xz`$ and $`g_1(z)=xz+1`$ weight one half each, with $`x\ne0`$. Use counting measure, write $`U_g f=f\circ g^{-1}`$, and put

```math
 \Lambda_{p,x}(k)=
 \inf_{\|f\|_2=1,\ |\mathrm{supp}(f)|\le k}
 \tfrac14\sum_{i=0}^1\|U_{g_i}f-f\|_2^2,\qquad
 F(u)=\left(\frac{\ln(e^e+u)}{\ln\ln(e^e+u)}\right)^3.
```

Let $`q`$ be the multiplicative order of $`x`$ and $`\varphi`$ Euler's totient. For every $`\kappa>0`$ there is a constant $`c_\kappa>0`$ such that at **every prime**, for every $`1\le k\le p/2`$ with $`\varphi(q)\ge\kappa\ln(2k)`$,

```math
             \Lambda_{p,x}(k)\ge
             \frac{c_\kappa}{[\ln(2k)F(\ln(2k))]^2}.                 \qquad (1)
```

The last section gives the same bound, with an absolute constant, whenever $`q\ge\log_2 p`$. In particular the estimate holds simultaneously at every such size for the high-order multipliers $`q\ge (\log_2p)\log_2\log_2\log_2p`$ at all sufficiently large primes. Indeed $`\varphi(q)\gg q/\ln\ln(3q)`$ and the latter function is eventually increasing. The loss in (1) depends on the size of the support. The proof also identifies an individual algebraic factor whenever a test at a specified physical scale fails. [Two-edge graph and the fixed-source asymptotic](the-small-set-dirichlet-eigenvalue-of-the-two-edge-affine-graph.md)

## An inverse bound at a specified path length

Write $`K=(1-e^{-1/(2e)})^{-1}`$. Choose $`w>\ln K`$, and set

```math
 U=\ln(8e^{\pi/4}k),\qquad D=\left\lfloor\frac{U}{w-\ln K}\right\rfloor,
 \qquad a_w=\frac1{64(1+e^{2w})}.
```

Suppose $`1\le k\le p/2`$ and the integer $`T\ge2D+1`$ satisfies $`\Lambda_{p,x}(k)<a_w/T^2`$. Then a primitive irreducible $`Q\in\mathbb Z[X]`$ has $`Q(x)=0\bmod p`$ and

```math
        1\le d=\deg Q\le D,\qquad
        (T-2D)\ln M(Q)+(w-\ln K)d\le U.                            \qquad (2)
```

Here $`M(Q)`$ is the absolute leading coefficient times the product of $`\max(1,|\alpha|)`$ over the roots with multiplicity. If $`D<\varphi(q)`$ the factor is noncyclotomic. If also $`U<(T-2D)\ln 2`$ it is the minimal polynomial of an algebraic unit up to sign.

To count the relevant frequencies, write $`\|u\|_{\mathbb R/\mathbb Z}`$ for distance to the nearest integer. Let $`R`$ count the nonzero $`h`$ with $`\|hx^i/p\|_{\mathbb R/\mathbb Z}\le e^{-w}/(2\sqrt T)`$ for $`0\le i<T`$. In the unitary Fourier basis the edge from $`h`$ to $`hx`$ has weight of modulus $`v(h)/2`$, where $`v(h)=|\cos(\pi h/p)|`$. Call it strong if it passes the displayed one-site test. At endpoint moduli $`a,b`$ the energy pays at least $`(a-b)^2/2`$ on a strong edge and at least $`\delta(a^2+b^2)/2`$ on each other edge, with $`\delta=e^{-2w}/(2T)`$ by $`1-\cos(\pi u)\ge2u^2`$ for $`|u|\le1/2`$. These statements count edge labels with their multiplicities, including cycles of length one or two.

Cut the nonzero cycles at the weak edges. A path with $`s>2T`$ vertices supplies $`s-T>s/2`$ starts counted by $`R`$, and in an entirely strong cycle every vertex is a start even if the test wraps around. The zero frequency and all these long paths and cycles carry squared Fourier mass at most $`k(1+2R)/p`$ for a unit vector supported on $`k`$ points. On a remaining path with moduli $`a_1,\ldots,a_s`$, telescoping and Cauchy–Schwarz give

```math
 \sum_{i=1}^s a_i^2\le 2s a_1^2+2s^2\sum_{i\lt s}(a_{i+1}-a_i)^2.
```

The square sum is at most $`(4s/\delta+4s^2)`$ times the energy allocated to that path, using the weak-edge penalty at its first vertex. If $`R\le p/(8k)`$ the remaining mass is at least one quarter, giving $`\Lambda_{p,x}(k)\ge a_w/T^2`$ since $`s\le2T`$. Thus failure forces $`R>p/(8k)`$.

## Counting short vectors at each prefix

For $`1\le j\le T`$ let $`L_j\subset\mathbb Z^j`$ be the index-$`p`$ lattice of polynomials of degree below $`j`$ vanishing at $`x`$ modulo $`p`$. In its canonical Euclidean lattice filtration let $`V_j`$ be the subspace through the last logarithmic slope at most $`w`$, including zero when all slopes exceed $`w`$. Set $`c_j=j-\dim V_j`$, $`d_j=\det(L_j\cap V_j)`$, and let $`\Gamma_j`$ be the orthogonal projection of $`L_j`$ to $`V_j^\perp`$, of determinant $`p/d_j`$. The determinant in dimension zero is one. The filtration makes $`e^w(L_j\cap V_j)^*`$ and $`e^{-w}\Gamma_j`$ weakly stable in their spans, meaning that every sublattice has determinant at least one. In the high quotient the lower bound before scaling is strict at positive rank. [Canonical filtration, pp. 1–2](https://arxiv.org/pdf/2610.29238#page=2)

For a counted start the centered vector representing $`(hx^i/p)_{0\le i<j}`$ belongs to $`L_j^*`$ and has norm at most $`e^{-w}/2`$. Its orthogonal projection to $`V_j`$ belongs to $`(L_j\cap V_j)^*`$, where a nonzero vector has norm at least $`e^{-w}`$. Hence it belongs to $`L_j^*\cap V_j^\perp=\Gamma_j^*`$. The first coordinate distinguishes all starts. In particular $`R>0`$ forces $`c_j>0`$ for every prefix. For $`\rho_s(B)=\sum_{v\in B}e^{-\pi\|v\|_2^2/s^2}`$ the fixed-scale Gaussian bound on a weakly stable rank-$`c`$ lattice is $`\rho_1(B)\le K^c`$. Counting these vectors and applying Poisson summation gives [Letwin, Reis and Rothvoss, Corollary 4.4, equation (4.6)](https://arxiv.org/pdf/2610.29238#page=19)

```math
 R\le e^{\pi/4}\rho_{e^{-w}}(\Gamma_j^*)
   =e^{\pi/4} e^{-wc_j}(p/d_j)\rho_{e^w}(\Gamma_j)
   \le e^{\pi/4}p\,(Ke^{-w})^{c_j}/d_j.                              \qquad (3)
```

The low lattice is integral, so $`d_j\ge1`$. Combining (3) with $`R>p/(8k)`$ gives $`1\le c_j\le D`$ at **every** prefix. In particular $`D\ge1`$. Both isometric padding maps $`f\mapsto f`$ and $`f\mapsto Xf`$ send $`V_j`$ into $`V_{j+1}`$. Indeed a positive-rank projection of the low lattice into the next high quotient would have determinant greater than $`e^{w l}`$ at its rank $`l`$. The source modulo the primitive kernel has determinant at most $`e^{w l}`$ by the low dual bound, and the projection contracts volumes. For $`j>D`$ the space $`V_j`$ is nonzero and $`\dim(V_j+XV_j)\ge\dim V_j+1`$ by the largest degree. Thus $`c_j`$ is nonincreasing from $`D+1`$ on. There are at least $`D+1`$ entries through $`T`$, so some adjacent entries agree. At the last such pair $`j,j+1`$ write $`c=c_j=c_{j+1}`$. Each later step is a strict drop, giving $`T-j\le c`$.

Here $`\dim(V_j+XV_j)=\dim V_j+1`$. This forces $`V_j=P\mathbb Q[X]_{<j-c}`$ on rational points, for a primitive integral polynomial $`P`$ of degree at most $`c`$. Indeed the subspace of $`f\in V_j`$ with $`Xf\in V_j`$ has codimension one, and it and its shift span $`V_j`$ when its dimension is positive. Induct from dimension one. Every integral point of $`V_j`$ evaluates to zero modulo $`p`$, since otherwise the low lattice has index $`p`$ in the integral saturation and hence determinant at least $`p`$, contradicting $`\det\Gamma_j>1`$. Therefore $`P(x)=0`$ modulo $`p`$. By Gauss's lemma the integral shifts $`X^iP`$, $`0\le i<j-c`$, form a basis of the low lattice. Its determinant is at least $`M(P)^{j-c}`$. Reflect the factors $`X-\alpha`$ for $`|\alpha|<1`$ to $`1-\overline\alpha X`$. This retains the shift Gram matrix by Parseval, and its first square coefficient minor is triangular with diagonal of modulus $`M(P)`$. Cauchy–Binet gives the estimate.

Take an irreducible factor $`Q`$ of $`P`$ vanishing at $`x`$ modulo $`p`$. It has nonzero constant term since $`x\ne0`$ and it is not $`X`$. Using $`j-c\ge T-2D`$ and $`\ln M(Q)\le\ln M(P)`$ in (3) proves (2). If $`Q`$ were cyclotomic, its root order in characteristic zero would be a multiple of $`q`$ and its degree at least $`\varphi(q)`$. An integral polynomial of measure below two with nonzero constant term has unit leading and constant coefficients.

## The bound in terms of support size

Let $`m=\ln(2k)`$ and take $`w=\ln K+6+6/\kappa`$. Then $`U<5m`$, so $`D<m`$ and $`D<\kappa m\le\varphi(q)`$. Dobrowolski's theorem, with the finitely many bounded degrees covered by the elementary finiteness of integral polynomials of bounded degree and measure, gives an absolute $`c_0>0`$ with $`\ln M(Q)\ge c_0/F(d)`$ for every noncyclotomic irreducible with nonzero constant term. This includes nonunits since their measure is at least two. Taking $`T=\lceil 2D+1+2U F(m)/c_0\rceil`$ makes (2) impossible because $`F`$ is nondecreasing. Thus $`\Lambda_{p,x}(k)\ge a_w/T^2`$, proving (1), including bounded $`k`$. [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401)

There is also a fixed-constant inverse. Under the same order hypothesis, at any $`T\ge2D+1`$ where the test fails, (2) retains a marked algebraic factor at the physical scale $`T`$. In particular, along any sequence with $`m^2\Lambda_{p,x}(k)\to0`$ one can take $`T/m\to\infty`$ and $`T^2\Lambda_{p,x}(k)<a_w`$. The resulting nontorsion units have degree $`O_\kappa(m)`$ and log Mahler measure tending to zero. Conversely, reductions of a fixed nontorsion unit of log measure $`H`$ have $`(\ln k)^2\Lambda_{p,x}(k)\to\pi^2H^2/2`$ whenever $`k\to\infty`$ and $`k/p\to0`$. The two statements identify the all-prime uniform positive constant with the Mahler gap; for the converse one may take split primes and discard the density-zero set at which the fixed root has order at most $`(\log_2p)^2`$. [Fixed-source limit and prime choice](the-small-set-dirichlet-eigenvalue-of-the-two-edge-affine-graph.md)

## Using a complete multiplicative period

For every fixed $`\epsilon>0`$, (1) also holds with a constant depending only on $`\epsilon`$ whenever

```math
         q\ge (2e^\gamma/3+\epsilon)\ln(2k),                         \qquad (4)
```

where $`\gamma`$ is Euler's constant. In particular $`q\ge\log_2 p`$ suffices for all $`k\le p/2`$ since $`2e^\gamma/3<1/\ln2`$. The inverse assertion about noncyclotomic factors still uses the totient condition stated after (2).

Here is a bound for the number $`R`$ of strong starts whenever $`q\le T`$. Set $`d=\varphi(q)`$ and $`u=e^{-w}/(2\sqrt T)`$, and let $`\zeta`$ be a primitive complex $`q`$th root of unity. For each start $`h`$ let $`z_i(h)`$ be the signed representative of $`hx^i`$ in $`[-p/2,p/2]`$. Form the vector of all $`d`$ conjugates of $`Z_h=\sum_{i<q}z_i(h)\zeta^i`$, and include the vector at $`h=0`$. These vectors lie in a real space of dimension $`d`$ because coordinates at conjugate embeddings are conjugate. Parseval for the full $`q`$-point Fourier transform bounds their Euclidean norms by $`qpu`$.

The $`d`$ primes above $`p`$ in the cyclotomic field have distinct residue maps sending $`\zeta`$ to the primitive $`q`$th roots in $`\mathbb F_p`$, since $`q\mid p-1`$. For distinct starts $`h,h'`$, the difference $`Z_h-Z_{h'}`$ vanishes at all these maps except $`\zeta\mapsto x^{-1}`$, where its residue is $`q(h-h')\ne0`$. Thus its absolute norm is a positive multiple of $`p^{d-1}`$. The arithmetic-geometric mean inequality gives Euclidean separation at least $`s=\sqrt d\,p^{1-1/d}`$, including separation from zero. If $`R>0`$ then $`qpu\ge s`$. Packing disjoint balls of radius $`s/2`$ in the enlarged ball gives

```math
      R+1\le(1+2qpu/s)^d\le(3qpu/s)^d
                  =p\left(\frac{3q e^{-w}}{2\sqrt{Td}}\right)^d.     \qquad (5)
```

Take $`m=\ln(2k)\to\infty`$. If $`q\ge m\ln\ln m`$, then $`\varphi(q)\gg m`$ and (1) applies directly. In the remaining range of (4), fix $`w=1+\ln K`$ and $`T=\lceil mF(m)\rceil`$, so $`q\le T`$. Uniformly there, $`\ln\ln q=(1+o(1))\ln\ln m`$ and $`d\ge(e^{-\gamma}-o(1))q/\ln\ln m`$. Consequently $`\ln(Td/q^2)\ge 3\ln\ln m-O(\ln\ln\ln m)`$. For $`R>0`$, (5) implies

```math
   \ln(p/R)\ge (3/2-o(1))d\ln\ln m
              \ge (3e^{-\gamma}/2-o(1))q>m+\ln4.
```

This gives $`R\le p/(8k)`$, so the short-path estimate proves (4). Bounded $`m`$ is covered by (1) since $`\varphi(q)\ge1`$. [Rosser and Schoenfeld, Theorem 15](https://projecteuclid.org/journals/illinois-journal-of-mathematics/volume-6/issue-1/Approximate-formulas-for-some-functions-of-prime-numbers/10.1215/ijm/1255631807)
