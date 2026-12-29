# The central half can have more runs than the Mahler measure predicts

Let $`P(T)=T^8+T^7-T^5-T+1`$, put $`H=\ln M(P)`$, and fix any root $`x`$ of $`P`$ modulo an odd prime $`p`$. For a law $`\nu`$ on starting frequencies $`h\in\mathbb F_p`$ write

```math
 R_{\nu,m}(x)=\Pr_\nu\{\|hx^i/p\|_{\mathbb R/\mathbb Z}\le1/4
                         \text{ for all }0\le i\lt m\}.
```

This is the probability that the half-circle words of $`h`$ and $`2h`$ agree throughout, with the same sign convention at zero. For the uniform field start $`U`$ and $`n=\lceil\log_2 p\rceil`$, every sufficiently large reduction prime satisfies

```math
 -\ln R_{U,n}(x)\le n\left(H-\frac{\ln2}{129}\right)+O(1),
 \qquad
 \min\left\{\ln p,\ \inf_{Q(x)=0\bmod p}
       [n\ln M(Q)+(\deg Q)\ln2]\right\}=nH+8\ln2.                      \tag{1}
```

The infimum ranges over monic irreducible nontorsion unit polynomials. The difference in (1) grows linearly with the original width. Thus the variational count for agreement among many dilated words fails for the two words $`h,2h`$. For every fixed $`0<\gamma<1/2`$, a positive proportion of primes in every sufficiently large dyad has reduction roots of order greater than $`p^\gamma`$ to which (1) applies. [Narrow-arc variational count](recovering-a-common-integer-recurrence-from-one-narrow-orbit.md) · [The original half-circle test](how-one-half-circle-records-binary-power-sum-growth.md)

## Independent integer carries inside the central half

The polynomial $`P`$ is irreducible modulo two, hence over the rationals. It is nonreciprocal and noncyclotomic, so $`H>0`$. Four Graeffe root-squaring steps give a polynomial of squared coefficient two-norm $`1941688365<2^{32}`$. Its Mahler measure is $`M(P)^{16}`$ and is at most its coefficient two-norm by Jensen and Parseval. In particular $`H<\ln2`$.

Represent the inverse of $`P`$ modulo $`T^{129}-1`$ by a Laurent polynomial $`V`$ supported on $`[-64,64]`$. Its coefficient norms satisfy $`\|V\|_\infty\le247/1000`$ and $`\|PV-1\|_1\le2/1000`$. The following PARI/GP calculation verifies the bounds with rational arithmetic.

```gp
{
  my(P=x^8+x^7-x^5-x+1, G=P);
  if(!polisirreducible(Mod(1,2)*P), error("reducible modulo two"));
  for(i=1,4,
    my(A=sum(j=0,4,polcoef(G,2*j)*x^j), B=sum(j=0,3,polcoef(G,2*j+1)*x^j));
    G=A^2-x*B^2);
  if(sum(j=0,8,polcoef(G,j)^2)!=1941688365, error("Graeffe norm"));
  my(W=lift(1/Mod(P,x^129-1)));
  my(Vshift=sum(j=-64,64,polcoef(W,j%129)*x^(j+64)));
  if(vecmax(apply(abs,Vec(Vshift)))>247/1000, error("inverse norm"));
  if(vecsum(apply(abs,Vec(P*Vshift-x^64)))>2/1000, error("residual norm"));
}
```

At each multiple of 129 in $`[0,m-9]`$ freely choose an integer $`b_i\in\{0,1\}`$ and set every other $`b_i`$ to zero, including outside the window. There is a real bilateral sequence $`v`$ with

```math
            \sum_{j=0}^8P_jv_{i+j}=b_i,\qquad
            \sup_i|v_i|\le\frac{247}{998}\lt0.248,                     \tag{2}
```

where $`P_j`$ is the coefficient of $`T^j`$. Convolve the reversed carry sequence $`(b_{-i})`$ with $`V`$. The translated supports of $`V`$ are disjoint, so the supremum is at most $`247/1000`$. Convolve the result with the inverse of $`1+(PV-1)`$ in the algebra of absolutely summable sequences. The Neumann series increases the supremum by a factor at most $`1/(1-2/1000)`$. Reversing time gives (2). There are $`2^{m/129+O(1)}`$ different interior carry strings.

## Finding the same carries modulo each prime

Here $`d=8`$, $`\alpha`$ is a root of $`P`$, $`O=\mathbb Z[\alpha]`$, and $`I`$ is the kernel of evaluation $`O\to\mathbb F_p`$ at $`x`$. Write $`I^\vee`$ for its trace-dual lattice. The first $`d`$ traces $`(\mathop{\mathrm{Tr}}(\xi\alpha^i))_{0\le i<d}`$ for $`\xi\in I^\vee`$ form exactly the lattice $`\mathbb Z^d+p^{-1}(1,x,\ldots,x^{d-1})\mathbb Z`$, using integer representatives. This is the ordinary dual of the index-$`p`$ congruence kernel in the power basis.

Scale each archimedean coordinate $`\sigma\xi`$ by $`\max(1,|\sigma\alpha|)^{m-1}`$, using one complex plane per conjugate pair. The scaled lattice has covolume $`\asymp_P e^{mH}/p`$. Its nonzero vectors have norm $`\gg_P(e^{mH}/p)^{1/d}`$. Indeed $`\xi I\subset O^\vee=P'(\alpha)^{-1}O`$ as $`I`$ is an ideal. Thus $`P'(\alpha)\xi I\subset O`$, and comparison of covolumes gives $`|N(P'(\alpha)\xi)|\ge1/p`$. Multiplying the archimedean coordinates by their scales proves the norm bound. Minkowski's second theorem gives $`d`$ independent vectors of length $`O_P((e^{mH}/p)^{1/d})`$. Their parallelepiped bounds the covering radius of the full lattice by the same order. When $`e^{mH}/p\to0`$, every translate of any fixed positive-radius ball therefore contains $`\gg_P p e^{-mH}`$ points, with the constant depending also on the chosen radius. The Voronoi cells centered in the ball cover its concentric half-ball once the covering radius is sufficiently small.

The first $`d`$ entries in (2) can be realized as the traces of a vector in the real Minkowski space, by invertibility of the Vandermonde matrix. In scaled coordinates take a fixed ball about the corresponding scaled vector. Choose its radius so that any perturbation in this ball adds a homogeneous trace sequence of magnitude at most $`1/4000`$ at every site through $`m-1`$, by the triangle inequality over the $`d`$ embeddings. Each lattice point in the translated ball gives a modular seed. Extend its first entries by the **inhomogeneous** recurrence with the chosen carries $`b_i`$. The difference from $`v`$ is homogeneous, so all entries have magnitude below $`0.248+1/4000`$. Modulo one they equal $`hx^i/p`$ because $`P`$ is monic, $`P(x)=0`$ and the carries are integers. Different lattice points in the ball give distinct seeds: if the first $`d`$ traces differed by integers, their pairwise differences, of magnitude below one, would vanish. Finally, the centered sequence of a seed determines every interior carry. The sets of starts obtained from different carry strings are disjoint.

At $`m=n`$ we have $`e^{mH}/p\to0`$ since $`H<\ln2`$. Each string supplies $`\gg_P p e^{-nH}`$ starts. Adding them proves the first inequality in (1).

## Excluding competing marked polynomials

In fact for any fixed $`c>0`$ and $`m\sim c\ln p`$, every marked candidate of cost $`m\ln M(Q)+(\deg Q)\ln2\le\ln p`$ at all sufficiently large reductions must equal $`P`$. Suppose there is a sequence of other candidates. Their log measures are bounded and $`D=\deg Q\le\ln p/\ln2`$. Bounded degrees give only finitely many polynomials since $`\|Q\|_1\le2^D M(Q)`$. Each nonzero resultant with $`P`$ has finitely many prime divisors.

Along unbounded degrees pass to $`D\to\infty`$. A root of $`Q`$ has absolute logarithmic height $`\ln M(Q)/D\to0`$, and its conjugates equidistribute on the unit circle by Bilu's theorem. The function $`\ln|P(z)|-8\ln^+|z|`$ is bounded above and upper semicontinuous on the Riemann sphere, taking value zero at infinity. Its circle integral is $`H`$. Since $`Q`$ is monic, summing $`\ln^+|z|`$ over its roots costs $`\ln M(Q)=O(1)`$. Upper semicontinuity under weak convergence gives

```math
 \limsup_{D\to\infty}\frac1D\ln|\mathop{\mathrm{Res}}(P,Q)|\le H\lt\ln2 .
```

This contradicts divisibility by $`p`$, since $`D\le\ln p/\ln2`$. At the original width $`P`$ meets the budget for all sufficiently large $`p`$. For the high-order assertion take primes that split completely in its splitting field. In $`X<p\le2X`$ a root of order at most $`(2X)^\gamma`$ forces $`p`$ to divide one of the nonzero norms $`N(\alpha^j-1)`$ with $`j\le(2X)^\gamma`$. Their total log size is $`O_P(X^{2\gamma})`$. Deleting these primes preserves the positive dyadic proportion given by Chebotarev. [Bilu, Theorem 1.1](https://people.math.harvard.edu/~demarco/Math295/Bilu_equidistribution.pdf#page=2) · [Degree-one reductions and the order sieve](https://arxiv.org/pdf/1810.13363#page=4)

## A prescribed orbit on a shorter window

Suppose every nonconstant additive Fourier coefficient of $`\nu`$ is $`O(p^{-\eta})`$ for some fixed $`0<\eta\le1`$. At $`m=\lfloor c\ln p\rfloor`$ for fixed $`c>0`$ with $`cH<\eta`$ we have uniformly

```math
                  R_{\nu,m}(x)\gg p^{-c(H-\ln2/129)} .                  \tag{3}
```

Choose one modular representative $`h_b`$ in the ball for each carry string as above, and let $`A`$ consist of the homogeneous starts whose centered phases remain of magnitude at most $`1/8000`$ and obey the exact $`P`$-recurrence. The scaled ball about zero gives $`|A|/p\gg_P e^{-mH}`$. Every point of $`h_b+A-A`$ has the same carries as $`h_b`$ and stays strictly within the central half, by the margin in (2). The function $`g_b(h)=|A\cap(A+h-h_b)|/|A|`$ is supported there and takes values in $`[0,1]`$. Its constant coefficient is $`|A|/p`$ and its normalized Fourier coefficient one-norm is one, by autocorrelation and translation. Hence $`\mathbb E_\nu g_b\ge |A|/p-O(p^{-\eta})\gg_P e^{-mH}`$. The supports for different strings are disjoint. Adding yields (3).

For a mark of order at least $`p^\gamma`$, the requisite bias holds with some $`\eta(\gamma)>0`$ for the uniform start on each specified multiplicative coset and on every segment of at least $`p^\gamma`$ distinct consecutive powers there. Formula (3) applies to each such orbit or segment when $`cH<\eta(\gamma)`$. The original-width result (1) concerns the uniform start on the entire field. The available orbit bias exponent need not exceed $`H/\ln2`$ there. [Bourgain, Theorem 3.2](https://www.numdam.org/item/10.1016/j.crma.2004.06.013.pdf#page=5)

## A neutral conjugate bounds the number of independent carry blocks

Let $`P(T)=\sum_{j=0}^d P_jT^j`$ be the monic irreducible polynomial of a nontorsion algebraic unit with a conjugate on the unit circle. This includes Salem numbers. Call an integer carry word $`b`$ of length $`m`$ admissible if real phases $`v_0,\ldots,v_{m+d-1}`$ in $`[-1/4,1/4]`$ satisfy $`b_i=P(S)v_i=\sum_{j=0}^d P_jv_{i+j}`$ at every $`0\le i\lt m`$. Fix distinct blocks $`C_0,C_1`$ of length $`L`$. Put $`P^*(T)=T^d P(T^{-1})`$ and $`D(T)=\sum_{i=0}^{L-1}(C_{1,i}-C_{0,i})T^i`$. If all $`2^J`$ concatenations of $`J`$ such blocks are admissible, then

```math
 J\le d\quad\text{if }P^*\mid D,\qquad
 J\ll_P (C_P L)^{d-1}M(P)^{L-1}\quad\text{otherwise}.                  \tag{4}
```

This applies to finite phase windows and to blocks padded with a fixed quiet interval.

Take a unit-modulus root $`z`$ of $`P^*`$. Any admissible word satisfies $`|\sum_{i=0}^{m-1}b_i z^i|\le\frac12\sum_{j=0}^d j|P_j|`$. Indeed, shifting the summation by $`j`$ changes at most $`2j`$ endpoint terms of magnitude at most $`1/4`$, and the interior sum has coefficient $`P(z^{-1})=0`$. For two block schedules the difference of these sums is $`D(z)\sum_{j=0}^{J-1}(\epsilon_j-\epsilon'_j)z^{Lj}`$. Averaging the sum of absolute projections of the $`J`$ unit vectors onto a uniformly chosen direction gives $`2J/\pi`$. Choose a direction attaining at least its mean, then opposite bits selecting the sign of each projection. Thus $`(2J/\pi)|D(z)|\le\sum_{j=0}^d j|P_j|`$. If $`P^*\nmid D`$, the norm of $`D(z)`$ is a nonzero integer. Each block is admissible, so the coefficients of $`D`$ have magnitude at most $`\|P\|_1/2`$. At every conjugate $`w`$ we obtain $`|D(w)|\le C_P L\max(1,|w|)^{L-1}`$. Multiplying over the other $`d-1`$ conjugates gives $`|D(z)|\ge(C_P L)^{1-d}M(P)^{1-L}`$, since $`M(P^*)=M(P)`$.

If $`P^*\mid D`$, let $`A(T)=T^dD(T)/P^*(T)`$. The leading coefficient of $`P^*`$ is a unit, so $`A`$ has integer coefficients supported in $`[d,L-1]`$. Its coefficient sequence satisfies $`P(S)A=D`$ because the shift multiplies its Laurent polynomial by $`T^{-1}`$. Fix a phase realization $`w`$ for $`J`$ copies of $`C_0`$. Every other realized schedule has phases of the form $`v=w+u+\sum_{j=0}^{J-1}\epsilon_j S^{-jL}A`$, where $`u`$ solves the homogeneous recurrence throughout the observed window. These solutions form a real space of dimension $`d`$ since the first $`d`$ entries determine all the rest. Fix $`s`$ with $`a=A_s\ne0`$. The translates of $`A`$ are disjoint and every site $`s+jL`$ lies in the phase window. At that site $`w_{s+jL}+u_{s+jL}`$ lies within $`1/4`$ of $`-\epsilon_j a`$. The threshold $`-a/2`$ strictly separates the two intervals even at their endpoints, since $`|a|\ge1`$. Thus the realized schedules occupy distinct regions of an arrangement of $`J`$ affine hyperplanes in dimension $`d`$. There are at most $`\sum_{i=0}^d\binom Ji`$ regions, by induction on the hyperplanes, counting the new regions on the last hyperplane. For $`J>d`$ this is strictly less than $`2^J`$.

**Every sofic subshift of admissible bi-infinite carry words has zero topological entropy.** A finite labeled graph of positive label entropy has a strongly connected component of positive label entropy, since each path crosses between components only a bounded number of times. Inside that component some two equal-length paths with the same endpoints have distinct label words. Appending a common return path gives two distinct equal-length loop labels at one vertex, allowing every concatenation in contradiction to (4). The entropy of the entire admissible language remains a separate question. For a single pulse whose phases tend to zero at both ends, triviality already follows from the homoclinic theorem for the companion toral automorphism. [Lind and Schmidt, Example 3.4](https://sites.math.washington.edu/~lind/Papers/HomoclinicPoints.pdf#page=6)

There is also a finite-size consequence for a right-resolving presentation, in which outgoing edges from the same state have distinct labels. Suppose it has $`s`$ states, a positive-entropy component, and every path of length at most $`m`$ has admissible carry labels. Inside that component, close two distinct outgoing edges at one branching state by shortest return paths. The resulting loops $`U,V`$ each have length at most $`s`$. The loops $`UV,VU`$ have distinct initial labels and the same length $`L\le 2s`$. Apply (4) to $`J=\lfloor m/L\rfloor`$ whenever $`J\ge1`$. This gives $`m\ll_P (1+s)^d M(P)^{2s}`$, so such a presentation requires at least $`c_P\ln m`$ states for large $`m`$. This counts states of the auxiliary graph presenting carry words. The affine Schreier graph acts on residues.
