# Finite abelian groups and the Schur growth rate

Let $s(G)$ be the minimum number of sum-free classes covering the nonzero elements of a nontrivial finite abelian group $G$. Repeated summands are allowed. A cover can be made a partition by choosing one class for each element. Write $C_q=\mathbb Z/q\mathbb Z$ and retain the interval convention for $S(k)$.

**Transfer theorem.** If $G=\prod_{i=1}^d C_{n_i}$ with $n_i\ge2$ and $s(G)\le k$, then for every positive integer $t$,

```math
 S(tk+d)\ \ge\ \prod_{i=1}^d(3n_i^t-1)-1 .
```

In particular the exact extended-real identity

```math
 \lim_{r\to\infty} S(r)^{1/r}
 = \sup_{G\ {\rm finite\ abelian},\ |G|>1} |G|^{1/s(G)}
 = \sup_{m\ge2} m^{1/s(C_m)}
```

holds. Thus the exponential upper bound in #483 is equivalent to the existence of an absolute $c>0$ such that $s(G)\ge c\log |G|$ for **every** nontrivial finite abelian group. A sequence of binary vector spaces with $s(\mathbb F_2^d)=o(d)$ would itself disprove the original interval conjecture.

## Reusing the group colouring at successive levels

Fix a sum-free $k$-colouring of $`G\setminus\{0\}`$. Put $H=\prod_i C_{n_i^t}$, and let $H_j$ consist of elements whose $`i`$th coordinate is divisible by $n_i^j$ for all $i$. For $0\le j<t$, the map from $H_j$ to $G$ obtained by dividing coordinate $i$ by $n_i^j$ and reducing modulo $n_i$ is a surjective homomorphism with kernel $H_{j+1}$. Colour $H_j\setminus H_{j+1}$ by the $G$-colour of its nonzero image, using a separate palette at each level. A putative one-colour triple lies at one level and maps to a one-colour triple in $G$. Thus $`H\setminus\{0\}`$ takes at most $tk$ colours. Choosing arbitrary representatives for the divisions gives the same images.

## Converting the enlarged group to an interval

Set $a_i=n_i^t$, $b_i=3a_i-1$, $M_0=1$ and $M_i=\prod_{h=1}^i b_h$. We colour every nonzero element of $C_{M_d}$. For a residue $x$ let $y_i(x)$ be its centred integer representative modulo $M_i$ in $(-M_i/2,M_i/2]$, and put $y_0(x)=0$.

If $|y_i(x)|>M_i/3$ for some $i$, give $x$ a fresh colour indexed by the first such $i$. At fixed $i$ these residues project into the open middle third of $C_{M_i}$, a sum-free set. Indeed the sum of two residues strictly between $M_i/3$ and $2M_i/3$ lies outside that interval modulo $M_i$. Every $M_i$ is coprime to three, so the remaining residues satisfy $|y_i(x)|<M_i/3$ for every $i$.

On this remaining set define the integer digits

```math
 v_i(x)=\frac{y_i(x)-y_{i-1}(x)}{M_{i-1}} .
```

They are integers because $M_{i-1}\mid M_i$. They satisfy $|v_i(x)|<(b_i+1)/3=a_i$. Reducing $v_i(x)$ modulo $a_i$ gives a vector $v(x)\in H$. It is nonzero when $x\ne0$, since zero reductions would force all the integer digits to vanish and hence $y_d(x)=0$.

For a triple $x+x'=z$ of remaining residues, each integer $y_i(x)+y_i(x')-y_i(z)$ is divisible by $M_i$ and has absolute value strictly less than $M_i$. Hence it is zero. Subtract the corresponding identity at $i-1$ and divide by $M_{i-1}$ to obtain the digit identity at $i$. In particular $v(x)+v(x')=v(z)$ in $H$. Pull back the $tk$-colouring of $`H\setminus\{0\}`$, keeping it disjoint from the $d$ colours used on the middle thirds. Restricting the cyclic colouring to $[1,M_d-1]$ proves the finite bound.

## Equality of the rates

For fixed $G$ and any sufficiently large $r$, take $t=\lfloor(r-d)/s(G)\rfloor$. The finite bound and monotonicity give $\liminf_r S(r)^{1/r}\ge |G|^{1/s(G)}$. Here the coordinates and the number $d$ of extra colours stay fixed as $t$ grows.

Conversely, given a sum-free $r$-colouring of $[1,N]$, colour the residues $\pm j$ for $1\le j\le N$ in $C_{3N+2}$ by the colour of $j$. Any signed zero relation of length three among these representatives has absolute value at most $3N$ and hence cannot wrap around the modulus. Moving terms across the equality gives an ordinary positive Schur triple. The remaining nonzero residues form the middle third and take one fresh colour. Therefore $s(C_{3N+2})\le r+1$. With $N=S(r)$ this gives

```math
 \limsup_r S(r)^{1/r}\le\sup_{m\ge2} m^{1/s(C_m)} .
```

Cyclic groups are finite abelian, so the lower and upper estimates imply the identity, including when its value is infinite.

The [finite construction check](check_group_transfer.py) verifies all modular sums on eight examples. These include mixed moduli, repeated factors and the three cubic cosets in the additive group of $\mathbb F_{16}$. At $t=2$ the last example colours all 14,640 nonzero residues modulo 14,641 with ten colours.

## Relation to the literature and the open step

Abbott and Hanson introduce $s(G)$ in Section 5, pp. 186–187, then discuss the maximum of their parameter over groups of a fixed order. Their bounds there concern the number of colours. The construction above converts a colouring of each individual group into interval colourings with a fixed additive overhead in the number of colours. Eliahou and Revuelta study the Schur degree of additive sets and consecutive block sums. Ageron et al. give lower bounds from integer templates. The binary projective-space papers study colourings with no monochromatic line, which for the binary field is exactly the parameter used here. The signed-cube research notes identify an extension to integers as a missing step. This transfer applies to full finite group colourings. A colouring given only on the integer signed cube has fewer constraints and need not descend to a group. [Abbott and Hanson](https://matwbn.icm.edu.pl/ksiazki/aa/aa20/aa2028.pdf#page=7) · [Schur degree](https://arxiv.org/abs/2006.01502) · [Integer templates](https://arxiv.org/abs/2112.03175) · [Bishnoi, Cames van Batenburg and Ravi](https://arxiv.org/abs/2512.01760) · [Binary vector space Ramsey bounds](https://arxiv.org/abs/2607.17263) · [Signed-cube research notes](https://erdosproblems.ai/wiki/research/schur_number_growth/signed_cube_reduction)

No unbounded family of values $|G|^{1/s(G)}$ or uniform upper bound on them has been obtained here. The finite transfer makes either result sufficient for the original conjecture, at its full scope.

## The same limiting constant on every fixed prime-power tower

Write $H(n)$ for the least number of sum-free colours on $[1,n]$, with $H(0)=0$. For every $n\ge2$,

```math
 H(n-1)\ \le\ s(C_n)\ \le\ H(\lfloor n/3\rfloor)+1 .
```

The lower bound is restriction to the interval. For the upper bound identify residues with their representatives in $[0,n)$. Give one fresh colour to $[n/3,2n/3)$, a sum-free set modulo $n$. Indeed two of its elements sum into $[2n/3,4n/3)$, whose reduction avoids that half-open interval. For each remaining nonzero residue take its centred representative and use the interval colour of its absolute value. These absolute values are at most $\lfloor n/3\rfloor$. If $3\mid n$ the remaining set contains only the negative sign of the boundary value $n/3$. A modular equation on the remaining representatives therefore lifts to an integer equality: for the discrepancy to be $\pm n$, all three absolute values must be $n/3$ and both signs must occur. A lifted equality gives a Schur triple of absolute values. This proves the upper bound including the divisibility boundary. When $3\nmid n$ the construction is symmetric.

Put $\gamma=1/\log\Lambda$, with $\gamma=0$ if $\Lambda=\infty$. Inverting the monotone function $S$ gives $H(n)/\log n\to\gamma$: if $H(n)=k$, then $S(k-1)<n\le S(k)$ and $\log S(k)/k\to\log\Lambda$. The finite squeeze above implies

```math
 \lim_{n\to\infty}\frac{s(C_n)}{\log n}=\gamma,\qquad
 \lim_{m\to\infty}\frac{s(C_{a^m})}{m}=\gamma\log a
 \quad (a\ge2).
```

In particular the *full interval question* is equivalent to a positive lower bound on $s(C_{2^m})/m$ for large $m$. A positive bound there would suffice for every finite abelian group by the rate identity. The cyclic group of order $2^m$ used here has a different addition law from the binary vector space of dimension $m$.

The limit also holds along any family $G=\prod_{i=1}^d C_{n_i}$ with $(\log|G|)/d\to\infty$. The transfer theorem gives $s(G)\ge\gamma\log|G|$. For the upper bound, colouring by the first nonzero coordinate and its cyclic colour gives $s(G)\le\sum_i s(C_{n_i})$. For every $\varepsilon>0$ the cyclic limit gives $s(C_n)\le(\gamma+\varepsilon)\log n+B_\varepsilon$ uniformly in $n\ge2$ with a finite constant $B_\varepsilon$. Summation gives $s(G)/\log|G|\le\gamma+\varepsilon+B_\varepsilon d/\log|G|$. Thus the ratio converges to $\gamma$ even for mixed moduli under the stated condition. Its value, including whether it is positive, remains unknown.
