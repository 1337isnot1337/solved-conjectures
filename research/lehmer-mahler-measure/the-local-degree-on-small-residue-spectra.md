# The local degree carried by small residue spectra

Let $`\alpha`$ be a degree-$`n`$ algebraic unit, $`L=\log M(\alpha)>0`$, $`E=\mathbb Q(\alpha)`$ and $`\rho=|\mathrm{disc}(E)|^{1/n}`$. Suppose that no two distinct conjugates have a root of unity as their quotient. This includes every Salem number. For a fixed rational prime $`p`$, consider multiplication by $`\alpha`$ on $`O_E/pO_E`$. For each geometric eigenvalue $`z`$, let $`m_z`$ be its algebraic multiplicity and $`h_z`$ its largest Jordan block size. Thus $`\sum_z m_z=n`$. For any set $`Z`$ of eigenvalues let $`s=|Z|`$ and $`\delta_Z=n^{-1}\sum_{z\in Z}m_z`$.

For every power $`q=p^a`$, including one, the proportion satisfies
```math
 \delta_Z\log p\ \le\ 2(1-1/n)L
       +\frac{\log(pn/\rho)}q+\frac{qs\log p}{n}.                    \tag{LD1}
```

Consequently, along any sequence of growing degree with $`L\to0`$, every set of $`o(n/\log n)`$ residual eigenvalues carries $`o(n)`$ dimensions, uniformly over the choice of the set. More precisely, for fixed $`p`$ the excess above $`2(1-1/n)L`$ in this upper bound can be taken to be $`O_p(\sqrt{s\log n/n})`$ whenever $`1\le s\le n`$, by dropping $`\rho\ge1`$ and taking the power of $`p`$ nearest on a logarithmic scale to $`\sqrt{n\log(pn)/(s\log p)}`$. The estimate counts the entire generalized eigenspaces, including every nilpotent layer. For example, if $`o(n/\log n)`$ dyadic residue values carry $`n-o(n)`$ dimensions, then $`\liminf M(\alpha)\ge\sqrt 2`$. [Earlier bound for the number of distinct eigenvalues FR4](frobenius-powers-and-the-residue-spectrum-of-a-salem-unit.md#the-minimal-polynomial-and-its-distinct-roots).

## A local determinant in each Frobenius orbit

For an integer $`J\ge1`$ put $`K_J=(p^J-1)/(p-1)`$. A more precise finite inequality is
```math
 \left(\frac Jn\sum_z\frac{m_z^2}{\lceil h_z/q\rceil}-1\right)\log p
 \ \le\ \log(nJ/\rho)+2\!\left(1-\frac1{nJ}\right)qK_J L.           \tag{LD2}
```

Use the tuple with entries $`\alpha^{q},\alpha^{qp},\ldots,\alpha^{qp^{J-1}}`$ in $`E^J`$. Each entry generates $`E`$ by the conjugate hypothesis. Their minimal polynomials are distinct since their logarithmic Mahler measures are the distinct positive numbers $`qp^i L`$. Thus the tuple generates a full-rank order. Its defining polynomial has absolute discriminant equal to $`|\mathrm{disc}(E)|^J`$ times the square of its index in $`O_E^J`$. Hadamard's inequality bounds that discriminant by $`(nJ)^{nJ}\exp(2(nJ-1)qK_J L)`$. [The global determinant and its normalization](frobenius-powers-and-the-residue-spectrum-of-a-salem-unit.md#a-simultaneous-estimate-for-any-set-of-rational-primes).

Over $`\mathbb Z_p`$, group the factors of $`O_E\otimes\mathbb Z_p=\prod_{v\mid p}O_{E_v}`$ by the Frobenius orbit of the residue of $`\alpha`$. In an orbit of length $`g`$ all the $`m_z`$ have a common value $`m`$ and the $`h_z`$ a common value $`h`$. The grouped local lattice in one copy has rank $`gm`$. Indeed the reduction of the local multiplication operator modulo the maximal ideal has that single orbit, and the full local characteristic polynomial modulo $`p`$ is a power of its irreducible residue polynomial. Equivalently, the filtration by powers of a local uniformizer has $`e_v`$ quotients isomorphic to the residue field. The algebraic multiplicity contributed by this place at each root of its orbit is $`e_v f_v/g`$, where $`f_v`$ is its residue degree.

On the $`J`$ copies of the group the tuple has a common monic annihilator modulo $`p`$ of degree $`r=g\lceil h/q\rceil`$. Use the irreducible polynomial of the orbit to the power $`\lceil h/q\rceil`$. Raising an operator to a power of $`p`$ permutes the roots within each orbit and at the $`i`$th entry reduces the largest Jordan height to $`\lceil h/(qp^i)\rceil`$. The projected order has rank $`N_g=gmJ`$, since distinct irreducible factors over $`\mathbb Q_p`$ of the full separable defining polynomial remain distinct after selecting these local factors. Equivalently, the full rational product algebra projects onto the selected group.

Lift the annihilator to a monic $`D\in\mathbb Z_p[X]`$. For $`0\le i<N_g`$ the polynomials $`D^{\lfloor i/r\rfloor}X^{i\bmod r}`$ are monic of successive degrees. Their values form a basis of the projected order, with the $`i`$th value divisible by $`p^{\lfloor i/r\rfloor}`$ in the local lattice. Twice the index valuation for this orbit is at least $`2\sum_{i<N_g}\lfloor i/r\rfloor\ge N_g(N_g/r-1)`$. The full order lies in the product of these projected orders. Sum over the orbits, compare with the archimedean discriminant bound, and divide by $`nJ`$ to obtain (LD2).

Cauchy–Schwarz on any $`Z`$, including sets not stable under Frobenius, gives
```math
 \frac1n\sum_z\frac{m_z^2}{\lceil h_z/q\rceil}
 \ \ge\ \frac{\delta_Z^2}{s/n+\delta_Z/q}.
```
For $`J=1`$, use $`\delta^2/(\delta+y)\ge\delta-y`$ with $`y=qs/n`$ in (LD2) and divide by $`q`$. This proves (LD1), with the empty set immediate.

## A bound for the part of the spectrum of high multiplicity

Consider a sequence with $`L\to0`$ and set $`b=\log(1/L)`$. For each fixed $`D>0`$, the fraction of the degree carried by roots with high algebraic multiplicity satisfies
```math
 \limsup\frac1n\sum_{m_z\ge D\log n/b}m_z\ \le\ \frac1D.              \tag{LD3}
```
To see this, take $`\log n\le q<p\log n`$ and $`J=\lfloor(b-\sqrt b)/\log p\rfloor`$. The elementary consequence $`L\gg 1/n`$ of (FR1) ensures $`\log J=o(\log n)`$. Also $`qK_J L=o(\log n)`$. Equation (LD2) now gives
```math
 \frac1n\sum_z\frac{m_z^2}{1+m_z/q}
       \ \le\ (1+o_p(1))\frac{\log n}{b}.
```
On $`m_z\ge D\log n/b`$ the increasing function $`m_z/(1+m_z/q)`$ is at least $`(1-o(1))D\log n/b`$. This gives (LD3). Combining the same inequality with Cauchy–Schwarz shows that a set carrying a fixed fraction $`\delta>0`$ of the degree contains at least $`(\delta^2-o_p(1))nb/\log n`$ distinct roots. The choice $`\delta=1`$ recovers the distinct-root bound. [Finite lower bound on the measure used to choose the parameters](frobenius-powers-and-the-residue-spectrum-of-a-salem-unit.md#the-minimal-polynomial-and-its-distinct-roots).

## The places that carry almost all the degree

Give each place $`v\mid p`$ weight $`e_v f_v/n`$. Write $`g_v=[\mathbb F_p(\bar\alpha):\mathbb F_p]`$ in its residue field and $`t_v`$ for the multiplicative order of $`\bar\alpha`$. Put $`S=nb/\log n`$. Along the same sequence, for every fixed $`\epsilon>0`$, a set of places of total weight at least $`1-\epsilon`$ simultaneously satisfies, for sufficiently large $`n`$,
```math
 e_v f_v/g_v\ \le C_{p,\epsilon}\log n/b,\qquad
 g_v\ \ge\log_p S-C_{p,\epsilon},\qquad
 t_v\ \ge c_{p,\epsilon}\sqrt S.                                     \tag{LD4}
```

In fact every place contributes $`e_v f_v/g_v`$ to each of the $`g_v`$ equal multiplicities in its orbit. Equation (LD3) removes all places whose orbit has multiplicity above $`D\log n/b`$ at cost at most $`1/D+o(1)`$. The union of the fields of degrees at most $`u`$ in $`\overline{\mathbb F}_p`$ has at most $`\sum_{i\le u}p^i`$ elements. The union of the elements of multiplicative orders at most $`v_0`$ has at most $`\sum_{i\le v_0}i`$ elements. For $`u=\lfloor\log_p S\rfloor-C`$ and $`v_0=c\sqrt S`$ these sets together have cardinality at most $`C'_p(p^{-C}+c^2)S`$. Outside the high-multiplicity orbits each of those elements accounts for at most $`Dn/S`$ dimensions. Choose $`D`$ large, then $`C`$ large and $`c`$ small in terms of $`p,\epsilon`$. This proves (LD4) with the stated local-degree weights.

For example, the generalized kernel of every nonzero polynomial of degree $`o(n/\log n)`$ applied to the reduced multiplication operator has dimension $`o(n)`$ when $`L\to0`$, even if the polynomial changes with the field. Its roots select precisely the relevant primary summands. In a Salem field, write $`F=\mathbb Q(\alpha+\alpha^{-1})`$. At a place of $`F`$ ramified in $`E/F`$, the relative involution acts trivially on the residue field and sends $`\alpha`$ to its inverse. Its residue therefore belongs to $`\{1,-1\}`$. Summing local degrees in the quadratic extension identifies the proportion of trace-field degree at these places with their proportion of Salem-field degree. Thus for every fixed $`p`$ that proportion is at most $`2L/\log p+O_p(\sqrt{\log n/n})`$. This bounds the dimensions affected by relative ramification in the integral model. It leaves open the archimedean period estimate and the uniform gap.

## Passage to the reciprocal trace field and its geodesic

The same estimate holds for multiplication on the trace field itself in every reciprocal signature. Let the irreducible reciprocal unit have degree $`2d`$ and retain the conjugate hypothesis. Write $`F=\mathbb Q(t)`$, $`t=\alpha+\alpha^{-1}`$, $`\rho_F=|\mathrm{disc}(F)|^{1/d}`$. In (LD2) use the multiplicities of $`t`$ on $`O_F/pO_F`$, replace $`n`$ by $`d`$, and replace $`\log(nJ/\rho)`$ by $`\log(4dJ/\rho_F)`$. The same substitution in (LD1) gives the finite trace-field bound. The asymptotic conclusions (LD3) and the bound for the number of residue values carrying given mass follow as written with degree $`d`$.

Indeed the polynomials $`C_u`$ with $`C_u(X+X^{-1})=X^u+X^{-u}`$ are integral and monic for $`u\ge1`$. The $`d`$ conjugates of $`C_u(t)`$ are distinct since equality would identify two powered conjugates of $`\alpha`$ up to inversion. For different $`u`$ these trace polynomials are distinct since unfolding their reciprocal pairs recovers the entire conjugate set of $`\alpha^u`$, of logarithmic measure $`uL`$. Also $`C_{p^j}(t)=t^{p^j}`$ modulo $`p`$, by the defining Laurent identity. Thus all local index calculations apply unchanged to the tuple with entries $`C_{qp^i}(t)`$. For the archimedean determinant of dimension $`dJ`$ use the monic basis $`1,C_1,\ldots,C_{dJ-1}`$. At the trace of a pair $`\{x,x^{-1}\}`$ choose the representative with $`|x|\ge1`$. The row norm is at most $`2\sqrt{dJ}|x|^{dJ-1}`$. The product of the moduli of these representatives for the full tuple is $`\exp(qK_J L)`$. This proves the indicated substitution without a total-reality assumption. The trace need not be a unit, and zero is allowed among its residual eigenvalues. [Chebyshev basis in a single trace field](relative-lvalue-damping.md#1-a-discriminant-bound-for-the-trace-generator).

The estimates also apply at once to a varying positive traverse $`u`$ of a Salem geodesic, using the generator $`\alpha^u`$ in the same field and period $`uL`$. Uniformly for $`u\le U`$ with $`UL\to0`$, the generalized kernel of every nonzero residual polynomial of degree $`o(n/\log n)`$ at the $`u`$th power of the operator occupies vanishing relative dimension. This includes tests whose degree after composition with $`X^u`$ exceeds the field degree.

There is a corresponding restriction on actual permutations of the conjugates. Fix a place of the splitting field over $`p`$ and choose any lift $`\varphi`$ of the residue Frobenius in its decomposition group. On a conjugate whose residue is $`z`$, the length of its cycle under $`\varphi`$ is a multiple of $`[\mathbb F_p(z):\mathbb F_p]`$. This follows by reducing the cycle equality and using $`\varphi(z)=z^p`$ in the residue field. For any integer $`h\ge1`$, all conjugates lying on cycles of length at most $`h`$, even taking their union over **every** Frobenius lift at the chosen place, therefore have residues in the union of the fields of degrees up to $`h`$. Their number divided by $`n`$ is at most
```math
 \frac{2L}{\log p}+O_p\!\left(\sqrt{p^h\log n/n}\right).
```
Indeed the characteristic polynomial of multiplication is the minimal polynomial of $`\alpha`$, so counting conjugates at this place with a given residue gives exactly $`m_z`$, also at ramified primes. Apply (LD1) and the geometric sum bound for the size of the union. In particular at every fixed $`p`$ an asymptotically full proportion of conjugates of a reduced near-one sequence lies on cycles longer than $`(1-\epsilon)\log_p n`$ for every fixed $`0<\epsilon<1`$, simultaneously for all the lifts. Long cycles are compatible with the surviving natural alternating and symmetric actions. [Galois actions remaining after norm descent](reduction-to-natural-alternating-blocks.md).

Finally, if Lehmer's conjecture fails for any algebraic integers, norm descent gives a sequence of units satisfying the conjugate hypothesis with no increase of measure. To see the descent step, when the degree of $`\alpha^k`$ drops for a torsion quotient of order $`k`$, take $`\nu=N_{\mathbb Q(\alpha)/\mathbb Q(\alpha^k)}\alpha`$. It is a root of unity times a positive power of $`\alpha`$, hence is nontorsion. Grouping the conjugates in each norm fiber gives $`M(\nu)\le M(\alpha)`$, also if the norm lands in a proper subfield. Repeat while the degree decreases. Thus (LD1)–(LD4) are necessary spectral restrictions on a reduced counterexample sequence to the full conjecture. [Norm descent for general units](mahler-gap-for-solvable-splitting-fields.md#descent-to-a-unit-without-torsion-quotients).

The [PARI/GP verifier](verify_salem_residue_ranks.gp) independently obtains the orbit masses from prime-ideal decomposition and compares the integral-basis determinants with the summed lower bounds in (LD2). It checks 144 unit determinants, of which ten yield a strictly stronger index bound, and 96 trace-field determinants across both totally real and mixed-signature fields.
