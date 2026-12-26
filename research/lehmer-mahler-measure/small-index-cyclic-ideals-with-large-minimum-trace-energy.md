# Small-index cyclic ideals with large minimum trace energy

For a prime $`q`$ write $`O=\mathbb Z[\zeta_q]`$ and define the squared length $`E(\gamma)=\mathop{\rm Tr}(\gamma\bar\gamma)/(q-1)`$. Write $`\lambda(I)=\min_{0\ne\gamma\in I} E(\gamma)`$ and $`N I=[O:I]`$. Let $`q\to\infty`$ through any primes and choose any integers $`s=s(q)\to\infty`$ with $`s=o(q)`$. There exist ideals invariant under complex conjugation, coprime to $`q`$, with

```math
  \lambda(I)\asymp s,\qquad \log N I\asymp s\log(q/s)=o(q).             \tag{1}
```

The constants are absolute. In fact $`O/I`$ is a product of two copies of the same prime field, with $`\zeta_q`$ acting by inverse elements of exact order $`q`$. Thus subexponential size, exact period and inversion symmetry together can admit arbitrarily large minimum trace energy. The inherited principal-ideal condition on $`(P(\zeta_q))`$ imposes an additional restriction. We give a class-group criterion for principal examples and an unconditional principal example at conductor 29.

## Coefficient vectors and two residue-field tests

Write $`\gamma=\sum_{i=0}^{q-1}a_i\zeta_q^i`$ with $`a_i\in\mathbb Z`$. The representations differ by adding one common integer to the coefficients, and

```math
   (q-1)E(\gamma)=q\sum_i a_i^2-\left(\sum_i a_i\right)^2.              \tag{2}
```

Averaging $`\sum_i(a_i-a_j)^2`$ over $`j`$ therefore gives $`2(q-1)E(\gamma)/q`$. Some integral representation has squared coefficient sum at most $`2E(\gamma)`$. For integral coefficients their absolute sum is bounded by their squared sum.

There are at most $`2^s\binom{q+s}{s}`$ arrays with $`\sum_i|a_i|\le s`$, by distributing at most $`s`$ nonnegative units among $`q`$ coordinates and choosing their signs. The absolute norm of every nonzero evaluation is at most $`s^{q-1}`$, by the triangle inequality at every conjugate. Consequently at most $`B=\exp(O(s\log(q/s)))`$ distinct rational primes divide any such nonzero norm. The factor $`(q-1)\log_2 s`$ bounding the number of primes in one norm fits in this bound.

Choose an auxiliary prime $`r`$ with $`\max(B+2,q)<r\le 2\lceil\max(B+2,q)\rceil`$, taking an integer upper bound for the number of forbidden primes. For each of the $`r-1`$ nonzero residues $`a\bmod r`$, Linnik's theorem supplies a prime $`\ell\equiv1\bmod q`$ and $`\ell\equiv a\bmod r`$ at most $`C(qr)^C`$. They are distinct, so some $`\ell`$ divides none of the forbidden norms and has $`\log\ell\ll s\log(q/s)`$. Choose an element $`u\in\mathbb F_\ell^\times`$ of order $`q`$. The evaluations at $`u`$ and $`u^{-1}`$ have distinct prime ideals as kernels. Take $`I`$ to be their product. The Chinese remainder theorem gives $`N I=\ell^2`$, and by (2) no nonzero element of energy at most $`s/2`$ can belong even to either kernel. [Linnik's least-prime theorem](https://www.impan.pl/shop/en/publication/transaction/download/product/83078#page=1).

For $`k=\lfloor s/2\rfloor`$, the sums $`\sum_{i\in S}\zeta_q^i`$ over all $`k`$-subsets have distinct images modulo $`I`$. Two different equal-size indicator vectors cannot differ by a constant vector, and their difference has absolute coefficient sum at most $`s`$. This gives $`\log N I\gg s\log(q/s)`$. Conversely take $`k=\lceil C_1s\rceil`$. For a sufficiently large absolute $`C_1`$ one has $`\binom qk>N I`$ by the upper bound on $`\log N I`$. Two indicator vectors then collide, giving a nonzero element of energy $`\le2kq/(q-1)`$ by (2). This proves (1).

The same pigeonhole bound works for every proper ideal $`J`$. When $`L=\log N J=o(q)`$ it gives $`\lambda(J)\ll 1+L/\log(q/L)`$. Indeed every proper ideal has norm at least $`q`$: a residue prime above $`q`$ has norm $`q`$, and at any other residue prime the image of $`\zeta_q`$ has order $`q`$. Choose $`k=\lceil C_2 L/\log(q/L)\rceil`$ and use $`\binom qk\ge(q/k)^k`$. Thus (1) attains the order of the general index bound.

## Principal ideals and one-polynomial presentations

Let $`F=\mathbb Q(\zeta_q+\zeta_q^{-1})`$ and $`e_q`$ be the exponent of its ordinary ideal class group. The two evaluation primes contract to the same degree-one prime $`\mathfrak p`$ of $`F`$, with $`I=\mathfrak p O`$. Therefore $`I^{2e_q}`$ has a totally positive generator in $`F`$, obtained by squaring a generator of $`\mathfrak p^{e_q}`$. It has minimum energy $`>s/2`$ by inclusion, and

```math
                  \log N(I^{2e_q})\ll e_q\,s\log(q/s).                 \tag{3}
```

In particular along any sequence of prime conductors for which $`e_q=o(q/\log q)`$, choose $`s\to\infty`$ sufficiently slowly. This produces **principal** conjugation-stable ideals with subexponential index and diverging minimum energy. The unconditional assertion (1) does not require such a sequence of real class groups.

For these ideals the real prime's **exact class order** is also the least positive exponent that makes $`I`$ principal in the full cyclotomic field. More generally, let $`\mathfrak a`$ be any ideal of $`O_F`$ coprime to $`q`$, and suppose $`\mathfrak a O=(x)`$. Then $`x/\bar x`$ is a unit all of whose conjugates have absolute value one, since complex conjugation commutes with every cyclotomic automorphism. Kronecker's theorem gives $`x/\bar x=\pm\zeta_q^k`$. At $`1-\zeta_q`$, the generator $`x`$ is a unit and conjugation acts trivially on the residue field. Its quotient is therefore one modulo this prime, forcing the positive sign since $`q`$ is odd. Choose $`2j\equiv k\pmod q`$. Then $`\zeta_q^{-j}x`$ is real, and contraction shows it generates $`\mathfrak a`$. Applying this argument to each power gives the exact order claim. It also shows that the minimum energy among **generators** of any such principal extension is attained among its real generators, since multiplication by $`\zeta_q^{-j}`$ preserves every archimedean absolute value.

These positive generators can be realized by actual monic irreducible reciprocal polynomials. Write a totally positive $`b\in O_F`$ as $`b(t)`$, $`t=\zeta_q+\zeta_q^{-1}`$, with $`b(T)\in\mathbb Z[T]`$ of degree less than $`(q-1)/2`$. The representation follows from $`O_F=\mathbb Z[t]`$. Write $`\Psi`$ for the minimal polynomial of $`t`$ and set

```math
   Q_A(T)=b(T)+(T+A)\Psi(T)^2,\qquad
   P_A(X)=X^qQ_A(X+X^{-1}).
```

For all sufficiently large positive integers $`A`$, $`Q_A`$ is strictly positive on $`[-2,2]`$. The polynomial $`b(T)`$ is positive in a neighborhood of each zero of $`\Psi`$, and on the compact complement $`\Psi^2`$ has positive minimum. The reciprocal polynomial $`P_A`$ has degree $`2q`$, constant and leading coefficients one, and evaluation $`P_A(\zeta_q)=b(t)`$. As a polynomial in $`A`$ its coefficient of $`A`$ is $`X\Phi_q(X)^2`$, coprime to its constant term in $`A`$ because $`P_0(0)=1`$ and $`b(t)\ne0`$. Thus it is irreducible over $`\mathbb Q(A)`$ by linearity and Gauss's lemma. Hilbert irreducibility gives arbitrarily large positive integer specializations irreducible over $`\mathbb Q`$. These inputs have no unit-circle roots. This presentation permits large Mahler measure and places the conductor at half the input degree. A small-measure input in the larger native prime window must meet both additional constraints. [Hilbert irreducibility and the exceptional specializations](https://indico.math.cnrs.fr/event/11410/attachments/4760/7351/SerreTopicsGaloisTheory.pdf#page=41). [Native prime-period criterion](the-median-cyclotomic-resultant-at-the-degree-of-the-input.md#removing-every-prime-that-divides-the-order).

Even without class-group assumptions the ideal in (1) has a presentation by **two** such polynomials of degree $`2q`$. Choose $`c\in\mathbb Z`$ congruent to $`u+u^{-1}`$ modulo $`\ell`$. In $`O_F`$ the elements $`\ell`$ and $`(t-c)^2+\ell`$ are totally positive and generate $`\mathfrak p`$. Indeed modulo $`\ell`$ the real order is a product of fields, and $`t-c`$ vanishes in exactly one factor. Apply the one-polynomial presentation separately to each generator.

## A principal example at conductor 29

For $`q=29`$, take $`\ell=59`$ and $`u=3`$. The kernel of the two evaluations is the principal ideal generated by

```math
    \gamma=1+\zeta+\zeta^3+\zeta^5+\zeta^6
           =\zeta^3(t^3+t^2-3t-1).
```

Both evaluations vanish. The real cubic expression has norm 59 in $`F`$, so $`|N_{O/\mathbb Z}\gamma|=59^2`$, equal to the index of the kernel. Formula (2) gives $`E(\gamma)=30/7`$. To verify minimality, any nonzero element with energy at most $`30/7`$ has a representation of squared coefficient sum $`b\le8`$ by averaging. Since $`|\sum a_i|\le b`$, (2) gives $`b\le\lfloor(120+b^2)/29\rfloor`$. Starting at eight gives successively six and five. Five distinct signed sites already have energy at least $`30/7`$. Vectors on at most four signed sites, or with one coefficient of magnitude two and at most one additional unit coefficient, are excluded by checking both evaluations. Consequently $`\lambda(I)=30/7`$.

The [exact verifier](verify_cyclic_ideal_trace_minimum.gp) computes the two norms, checks the signed arrays modulo 59, and verifies an irreducible degree-58 presentation with no unit-circle roots using $`b(T)=(T^3+T^2-3T-1)^2`$ and $`A=3`$.
