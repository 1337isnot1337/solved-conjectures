# Integral Gram pairs in the actual quaternion genus

This computes the proper-genus average of the number of ordered
quaternion pairs with a prescribed positive definite Gram matrix.
It applies to the even-degree source whose quaternion algebra splits
at every finite place. The answer is an exact sum of quadratic-order
class numbers, with the original proper-isometry weights. In its
analytic form the discriminant factor is $`D_F^{-5/2}`$; the
nonprimitive correction is divisor-count sized.

The calculation uses the classical optimal-embedding trace formula.
Its purpose here is to replace a residue proportion by an integral
count in the actual auxiliary packet. A larger disjoint collar does
not follow without summing the allowed Gram matrices and treating
dependent projected pairs. Those qualifications are essential for
[the two projected units in HM5](how-much-covariance-a-quaternion-minimum-can-certify.md#an-arithmetic-restriction-on-the-two-projected-vectors).

## 1. Proper genus, fixed Gram matrix and statement

Let $`F`$ be totally real of even degree $`d`$, with absolute
discriminant $`D`$ and ordinary class number $`h_F`$.
Let $`B/F`$ be totally definite and split at
all finite places. Write $`M_i`$ for the proper classes in the genus
of a maximal-order norm lattice, and put

```math
 w_i=|\mathop{\mathrm{Aut}}^+(M_i,N_B)|,\qquad
 m_H=\sum_iw_i^{-1}
     =2D^3(16\pi^4)^{-d}\zeta_F(2)^2,\qquad
 \pi_i=(m_Hw_i)^{-1}.
 \tag{IG1}
```

These are the unscaled marked lattices $`M_i`$, not the Schwartz
supports $`2M_i`$. The mass is exactly
[QM1–QM2](quaternion-auxiliary-rallis-interface.md#14-exact-mass-of-the-proper-quaternion-genus).
Let $`B_M(b,c)=N_B(b+c)-N_B(b)-N_B(c)`$ be the full polar form.
Fix $`\nu,\mu\in O_F^{+}`$ and $`\rho\in O_F`$ such that

```math
 \delta=\rho^2-4\nu\mu\ll0,
 \qquad
 r_i(\nu,\mu,\rho)
 =\#\{(b,c)\in M_i^2:N_Bb=\nu,\ N_Bc=\mu,\ B_M(b,c)=\rho\}.
 \tag{IG2}
```

Here $`O_F^{+}`$ means totally positive nonzero algebraic integers.
The pairs in IG2 are independent over $`F`$. Let

```math
 K=F(\sqrt\delta),\qquad
 \theta=(\rho+\sqrt\delta)/2,\qquad S=O_F[\theta],\qquad
 \mathfrak g=(\nu,\mu,\rho).
```

The field $`K`$ is CM. For a quadratic order $`S'\subset K`$, let
$`h(S')=|\mathop{\mathrm{Pic}}S'|`$ and
$`w(S')=[S'^\times:O_F^\times]`$. For every integral ideal
$`\mathfrak a\mid\mathfrak g`$ define

```math
 S_{\mathfrak a}=O_F+\mathfrak a^{-1}\theta\subset K,
 \qquad
 \mathcal H(S_{\mathfrak a})
 =\sum_{S_{\mathfrak a}\subset S'\subset O_K}\frac{h(S')}{w(S')}.
```

The exact average is

```math
 \boxed{\displaystyle
 \sum_i\pi_i r_i(\nu,\mu,\rho)
 =\frac1{h_Fm_H}
   \sum_{\mathfrak a\mid\mathfrak g}
       N\mathfrak a\,\mathcal H(S_{\mathfrak a}).}
 \tag{IG3}
```

In particular, primitive Gram data $`\mathfrak g=O_F`$ give
$`\mathcal H(S)/(h_Fm_H)`$, without a divisor factor. The proof
below includes all finite primes, including dyadic primes, and
does not assume equidistribution of integral pairs in residue classes.

## 2. Normalizing a represented pair

For a maximal-order type $`R`$, put

```math
 P_R=|N_{B^\times}(R)/F^\times|,
 \qquad W_R=|R^\times/O_F^\times|.
```

Both groups are finite because $`B`$ is totally definite. The
proper-genus and type conventions are those of
[US4–US8](unit-representing-packet-mass.md#2-quaternion-types-and-unit-scaled-order-lattices).

Choose $`b_0\in B^\times`$ with $`N_Bb_0=\nu`$. Such an element
exists by the quaternion reduced-norm theorem: the only conditions
are positivity at the real ramified places. Given a represented
pair in a genus lattice $`M`$, left multiplication by $`b_0b^{-1}`$
is a proper norm-isometry. After this normalization the pair and
lattice have the form

```math
 M=b_0J,\qquad b=b_0,\qquad c=b_0z/\nu,
 \qquad \mathop{\mathrm{Trd}}z=\rho,\quad N_Bz=\nu\mu.
 \tag{IG4}
```

Here $`J=b^{-1}M`$ is a locally principal right ideal of the
maximal order $`R=O_r(M)`$, with

```math
 R\subset J,\qquad N_B(J)=(\nu)^{-1},\qquad z\in\nu J\subset R.
```

Indeed $`1\in J`$ and $`JR\subset J`$, giving $`R\subset J`$.
The norm ideal follows from $`N_B(M)=O_F`$. At a finite place
write $`J=g^{-1}R`$. Its norm condition says
$`N_B(g)O_v=\nu O_v`$; the adjugate identity makes
$`\nu g^{-1}\in R`$, proving the last inclusion. Also
$`z=\bar b c`$, so its trace is the full polar entry in IG2.

Conversely any $`(R,J,z)`$ with these properties gives IG4.
Locally write $`J=jR`$. The element $`b_0j`$ has unit norm.
Choose $`u\in R^\times`$ with that same norm; this is possible
in $`M_2(O_v)`$. Left multiplication by $`b_0ju^{-1}`$ is a
proper norm-isometry carrying $`R`$ to $`b_0J`$. Thus the resulting
lattice lies in the same proper genus.

A proper norm-isometry fixing $`b_0`$, transferred by multiplication
by $`b_0^{-1}`$, fixes $`1`$ and is inner conjugation. Once the
right-order type is fixed to $`R`$, these conjugations form
$`N_{B^\times}(R)/F^\times`$. Their stabilizer on $`(J,z)`$ is
exactly the proper automorphism group of the represented ordered
pair. Finite orbit–stabilizer therefore gives

```math
 \sum_i\frac{r_i(\nu,\mu,\rho)}{w_i}
 =\sum_{[R]}\frac1{P_R}
   \sum_{\substack{z\in R\,:\ \mathop{\mathrm{Trd}}z=\rho
                 \\ N_Bz=\nu\mu}}
       n_R(z),
 \tag{IG5}
```

where $`n_R(z)`$ counts the right superideals $`J`$ in IG4.
This is a count of proper quadratic lattice classes. It has not
replaced their weights by quaternion ideal-class weights.

## 3. The exact local superideal count

Let $`O`$ be a finite completion of $`O_F`$, with uniformizer
$`\varpi`$ and residue size $`q`$. Identify $`R=M_2(O)`$.
Put $`k=v(\nu)`$, $`l=v(\mu)`$. If the Smith exponents of
$`z`$ are $`r\le s`$, then $`r+s=k+l`$; $`r`$ is the
minimum valuation of its entries.

A right ideal is the set of matrices whose columns lie in a
rank-two lattice $`L`$. The conditions on $`J`$ become
$`O^2\subset L`$, $`\det L=\varpi^{-k}O`$, and
$`zO^2\subset\nu L`$. Hence $`L'=\nu L`$ is an index
$`q^k`$ sublattice of $`O^2`$ containing
$`\varpi^kO^2+zO^2`$. The quotient by this last lattice has
invariant exponents

```math
 a=\min(k,r),\qquad b=\min(k,s),\qquad
 m=a+b-k=\min(k,l,r),\qquad 0\le m\le a\le b.
```

Thus $`L'`$ is specified by a submodule of length $`m`$ in
$`O/\varpi^a\oplus O/\varpi^b`$. Every such submodule is
annihilated by $`\varpi^m`$ and lies in the $`\varpi^m`$-torsion,
which is $`(O/\varpi^m)^2`$. The perfect additive pairing on this
module identifies these submodules with index $`q^m`$ sublattices
of $`O^2`$. All such sublattices contain $`\varpi^mO^2`$.
Triangular normal forms, with diagonal exponents $`i,m-i`$,
give $`q^i`$ choices for $`0\le i\le m`$. Consequently the
local number is

```math
                      1+q+\cdots+q^{\min(k,l,r)}.
 \tag{IG6}
```

Let $`\mathfrak c_R(z)`$ be the content ideal, defined locally by
the minimum entry valuation. It is independent of the chosen
split integral coordinates. Local ideals glue uniquely, so IG6
gives the global identity

```math
 n_R(z)
 =\sum_{\substack{\mathfrak a\mid(\nu),\ \mathfrak a\mid(\mu)
                 \\ z\in\mathfrak aR}}N\mathfrak a.
 \tag{IG7}
```

The condition $`z\in\mathfrak aR`$ implies
$`\rho\in\mathfrak a`$, so only $`\mathfrak a\mid\mathfrak g`$
occur. No residue characteristic was excluded.

For such an ideal, $`S_{\mathfrak a}`$ is an integral order.
Indeed $`\rho\in\mathfrak a`$ and $`\nu\mu\in\mathfrak a^2`$
make $`O_F+\mathfrak a^{-1}\theta`$ closed under multiplication
using $`\theta^2=\rho\theta-\nu\mu`$. It is locally finite over
$`O_F`$, hence integral and contained in $`O_K`$. An embedding
$`S\to R`$ sending $`\theta`$ to $`z`$ has
$`z\in\mathfrak aR`$ precisely when it extends to an embedding
$`S_{\mathfrak a}\to R`$.

## 4. The embedding trace formula with the proper weights

For a quadratic order $`T\subset K`$, separate its embeddings
into $`R`$ according to the uniquely determined optimal overorder
$`S'=K\cap R`$, with the embedding of $`K`$ understood. If
$`e_R(S')`$ counts optimal embeddings of $`S'`$ modulo $`R^\times`$,
the number of actual embeddings in these orbits is

```math
                  e_R(S')\,W_R/w(S').
```

The stabilizer is $`S'^\times/O_F^\times`$. By
[Voight, Theorem 30.4.7](https://jvoight.github.io/quat-book.pdf#page=556),
the sum of $`e_R(S')`$ over the right ideal class set is
$`h(S')`$ times the product of local optimal embedding numbers.
Every local number is one by
[Proposition 30.5.3(a)](https://jvoight.github.io/quat-book.pdf#page=560),
because every local maximal order here is $`M_2(O_v)`$.

The number of right ideal classes with left order of type $`R`$
is $`h_FW_R/P_R`$. This is the exact type orbit calculation in
[US8](unit-representing-packet-mass.md#4-the-type-normalizer-mass-removes-the-ordinary-class-number):
in the present finite-split case the central ideal group acting on
ideal classes has order $`h_F`$, with stabilizer of order
$`P_R/W_R`$. Thus the trace formula becomes

```math
 \sum_{[R]}\frac{W_R}{P_R}e_R(S')=\frac{h(S')}{h_F}.
```

It follows that

```math
 \sum_{[R]}\frac{\#\{O_F\text{-algebra embeddings }T\to R\}}{P_R}
       =\frac1{h_F}\sum_{T\subset S'\subset O_K}\frac{h(S')}{w(S')}.
 \tag{IG8}
```

The CM field embeds into $`B`$: at every ramified place of $`B`$
it is a field, and $`B`$ has no finite ramification. This is the
local-global embedding criterion used in the trace formula.
Apply IG8 with $`T=S_{\mathfrak a}`$ to each term of IG7, then
use IG5 and divide by $`m_H`$. This proves IG3.

## 5. Class numbers, conductor factors and the discriminant power

Write $`\mathfrak d_{K/F}`$ for the relative field discriminant,
$`R_K=N\mathfrak d_{K/F}`$, and $`\chi_K`$ for its quadratic
Hecke character. There is an integral ideal $`\mathfrak f`$ with

```math
 S=O_F+\mathfrak fO_K,
 \qquad (\delta)=\mathfrak f^2\mathfrak d_{K/F}.
```

To see the order description locally, choose an integral basis
$`1,\omega`$ of the quadratic algebra over a DVR. An order
containing $`O`$ is $`O+\varpi^kO\omega`$ for a unique
$`k\ge0`$; these descriptions glue. Its trace discriminant is
$`\varpi^{2k}`$ times the maximal-order discriminant. Applying
this to $`S_{\mathfrak a}`$, whose discriminant is
$`(\delta)\mathfrak a^{-2}`$, shows that
$`\mathfrak a\mid\mathfrak f`$ and its conductor is
$`\mathfrak f/\mathfrak a`$.

For $`T_{\mathfrak c}=O_F+\mathfrak cO_K`$, the finite-idelic
class-group sequence gives

```math
 \frac{h(T_{\mathfrak c})}{w(T_{\mathfrak c})}
 =\frac{h_K}{w(O_K)}\,N\mathfrak c
       \prod_{\mathfrak p\mid\mathfrak c}
                    (1-\chi_K(\mathfrak p)/q_{\mathfrak p}).
 \tag{IG9}
```

In detail, extension to $`O_K`$ gives a surjection on the invertible
ideal class groups. Its kernel is the quotient of
$`\widehat O_K^\times/\widehat T_{\mathfrak c}^\times`$ by the
image of $`O_K^\times/T_{\mathfrak c}^\times`$. The latter unit
index cancels upon dividing the class number by $`w(T_{\mathfrak c})`$.
At $`\mathfrak p^k\Vert\mathfrak c`$ the former index is
$`q^k(1-\chi_K(\mathfrak p)/q)`$. This follows by counting
units modulo $`\mathfrak p^kO_K`$ in the split, unramified and
ramified quadratic algebras, respectively. It holds also in
residue characteristic two.

For clarity, the CM class-number normalization is

```math
 \frac{h_K}{h_Fw(O_K)}
   =\frac{2\sqrt{DR_K}}{(2\pi)^d}L_F(1,\chi_K).
 \tag{IG10}
```

With $`w_K=|\mu(K)|`$ and
$`Q_K=[O_K^\times:\mu(K)O_F^\times]`$, one has
$`w(O_K)=w_KQ_K/2`$ and
$`\mathop{\mathrm{Reg}}_K=2^{d-1}\mathop{\mathrm{Reg}}_F/Q_K`$.
Dividing the analytic class-number formulas for $`K`$ and $`F`$
therefore proves IG10, with the doubled complex logarithms in the
regulator. These are the same conventions as the
[CM residue conversion HT3](auxiliary-norm-one-class-mass.md#2-exact-residue-and-regulator-conversion).
No estimate for $`L_F(1,\chi_K)`$ is used.

Define the explicit conductor factor

```math
 \mathcal E_K(\mathfrak c)
  =\prod_{\mathfrak p^k\Vert\mathfrak c}
       \left(1+\frac{(1-\chi_K(\mathfrak p))(1-q_{\mathfrak p}^{-k})}
                        {q_{\mathfrak p}-1}\right),
 \qquad \mathcal E_K(O_F)=1.
```

Indeed a geometric sum at each prime gives

```math
 \sum_{\mathfrak b\mid\mathfrak c}N\mathfrak b
 \prod_{\mathfrak p\mid\mathfrak b}(1-\chi_K(\mathfrak p)/q_{\mathfrak p})
 =N\mathfrak c\,\mathcal E_K(\mathfrak c).
```

Combining IG1, IG3, IG9 and IG10 gives

```math
 \boxed{\displaystyle
 \sum_i\pi_i r_i(\nu,\mu,\rho)
 =(8\pi^3)^dD^{-5/2}
   \frac{\sqrt{|N\delta|}\,L_F(1,\chi_K)}{\zeta_F(2)^2}
   \sum_{\mathfrak a\mid\mathfrak g}
                  \mathcal E_K(\mathfrak f/\mathfrak a).}
 \tag{IG11}
```

In particular

```math
 \tau_F(\mathfrak g)
 \le\sum_{\mathfrak a\mid\mathfrak g}\mathcal E_K(\mathfrak f/\mathfrak a)
 \le\tau_F(\mathfrak g)
       \prod_{\mathfrak p\mid\mathfrak f}
                    \frac{1+q_{\mathfrak p}^{-1}}{1-q_{\mathfrak p}^{-1}}.
 \tag{IG12}
```

Here $`\tau_F`$ is the ideal divisor count. The cancellation
$`N\mathfrak a\,N(\mathfrak f/\mathfrak a)=N\mathfrak f`$
is what removes the larger divisor-norm loss.

## 6. A uniform upper bound on bounded Salem families

Suppose now that $`F`$ ranges over even-degree trace fields of
Salem numbers of measure at most a fixed $`B`$, with $`d\to\infty`$.
For every fixed $`\varepsilon>0`$, uniformly over all the Gram
triples in IG2, the exact formula implies

```math
 \sum_i\pi_i r_i(\nu,\mu,\rho)
 \le (8\pi^3)^dD^{-5/2+\varepsilon}
        |N\delta|^{1/2+\varepsilon}\exp(o_{B,\varepsilon}(d)).
 \tag{IG13}
```

Here the CM extension $`K`$ is allowed to vary with the triple.
Its quadratic character has arithmetic conductor $`DR_K`$ and
completed gamma factor $`\Gamma_{\mathbb R}(s+1)^d`$.
It is a nontrivial entire degree-one member of the family in
[UL1–UL2](uniform-tempered-edge-lower-bound.md#2-uniform-near-one-upper-and-derivative-bounds).
The sparse Euler bound
[LF7](relative-lvalue-damping.md#3-an-euler-product-with-subexponential-growth)
is over $`F`$ and is independent of this choice of character.
Choosing the fixed strip width sufficiently small gives, for
each fixed $`\eta>0`$,

```math
 L_F(1,\chi_K)
 \le (D|N\delta|)^\eta\exp(o_{B,\eta}(d)).
```

Indeed $`R_K\le|N\delta|`$, and the factor $`e^d`$ in UL1
is absorbed by a fixed power of $`D`$ using the elementary
discriminant lower bound. No exceptional-zero exclusion is
needed for this upper estimate.

For completeness, the other factors admit a uniform ideal bound.
For any fixed $`\eta>0`$, choose a constant cutoff $`Q_\eta`$
so that, for $`q>Q_\eta`$ and $`k\ge1`$,
$`k+1\le q^{\eta k}`$ and
$`(1+q^{-1})/(1-q^{-1})\le q^\eta`$.
The number of prime ideals below this cutoff is
$`o_B(d)`$ by LF6. For those primes the quantities
$`(k+1)q^{-\eta k}`$ are bounded uniformly in $`k`$, and the
Euler quotient is at most three. Hence

```math
 \tau_F(\mathfrak g)\mathcal E_K(\mathfrak f)
 \le (N\mathfrak g\,N\mathfrak f)^\eta
                         \exp(o_{B,\eta}(d))
 \le |N\delta|^\eta\exp(o_{B,\eta}(d)).
```

Each local factor of $`\mathcal E_K`$ is nondecreasing in the
conductor exponent, so the sum in IG11 is at most
$`\tau_F(\mathfrak g)\mathcal E_K(\mathfrak f)`$.
Use $`\mathfrak g\mid\mathfrak f`$, the discriminant identity
and $`\zeta_F(2)\ge1`$ in IG11. Taking $`\eta`$ smaller
than $`\varepsilon/2`$ proves IG13. Its error is uniform in the
conductor and entries of the Gram matrix.

## 7. What this certifies for short returns

Let $`\mathscr G`$ be any finite set of triples satisfying IG2,
and let $`\mathcal A(\nu,\mu,\rho)`$ denote the right side of
IG11. Since a represented ordered pair has at least its distinct
negative, the actual probability of a class representing some
triple in $`\mathscr G`$ satisfies

```math
 \sum_{i:\,\exists(\nu,\mu,\rho)\in\mathscr G,\ r_i>0}\pi_i
 \le\frac12\sum_{(\nu,\mu,\rho)\in\mathscr G}
                         \mathcal A(\nu,\mu,\rho).
 \tag{IG14}
```

Thus a bound for this explicit sum, or its IG13 majorant, is a genuine genus-mass
shortage estimate for the specified independent pairs. It does
not require assigning uniform residue density to an archimedean
box. The finite-field calculation in
[LC1–LC5](local-density-of-the-two-projected-unit-vectors.md)
addresses a different, necessary completion test.

To turn IG14 into a collar, the set must cover all positive
definite quaternion Gram matrices allowed by the real bounds,
the binary completion HM5 and the actual source records. The
variation of $`K`$, its conductors and its class numbers must
remain in that summation. Completing a pair to a marked isometry
is still a further condition; dropping that condition gives an
upper count, not an equality of pair counts and geodesic returns.

There is also a necessary dependent sector. If $`\nu>0`$ and
$`\rho^2=4\nu\mu`$, definiteness gives
$`c=(\rho/(2\nu))b`$. The integral condition is exactly

```math
 b\in M_i,\qquad (\rho/(2\nu))b\in M_i,\qquad N_Bb=\nu.
```

This is a one-vector problem. Cases with one projected vector zero are
one-vector problems as well. They are not excluded by the
geometry: the explicit returns in
[ER1](explicit-returns-of-the-principal-salem-axis.md#the-integral-isometry)
fix a spacelike binary line and mix only the other binary
direction with one quaternion line. Their two projected vectors
therefore lie on that one quaternion line. An independent-pair
shortage alone cannot exclude all short returns.

## Sources and review scope

The derivation above is a supporting application of classical
quaternion embedding counts, not a new claim about their prior
status. The actual primary text read was Voight's *Quaternion
Algebras*, printed pp. 536–541: Theorem 30.4.7 and its complete
proof, the type grouping in 30.4.20–21, and Proposition 30.5.3(a)
with both displayed proofs. The full book and the external
reduced-norm theorem were not audited. The proper genus mass,
normalizer weights, CM residue conventions, LF6–LF8 and UL1–UL2
were reopened in the linked saved notes. The author read the
complete saved proof. Scoped Markdown, repair idempotence, all
nine local link targets, control-byte and terminal-newline checks
passed. An additional exact enumeration of triangular lattice
normal forms checked IG6 in 207 cases over residue sizes two,
three and five; the argument in Section 3 is the proof.
Independent review of this complete source-specific derivation
is pending. No quantitative larger
collar, covariance lower bound or Mahler gap is asserted.
