# Nondihedral shifted Hecke correlations at maximal order

A principal Salem collar witness forces a large shifted Hecke sum on an actual **nondihedral** eigensystem of the original maximal quaternion order. One congruence condition on the summation variable annihilates every dihedral eigensystem simultaneously. If the coefficient at one prime is also taken with a specified square factor removed, the same box must give large sums on a growing number of eigensystems with distinct, quantitatively separated parameters at that prime. Both conclusions follow from the zero of the physical Brandt kernels at the missing pair. [The missing pair and the original correlation HA9–HA10](hecke-amplification-on-large-collar-pairs.md#a-shifted-hecke-sum-forced-by-any-principal-witness).

Use the actual principal packet of HA9, with bounded Salem measure $\lambda\le B$, even trace degree $d\to\infty$, discriminant $D$ satisfying $D^{1/d}\to\infty$, and the totally definite quaternion algebra split at every finite place. On a fine spinor label use $Y$, probabilities $\mu_x=1/(M u_x)$, and $M=D^{3/2+o_B(1)}$. The norm-one stabilizers satisfy $u_x\le2\max(60,16d^2)$. The simultaneous eigenspaces are those of the commuting self-adjoint exact determinant operators $T(\xi,\mathfrak t)$. Write $A=N((\xi)\mathfrak t^2)$ and $L(\xi,\mathfrak t)=T(\xi,\mathfrak t)/\sqrt A$ when this ideal is integral. The eigenvalue on constants is $\sigma_1((\xi)\mathfrak t^2)/\sqrt A$. On nonconstant eigenspaces its modulus is at most $\tau_F((\xi)\mathfrak t^2)$. [Exact product law BP2](brandt-projectors-in-the-principal-period-adjoint.md#the-algebra-of-all-fractional-norm-rows). [Temperedness of the actual constituents](brandt-mixing-for-realized-rank-one-returns.md#tempered-spectrum-and-the-local-norm).

## A single congruence excludes every dihedral system

At a prime $\mathfrak p$ of norm $q$ define $E_j=L(1,\mathfrak p^j)$, $X_{\mathfrak p}=E_1$. Thus $E_0=I$ and $X_{\mathfrak p}$ has eigenvalue $x_0=q+1+q^{-1}$ on constants. The product law gives $X_{\mathfrak p}E_j=E_{j+1}+E_j+E_{j-1}$ for $j\ge1$. In particular $E_j$ is a monic degree-$`j`$ polynomial in $X_{\mathfrak p}$. The centered parameters lie in $[-1,3]$: outside that interval the recurrence has a root of modulus greater than one, whose coefficient cannot vanish. Otherwise the decaying root would be $E_1=X_{\mathfrak p}$ in scalar coordinates; its reciprocal would then be $-1$, contrary to strict decay. Exponential growth contradicts the tempered bound $|E_j|\le2j+1$.

For every normalized exact determinant operator there is the identity
```math
 L(\xi,\mathfrak t)^2
   =\prod_{\mathfrak p^e\parallel(\xi)\mathfrak t^2}
                       (E_0(\mathfrak p)+\cdots+E_e(\mathfrak p)).
                                                                        \tag{MH1}
```
Indeed squaring by BP2 gives terms $`N\mathfrak c\,T(\xi^2,\mathfrak t^2\mathfrak c^{-1})/A`$ for divisors $\mathfrak c$ of $\mathfrak n=(\xi)\mathfrak t^2$. A central rescaling by $\xi$ identifies the term with $L(1,\mathfrak n\mathfrak c^{-1})$. Distinct-prime factors then multiply with no cross terms. In particular if $X_{\mathfrak p}=-1$, then $E_j=(-1)^j$ and every normalized exact determinant eigenvalue with odd effective exponent at $\mathfrak p$ vanishes. This identity retains generator and ideal-class data at every prime.

Here a dihedral system means one arising from a cuspidal quadratic automorphic induction in the norm-one packet. The weight-two discrete series at all real places require the inducing extension $`K/F`$ to be totally imaginary: at a split real place the induced parameter would be reducible. At every finite place a lift to $`\mathrm{GL}_2(F_v)`$ contains a vector invariant under $`\mathrm{SL}_2(O_v)`$. That compact subgroup is normal in $`\mathrm{GL}_2(O_v)`$, whose quotient by it is $`O_v^\times`$. Decompose the invariant vectors under this compact abelian quotient and extend one constituent character to $`F_v^\times`$. Twisting by its inverse through the determinant gives a hyperspecial-fixed vector. Thus the projective local parameter is unramified, including at dyadic places. If $`K_v/F_v`$ were ramified, an inertia element outside the inducing subgroup would act antidiagonally on the two inducing lines. Such an element is never scalar. Consequently $`K`$ is unramified at all finite places. At any inert place its Frobenius acts antidiagonally, so its two eigenvalues have ratio $`-1`$. On the normalized even sphere $`X_{\mathfrak p}`$ the eigenvalue is the sum of this ratio, one, and its reciprocal, hence $`-1`$, unchanged by any determinant twist. This applies to each constituent of such a restriction, including when the local restriction splits. [Labesse and Langlands, *L-indistinguishability for SL(2)*](https://publications.ias.edu/sites/default/files/l-indistinguishability-for-sl2_rpl_0.pdf). [Norm-one lifting and definite transfer used in BM4](brandt-mixing-for-realized-rank-one-returns.md#tempered-spectrum-and-the-local-norm).

Let $\delta=(\lambda-\lambda^{-1})^2$, and let $\mathfrak r$ be the squarefree parity ideal of $(\delta)$. Its norm is $\exp(o_B(d))$ since $N\mathfrak r\le |N\delta|=\exp(o_B(d))$. In the narrow ideal group modulo squares, $[\mathfrak r]=[(-\delta)]$. For the character of every CM quadratic $K/F$ unramified at finite places,
```math
                       \chi_K(\mathfrak r)=-1.                            \tag{MH2}
```
Indeed $-\delta$ is negative just at the primary place, and every infinite local character of $K/F$ is the sign. The global principal idele has trivial character. Therefore at least one prime of $\mathfrak r$ is inert in every such $K$, allowing the prime to depend on $K$. When $\mathfrak r=O_F$, (MH2) rules out all these fields. [The parity ideal and the marked normal](saturated-unit-orthogonal-perpendiculars.md#exact-integral-parametrization). [The spinor character on the indicated principal ideal SCV4](spinor-component-energy-of-the-quaternion-period.md#a-bound-on-each-quaternion-spinor-label-before-joining-components).

Use the HA9 inner box $H/2\le w_0\le H$, $|w_\sigma|\le1/2$ at the other places, with $w=1+2\delta k$, $\nu_k=k(1+\delta k)$. First impose $v_{\mathfrak p}(k)=1$ at each $\mathfrak p\mid\mathfrak r$. One may select a single admissible residue class modulo $\mathfrak r^2$, by the Chinese remainder theorem. Then $1+\delta k$ is a unit at all these primes. It follows from (MH1)–(MH2) that on every dihedral system
```math
 L_\alpha(k,O_F)L_\alpha(1+\delta k,O_F)
                    =L_\alpha(\nu_k,O_F)=0\quad\text{for every such }k. \tag{MH3}
```
Subscripts denote joint eigenvalues. At a principal witness take the height $H=D^{5/4+o_B(1)}$ and missing pair $x,y$ supplied by HA10. On this selected box $n'=D^{3/4+o_B(1)}$. In fact the translated box estimate of LR3 on a residue class modulo $\mathfrak d$ gives at least $C_B^{-d}H/(\sqrt D N\mathfrak d)$ points as soon as $H\ge C_B^dD N\mathfrak d$. The upper bound is the unrestricted HA9 count; here $N\mathfrak d=(N\mathfrak r)^2$. All rows have $\sqrt{|N\nu_k|}\ge C_B^{-d}H$. The sum of their normalized matrices vanishes at $x,y$ while its constant eigenvalue is at least $C_B^{-d}Hn'$. Testing the centered matrix on normalized point masses gives operator norm at least $C_B^{-d}Hn'\sqrt{\mu_x\mu_y}$. Thus some nonconstant, nondihedral system satisfies
```math
 \left|\sum_{k} L_\alpha(k,O_F)L_\alpha(1+\delta k,O_F)\right|
                 \ge (n')^{2/3-o_B(1)} .                                \tag{MH4}
```
This uses the original operators, with no factor removed. The congruence can be fixed from the field before the missing pair or the spectrum is known. [Uniformity of LR3 for translated fractional ideal boxes](realized-rank-one-perpendiculars.md#a-uniform-lower-estimate-in-a-translated-box).

## Two marked primes can be necessary

Take $F=\mathbb Q(\sqrt{15})$ and the Salem root with $\lambda+\lambda^{-1}=2+\sqrt{15}$. Its trace conjugate is in $(-2,2)$ and its irreducible polynomial is $X^4-4X^3-9X^2-4X+1$. Here $\delta=15+4\sqrt{15}$ has norm $-15$, so the parity ideal consists of the single primes above 3 and 5. The CM fields $F(\sqrt{-3})$ and $F(i)$ both have absolute discriminant $60^2$, the product of their three quadratic discriminants; hence they are unramified over $F$ at every finite prime. Their inert primes among the two marks are respectively the prime above 5 alone and the prime above 3 alone. At 3 use $\sqrt{-5}$ in the first biquadratic field, and at 5 use $\sqrt{-3}$; in the second field use $i$ at both places. Thus a test of (MH2) using a single marked prime misses one of these fields.

For instance $k=75+19\sqrt{15}$ has norm 210 and $1+\delta k$ has norm 1381, giving valuation one for $k$ at both marks. The height is $w=4531+1170\sqrt{15}$. Its compact conjugate lies strictly between $-1/2$ and $1/2$, as follows by squaring $2\cdot4531-1<2\cdot1170\sqrt{15}<2\cdot4531+1$. Its primary value lies between 9061 and 9063, in the inner box for $H=10000$. The example verifies the two-prime arithmetic test independently of whether either field supplies a particular cuspidal eigenform.

## Keeping many distinct parameters on the same box

Fix any prime $\mathfrak p\mid2$ of norm $q\le2^d$. For integer $m\ge1$ impose $v_{\mathfrak p}(k)=2m+\mathbf1_{\mathfrak p\mid\mathfrak r}$ and keep valuation one at all other primes of $\mathfrak r$. Fix one residue attaining these valuations. Its modulus has norm at most $(N\mathfrak r)^2 q^{2m+1}$. Denote its inner-box size again by $n'$, and form the single shifted sum
```math
 s_\alpha=\sum_k L_\alpha(k,\mathfrak p^{-m})
                       L_\alpha(1+\delta k,O_F).
                                                                          \tag{MH5}
```
The first effective norm ideal has been divided by $\mathfrak p^{2m}$. The two effective ideals are still coprime, so the operator for each summand is $L(\nu_k,\mathfrak p^{-m})$. Its effective exponent remains odd at every prime of $\mathfrak r$. Thus all dihedral systems again give identically zero. Let $S$ be the sum of these operators and $Z$ its eigenvalue on constants. The row sum gives $Z\ge C_B^{-d}H n'/q^m$.

For every real polynomial $F$ of degree at most $m$ one has
```math
                          (F(X_{\mathfrak p}) S)(x,y)=0.                  \tag{MH6}
```
It suffices to check $F=E_j$ for $0\le j\le m$. By BP2 all the terms of the product with a summand are positive multiples of $T(\nu_k,\mathfrak p^{j-m}\mathfrak c^{-1})$, where $\mathfrak c$ is an integral common divisor of the two effective ideals. The factor $\mathfrak p^{j-m}\mathfrak c^{-1}$ contains $O_F$, so the quaternion vectors counted form a subset of the original shell of $T(\nu_k,O_F)$. That shell is empty at the physical pair $x,y$. The argument covers also $\mathfrak p\mid\mathfrak r$, where the single residual exponent may introduce one more term.

For any $R\le m$ prescribed parameters $a_1,\ldots,a_R\in[-1,3]$ use the polynomial
```math
 F(t)=\prod_{i=1}^R(t-a_i)\,\mathcal C_{m-R}((t-1)/2),
```
where $\mathcal C_j(\cos\theta)=\cos(j\theta)$. On the centered interval its absolute value is at most $4^R$. At $x_0$, each linear factor is at least $q(1-1/q)^2$ and the Chebyshev factor is at least $q^{m-R}/2$. In (MH6) subtract the constant projector of eigenvalue $F(x_0)Z$ and use the two point masses as in (MH4). Thus there is a nonconstant system with $X_{\mathfrak p}$-parameter $t_\alpha$ different from every $a_i$, satisfying
```math
      |s_\alpha|\ge C_B^{-d}16^{-R} H n'/M .                             \tag{MH7}
```
It is nondihedral by (MH3) applied to the effective exponents in (MH5). Moreover, for $R\ge1$ the same system can be chosen with $\min_i|t_\alpha-a_i|\ge C_{B,K}^{-d}16^{-R}H/M$ when $H\le D^K$. Indeed $|s_\alpha|\le C_{B,K}^d n'$ by the polynomial-range divisor bound, and $|F(t)|\le4^{R-1}\min_i|t-a_i|$ on the centered interval. Both estimates follow at the system maximizing $|F(t_\alpha)s_\alpha|$. [Uniform divisor bound at polynomial ideal norm](second-moment-of-realized-rank-one-returns.md#a-genus-mean-with-an-exponential-constant-at-polynomial-discriminant-size).

Iterate (MH7) with the already obtained parameter values as the list. For example take $m=\lfloor\sqrt{\log D/d}\rfloor$. Then $m\to\infty$, $q^{2m+1}=D^{o(1)}$, and $16^m=D^{o(1)}$. The single sum (MH5) reaches $(n')^{2/3-o_B(1)}$ on at least $m+1$ distinct nondihedral parameter values, mutually separated by $D^{-1/4-o_B(1)}$. This holds for every choice of the prime above two, with the box chosen for that prime. An estimate valid after discarding a bounded number of eigensystems would already exclude this mechanism if it gave a fixed power saving below the threshold for the remaining nondihedral sums (MH5).

There is also an exact sign constraint. Let $k_\alpha(x,y)$ be the probability kernel of the joint projector and group the nonconstant systems by $t=t_\alpha$. The real signed weights $w_t=-\sum_{\alpha:t_\alpha=t} k_\alpha(x,y)s_\alpha/Z$ satisfy $\sum_t w_t F(t)=F(x_0)$ for all polynomials of degree at most $m$, by (MH6). In increasing order of $t$, the nonzero weights have at least $m$ sign changes. Otherwise a polynomial of degree at most $m-1$, with one root in each sign-change gap, would have the sign of $w_t$ on its support after an overall choice of sign. Multiplying by $x_0-t$ would give a strictly positive weighted sum but zero evaluation at $x_0$.

All these nondihedral modes are required by a missing physical pair. The period adjoint may occupy different eigenspaces. Bounds on the remaining nondihedral correlations at maximal order, or an absolute lower bound for the desired period, are still needed to decide the Salem-gap criterion.

## The dihedral projector at individual ideal classes

There is an unconditional local estimate, independent of a collar assignment. For a joint spectral subspace $U$ let $p_U(x)=\langle P_U e_x,e_x\rangle$ with $e_x=\mathbf1_x/\sqrt{\mu_x}$. Thus $p_U(x)$ is the projection mass of a unit atom; if $k_U$ is its probability kernel then $p_U(x)=\mu_x k_U(x,x)$. Let $`U_*`$ consist of all centered joint eigenspaces with $X_{\mathfrak p}=-1$ at **some** $\mathfrak p\mid\mathfrak r$, so it contains all dihedral constituents. On every fine spinor label, outside a set of $\mu$-probability at most $D^{-1/4+o_B(1)}$, one has
```math
                 p_{U_*}(x)\le C\frac{\log N\mathfrak r}{\log D}
                              =\frac{o_B(d)}{\log D}.                    \tag{MH8}
```
The empty set of primes gives the zero projection. This bound applies even when several CM fields are inert at the same place. In particular any unit vector $f$ in their combined subspace has $`\mu_x|f(x)|^2\le p_{U_*}(x)`$ at each of the retained points.

For the proof let $R_x=B_F\cap x\widehat R x^{-1}$ be the maximal order at $x$, and fix an integral ideal $\mathfrak a$ of norm $A\le D^K$. The number $n_{\mathfrak a}(R_x)$ of noncentral norm-one elements in $\mathfrak a^{-1}R_x$ satisfies the conditional estimate
```math
 \mathbb E_{x\sim\mu} n_{\mathfrak a}(R_x)
 \le C_{B,K}^d D^{-1} A(1+\sqrt A + A/\sqrt D).                        \tag{MH9}
```
In (BP1) count independent vectors $b\in M_{xy}$, $c\in\mathfrak a^{-1}M_{xy}$ with both norms one. The first vector implies $x=y$ as classes: an integral matrix of determinant one is locally invertible, and $b$ then gives a rational norm-one identification. On the diagonal $M_{xx}=R_x$, and each of its $u_x$ units identifies independent second vectors with the noncentral norm-one elements in $\mathfrak a^{-1}R_x$ by left multiplication by $b^{-1}$. Thus the conditional proper-genus mean of this pair count is **exactly** $M^{-1}\mathbb E_\mu n_{\mathfrak a}(R_x)$ because $\mu_x^2u_x=\mu_x/M$.

For each polar trace $\rho$ the conditional mean of these independent pairs is at most twice its full proper-genus mean. More explicitly the trace restriction and the two fractional-ideal tests are invariant under the local integral proper isometries. Unfold the characteristic function of this pair orbit against a fine spinor character as in SCV4. Its stabilizer contains the torus of the totally imaginary field $F(\sqrt{\rho^2-4})$. A nontrivial character can survive only for that quadratic field: for any distinct character field a prime split in the pair field and inert in the character field gives a stabilizer element of character $-1$. Every surviving nontrivial character takes value $-1$ on $[(-\delta)]$. Consequently the sum of the conditional counts on a label and its translate by that class is twice the full mean. Positivity gives the bound, uniformly in the label and the fractional lattice. [Spinor-character unfolding and the two-label identity](spinor-component-energy-of-the-quaternion-period.md#a-bound-on-each-quaternion-spinor-label-before-joining-components).

Here $\rho\in\mathfrak a^{-1}$ has $|\rho_\sigma|<2$ at all embeddings, and the effective discriminant is $(\rho^2-4)\mathfrak a^2$ of norm at most $4^d A^2$. The projective Gram estimate DCQ2 bounds the global mean at each trace by $C_{B,K}^dD^{-5/2}A$ with no principality condition on $\mathfrak a$. GI1 counts at most $C^d(1+\sqrt A+A/\sqrt D)$ traces. Summation and multiplication by $M$ give (MH9). [Two fractional ideals and the effective discriminant DCQ2](centered-quaternion-coefficients-across-diagonal-cusps.md#quaternion-pairs-with-two-fractional-ideals). [Ideal lattice count GI1](gaussian-interpolation-for-short-perpendiculars.md#primal-and-dual-estimates).

Take $h_{\mathfrak p}=\lfloor\log D/(4\log q)\rfloor$ and $\mathfrak a=\mathfrak p^{2h_{\mathfrak p}}$ for each $\mathfrak p\mid\mathfrak r$. Each $A\le D^{1/2}$, so Markov's inequality and (MH9) show that $n_{\mathfrak a}(R_x)=0$ for all these primes outside probability $D^{-1/4+o_B(1)}$. This union bound uses $\omega(\mathfrak r)\le\log N\mathfrak r/\log2=o_B(d)$. Also $\log q=o_B(d)$ uniformly on this support, so all the chosen depths grow.

At such an $x$ consider one of these primes and write $h=h_{\mathfrak p}$. The vertices of even tree distance at most $2h$ from the base vertex inject into $Y$ by varying the $\mathfrak p$ component of $x$. If two vertices coalesced, a rational norm-one $g$ would identify them. Away from $\mathfrak p$ it would lie in $R_x^1$. At $\mathfrak p$ it would move the vertex of $R_x$ by at most $4h$. By the determinant-one elementary divisors $(-j,j)$ this means $g\in\mathfrak p^{-2h}R_x$. Such a $g$ is $\pm1$ by construction, and central elements fix all vertices. The same bound applied to an element fixing any one of these vertices shows that its stabilizer is exactly $`\{\pm1\}`$. All the corresponding atoms thus have the same probability as $x$.

For $1\le j\le h$ set $V_j=(E_j-q^{-1}E_{j-1})/\sqrt{1+q^{-1}}$. This is the normalized single sphere of radius $2j$, since subtracting the inner spheres leaves $q^{-j}$ times its indicator. The sphere has $(1+1/q)q^{2j}$ vertices. Consequently $e_x,V_1e_x,\ldots,V_he_x$ are orthonormal by the injection and equal atom weights. On the full $X_{\mathfrak p}=-1$ eigenspace $V_j$ takes value $(-1)^j\sqrt{1+1/q}$. Applying Bessel's inequality to the unit normalization of the projection of $e_x$ to that eigenspace gives
```math
       p_{\{X_{\mathfrak p}=-1\}}(x)
                     \le \frac{1}{1+h_{\mathfrak p}(1+1/q)} .
```
The inequality also holds for a zero projection. Since the prime operators commute, the projector of the union of these spectral events is bounded by the sum of their projectors. Summing the displayed bound and using $\sum_{\mathfrak p\mid\mathfrak r}\log N\mathfrak p=\log N\mathfrak r$ proves (MH8).
