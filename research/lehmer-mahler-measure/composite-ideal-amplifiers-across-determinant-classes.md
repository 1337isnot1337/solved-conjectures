# Composite ideal amplifiers across determinant classes

Let $F$ be a totally real Salem trace field of even degree $d$, with discriminant $D$, Salem number at most $B$ and $D^{1/d}\to\infty$. Use the totally definite quaternion algebra split at every finite prime. Fix any fine quaternion spinor label in the principal binary packet. Its norm-one class set $Y$ has $N$ points, with probability $\mu_x=1/(Mu_x)$, mass $M=D^{3/2+o_B(1)}$ and norm-one stabilizer orders $u_x\le 2\max(60,16d^2)$. Let $P_\alpha$ be the simultaneous spectral projectors of all fractional exact-determinant Brandt matrices, $e_x=\mathbf1_x/\sqrt{\mu_x}$ and $p_\alpha(x)=\langle e_x,P_\alpha e_x\rangle$. The centered projectors exclude the constant system. For either the uniform law on $Y$ or the probability $\mu$, every fixed $s\ge1$ satisfies

```math
 Z(x)=\max_{\alpha\ne0}p_\alpha(x),\qquad
 \mathbb E_x Z(x)^s\le D^{-s/(2s+4)+o_{B,s}(1)}.                     \tag{CA1}
```

This is an unconditional estimate for the actual maximal order. The bank tests composite ideals in different determinant classes, retaining a large local response even when the first Hecke coefficient vanishes. The exponent for the first moment is $-1/6$ and for the second it is $-1/4$. Markov's inequality applies to the maximum at each site, so the same exceptional set suffices for all joint eigenspaces. [Normalized quaternion kernels BP1–BP6](brandt-projectors-in-the-principal-period-adjoint.md). [Prime bank, stabilizer weights and mean excess of returning paths PA1–PA5](prime-ideal-amplifiers-for-the-maximal-order-projectors.md).

## Correspondences between determinant classes

Use the union of the right ideal class sets of the chosen maximal order, one set for each fractional determinant **ideal**, taking the left quotient by the rational group of reduced norm one. Equivalently the union is $B^1(F)\backslash B^\times(\mathbb A_f)/\widehat R^\times$, where in this formula $B$ denotes the quaternion algebra. On the norm-one-ideal sector this gives $Y$, since local order units realize every unit determinant. Give each sector reciprocal-stabilizer measure divided by the same $M$. For a fractional ideal $\mathfrak t$ let $C_{\mathfrak t}$ send a right ideal to its central multiple by $\mathfrak t$. For a totally positive $\nu$ let $L_\nu$ be left multiplication by a rational quaternion of reduced norm $\nu$. The reduced norm theorem supplies one, and its choice disappears on the left quotient. The operators transport masses and are unitary between sectors. Their products satisfy $L_\nu L_\eta=L_{\nu\eta}$ and $L_\nu^2=C_{(\nu)}$, the latter by choosing the scalar quaternion $\nu$. Use operators on vectors in the forward direction under these transports.

For an integral ideal $\mathfrak n$ let $H_{\mathfrak n}$ send a site along the primitive right sublattices of relative index $\mathfrak n$, normalized by the square root of the primitive degree. At a prime of residue size $q$ and exponent $j>0$ the degree is $q^j(1+q^{-1})$. In ordinary function coordinates the forward operator is the adjoint of the outgoing sum on tests. For the reciprocal-stabilizer adjoint, orbit-stabilizer counting reverses each incidence. A primitive sublattice $U\subset X$ at index $\mathfrak n$ gives the primitive sublattice $\mathfrak n X\subset U$ at the same index. The free degrees in the two directions coincide. Consequently

```math
 H_{\mathfrak n}^*=C_{\mathfrak n}^{-1}H_{\mathfrak n}.
```

The sphere operators commute with the central and rational left transports. Their pairwise commutation follows by projecting local chains to the radial sphere convolution on the regular tree, and the terminal tree vertex and terminal determinant ideal determine the terminal lattice. Local operators at different primes act independently. This is the lattice-chain proof of the exact product law BP2 before fixing the terminal determinant.

Write $G=|\mathrm{Cl}^+(F)/\mathrm{Cl}^+(F)^2|$. For a class $g$ in this quotient fix a fractional ideal $\mathfrak d_g$ representing it. For an index $\mathfrak n$ in this class choose $\nu$ totally positive and $\mathfrak t$ fractional with $\mathfrak n=(\nu)\mathfrak t^2\mathfrak d_g$. Define

```math
 V_i=L_\nu^{-1}C_{\mathfrak t}^{-1}H_{\mathfrak n},\qquad
 V_i^*=C_{\mathfrak d_g}^{-1}V_i.                                      \tag{CA2}
```

The second formula is an identity on the union. Starting in $Y$, $V_i$ has target determinant ideal $\mathfrak d_g$. The same statement holds after twisting $V_i$ by any of the $G$ degree-one permutations in PA5, which are commuting involutions on the union. For $i,j$ in this class, $`V_i^*V_j`$ on $Y$ is a self-adjoint operator in the original exact-determinant algebra. Indeed a chain ending at determinant ideal one has its rational reduced norm prescribed by the two left factors, and local sphere convolution sorts it into primitive radii with that rational normalization. Each primitive sum lies in the exact algebra by subtracting the imprimitive divisors from the cumulative sums of BP2. Commutativity and CA2 give

```math
 (V_i^*V_j)^2=(V_i^*V_i)(V_j^*V_j).                                   \tag{CA3}
```

For any unit vector $f$ in a joint eigenspace, the real Gram matrix of $V_i f$ therefore attains equality in Cauchy–Schwarz for each pair. All its nonzero vectors in this target sector lie on one line. For a unit vector $f_g$ on that line choose scalars with $V_i f=v_i f_g$. If $v_i\ne0$, then $`V_i^*f_g=\overline v_i f`$, since $`V_i^*V_i f=|v_i|^2 f`$. This includes repeated joint eigenvalues. The argument requires only scalar action of the exact algebra on its joint eigenspace.

For indices of norm at most $T^2$, two members of the bank in this class have point Gram matrix

```math
 \langle V_i e_x,V_j e_x\rangle=\mathbf1_{i=j}+R_{ij}(x),\qquad
 R_{ij}(x)\ge0,\qquad
 \mathbb E R_{ij}(x)\le E(T)=C_{B,K}^dD^{-1}(1+T+T^2/\sqrt D),        \tag{CA4}
```

for fixed polynomial range $T\le D^K$. The index $i$ specifies the chosen primitive ideal and one of its distinct determinant twists. On the free trees, distinct primitive spheres are disjoint. Distinct twists at the same sphere have nonsquare rational relative determinant, excluding scalar returns. Equal rows have free squared norm one. Every other path has a noncentral rational identification after returning to the original sector. The PA3 product estimate applies because the product of the two cumulative indices has norm at most $T^4$, its local divisor multiplicities cost $C_{B,K}^d$, and once the path closes in determinant ideal the rational correction is exactly the one used for a base-algebra row. Central scaling can replace one index by its reversed primitive sphere without changing its effective norm. Thus the two measures admitted by PA3 also give CA4. [Independent-pair bound for the diagonal with arbitrary fractional content](quaternion-endpoint-mixing-and-direct-self-returns.md#a-sharper-direct-return-estimate-from-the-maximal-order).

## A bank of enough integral ideals

Choose $T_0=D^{1/2+\eta}$ with fixed $0<\eta<1/2$, and $R=T_0^{1/d}$. Some translate of $[0,R]^d$ contains at least $T_0/\sqrt D$ embedded integers, by integrating its count over a fundamental domain. Subtract one of these points and add the integer $4\lceil R\rceil$. The resulting points are totally positive algebraic integers with all coordinates in $[4\lceil R\rceil-R,4\lceil R\rceil+R]$. Their norms are at most $9^dT_0$. Two giving the same ideal would have unit quotient with each conjugate strictly between $1/2$ and $2$, and the integer norm of its difference from one would have absolute value less than one. Thus the ideals are distinct. Retain $I=\lfloor T_0/\sqrt D\rfloor$ of them and put $T=9^dT_0$.

For each ideal $\mathfrak a$ retained, use a bank with the following finite options at each prime $\mathfrak p^e\Vert\mathfrak a$. If $e=1$, allow primitive radii $1,2$. If $e\ge2$, allow $2e-2,2e$. Form their products across the support. Every resulting index has norm at most $T^2$. The number of possible indices is at most $C_{B,K}^d I$ because each input has at most $\tau_F(\mathfrak a)$ choices. Conversely an index determines its support and at most two original exponents at each supported prime, so can come from at most $C_{B,K}^d$ inputs. These estimates use the uniform polynomial-range ideal divisor bound. [Effective divisor estimate SM3](second-moment-of-realized-rank-one-returns.md).

On a centered system let $t\in[-1,3]$ be the parameter of the normalized radius-two cumulative row $X_{\mathfrak p}$. Write $E_0=1,E_1=t$, $E_{j+1}=(t-1)E_j-E_{j-1}$. The amplitude of the primitive even radius $2j$, for $j\ge1$, is the absolute value of $w_j/\sqrt{1+q^{-1}}$, with $w_j=E_j-q^{-1}E_{j-1}$. The odd radius-one amplitude is $\sqrt{(1+t)/(1+q^{-1})}$. These formulas give the factor in $`\|V_i f\|`$ even for an index leaving $Y$, since in $`V_i^*V_i`$ all transports cancel centrally and the local squared amplitudes multiply. The radius-one square is the normalized two-step adjacency, with cumulative parameter $1+t$. [Local recurrence and square identity MH1](nondihedral-shifted-hecke-correlations-at-maximal-order.md#a-single-congruence-excludes-every-dihedral-system).

Put $w_0=1+q^{-1}$. Then the same recurrence holds for $w_j$ starting at $j=1$. Iterating it backwards, the coefficients expressing $w_0$ using $w_{e-1},w_e$ have absolute values at most $e,e-1$, since the Chebyshev polynomials of the second kind satisfy $|U_j((t-1)/2)|\le j+1$. Hence for $e\ge2$ one of the permitted radii has amplitude at least $1/(4e)$. For $e=1$ either $|t-q^{-1}|\ge1/4$ or $1+t\ge3/4$. Thus every input has one responsive index of amplitude at least $\prod_{\mathfrak p^e\Vert\mathfrak a}(8(e+1))^{-1}\ge C_{B,K}^{-d}$. After identifying repeated indices there are at least $C_{B,K}^{-d} I$ responsive members on **every** centered eigensystem. The small local amplitudes at different places may occur on the same eigensystem.

Let $B_g$ be the number of distinct bank indices in class $g$ and $k_g$ the number responsive on the chosen system in that class. Add all $G$ twists to each row. For $p=p_\alpha(x)>0$ take $f=P_\alpha e_x/\sqrt p$. In each class select the $Gk_g$ responsive rows and align their phases against $f_g$. Their sum applied to $e_x$ has squared norm at least $C^{-d}p G^2 k_g^2$ by CA3. Its upper bound by CA4 is $Gk_g$ plus the sum of $R_{ij}(x)$ over **all** pairs of tested rows in that class. Divide these inequalities by $B_g$ for nonempty classes and sum. Cauchy–Schwarz gives $\sum_g k_g^2/B_g\ge C^{-d} I$, while $\sum_g G k_g/B_g\le G^2$. The error is a common nonnegative function whose expectation before division by $G^2 I$ is at most $G^2 E(T)\sum_g B_g$. In particular

```math
 Z(x)\le C^d/I+\mathcal E(x),\qquad
 \mathbb E\mathcal E(x)\le C^d E(T).                                   \tag{CA5}
```

As $Z\le1$, its $`s`$th moment is at most $C_{B,K,s}^d(I^{-s}+E(T))$. Taking $\eta=1/(2s+4)$ balances $I^{-s}$ against $D^{-1}T^2/\sqrt D$ and proves CA1. The auxiliary determinant spaces enter only in estimating the projectors on the original, fixed maximal-order class set.

## The physical spectrum with critical collar weights

For the principal packet choose any admissible disjoint tube radii, and set $W=A_5(s)$ on the geometric records, pulled back to both ideal coordinates of every fine spinor label. For the centered normalized principal synthesis of PA9 put $`K_W=S_1D_WS_1^*`$. Then for fixed $1\le l<3/2$,

```math
 \mathrm{tr}(K_W^l)\le
 D^{3/2-l(2-l)/(2(3-l))+o_{B,l}(1)}.                                  \tag{CA6}
```

In particular the ordinary trace is at most $D^{5/4+o_B(1)}$. For $l=3-\sqrt3$, at most $D^{\sqrt3-1/2+(3-\sqrt3)\epsilon+o_B(1)}$ eigenvalues exceed $D^{-\epsilon}$. These bounds permit coherent linear combinations of different projectors. Returning the single uncentered principal mean adds at most one to the counting bound by singular-value interlacing.

To prove CA6, work temporarily at a fine label $b$. Write $P_{xy}^\alpha=\langle e_x,P_\alpha e_y\rangle$, $r_\alpha=\mathrm{rank}(P_\alpha)$, and form the nonnegative kernel in ordinary counting coordinates

```math
 J_{xy}=\sum_{\alpha\ne0}\frac{|P^\alpha_{xy}|^2}{r_\alpha},\qquad
 \Phi(x)=\sum_{\alpha\ne0}p_\alpha(x)^2\le Z(x).
```

The sums of rows and columns of $J$ are at most one since $\sum_y|P^\alpha_{xy}|^2=p_\alpha(x)$. Positivity of each projector and Cauchy–Schwarz give $J_{xy}\le\sqrt{\Phi(x)\Phi(y)}$. For every $a\ge1$ this yields

```math
 \sum_{x,y} J_{xy}^a\le\sum_{x,y}J_{xy}
     \Phi(x)^{(a-1)/2}\Phi(y)^{(a-1)/2}
     \le\sum_x\Phi(x)^{a-1}.                                           \tag{CA7}
```

Let $B_b$ compress multiplication by $W$ to the centered projector kernel span in $L^2(Y^2,\mu\otimes\mu)$. The orthonormal kernels are $P_{xy}^\alpha/\sqrt{\mu_x\mu_y r_\alpha}$. For an orthonormal eigenbasis of the compression, apply scalar Jensen to the squared absolute values of each eigenfunction against $\mu\otimes\mu$. Summing gives $\mathrm{tr}(B_b^l)\le\sum_{xy} W_{xy}^l J_{xy}$. The synthesis restricts to each conditional space by a map $A_b$ with $`\|A_b\|^2\le D^{-5/2+o_B(1)}`$ and range in that span. Conditional means vanish for every centered principal adjoint because all exact norm rows have constant first moment on all fine labels. The positive physical Gram is the average of $`A_b^*B_b A_b`$ over those labels with their equal masses $1/G$. The Schatten norm triangle inequality and scalar Jensen thus bound $\mathrm{tr}(K_W^l)$ by $D^{-5l/2+o_B(1)}$ times the average of $\mathrm{tr}(B_b^l)$. [Conditional synthesis and mean PA9](prime-ideal-amplifiers-for-the-maximal-order-projectors.md#eigenvalue-tail-for-coherent-inputs-and-the-physical-principal-output).

The critical volume moment and the ordinary-record stabilizer bound give $\sum_i W_i^{3/2}\le D^{5+o_B(1)}$ on all proper quaternion records. Indeed the total proper mass is $2M^2=D^{3+o_B(1)}$, the reciprocal-stabilizer probability moment is at most $3\pi/(2c_F)=D^{2+o_B(1)}$, and the stabilizer orders are polynomial in $d$. On any fine label a proper record has at most $G$ preimages in $Y^2$, by the simultaneous degree-one identifications. Allowing reversal costs at most two. Averaging over the $G$ labels before applying Hölder therefore gives

```math
 \frac1G\sum_b\sum_{xy}W_{xy}^{3/2}\le D^{5+o_B(1)}.                 \tag{CA8}
```

[Critical collar moment CV1](critical-volume-moment-of-principal-collars.md). [Ordinary count and stabilizer bounds QRC1–QRC3](ordinary-counts-and-stabilizers-of-quaternion-records.md). [Exact two-coordinate fibers](quaternion-endpoint-mixing-and-direct-self-returns.md#direct-returns-to-the-same-geometric-record).

Take $a=3/(3-2l)$, conjugate to $3/(2l)$, and $s=a-1$. Apply Hölder with the measure consisting of counting pairs and averaging labels. By CA7 the $`a`$th power of the kernel norm is at most $D^{3/2+o_B(1)}\sup_b\mathbb E_{x\sim\mathrm{Unif}(Y)}\Phi(x)^s$, since each $Y$ has $N\le 2\max(60,16d^2)M$ points. Equations CA1 and CA8 yield the exponent

```math
 -\frac52 l+\frac{10}3l+\frac{1}{a}
       \left(\frac32-\frac{s}{2s+4}\right)
      =\frac32-\frac{l(2-l)}{2(3-l)}.
```

These bounds leave open the size of the largest individual weighted eigenvalue.

## Further saving when small prime ideals are abundant

Suppose there are $P=D^{1/5+o_B(1)}$ distinct primes of norm at most $Q=D^{1/5}$. Under this additional hypothesis the centered traces satisfy

```math
 \sup_b\mathbb E_{x\sim\mathrm{Unif}(Y)}\Phi(x)^2\le D^{-4/5+o_B(1)},
 \qquad \mathrm{tr}(K_W)\le D^{16/15+o_B(1)}.                         \tag{CA9}
```

Here are details because squaring an averaged bound for $\Phi$ would lose control of exceptional sites. Apply the sitewise positive-square tests in the proof of PA1. In the small-$`G`$ case the good systems have a common atom bound $C/P^2$ plus a nonnegative error of mean $O(E(Q))$. On their complement the atom bound is $C/P$ plus such an error. The spectral mass $p_{\rm bad}(x)$ is bounded by a constant times the point diagonal of the square of the mean of $X_{\mathfrak p}-(N\mathfrak p)^{-1}$. Its free-tree diagonal is $O(1/P)$. For each nonfree term bound the absolute value by using the positive cumulative products in PA3. The total normalized error has mean $O(E(Q))$. Thus $p_{\rm bad}(x)\le C/P+R(x)$ with nonnegative $R$ of that mean. For large $G$ the good atom bound becomes $C/(GP)$ with error $O(E(Q))$ in mean, while the bad atom bound is $1/G$ with error $O(E(1))$. In this case apply the analogous positive-square test of the mean of the squared primitive radius-two operators minus identity. Its free diagonal is again $O(1/P)$, by local independence and the bounded free fourth moment. The nonfree error has mean $O(E(Q^2))$. The split between the two cases is $G$ below or above a fixed positive constant times $P$, as in PA1. Bounding the collision sum of each group by its common atom bound times its spectral mass gives in both cases

```math
 \Phi(x)\le C/P^2+R_1(x),\qquad
 R_1\ge0,\qquad \mathbb E R_1\ll E(Q)+E(Q^2)/P.
```

Since $\Phi\le1$, its second moment is $O(P^{-4}+E(Q)+E(Q^2)/P)$, which proves the first part of CA9. Apply CA7–CA8 at $l=1,a=3$. The exponent is $4/3-(4/5)/3=16/15$. This refinement uses small primes only for CA9. The composite-ideal argument proving CA1 and CA6 uses no analytic prime-counting input.

## Removing the prime hypothesis at all fixed discriminant powers

Cureton and Thorner's Theorem 1.1 gives the uniform zero-free half-plane $\Re(s)>31/32$ for every Dedekind zeta function. Apply Frei, Sofos and Widmer's Corollary 1.2 with $\delta=1/32$ and with the Galois extension equal to the identity extension $F/F$. Its sole conjugacy class has relative size one. The resulting **number of prime ideals** in $Q/2<N\mathfrak p\le Q$ lies between $Q/(4\log Q)$ and $3Q/(4\log Q)$ as soon as

```math
 Q\ge c(\log D)^{32}(\log\log D)^{64}.
```

Here $c$ is absolute after fixing $\delta$. In particular $P=Q^{1+o(1)}$ for every fixed $Q=D^v$, $v>0$, uniformly over our fields. Neither theorem in this application passes to the normal closure of $F/\mathbb Q$. This supplies the primes in CA9 and PA2 unconditionally by these external results. [Cureton and Thorner, Theorem 1.1](https://hexagonmath.org/pdf/2610.00200v2#page=3). [Authors’ formal theorem and proof repository](https://github.com/AxiomMath/DedekindZetaZeroFree). [Frei, Sofos and Widmer, Theorem 1.1 and Corollary 1.2](https://arxiv.org/pdf/2610.18491#page=2).

In fact, with either site law one obtains

```math
 \begin{split}
 \mathbb E Z^s&\le D^{-s/(s+1)+o_{B,s}(1)}\qquad (s\ge1),
 \\ \mathbb E \Phi^s&\le D^{-\rho(s)+o_{B,s}(1)}\qquad (s\ge1),
 \\ \rho(s)&=\min\left(\frac{3s}{2s+3},\frac{2s}{2s+1}\right).
 \end{split}                                                           \tag{CA10}
```

For the first inequality keep the sitewise proof of the atom part of PA1. When $G\gg P$ the degree-one test alone bounds every atom by $O(1/P)$ plus the error of mean $O(E(1))$. Otherwise the good systems respond to the paired prime tests and the others to the primitive radius-two test, giving a common atom bound $C/P$ plus a nonnegative error of mean $O(E(Q))$. Using $Z\le1$ and $v=1/(s+1)\le1/2$ gives the exponent in CA10. For the collision use the common nonnegative error for $\Phi$ in the proof of CA9. Its $`s`$th moment is bounded by $O_s(P^{-2s}+E(Q)+E(Q^2)/P)$ after clipping at one. Take $v=3/(4s+6)$ if $1\le s\le3/2$ and $v=1/(2s+1)$ otherwise. The largest terms have precisely the exponents in CA10. At $s=2$ this gives CA9 on every field in the family. In particular, at most $D^{16/15+\epsilon+o_B(1)}$ arbitrary orthogonal principal output modes have weighted eigenvalue above $D^{-\epsilon}$. Realizing a large leading mode on an admissible assignment remains open.
