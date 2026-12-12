# Physical period eigenvalues on simultaneous collars and determinant orbits

Fix a bounded Salem number, an even-degree trace field of degree $d$ and discriminant $D$, and the totally definite quaternion algebra split at all finite primes. In the asymptotic statements $d,D^{1/d}$ tend to infinity, and the binary characters are the permitted dyadic ones. Write $`S=\sqrt{hL}\,\mathcal T`$ for the ordinary joint synthesis with its original input probability and Petersson output norm. Here $h$ is the binary class number and $L$ the primitive period. Let $H_2$ be the binary subgroup detected by the unit-index frequencies. There is **one admissible assignment of disjoint tubes** for which the full physical output Gram has its $`|H_2|`$th eigenvalue at least $c_B^d D^{-7/5}$ for all sufficiently large fields, with $c_B>0$ depending only on the Salem measure ceiling. It comes from the genus-mean directions. On the centered principal slice, the actual orbit structure also gives a finite calculation of the dependence on the tube weights inside each pair of order types. [Absolute scale of the unweighted period](sharp-period-scale-from-the-dyadic-weil-action.md). [Simultaneous collars in all binary classes](uniform-coplanar-counts-and-collars-on-the-whole-salem-packet.md).

## Retaining the mean spectrum on one admissible assignment

Let $J$ isometrically include binary class functions as functions constant in the quaternion variable, and put $`S_c=S(I-JJ^*)`$. Write $`A=(SJ)^*(SJ)`$. Suppose the retained quaternion probability at binary label $a$ is $q_a\ge 1-\delta>0$. Denote the full retained set by $E$. If every retained record has the same tube factor $W_0>0$ and the others are omitted, the ordered eigenvalues of the actual joint output Gram $`K_W=S D_W S^*`$ satisfy

```math
 \left[\sqrt{(1-\delta)\lambda_j(A)}-\sqrt\delta\,\|S_c\|\right]_+
 \le \sqrt{\lambda_j(K_W)/W_0}
 \le \sqrt{\lambda_j(A)+\|S_c\|^2}.                                  \tag{DO1}
```

Use the isometry $J_E u(a,i)=u(a)\mathbf1_E(a,i)/\sqrt{q_a}$. Then $`J^*J_E`$ is the diagonal matrix with entries $\sqrt{q_a}$, while the squared norm of the perpendicular part of $J_Eu$ is the binary average of $(1-q_a)|u(a)|^2$. The $`j`$th singular value of $`SJ(J^*J_E)`$ is at least $\sqrt{1-\delta}$ times the $`j`$th of $SJ$, by positive order on their output Grams. Adding the perpendicular part of $SJ_E$ changes any singular value by at most $`\sqrt\delta\,\|S_c\|`$. Finally $`J_EJ_E^*\preceq D_{\mathbf1_E}\preceq I`$ and $`SS^*=SJJ^*S^*+S_cS_c^*`$. These two positive inequalities give (DO1), extending the spectra by zeros if necessary.

For $0<\theta<3/5$, remove all records incident to a self- or cross-perpendicular of distance cosine at most $D^\theta$. The remaining open tubes of radius $s=\tfrac12\mathrm{arcosh}(D^\theta)$ are disjoint, including between different binary labels. Here $\delta\le D^{-c_\theta}$ and $W_0=A_5(s)\sim\pi^2D^\theta/2$. Each character of $H_2$ has a genus-mean eigenvalue at least $Z\exp(-o_B(d))$, with $Z=2/[LD^2\zeta_F(2)(64\pi)^d]=D^{-2+o_B(1)}$. These are orthogonal character spaces. The full centered map satisfies $`\|S_c\|^2\le D^{-5/2+o_B(1)}`$. Substitution gives

```math
 \lambda_{|H_2|}(K_W)\ge A_5(s) Z\exp(-o_B(d))
                   =D^{-2+\theta+o_B(1)}.                            \tag{DO2}
```

Taking $\theta$ sufficiently close to $3/5$ gives a lower bound $D^{-7/5-\epsilon}$ for each fixed $\epsilon>0$. The binary space and the construction are simultaneous even when the retained probabilities differ by class. For $|H_2|=1$ this recovers the existing lower bound for the leading ordinary eigenvalue. Its $`d`$th root can still tend to zero. [All-label geometric counts WC3–WC4](uniform-coplanar-counts-and-collars-on-the-whole-salem-packet.md#disjoint-collars-when-every-binary-class-is-present). [Unit-index lower bound](sharp-period-scale-from-the-dyadic-weil-action.md#a-matching-lower-bound-on-unit-index-rows). [Centered norm](the-centered-period-on-large-disjoint-geodesic-tubes.md).

The same assignment can also keep positive weight on every centered unit row. Set $`H_*=16^{1/5}5^{(d-1)/2}`$ and $`s_*=\tfrac12\mathrm{arcosh}(H_*)`$. For all large fields $`s_*\le s`$. Give radius $`s_*`$ to every previously omitted record. Every pair involving a retained large tube has distance greater than $2s$, by the definition of the original selection. All remaining distinct lifts have distance at least $`2s_*`$ by (IPR2). Thus the two radii are simultaneously admissible; positivity preserves (DO2). On the centered map the same weight satisfies

```math
 \lambda_{|\Sigma_E|}(S_c D_W S_c^*)\ge
      A_5(s_*)\frac{c_B^d}{L D^2 M}=D^{-7/2+o_B(1)},                \tag{DO9}
```

where $\Sigma_E$ is the norm-squareclass subgroup in the mixed unit-row estimate (BI7). Indeed $`D_W\succeq A_5(s_*)I`$ on the whole joint input, and (BI7) bounds the indicated unweighted singular value squared. For a centered **principal** lower bound of the same order, take the actual identity-chart output that realizes $b_1(i)=r_i(1)-1/M$ at squared cost at most $C_B^dLD^2$. The integer counts satisfy $\mathbb E r_i(1)=1/M$ and $r_i(1)^2\ge r_i(1)$, so $\mathbb E|b_1|^2\ge M^{-1}-M^{-2}$. Testing this output gives $`A_5(s_*)(M^{-1}-M^{-2})/(C_B^dLD^2)`$. The count and norm here refer to the same principal probability. Equations (DO2) and (DO9) provide different lower scales for the full and centered operators on one physical assignment. [Uniform lift separation IPR2](integral-binary-coefficients-and-coplanar-axis-counts.md). [Actual inverse cost and mixed unit-row singular values BI7](absolute-cost-of-the-degree-one-brandt-projectors.md).

The constants in (WC3) allow the endpoint itself at a degree-exponential cost. Set $H=a_B^{-d}D^{3/5}$ with a fixed $a_B>1$ large enough that $C_B a_B^{-5/2}\le1/2$ in (WC3), and use $s=\tfrac12\mathrm{arcosh}(H)$. This tends to infinity and exceeds $`s_*`$ eventually. The coplanar loss is at most $2^{-d}$ on every label, since $P_J\ge1$. At $H\le D^{3/5}$ the three terms in (WC4) sum to at most $D^{-9/10+o_B(1)}$. Hence the same calculation gives

```math
 \lambda_{|H_2|}(K_W)\ge c_B^d D^{-7/5}                              \tag{DO10}
```

for a constant $c_B>0$ independent of the field. Both this endpoint choice and the fixed-$`\theta`$ choice have $W_i\le W_0$ also in the two-radius variant. For either one, the two sides of (DO1) for the top give $\lambda_1(K_W)/(W_0\lambda_1(A))=1+O(\delta+D^{-1/2+o_B(1)})$. Here the cross-error $`\sqrt\delta\,\|S_c\|/\sqrt{\lambda_1(A)}`$ is bounded by half the sum of the corresponding squares. In particular at every fixed $0<\theta<3/5$ the attained top has the exact degree-root limit $(D^{2-\theta}\lambda_1(K_W))^{1/d}\to1/(64\pi)$. The primitive unit satisfies $\log L=o_B(d)$ by Dobrowolski, and $\log\zeta_F(2)=o_B(d)$, as used in the unweighted degree-root limit. This evaluates the leading eigenvalue for these assignments. The supremum over assignments may be larger. [Unweighted degree-root constant and primitive period](sharp-period-scale-from-the-dyadic-weil-action.md).

## Exact determinant frequencies on proper records

Fix one fine spinor label and its site space $Y$ with probability $\mu_x=1/(M u_x)$, where $M=D^{3/2}\zeta_F(2)/(4\pi^2)^d$ and $u_x=|R_x^1|$ for the maximal order $R_x$ at $x$. The physical conditional probability is the pushforward of $\mu\otimes\mu$ by $(x,y)\mapsto M_{xy}$. Write $\Sigma$ for the totally positive squareclasses of even valuation at every finite place, $G=|\Sigma|$, and $H_x$ for the stabilizer of $x$ under the degree-one Brandt permutations. Then

```math
 H_x\simeq (N_B(R_x)/F^\times)/(R_x^1/\{\pm1\}),\qquad
 |H_x|\le4,\qquad \mu(\Sigma x)=\frac{G}{2M|N_B(R_x)/F^\times|}.
                                                                         \tag{DO3}
```

Here $N_B(R_x)$ denotes the multiplicative normalizer. At each finite prime the normalizer of the split maximal order is the product of the local center with the order units. Its determinant valuation is even. Its rational normalizers therefore give elements of $\Sigma$ that fix $x$, since central ideal multiplication cancels the local central factors in the underlying right ideal. Conversely a fixed right ideal class supplies a rational multiplier of the given norm squareclass normalizing its left order. If its norm is a square, rescale to norm one. The remaining local central factors now have valuation zero, so this multiplier belongs to $R_x^1$. This proves the quotient formula. Conjugation on the trace-zero lattice realizes the projective normalizer as a finite rotation group at one real place. Indeed its action on the full integral trace lattice preserves a positive definite form, and its projective action at one place is faithful. A Sylow two-subgroup surjects onto any elementary abelian two-quotient. If nontrivial it has a central involution; the subgroup preserves its rotation axis, hence acts faithfully on the perpendicular two-plane. A finite subgroup of its orthogonal group is cyclic or generated by a rotation and a reflection. Thus the elementary abelian two-quotient has order at most four. Since $H_x$ is such a quotient, orbit–stabilizer and the definition of $\mu$ give (DO3). [Degree-one action and site stabilizers](period-energy-on-growing-brandt-norm-ideals.md#all-squareclasses-over-one-ideal). [Rational rotations and the bound for their order](ordinary-counts-and-stabilizers-of-quaternion-records.md#finite-rotations).

On the rectangle $O_x\times O_y$, where $O_x=\Sigma x$, the distinct proper records are in bijection with the relative shifts

```math
 T_{xy}=\Sigma/(H_xH_y),\qquad |T_{xy}|\ge G/16.                      \tag{DO4}
```

Indeed the equivalence on ordered pairs is the simultaneous action of $\Sigma$. A pair $(s x,t y)$ gives the class of $s^{-1}t$, and every such class has equal conditional probability. A geometric tube weight pulls back to a nonnegative function $w$ on these shifts. Reversal also exchanges the two coordinate orbits. It preserves the weights and requires no change to the product integration. [Physical fibers and reversal](quaternion-endpoint-mixing-and-direct-self-returns.md#direct-returns-to-the-same-geometric-record).

Every joint spectral projector of the commuting Brandt algebra belongs to a single character of $\Sigma$. Its kernel on the rectangle transforms by that character under either coordinate separately, since composing its operator on either side with a determinant permutation acts by its eigenvalue. It vanishes there if the character is nontrivial on $H_xH_y$. Consequently any combination of projectors supported in a character set $\Xi$ restricts to $p(v)=\sum_{\chi\in\Xi\cap\widehat T_{xy}} a_\chi\chi(v)$. For uniform probability on $T_{xy}$ the two exact forms are

```math
 \mathbb E|p|^2=\sum_\chi|a_\chi|^2,\qquad
 \mathbb E w|p|^2=\sum_{\chi,\psi}
      \overline{a_\chi}a_\psi\widehat w(\chi\psi),\qquad
 \widehat w(\xi)=\mathbb E_v w(v)\xi(v).                               \tag{DO5}
```

In particular the squared mass of a nonzero $p$ on any one shift, as a fraction of its rectangle mass, is at most $\min(1,|\Xi|/|T_{xy}|)$. On a specified set of $l$ shifts replace $|\Xi|$ by $l|\Xi|$. For a single determinant character the weight can be replaced by its rectangle average even if arbitrarily many different Hecke projectors occur in that character.

This calculation bounds the physical energy of an ordinary centered principal adjoint $`p=S_1^*g`$, with $`\|g\|=1`$, when its expansion on each fine label uses at most $m$ determinant characters. The choices of those characters can vary by label. For an admissible weight and the cutoff $H_0=C_B^dD$ of (HA5), its low part satisfies $W_{\rm low}\le\pi^2 H_0^2$. Its high part, viewed as a kernel on $Y$, has operator norm at most $C_B^d M(1+\log D)$. Its mean on a rectangle is bounded by this norm divided by $\sqrt{\mu(O_x)\mu(O_y)}$, by testing against normalized orbit indicators. Equation (DO3) and the rotation bound $|N_B(R_x)/F^\times|\le K_d=\max(60,16d^2)$ bound that mean by $2K_d C_B^dM^2(1+\log D)/G$. On each rectangle $`\|p\|_\infty^2\le m\mathbb E|p|^2`$, with conditional expectation. Integrating over all rectangles and fine labels and applying $`\|S_1\|^2\le D^{-5/2+o_B(1)}`$ proves

```math
 \mathbb E_\pi W|p|^2\le D^{-1/2+o_B(1)}
                   +\frac{m}{G}D^{1/2+o_B(1)}.                       \tag{DO6}
```

This gives a character-count obstruction distinct from a bound on the number of Hecke eigenvalues. The arithmetic estimate $G\le D^{1/2+o_B(1)}$ allows even the one-character upper bound to exceed a degree-exponential target. [Geometric operator bound HA5](hecke-amplification-on-large-collar-pairs.md#rows-rectangles-and-the-high-radius-operator). [Normalized principal range](brandt-projectors-in-the-principal-period-adjoint.md#the-algebra-of-all-fractional-norm-rows).

## Realization and its absolute cost

The single-shift concentration bound from (DO5) is sharp as a conditional statement on every diagonal rectangle $O_x\times O_x$ with enough nontrivial characters. Put $Q_\chi=G^{-1}\sum_{s\in\Sigma}\chi(s)T_s$ for a determinant-character projector on $Y$. Its probability kernel on this rectangle, for $`\chi|_{H_x}=1`$, is $\chi(v)/\mu(O_x)$. The probability kernel of $T_s$ is $M$ times its uncentered norm row. Thus for nontrivial $\chi$ the same $Q_\chi$ on every fine label is realized by $M G^{-1}\sum_s\chi(s)b_s$, using the centered norm row $b_s$. Fix any $m$ distinct nontrivial characters trivial on $H_x$ and any shift $v_0$. The coefficients $a_\chi=\chi(v_0)/\sqrt m$ give squared mass fraction $m/|O_x|$ at $v_0$ on this rectangle. In fact for arbitrary coefficients of squared sum one an actual output $g$ has these kernels as its principal centered adjoint, and satisfies

```math
 S_1^*g=\sum_\chi a_\chi Q_\chi,\qquad
 \|g\|^2\le C_B^d LD^{13/2}M^2/G.                                   \tag{DO7}
```

The equality uses probability kernels. Orthogonality of the characters on $\Sigma$ gives $\sum_s|(M/G)\sum_\chi a_\chi\chi(s)|^2=M^2/G$, so (BI2) gives exactly this cost. In particular let $b$ be the chosen fine label with unconditional probability $\omega_b$. For any admissible weight, testing the normalized output from (DO7) and retaining this one rectangle gives the absolute inequality

```math
 \|S_1D_W S_1^*\|\ge
     \frac{c_B^d G\omega_b}{LD^{13/2}M^2}
     \lambda_{\max}\bigl[(\widehat w(\chi\psi))_{\chi,\psi\in\Xi}\bigr].
                                                                         \tag{DO8}
```

The two powers of $\mu(O_x)$ from product probability cancel the squared kernel denominator. Choosing all compatible nontrivial characters recovers the compression to the orthogonal complement of the constant shift. If $|O_x|>1$, its largest eigenvalue is at least $(1-1/|O_x|)\max w$, by projecting a normalized point mass at a maximizer onto that complement. These assertions give no uniform lower estimate on the largest available $w$. In addition, (BI10) bounds the contribution of the entire degree-one norm-row span by $D^{-1/6+o_B(1)}$ for every unit output. Thus conditional sharpness in (DO5) and exact realizability do not provide the remaining absolute centered period comparison. [Absolute simultaneous inverse bound BI2 and obstruction BI10](absolute-cost-of-the-degree-one-brandt-projectors.md).
