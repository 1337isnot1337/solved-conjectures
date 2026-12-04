# Prime ideal amplifiers for the maximal-order quaternion projectors

Consider the principal Salem packet of (HA5) with $d$ even, $D=|\mathrm{disc}(F)|$, bounded Salem measure and growing root discriminant $r=D^{1/d}$. The quaternion algebra is definite and split at every finite prime. On **each** fine spinor label take its maximal-order class set $Y$ with $N=|Y|$, mass $M=D^{3/2+o_B(1)}$ and probability $\mu_x=1/(M u_x)$ as in (BP1). For the simultaneous orthogonal projectors $P_\alpha$ of the exact-determinant Brandt algebra put
```math
 e_x=\mathbf1_x/\sqrt{\mu_x},\qquad
 p_\alpha(x)=\langle P_\alpha e_x,e_x\rangle,qquad
 r_\alpha=\mathrm{rank}\,P_\alpha.
```
Below $\alpha\ne0$ omits the constants. The estimates include the remaining nondihedral eigensystems. They need no simplicities of eigenvalues or multiplicities. [The actual algebra and its normalized physical kernels BP1–BP6](brandt-projectors-in-the-principal-period-adjoint.md). [The missing nondihedral correlation MH4](nondihedral-shifted-hecke-correlations-at-maximal-order.md).

Choose $P\ge1$ distinct finite prime ideals of norm at most $Q$, with $2\le Q\le D^K$ for fixed $K$. Write
```math
 E(T)=C_{B,K}^{d}D^{-1}(1+T+T^2/\sqrt D).
```
The constants in front of the prime-count terms below are absolute. Enlarge the constant in $E$ for the indicated fixed powers of $Q$. With expectation taken either uniformly over $Y$ or with probability $\mu$, the two estimates are
```math
 \begin{split}
 \mathbb E_x\max_{\alpha\ne0}p_\alpha(x)&\ll P^{-1}+E(Q),
 \\ \mathbb E_x\sum_{\alpha\ne0}p_\alpha(x)^2
                   &\ll P^{-2}+E(Q)+E(Q^2)/P.                         \tag{PA1}
 \end{split}
```
The first bounds every single joint eigenspace at the same points. Unconditionally its right side can be made $r^{-3/4+o(1)}$. Take $Q=D^{3/4-1/\sqrt{\log r}}$ and one ideal above each rational prime up to $Q^{1/d}$. The rational prime number theorem bounds the prime-count term, and $C_{B,K}^d D^{-2/\sqrt{\log r}}$ is smaller than every fixed inverse power of $r$: the trace discriminant estimate gives $\log r=O_B(\log(2d))$. [Salem trace-field discriminant estimate SM3](second-moment-of-realized-rank-one-returns.md).

If $F$ has $D^{3/10-o(1)}$ primes up to $Q=D^{3/10}$, the second bound in (PA1) is $D^{-3/5+o_B(1)}$. For every admissible tube-weight assignment $W$ this gives
```math
 D^{-5/2}\sum_{\alpha\ne0}\frac{r_\alpha}{N}
    \mathbb E_{x,y\sim\mu}
       W(x,y)\frac{|k_\alpha(x,y)|^2}{r_\alpha}
                  \le D^{-1/10+o_B(1)}.                               \tag{PA2}
```
Here $k_\alpha$ is the probability kernel of $P_\alpha$ and $x,y$ are independent. The shape $k_\alpha/\sqrt{r_\alpha}$ has unit squared norm on this label and is an attainable principal direction by BP6. The prefactor is the physical unweighted squared-norm upper scale in GB1 and SCV4, up to $D^{o_B(1)}$. Thus for any fixed $0<\epsilon<1/10$, projectors whose scaled contribution exceeds $D^{-\epsilon}$ have total rank fraction at most $D^{-1/10+\epsilon+o_B(1)}$. This permits an exceptional projector or coherent sums of different projectors. A uniform bound on the maximal-order shifted sums and an absolute lower bound for the full period remain open. [Principal norm scale GB1 and its conditional version](period-energy-on-growing-brandt-norm-ideals.md). [Uniformity on individual spinor classes SCV4](spinor-component-energy-of-the-quaternion-period.md).

More generally, $P\ge D^{1/4+\eta-o(1)}$ at the same $Q$, for $0<\eta\le1/20$, gives $D^{-2\eta+o_B(1)}$ on the right of (PA2) by (PA1). The prime-count test is an arithmetic condition on the field alone. The Riemann hypothesis for its Dedekind zeta function suffices. The uniform prime ideal theorem then gives an error $O(\sqrt Q\log Q(\log D+d\log Q))$ in the ideal Chebyshev function. Powers of exponent at least two contribute at most $O(d\sqrt Q\log^2 Q)$ by counting rational prime powers. At the displayed polynomial scale the remaining primes give $P\gg Q/\log Q$. [Grenié and Molteni, explicit prime ideal theorem under GRH](https://arxiv.org/abs/1312.4463).

## Returning paths on the class set

Put $L(\xi,\mathfrak t)=T(\xi,\mathfrak t)/\sqrt A$ with effective ideal $\mathfrak n=(\xi)\mathfrak t^2$ of norm $A$. A primitive sphere of this index uses only local matrices with elementary-divisor difference $v_{\mathfrak p}(\mathfrak n)$ at every prime. Normalize its counting matrix by the square root of its number of local choices. Its rows then give vectors of norm one on the unquotiented product of trees. It is bounded entrywise by $L(\xi,\mathfrak t)$, since the primitive degree is at least $A$. Degree-one rows are permutations.

For fixed-length products of these normalized rows, the diagonal in point coordinates counts all returning paths, with their prescribed positive weights. The paths returning without any projective rational identification have exactly their free-tree contribution, provided the product of the rational determinants is a square in $F$; otherwise the scalar contribution is zero. Indeed a given ending coset can admit a scalar rational representative only at the unchanged tuple of tree vertices and only with square determinant. In this case the scalar path contributes once, since one divides by the stabilizer of the terminal class. Every other returning coset admits a noncentral rational quaternion representative. This remains true if extra noncentral units also represent a scalar coset.

Here is the needed bound for the additional diagonal. For a single cumulative row of effective index norm $A$, after removing its scalar coset the mean diagonal is at most
```math
       C_{B,K}^{d}D^{-1}(1+A^{1/4}+\sqrt{A/D}).                        \tag{PA3}
```
The norm-one first vector in (MH9) reduces its noncentral diagonal to the independent pair of norms $1,\xi$. The polar box of this pair has effective volume at most $4^d\sqrt A$ and its effective discriminant norm is at most $4^d A$. Apply the two-label inequality per trace, (DCQ2), and (GI1), then divide by $\sqrt A$. This bounds its $\mu$-mean; passage to the uniform site mean costs at most $\max u_x/\min u_x\le2\max(60,16d^2)$ on this nonnegative error only. [The fractional-norm diagonal reduction, QE11–QE12](quaternion-endpoint-mixing-and-direct-self-returns.md#a-sharper-direct-return-estimate-from-the-maximal-order).

For a product with effective index norms $A_i$ replace $A$ in (PA3) by $\prod_i A_i$. Indeed a normalized cumulative product expands by BP2 with coefficient one per common divisor; iteration costs at most the divisor function of the product to a bounded power. Every summand has effective norm at most the product and the divisor loss is $C_{B,K}^d$ at polynomial norm. The double-coset decomposition retains rational determinant and ending vertex. Thus discarding the free scalar paths in the positive primitive product leaves at most the noncentral counts of these cumulative summands. In particular a family of distinct primitive supports of effective index norm at most $Q^2$ has at site $x$ a Gram matrix
```math
     \langle V_i e_x,V_j e_x\rangle=\mathbf1_{i=j}+R_{ij}(x),
       \qquad R_{ij}(x)\ge0,\qquad \mathbb E_x R_{ij}(x)\le E(Q).       \tag{PA4}
```
Here a support specifies both the effective ideal and the determinant squareclass. Distinct primitive ideals have disjoint spheres at some prime; distinct squareclasses cannot have a scalar return. For equal supports the reversed path returns on the trees with squared norm one.

Suppose the tested centered eigenvalues $v_i(\alpha)$ are bounded by an absolute constant. Give each row a nonnegative weight $a_i$ with $A_0=\sum_i a_i>0$. On any collection of systems satisfying $\sum_i a_i v_i(\alpha)^2\ge c A_0$ with fixed $c>0$ one has
```math
 p_\alpha(x)\ll_c \frac{\sum_i a_i^2}{A_0^2}
                +\frac{\sum_{i,j}a_i a_j R_{ij}(x)}{A_0^2}.            \tag{PA5}
```
Apply the matrix $\sum_i a_i v_i(\alpha)V_i$ to $e_x$. Its component in $P_\alpha$ is $(\sum_i a_i v_i(\alpha)^2)P_\alpha e_x$. Bounding its squared norm by (PA4) proves (PA5). Crucially the nonnegative error on the right is independent of the tested eigensystem and has mean $O_c(E(Q))$.

## Primes with matching narrow squareclasses

Let $G=|\mathrm{Cl}^+(F)/\mathrm{Cl}^+(F)^2|$. The group $\Sigma$ of totally positive squareclasses with even finite valuations also has order $G$. In fact sending $[s]$ to the ordinary ideal class of the square root of $(s)$ maps onto the image of $\mathrm{Cl}^+(F)[2]$ in the ordinary class group, with kernel the totally positive units modulo squares. The kernel from narrow to ordinary classes is the principal sign group; it has exponent two and order $2^d/|\mathrm{sgn}(O_F^\times)|$. The positive-unit kernel has this same size by the unit theorem. The remaining factor is $|\mathrm{Cl}^+(F)[2]|=G$. The $G$ degree-one permutations have distinct determinant squareclasses, with eigenvalues of absolute value one. Applying (PA5) gives every system a common bound $G^{-1}+O(R_0(x))$ with $\mathbb E R_0\le E(1)$.

Write $X_p=L(1,p)$ and $q=Np$. On a centered system $-1\le X_p\le3$. The single-prime primitive sphere of radius two is $V_p=(X_p-q^{-1})/\sqrt{1+q^{-1}}$. For distinct $p,l$ representing the same class in $\mathrm{Cl}^+(F)/\mathrm{Cl}^+(F)^2$ choose one positive determinant and fractional ideal of effective index $pl$. Such a choice exists by definition of this quotient. The cumulative row $L_{pl}$ has only primitive local choices and $(L_{pl})^2=(1+X_p)(1+X_l)$ by (MH1). Its primitive normalization $V_{pl}$ divides $L_{pl}$ by $\sqrt{(1+1/Np)(1+1/Nl)}$. These eigenvalues and the $V_p$ eigenvalues are absolutely bounded on the centered spectrum. Twisting any of these rows by the degree-one permutations gives $G$ distinct determinant squareclasses at the same primitive index, preserving all absolute eigenvalues. [The square identity and local parameter interval MH1](nondihedral-shifted-hecke-correlations-at-maximal-order.md#a-single-congruence-excludes-every-dihedral-system).

Write $P_g$ for the number of tested primes with narrow class $g$ modulo squares. If at least $bP$ primes have $1+X_p\ge 1/4$ on a given system, call those primes selected and let $B_g$ count them. The unordered pairs of distinct selected primes in the same class have total weight at least
```math
   \sum_{g:P_g>0}\binom{B_g}{2}/P_g
                   \ge \tfrac12(b^2P-G).                               \tag{PA6}
```
This is Cauchy–Schwarz on $\sum B_g^2/P_g$, followed by $\sum B_g/P_g\le G$. With weight $1/P_g$ on every eligible pair, the total weight is at most $P/2$ and its squared-weight sum at most $G/2$. When $G<b^2P/2$, (PA5) for all twists bounds the corresponding atoms by $O_b(P^{-2})$ plus a common error of mean $O_b(E(Q))$.

For the first assertion of (PA1), use $b=1/2$. If $G\ge P/16$, use the degree-one bank. Otherwise (PA6) applies to systems with at least half the primes selected. On every remaining system at least half the primes have $1+X_p<1/4$, so $|V_p|$ is bounded below there. Equation (PA5) for the single-prime spheres gives $O(P^{-1})$ and a common error of mean $O(E(Q))$.

## Averaging over the actual projectors

Ordinary trace divided by $N$ is the probability on eigensystems weighted by $r_\alpha/N$. A spectral event of rank fraction $\beta$ has local mass $p_{\rm event}(x)=\sum_{\alpha\in\mathrm{event}}p_\alpha(x)$ with **uniform** site mean $\beta$. It suffices first to prove the collision estimate for uniform sites. Its transfer to $\mu$ for terms not containing a geometric error also follows from (PA3) applied to the weighted trace, as detailed below.

Fix $b=1/16$. When $G<b^2P/2$, the good systems have at least $bP$ primes with $1+X_p\ge1/4$. On the bad centered systems the average of $X_p$ is at most $-1/2$, since $1+X_p\le4$. Their spectral fraction is $O(P^{-1}+E(Q))$. On the free trees $X_p$ has mean $q^{-1}$, and $X_p-q^{-1}$ has bounded second moment. The free mean of its product with $X_l-(Nl)^{-1}$ at $l\ne p$ is zero. By (PA3) for products the actual trace of the square of $P^{-1}\sum_p(X_p-q^{-1})$ is at most $C/P+C E(Q)$. Markov's inequality proves the assertion. It holds for the site-weighted spectral probability $\mathbb E_{x\sim\mu}p_{\rm event}(x)$ as well, since the same positive square test dominates the event as operators and (PA3) also estimates its $\mu$-average diagonal. The constant eigenspace need not be omitted in forming the positive-square upper estimate.

On good systems (PA6) and all twists give the $P^{-2}$ bound in (PA5). The local collision sum on these systems is at most the common atom bound because their local masses sum to at most one. The bad systems have many $|V_p|$ bounded below and the single-prime test gives $O(P^{-1})$ plus a common error. Thus their local collision sum is at most $C p_{\rm bad}(x)/P$ plus that error. Averaging yields $O(P^{-2}+E(Q))$ in this case.

When $G\ge b^2P/2$ use all twists of the single-prime spheres. The good centered systems now have $P^{-1}\sum_p V_p^2\ge1/2$ and hence a common atom bound $O((GP)^{-1})$ plus an error of mean $O(E(Q))$. Their complement has spectral fraction $O(P^{-1}+E(Q^2))$ under either site law. Indeed on the free trees $V_p^2$ has mean exactly one, its fourth moment is bounded absolutely by the tempered spherical spectrum, and disjoint primes are independent. Apply (PA3) to the square of $P^{-1}\sum_p(V_p^2-I)$, whose terms have effective norms at most $Q^8$ before taking the fourth root in (PA3). Finally on these bad systems use the degree-one bound $G^{-1}+O(R_0(x))$. Their contribution is at most $O((P^{-1}+E(Q^2))/G+E(1))$. Combining cases gives (PA1).

For (PA2), positivity of the projectors gives $|k_\alpha(x,y)|^2\le k_\alpha(x,x)k_\alpha(y,y)$. For each normalized projector the contribution from $\cosh s\le H_0=C_0^dD$ is at most $\pi^2 H_0^2$, since its squared norm is one. On larger collars (HA5) bounds the weight-kernel operator norm by $C_B^d M(1+\log D)$. Thus the rank-weighted mean of these contributions is bounded by
```math
 \pi^2 H_0^2+
 \frac{C_B^d M(1+\log D)}{N}
        \sum_{x\in Y}\mu_x^{-1}\sum_{\alpha\ne0}p_\alpha(x)^2.          \tag{PA7}
```
The rank factor cancels on division by $r_\alpha$, even in a joint eigenspace of higher multiplicity. Use $`\mu_x^{-1}\le M\,2\max(60,16d^2)`$ and the uniform-site bound (PA1). At $Q=D^{3/10}$ the largest errors are $P^{-2}=D^{-3/5+o(1)}$ and $E(Q^2)/P=D^{-3/5+o_B(1)}$. Multiplying (PA7) by $D^{-5/2}$ proves (PA2). [High-collar kernel bound HA5 and projector normalization HA6](hecke-amplification-on-large-collar-pairs.md#rows-rectangles-and-the-high-radius-operator).

## Eigenvalue tail for coherent inputs and the physical principal output

Keep the prime-count hypothesis of (PA2). On a fixed fine spinor label $b$, let $B_b$ compress multiplication by $W$ to the centered principal row space with orthonormal basis $k_\alpha/\sqrt{r_\alpha}$. Every eigenvalue is nonnegative. Each $r_\alpha\ge1$, so (PA2) bounds its **ordinary** trace and hence every eigenvalue in decreasing order:
```math
 D^{-5/2}\lambda_j(B_b)
       \le \frac{N_b}{j}D^{-1/10+o_B(1)},\qquad N_b=|Y_b|.             \tag{PA8}
```
This includes arbitrary coherent combinations of different Hecke projectors, rather than requiring the eigenvector of the compression to be a single projector.

For the actual physical map take the centered normalized principal synthesis $`S_1=\sqrt{hL}\,U\mathcal T P_{\rm c}\iota`$ of (GB1). For a unit output $g$ let $A_b g$ be the restriction of $`S_1^*g`$ to the conditional probability on spinor label $b$. Every principal quaternion norm row has the same conditional first moment $\sigma_1(\mathfrak n)/M$ on every label by (BP1)–(BP2). Therefore centering globally also centers the restricted row. The range of $A_b$ is contained in the space of $B_b$. Moreover (SCV4) gives $`\|A_b\|^2\le2\|S_1\|^2\le D^{-5/2+o_B(1)}`$. If $\omega_b$ are the unconditional probabilities of the fine labels, the positive output Gram is $`\sum_b\omega_b A_b^*B_b A_b`$. From $`A_b A_b^*\preceq\|A_b\|^2 I`$, (PA8), and $N_b\le 2\max(60,16d^2) M$ one obtains
```math
 \mathrm{tr}(S_1 D_W S_1^*)\le D^{7/5+o_B(1)},\qquad
 \lambda_j(S_1D_W S_1^*)\le D^{7/5+o_B(1)}/j .                       \tag{PA9}
```
The average over the conditional probabilities costs no factor for the number of labels. At most $D^{7/5+\epsilon+o_B(1)}$ physical eigenvalues exceed $D^{-\epsilon}$. For $0<\epsilon<1/10$ this is a power-saving fraction of the $D^{3/2+o_B(1)}$ ambient principal rank given by (BP3); global centering removes at most one dimension. Restoring the mean on this single binary class adds a map of rank at most one even after right multiplication by $D_W^{1/2}$. By singular-value interlacing the same count with an additive one holds for the uncentered normalized principal synthesis. These estimates are uniform in the assigned tube weights and leave the leading eigenvalue and the other binary labels open. [Unweighted principal normalization and centered bound CTP2](the-centered-period-on-large-disjoint-geodesic-tubes.md#reduction-to-one-radius-and-a-set-of-separated-geodesics). [Principal rank BP3](brandt-projectors-in-the-principal-period-adjoint.md#the-algebra-of-all-fractional-norm-rows).
