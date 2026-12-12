# Both quaternion endpoints and the proportion of direct self-returns

In the principal Salem packet, consider the actual perpendiculars constructed by (LR2). Fix a fine quaternion spinor label and one inner-box height $`w=1+2\delta k`$, where $`\delta=(\lambda-\lambda^{-1})^2`$, $`H/2\le w_0\le H`$ and $`|w_\sigma|\le1/2`$ at the compact places. Put $`c=1+\delta k`$. Both $`k,c`$ are totally positive and their integral ideals are coprime. Sample the target with the reciprocal-stabilizer probability and weight it by the number of LR2 vectors of norm $`kc`$ there. Count each vector at that target with the same weight. This is the normalized ordered arc measure at the chosen height and marked unit direction, before reversing the marks. The two quaternion records of such an arc are the opposite pairs of an explicit square of ideal classes.

Suppose the trace field has even degree $`d`$, discriminant $`D`$, the definite quaternion algebra is split at all finite places, and $`\lambda\le B`$. As $`d,D^{1/d}\to\infty`$, uniformly in the fine spinor label and the chosen inner shell of polynomial height $`C_0^d D\le H\le D^{K_0}`$, one has
```math
 \Pr(\text{the two underlying closed geodesics agree})
       \le D^{1/2+o_B(1)}(D^{-3/2}+H^{-1/2})^2.                      \tag{QE1}
```
The degree losses can also depend on the fixed ceiling $`K_0`$. In particular at $`H=D^{5/4}`$ at most $`D^{-3/4+o_B(1)}`$ of this arc mass returns directly to the same geometric record. This includes coincidences after reversal or proper rational isometry, even when the embedded lattices are different. The estimate also holds after mixing the indicated shells with arbitrary nonnegative weights. The maximal-order diagonal estimate below improves the exponent at this height to $`-5/4+o_B(1)`$ on every shell and to $`-11/8+o_B(1)`$ for the full inner-box average. [Integral arcs and the inner box LR2–LR3](realized-rank-one-perpendiculars.md). [Local formula for the other endpoint EP1–EP3](quaternion-endpoints-of-constructed-perpendiculars.md).

## The four ideal classes of an actual vector

Use the maximal order $`R`$ of the fine label and write $`Y=B^1(F)\backslash B^1(\mathbb A_f)/\widehat R^1`$. Its probability at $`x`$ is $`\mu_x=1/(M u_x)`$, with $`u_x`$ the norm-one unit stabilizer and $`M=D^{3/2}\zeta_F(2)/(4\pi^2)^d`$. A pair $`x,y\in Y`$ gives the quaternion lattice with finite completion $`x\widehat R y^{-1}`$, denoted $`M_{xy}`$ also for its rational lattice. This sends product probability to proper genus probability on the fine label. Fix rational quaternions $`a_k,a_c`$ of respective reduced norms $`k,c`$. All right ideals below may be read locally as lattices in the two-column matrix model.

Given a vector $`b\in M_{xy}`$ of reduced norm $`kc`$, set $`X=x\widehat R`$ and $`V=b y\widehat R\subseteq X`$. The determinant index ideal of $`V`$ in $`X`$ is $`(kc)`$. There are unique intermediate local right ideals $`U_k,U_c`$ of determinant index ideals $`(k),(c)`$. Specifically, $`U_c=V`$ at primes dividing $`c`$ and $`U_c=X`$ elsewhere, with roles exchanged for $`U_k`$. Then $`V=U_k\cap U_c`$. The norm-one class of $`a_s^{-1}U_s`$ is well-defined for $`s=k,c`$, since an integral unit correction can make each local determinant exactly one. Call it $`z_s`$. The two physical records in this oriented LR2 return are
```math
                         M_{xy},\qquad M_{z_c z_k}.                     \tag{QE2}
```
In fact the finite completion of its incoming quaternion lattice after undoing the boost is
```math
               c^{-1} U_c\,U_k^{-1} b
        =c^{-1} a_c\,\widehat M_{z_c z_k}\,a_k^{-1}b,                 \tag{QE3}
```
where $`(t\widehat R)^{-1}=\widehat R t^{-1}`$. Away from $`c`$ this equals $`x\widehat R y^{-1}`$. At primes dividing $`c`$ it equals $`(by)\widehat R(\bar b x)^{-1}`$ because $`k`$ is a unit and $`\bar b=kc\,b^{-1}`$. These are precisely the two lattices in EP1–EP2. The two rational multipliers in (QE3) have product of reduced norms one, so their action is a proper rational norm isometry. The orientation on the binary plane is supplied by the boost fixing the marked tangent.

Equivalently sample $`x`$ with law $`\mu`$ and choose the two intermediate sublattices independently and uniformly at determinant indices $`(k),(c)`$. Their intersection determines $`y`$ after left normalization by any rational quaternion of norm $`kc`$. This gives the four corners $`x,z_c,z_k,y`$. To check the measure, at fixed $`x`$ the choices of the intersection are the determinant-$`kc`$ right cosets of the exact Brandt correspondence. A coset ending at class $`y`$ represents precisely $`u_y`$ vectors. In the original arc count each vector at $`(x,y)`$ is weighted by $`\mu_x\mu_y`$ and $`u_y\mu_y=1/M`$ is constant. The vectors in that fiber determine the same intersection and intermediate right ideals, hence the same proper endpoint class by (QE3). Thus this sampling gives exactly the normalized arc law after pushing to both physical endpoints. [The determinant correspondence and product disintegration BP1–BP2](brandt-projectors-in-the-principal-period-adjoint.md#two-ideal-coordinates-on-a-quaternion-spinor-label).

The split matrix model can be tested without enumerating a quaternion genus. For determinant factorizations $`4\cdot9`$, $`5\cdot6`$ and $`6\cdot25`$ the verifier enumerates all 535 integral sublattices, recovers their two coprime intermediates, and checks both local lattice identities of (QE3) with rational changes of basis. [Exact PARI/GP check](verify_unit_marked_shells.gp).

## Mixing on the space of two nested lattices

Condition on the elementary divisors of the $`c`$-step. At $`\mathfrak p^e\parallel(c)`$ these are $`(j,e-j)`$ for $`0\le2j\le e`$, with tree distance $`l=e-2j`$. Write $`t`$ for the collection of these types and $`p_t`$ for their probabilities. The pairs of nested lattices of this type form the compact adelic quotient with level
```math
 K_t=\widehat R^1\cap d_c\widehat R^1d_c^{-1},
```
where $`d_c`$ is diagonal locally, of determinant $`c`$ and of the prescribed type. Indeed integral determinant-one matrices act transitively on sublattices of each elementary-divisor type, since the stabilizer of the diagonal form in the full integral group has surjective unit determinant. The two endpoint maps from this quotient to $`Y`$ take $`x`$ to $`[x]`$ and $`[a_c^{-1}x d_c]`$; each pushes Haar probability to $`\mu`$.

The square law at fixed type can now be sampled by one normalized $`k`$-step on this quotient. Its two pairs are $`(x,z_c)`$ and $`(z_k,y)`$. At primes dividing $`k`$ the $`c`$-level is maximal and the step runs over all local determinant-$`k`$ sublattices. At primes dividing $`c`$ use $`\mathrm{diag}(k,1)`$, a unit matrix commuting with $`d_c`$ and normalizing $`K_t`$; at the other untested primes the diagonal unit suffices. Normalize on the left by $`a_k^{-1}`$. The second endpoint of the new pair has right ideal given, up to rational left normalization, by the intersection of the two intermediate lattices: at primes dividing $`k`$ the factor $`d_c`$ is a unit, and at primes dividing $`c`$ the diagonal $`k`$-unit preserves both lattices. Any two rational corrections with the same reduced norm differ on the left by a rational norm-one element. This proves the claimed square law on the actual determinant-one class set. Interchanging $`k,c`$ gives a second conditioning, on pairs $`(x,z_k)`$ and $`(z_c,y)`$.

On mean-zero functions of the nested lattices the normalized $`k`$-step has operator norm at most
```math
         \epsilon_k=\tau_F((k))/\sqrt{N(k)} .                           \tag{QE4}
```
This is the proof of (BM4) at a level supported away from $`(k)`$. Rational conjugation in the exact-determinant normalization is unitary. At all tested places the convolution is the full spherical sum, divided by the degree; the remaining local translations have norm one. The spectral input is temperedness at those tested places for each nonconstant constituent of the definite norm-one quotient, with trivial type at infinity. The proof by lifting to weight-two Hilbert forms applies to the whole adelic space before taking finite level invariants. At $`K_t`$ the local center acts trivially, as it does at maximal level, so the same central-character extension applies. [Automorphic lifting and the tree estimate BM4](brandt-mixing-for-realized-rank-one-returns.md#tempered-spectrum-and-the-local-norm). [Blasius, Theorem 1](https://arxiv.org/pdf/math/0511007#page=1).

Write $`P_{c,t}`$ for the transition from $`x`$ to $`z_c`$ at type $`t`$. Its mean-zero norm is at most $`e_t`$ with
```math
                   \sum_t p_t e_t^2
                       \le \frac{\tau_F((c))^{C}}{N(c)}                \tag{QE5}
```
for an absolute $`C`$. Locally the sphere has size $`b_l=(q+1)q^{l-1}`$ for $`l>0`$ and $`b_0=1`$. Its probability is $`b_l/(1+q+\cdots+q^e)`$ and the normalized sphere operator has tempered norm at most $`2(l+1)q^{-l/2}`$, by differencing the two cumulative sphere polynomials in (BM4). Use the bound one when $`l=0`$. Summing the squared bounds with these weights gives at most $`C_1(e+1)^3/q^e`$ for $`e>0`$. The local product gives (QE5), absorbing one absolute factor per prime into the divisor count.

For example, the expectation of a product of four functions of the four individual corners, each bounded by one in absolute value, differs from the product of their separate $`\mu`$-means by at most
```math
                   \epsilon_k +2\left(\sum_t p_t e_t^2\right)^{1/2}.
                                                                        \tag{QE6}
```
At fixed $`t`$ apply (QE4) to the two products on the two $`c`$-steps. The covariance is at most $`\epsilon_k`$ by Cauchy–Schwarz. Each product mean on a single $`c`$-step differs from its independent value by at most $`e_t`$. Average over $`t`$. In the inner box $`N(k),N(c)`$ are each between $`C_B^{-d}H`$ and $`C_B^dH`$: use $`k=(w-1)/(2\delta)`$, $`c=(1+w)/2`$ and the compact restrictions, with $`1\le|N\delta|\le C_B^d`$. The polynomial-range divisor bound then makes (QE6) at most $`C_{B,K_0}^d/\sqrt H`$. This estimate tests all four corners jointly without a factor for the number of ideal classes. [Uniform ideal divisor estimate SM3](second-moment-of-realized-rank-one-returns.md).

## Direct returns to the same geometric record

Let $`\Sigma`$ be the totally positive squareclasses of $`F`$ with even valuations everywhere finite. Each $`s\in\Sigma`$ acts on $`Y`$ by a measure-preserving involution $`\sigma_s`$, the degree-one Brandt operator. For the ideal $`\mathfrak a^2=(s)`$ it sends a local right ideal $`X`$ of unit determinant ideal to the class of $`a_s^{-1}\mathfrak a X`$, where $`N_B(a_s)=s`$. Two pairs give the same proper quaternion record precisely when they differ by applying a common $`\sigma_s`$ to both coordinates. Indeed a proper rational isometry has the form $`z\mapsto A z B^{-1}`$ with equal positive reduced norm $`s`$ for $`A,B`$. At any prime equality of the two quaternion lattices yields $`u R_v v^{-1}=R_v`$ for $`u=x'^{-1}Ax`$ and $`v=y'^{-1}By`$. Then $`u R_v=R_v v`$ is a two-sided fractional ideal of the split maximal order; it is $`\pi^j R_v`$. This makes $`v_\mathfrak p(s)=2j`$ and shows that the same central fractional ideal corrects both coordinates. Conversely these simultaneous actions give a proper rational isometry. Reversal of the principal binary marking additionally interchanges $`x,y`$, because quaternion conjugation takes $`x\widehat R y^{-1}`$ to $`y\widehat R x^{-1}`$. This accounts for all unoriented record identifications. [Degree-one involutions BP5](brandt-projectors-in-the-principal-period-adjoint.md#a-lower-comparison-for-every-weight-on-an-actual-shell). [The reversal JP4](joint-binary-quaternion-packet.md#2-joint-axes-on-the-actual-compact-quotient).

Fix $`s\in\Sigma`$. In the $`c`$-step of type $`t`$ consider the event that the second endpoint is the $`\sigma_s`$-image of the first. Its probability $`l_t`$ is at most $`M^{-1}+e_t`$. Indeed summing the centered matrix coefficients between the singleton indicators at $`x`$ and $`\sigma_s x`$ gives an error at most $`e_t\sum_x\mu_x(1-\mu_x)\le e_t`$; the independent term is $`\sum_x\mu_x^2\le 1/M`$. If both $`c`$-steps satisfy this event then $`z_c=\sigma_s x`$ and $`z_k=\sigma_s y`$. By (QE4) its joint probability at fixed $`t`$ is at most $`l_t^2+\epsilon_k l_t(1-l_t)`$. Averaging in $`t`$ and using (QE5) bounds this by $`C_{B,K_0}^d(M^{-1}+H^{-1/2})^2`$. For a reversed identification impose the same event on both $`k`$-steps and use the interchanged estimate. Summing over $`s`$ covers all physical self-returns. In this sum $`|\Sigma|\le2^d|\mathrm{Cl}(F)[2]|`$ by taking the class of the square root of the principal ideal. Every ordinary ideal class has an integral representative of norm at most $`\sqrt D`$ by Minkowski's bound. For fixed $`e>0`$ their number is at most $`D^{(1+e)/2}\zeta_F(1+e)`$, which gives $`D^{1/2+o(1)}`$ along the stated family by first fixing $`e`$ and then taking it to zero. This proves (QE1).

For fixed field, as the two determinant norms tend to infinity in the inner box, both (QE4) and (QE5) tend to zero by the fixed-field divisor bound. By (QE6) on point masses the entire joint law converges to $`\mu^{\otimes4}`$, since the class set is finite. In particular if $`p_R`$ is the geometric record distribution induced from two independent classes on this fine label, the limiting fraction of direct self-returns is **exactly** $`\sum_R p_R^2`$. At finite height (QE1) bounds only this constructed unit-direction family. Other directions and the longer self-returns obtained by doubling an arc still constrain the individual collars.

## How many different physical geodesics can carry these arcs?

Even allowing a different list of $`m`$ preferred incoming geodesics at **each target**, the fraction of arcs in the shell coming from the preferred lists is at most
```math
   C_{B,K_0}^d \sqrt{m|\Sigma|
                  \left(M^{-2}+H^{-1}+M/H^2\right)}.                 \tag{QE7}
```
For $`H=D^{5/4}`$ and any fixed $`0<\epsilon<1/2`$, a list of $`D^{1/2-\epsilon}`$ geodesics per target carries at most $`D^{-\epsilon/2+o(1)}`$ of the arc mass. Outside a power-saving fraction of the actual target probability, a single such shell therefore joins the target to more than $`\lfloor D^{1/2-\epsilon}\rfloor`$ distinct geometric records. At $`H=D^{5/2}`$ the same conclusions hold with list size $`D^{2-\epsilon}`$ for fixed $`0<\epsilon<2`$. Every geodesic actually joined to the target by such a perpendicular has its own disjoint tube radius at most $`\mathop{\mathrm{arcosh}} w_0`$ minus the target's assigned radius. These assertions quantify the spread of the actual arcs among physical records, including at distances twice the critical collar scale.

Here is the collision estimate used for (QE7). For two observations of the same finite partition at the two ends of a stationary transition with mean-zero norm at most $`e`$, let $`p`$ be its vector of marginal probabilities. The joint probability table has Euclidean norm, counting all cells, at most
```math
                  s+e\sqrt s,\qquad s=\sum_i p_i^2.                  \tag{QE8}
```
Discard cells of zero mass. On the span of the normalized cell indicators the centered operator compresses to a matrix $`B`$ of norm at most $`e`$. The difference from the independent table is $`D_p^{1/2}BD_p^{1/2}`$, with $`D_p=\mathrm{diag}(p)`$. Its Frobenius norm is at most $`\|D_p^{1/2}\|_4^2\|B\|_{\rm op}\le e\sqrt s`$ by Schatten Hölder, where the $`4`$-norm is the Schatten norm. The independent table has Frobenius norm $`s`$.

At $`c`$-type $`t`$ let $`p_t^{(2)}`$ be the joint table of the two individual ideal classes on that step, read as a probability vector. With $`s_0=\sum_x\mu_x^2\le M^{-1}`$, (QE8) gives $`\|p_t^{(2)}\|_2\le s_0+e_t\sqrt{s_0}`$. On the space of nested lattices take the partition by the ordered pair of its endpoint classes. The full four-corner table $`\mathcal L_t`$, flattened in any order, then satisfies
```math
       \|\mathcal L_t\|_2\le \|p_t^{(2)}\|_2^2
                                +\epsilon_k\|p_t^{(2)}\|_2 .
```
Average over types by the triangle inequality, using (QE5) also for the squared term. With $`L=M^{-1}+M^{-1/2}H^{-1/2}`$ this gives $`\|\mathcal L\|_2\le C_{B,K_0}^d L(L+H^{-1/2})`$ for the normalized physical shell law in the four ideal coordinates. The equality of record classes proved above shows that at most $`2|\Sigma|`$ ordered pairs in $`Y^2`$ represent any one unoriented geometric record. The specified lists can therefore occupy at most $`|Y|^2\,2|\Sigma|m`$ cells of this four-dimensional table. Since $`|Y|\le2\max(60,16d^2)M`$ by the unit stabilizer bound, Cauchy–Schwarz gives (QE7) after squaring and simplifying. For example, splitting the simplification at $`H=M`$ bounds $`M^2 L^2(L+H^{-1/2})^2`$ by an absolute multiple of the parenthesized sum in (QE7). [Stabilizer bound and fine-label size](brandt-projectors-in-the-principal-period-adjoint.md#the-algebra-of-all-fractional-norm-rows).

For the target-probability conclusion, take all actually occurring records when there are at most $`m`$ of them, and the empty list otherwise. The arc marginal of this event is exactly its total arc share. This marginal is the transition table of the normalized $`kc`$-step on $`Y`$. Its total variation distance from $`\mu\otimes\mu`$ is at most $`\tfrac12\sqrt{|Y|}\,\tau_F((kc))/\sqrt{N(kc)}`$. Indeed the centered probability kernel has squared $`L^2(\mu\otimes\mu)`$ norm equal to its squared Hilbert–Schmidt norm, at most $`(|Y|-1)\epsilon_{kc}^2`$ by (BM4). The variation bound is at most $`C_{B,K_0}^d\sqrt M/H`$, a power saving at both stated cutoffs. Product probability pushes to the required proper record probability and then to its geometric image. Equivalently one may test the event on the chosen orientation, which already supplies the stated number of neighbors to its underlying geodesic. The large-collar period lower bound still depends on the weights at the targets that survive these incidences.

## When the two physical endpoints distinguish the arc law from independence

Let $`\Pi`$ be the probability law on unoriented geometric records induced by $`\mu\otimes\mu`$ on this fine label, and $`\mathcal A_k`$ the joint law of the two geometric records of an LR2 arc in the shell. At $`H=D^{5/4}`$,
```math
             \|\mathcal A_k-\Pi\otimes\Pi\|_{\rm TV}
                      \ge 1-D^{-1+o_B(1)} .                            \tag{QE9}
```
Indeed there are at most $`|Y|\sigma_1((k))\sigma_1((c))`$ distinct ordered four-corner outcomes, because after choosing the first class it suffices to specify its two local sublattices. Passing to the physical records only decreases the number of outcomes. Under $`\Pi`$ each geometric record has probability at most $`2|\Sigma|/M^2`$ by its fiber size and the point-mass bound. The actual supporting set therefore has independent probability at most $`C_{B,K_0}^d|\Sigma|^2H^2/M^3`$. This proves (QE9), and gives total variation tending to one throughout $`H\le D^{7/4-\eta}`$ in the inner-box range, for fixed $`\eta>0`$. Hence the increasing number of neighbors in (QE7) coexists with a power-savingly small fraction of all possible physical pairs.

Conversely at $`H\ge D^{3+\eta}`$ in polynomial range, the variation distance is at most $`D^{-\eta/2+o_B(1)}`$. This already holds before passing to geometric labels. At type $`t`$ the partition by the two endpoint classes of a $`c`$-step has at most $`|Y|^2`$ positive-probability cells. The centered normalized transition kernel of the compressed $`k`$-step has Hilbert–Schmidt norm at most $`|Y|\epsilon_k`$. Hence the four-corner law there is within $`|Y|\epsilon_k/2`$ in variation of the product of two copies of the $`c`$-step endpoint law. That endpoint law is within $`\sqrt{|Y|}e_t/2`$ of $`\mu\otimes\mu`$ by the same compression on singletons. The product of two copies costs at most twice this latter distance. Average over types and use (QE4)–(QE5) to bound the total by $`C_{B,K_0}^d M/\sqrt H`$. Pushing forward contracts total variation. The intermediate range, including distances twice the critical collar radius, remains undecided for arbitrary joint tests on the two geometric records.

## A bound at every target, including those carrying a large period

For every individual target in a fine spinor label and every list of $`m`$ incoming geometric records, their conditional share of this shell is at most
```math
           \frac{2m|\Sigma|}{M}
                     + C_{B,K_0}^d\sqrt{\frac{M}{H}}                    \tag{QE10}
```
whenever $`H\ge D^{3/2+\eta}`$ in the stated polynomial range, for fixed $`\eta>0`$ and sufficiently large degree. Every target has a nonempty shell there. At $`H=D^{5/2}`$ the bound is a power saving for every list of at most $`D^{1-\epsilon}`$ records, even when the target radii and period coefficients are used to choose the lists. Multiplying the arc measure by **any nonnegative weight depending on its target**, and normalizing when its mean is positive, preserves this estimate. This includes the tube factor times the squared period adjoint. The estimate concerns where the other ends of arcs from the weighted targets lie; it does not bound the total weighted period.

To prove it, fix the target ideal pair $`x,y`$. The marginal law of the intermediate $`z_c`$ is the conditional law at the middle of two consecutive Brandt steps, of indices $`c,k`$. This follows directly from the coprime sublattices: after choosing $`U_c`$, the $`k`$-step inside it is arbitrary at primes dividing $`k`$ and keeps its $`c`$-parts, hence produces exactly the intersections $`V`$. Normalizing the first step by $`a_c^{-1}`$ gives the same $`k`$-transition law (BM3) from that class. Write $`P_s(x,z)`$ for the probability at $`z`$ in the stochastic matrix of the full $`s`$-step. With respect to $`\mu_z`$ the conditional density is proportional to
```math
                  u(z)v(z),\qquad
 u(z)=P_c(x,z)/\mu_z,\quad v(z)=P_k(z,y)/\mu_y .
```
Each factor has mean one, and by (BM4) and self-adjointness its $`L^2`$ distance from one is at most $`C_{B,K_0}^d\sqrt{M/H}`$, uniformly even for the smallest atoms. Indeed a centered point-evaluation density has squared norm $`\mu_x^{-1}-1`$, and $`\mu_x^{-1}\le2\max(60,16d^2)M`$. By expanding $`uv-1`$ and using Cauchy–Schwarz, its $`L^1`$ norm has the same upper bound, after adjusting the constant, once that bound is small. The normalization is therefore positive, and the conditional law is within the same bound in total variation of $`\mu`$. The argument applies also to $`z_k`$ with the order reversed.

The preimage of the prescribed list contains at most $`2m|\Sigma|`$ possible $`z_c`$ coordinates, hence has $`\mu`$-mass at most $`2m|\Sigma|/M`$. This proves (QE10) for each ordered ideal pair and therefore on its physical image. At $`H=D^{5/2}`$ it shows that *every* target, even a target omitted by the typical-record estimate (QE7), has at least $`(1-o(1))M/(2|\Sigma|)`$ distinct source geodesics at that length.

## A sharper direct-return estimate from the maximal order

Let $`I_c`$ be one if $`(c)`$ is a square ideal and zero otherwise, and define $`I_k`$ in the same way. Uniformly on every fine spinor label and inner shell in the range of (QE1), the actual fraction of direct physical self-returns satisfies

```math
 \Pr(\mathrm{self})\le C_{B,K_0}^{d}\left\{
 \frac{I_c+I_k}{H}+
 \frac{|\Sigma|}{D}\left[
 H^{-3/4}+\frac{1}{\sqrt{DH}}+
 \frac1M(H^{-1/4}+D^{-1/2})\right]\right\}.                 \tag{QE11}
```

In particular at $`H=D^{5/4}`$ the bound is $`D^{-5/4+o_B(1)}`$ on every shell, and $`D^{-23/16+o_B(1)}`$ when neither ideal is a square.

Fix $`s\in\Sigma`$, write $`\mathfrak s^2=(s)`$, and consider the proper identification on the two $`c`$-steps. Write $`A=N(c)`$. At type $`t`$ let $`\mathfrak a`$ be the product of the smaller Smith powers, $`A'=A/(N\mathfrak a)^2`$, and $`b_t`$ the number of sublattices of this type. Thus $`p_t=b_t/\sigma_1((c))`$, and $`l_t=\sum_x\mu_x P_{c,t}(x,\sigma_s x)`$. The bound for each sphere in (QE5) gives $`e_t\le C_{B,K_0}^{d}/\sqrt{A'}`$, by the divisor estimate. There are at most $`\tau_F((c))`$ types.

In point coordinates $`b_tP_{c,t}`$ is dominated entrywise by $`T(c,\mathfrak a^{-1})`$, since every vector of this type is divisible by $`\mathfrak a`$. Multiplication by the permutation $`T(s,\mathfrak s^{-1})`$ preserves this inequality. By (BP2) the resulting cumulative matrix is $`T(sc,\mathfrak t)`$, where $`\mathfrak t=(\mathfrak a\mathfrak s)^{-1}`$ and $`(sc)\mathfrak t^2`$ has norm $`A'`$. Averaging its point-coordinate diagonal bounds $`b_t l_t`$ by the $`\mu`$-mean of the number of quaternions of norm $`sc`$ in $`\mathfrak t^{-1}R_x`$, divided at each $`x`$ by $`u_x\ge1`$. There are at most two central quaternions, both requiring $`sc`$ to be square in $`F`$.

For the noncentral count use the independent-pair argument of (MH9) with first norm one and second norm $`sc`$. Its conditional proper-genus mean is exactly $`1/M`$ times the $`\mu`$-mean of the noncentral count without the $`u_x`$ divisor. At each polar trace the two-spinor-label bound in (MH9) holds unchanged, since the centralizer field is totally imaginary. The polar trace lies in $`\mathfrak t^{-1}`$ with $`|\rho_\sigma|<2\sqrt{(sc)_\sigma}`$. Its effective box volume is at most $`4^d\sqrt{A'}`$, and $`N((\rho^2-4sc)\mathfrak t^2)\le4^d A'`$. Thus (GI1) and (DCQ2), including the factor $`M`$, give

```math
 b_t l_t\le 2\,\mathbf1_{sc\in F^{\times2}}
 + C_{B,K_0}^{d}D^{-1}\sqrt{A'}
 \left(1+(A')^{1/4}+\sqrt{A'/D}\right).
```

By the proof of (QE1), the joint probability for this identification is at most $`\sum_t p_t l_t(M^{-1}+\epsilon_k+e_t)`$. Average the last display first by dividing by $`\sigma_1((c))\ge A`$ and summing over types, and then with the extra factor $`e_t`$. The two noncentral contributions before multiplication by $`M^{-1}+\epsilon_k`$ and by one, respectively, are bounded by

```math
 \begin{split}
 C_{B,K_0}^{d}D^{-1}(A^{-1/2}+A^{-1/4}+D^{-1/2}),
 \\ C_{B,K_0}^{d}D^{-1}(A^{-1}+A^{-3/4}+(DA)^{-1/2}).
 \end{split}
```

The central contribution to each average is at most $`C_{B,K_0}^d/A`$ for the single squareclass $`s=[c]`$; it can occur only when $`I_c=1`$. Summing over $`s`$ therefore costs $`|\Sigma|`$ only on the noncentral terms. Interchange $`k,c`$ for the reversed identification, use $`A,N(k)=C_B^{\pm d}H`$ and $`\epsilon_k\le C_{B,K_0}^d H^{-1/2}`$, and combine the bounds to obtain (QE11). [Diagonal reduction and uniformity in the spinor label MH9](nondihedral-shifted-hecke-correlations-at-maximal-order.md#the-dihedral-projector-at-individual-ideal-classes).

At $`H=D^{5/4}`$ the average of (QE11) over the full inner box is at most $`D^{-11/8+o_B(1)}`$, either uniformly in $`k`$ or with each shell weighted by its actual arc mass. Indeed the number of square ideals of norm at most $`C_B^dH`$ is at most $`D^{o_B(1)}\sqrt H`$ by counting their square roots with $`\zeta_F(1+\epsilon)`$ for each fixed $`\epsilon>0`$. For either determinant two inner-box generators of the same ideal differ by a unit with absolute values at most three at every embedding, by the bounds for $`w`$; the denominator $`2\delta`$ cancels for $`k`$. Such units number at most $`C^d`$: they lie in a Euclidean ball of radius $`3\sqrt d`$, and two distinct algebraic integers have distance at least $`\sqrt d`$ by the norm inequality. By (LR3) there are at least $`C_B^{-d}H/\sqrt D`$ inner-box values of $`k`$, so the fraction with $`I_c+I_k>0`$ is at most $`D^{-1/8+o_B(1)}`$. The physical shell mass $`\sigma_1((kc))/M`$ lies between $`C_{B,K_0}^{\pm d}H^2/M`$, yielding the same fraction at the level of powers of $`D`$.

The term for a square ideal can be identified exactly. Put $`d_c=\sigma_1((c))`$, $`d_k=\sigma_1((k))`$ and

```math
       p_0=\frac{I_c}{d_c}+\frac{I_k}{d_k}
                           -\frac{I_c I_k}{d_c d_k}.
```

If $`(c)=\mathfrak b^2`$, the $`c`$-type of tree distance zero at every prime is the unique sublattice $`\mathfrak b X`$ of that type. It occurs with probability $`1/d_c`$. Its endpoint is the degree-one translate $`\sigma_c x`$. Its opposite edge in the square has the same type, hence $`y=\sigma_c z_k`$. The two records in (QE2) are properly isometric. The all-zero $`k`$-type likewise gives $`z_k=\sigma_k x`$ and $`z_c=\sigma_k y`$, identifying the two geometric records after reversal of the principal binary marking. These two type choices are independent by the coprime sublattice construction. Their union consists of self-returns and has precisely the displayed probability $`p_0`$.

For every other $`c`$-type the bound on $`b_t l_t`$ in the preceding argument holds with its central term removed, even if $`sc`$ is a square. Indeed the exact type retains unequal elementary divisors at some prime. Each local representative of the degree-one $`s`$-correspondence is a scalar times an integral invertible matrix, since its effective determinant ideal is the unit ideal. Composition therefore preserves every elementary-divisor difference. In a diagonal exact-determinant coset a scalar rational vector has local matrix $`x_v^{-1}b x_v=b`$ up to integral units, so all elementary-divisor differences vanish. Thus the exact-type twisted diagonal is bounded by the **noncentral** part of the cumulative diagonal used above. To count self-returns outside the deterministic union, sum the proper calculation only over nonzero $`c`$-types and its reversed counterpart only over nonzero $`k`$-types. Discarding the other type restriction in each upper bound preserves the stationary transition used in (QE4). This gives

```math
 0\le\Pr(\mathrm{self})-p_0
  \le C_{B,K_0}^{d}\frac{|\Sigma|}{D}
    \left[H^{-3/4}+(DH)^{-1/2}
                +M^{-1}(H^{-1/4}+D^{-1/2})\right].                 \tag{QE12}
```

At $`H=D^{5/4}`$ the error is at most $`D^{-23/16+o_B(1)}`$ on every shell. If at least one ideal is a square then $`p_0=D^{-5/4+o_B(1)}`$, so the error is relatively at most $`D^{-3/16+o_B(1)}`$ on such shells.
