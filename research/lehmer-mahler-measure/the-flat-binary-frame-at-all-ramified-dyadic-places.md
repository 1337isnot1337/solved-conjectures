# The flat binary frame at all relatively ramified dyadic places

Let $`E_v/F_v`$ be a ramified quadratic extension of dyadic fields. Write $`O=O_{F_v}`$, $`S=O_{E_v}`$, $`q=|O/\pi O|`$, $`e=v_F(2)`$ and $`\delta=v_F(\mathfrak d_{E/F})`$. Take the binary Weil representation $`\omega`$ with different-adjusted additive character of conductor $`O`$. Use the SC dilation and DF quadratic unit character $`\lambda`$, so the unit seed $`b(x)`$ is proportional to $`\lambda(2x)1_{S^\times}(2x)`$. Set $`K=\mathrm{SL}_2(O)`$. The binary compact frame and its scalar compact Gram have just one possible strictly positive eigenvalue, satisfying

```math
 g_v=\frac1{\dim\mathop{\mathrm{span}}\{\omega(k)b:k\in K\}},\qquad
 \frac{q^{-2e-j}}{1+q^{-1}}\le g_v\le\frac{2q^{-2e}}{1-q^{-1}},
 \qquad j=\begin{cases}2\delta,&\delta\ \mathrm{even},
                        \\ 2\delta+1,&\delta=2e+1 .
       \end{cases}                                                    \tag{RF1}
```

Both bounds are uniform in the residue degree. At $`e\ge5\delta/2`$ RG1 gives an exact numerical formula. [Compact comparison SC1–SC5](split-quaternion-comparison-with-the-binary-compact-gram.md). [DF conducting exponents](dyadic-conductor-and-smaller-orthogonal-frame.md#1-the-permitted-local-choice). [Deeply ramified base formula RG1](compact-period-weight-at-relatively-ramified-dyadic-places.md).

## Unit similitudes and the norm of a position

With Haar probability on $`K`$, the positive operator

```math
             F_b=\int_K|\omega(k)b\rangle\langle\omega(k)b|\,dk
```

has trace one. Its range is the finite-dimensional cyclic span $`\mathcal W`$ of $`b`$ since the seed is smooth and $`K`$ is compact. It commutes with $`\omega(K)`$. It also commutes with multiplication of the argument by **every** $`u\in S^\times`$. Indeed $`L_u f(x)=f(ux)`$ is unitary, $`L_u b=\lambda(u)b`$, and

```math
 L_u\omega(k)L_u^{-1}=\omega(D_{Nu} k D_{Nu}^{-1}),\qquad
 D_{Nu}=\mathop{\mathrm{diag}}(Nu,1).
```

On upper unipotents this is norm scaling, on diagonal units the substitutions commute, and on the Fourier generator it follows by the change of variables with unit Jacobian and trivial binary discriminant character on $`Nu`$. Since $`Nu`$ is a unit, conjugation preserves $`K`$ and its Haar probability, hence the frame. [Similitude action on the actual binary vector](character-spaces-of-the-genus-mean-period-operator.md#the-symmetry-on-the-physical-quotient).

The integral upper unipotent $`n(t)`$ acts by multiplication by $`\psi(tNx)`$. Its character projection $`P_\xi`$ for $`\xi\in F_v/O`$ restricts functions to the positions with $`Nx\equiv\xi\bmod O`$. Every character present in $`b`$ has $`v_F(\xi)=-2e<0`$. Since $`v_F(Nx)=v_E(x)`$ in the ramified quadratic field, every position in such a fiber has $`v_E(x)=-2e`$. Thus the entire fiber lies in the support $`(1/2)S^\times`$. The occupied classes are exactly $`v/4\bmod O`$ for unit norm residues $`v\in N(S^\times)\bmod4O`$.

Fix one such class. Its stabilizer $`H=\{u\in S^\times:Nu\equiv1\bmod4O\}`$ acts transitively on the entire fiber. For positions $`x,y`$ in it, $`y/x`$ is a unit, and $`Ny-Nx\in O`$ with $`v_F(Nx)=-2e`$ implies $`N(y/x)\in1+4O`$. Conversely each element of $`H`$ preserves the fiber. The $`\lambda|_H`$-character space on it is the single line spanned by $`b_\xi=P_\xi b`$. The ratio of any smooth translating eigenfunction to the nonvanishing $`b_\xi`$ is invariant on a transitive orbit, hence constant. The same uniqueness holds in $`L^2`$, since the fiber is a translate of $`H`$ in $`E_v^\times`$ with Haar measure up to a scalar.

The frame commutes with both $`P_\xi`$ and $`H`$, so preserves this line. The full unit group permutes all the occupied classes transitively by its own unit norms, and transports the lines into each other. Therefore their eigenvalues coincide. Summing over the finite set of classes gives $`F_b b=g_v b`$. Its commutation with $`K`$ gives the same scalar on the entire cyclic space, and trace one gives RF1's first equality. If $`f(k)=\langle\omega(k)b,b\rangle`$, inserting this frame gives $`f*f=g_v f`$ and hence $`G_b^2=g_vG_b`$ on each scalar block. Its positive multiplicity is $`\dim(\bar\pi\otimes\mathcal W)^K`$, since contraction with the cyclic seed is injective on invariant tensors. [Convolution transfer and scalar multiplicity](odd-absolute-ramification-in-the-binary-compact-gram.md#scalar-multiplicities-and-the-finite-rallis-comparison).

## Bounds from a subgroup preserving the seed line

DF supplies a period $`\pi^nS`$ of the undilated seed, with $`n=e+\delta/2`$ when $`\delta`$ is even, and $`n=2e+1`$ in the remaining case $`\delta=2e+1`$. After dilation $`b`$ is periodic under $`\pi^{n-e}S`$. Its polar Fourier support lies in $`\pi^{-(n-e)}S^\#`$, where the trace dual $`S^\#`$ has $`E_v`$-valuation $`-\delta`$. Thus the norm of every nonzero Fourier position has $`F_v`$-valuation at least $`-2(n-e)-\delta=-j`$. Lower unipotents of depth $`j`$ fix $`b`$ by Fourier conjugation. Upper unipotents of depth $`2e`$ fix it by its original norm support, and diagonal units preserve its line.

Gauss decomposition now shows that the subgroup with $`k_{12}\in\pi^{2e}O`$ and $`k_{21}\in\pi^jO`$ preserves the seed line. Its index is $`(1+q^{-1})q^{2e+j}`$. The first condition alone has index $`(1+q^{-1})q^{2e}`$ by counting primitive projective lines. In that subgroup the lower-unipotent coordinate $`k_{21}/k_{11}`$ runs over $`O`$ with its Haar probability, giving the additional index $`q^j`$. On the subgroup $`|f(k)|=1`$. Since $`g_v=\langle F_b b,b\rangle=\int_K|f(k)|^2\,dk`$, this proves the lower bound in RF1.

The rank of the orbit frame is at least the number $`m_v`$ of unit norms modulo $`4O`$, since the $`m_v`$ nonzero $`b_\xi`$ are orthogonal and lie in $`\mathcal W`$. The local norm subgroup has index two on the units, whence $`m_v\ge(1-q^{-1})q^{2e}/2`$, also when its relative conductor exceeds $`2e`$. Combined with flatness this proves the upper bound. [Local norm groups and the upper-unipotent count SC4](split-quaternion-comparison-with-the-binary-compact-gram.md#2-averaging-the-entire-upper-unipotent).

## Consequence for the inverse-weighted period operator

Consider the even-degree, finite-split quaternion Salem source at fixed measure ceiling $`B`$ with its DF choice, and put $`d=[F:\mathbb Q]`$. Combining RF1 at ramified dyadic places, OG1 at the other dyadic places and SC7 at odd ramified places gives

```math
 4^{-d}\exp(-o_B(d)) I\ \preceq\ \mathcal R|_{\mathop{\mathrm{ran}}\mathcal R}
 \ \preceq\ 4^{-d}\exp(o_B(d)) I .                                   \tag{RF2}
```

Indeed the dyadic factors $`q^{-2e}`$ multiply to $`4^{-d}`$. The logarithmic loss at relatively ramified dyadic places is $`O(\sum_v\delta_v\log q_v)=o_B(d)`$ by the relative discriminant bound. The other dyadic corrections are bounded per place and occur $`o_B(d)`$ times. The odd ramified corrections likewise have total logarithm $`o_B(d)`$. The local binary frames are scalars on their supports, and the two-sided multiplier comparison SC3 and the physical evaluation-range verification transfer the product bounds to RF2. [Relative discriminant RC3](relative-lvalue-damping.md). [Good factors and the physical positive range](split-quaternion-comparison-with-the-binary-compact-gram.md#5-a-class-of-fields-with-a-flat-positive-spectrum-at-exponential-scale).

Every output of the unweighted joint synthesis $`\mathcal T`$ lies in that positive range. Consequently the inverse-weighted input Gram $`hL\mathcal T^*\mathcal R^\dagger\mathcal T`$ is bounded above and below in positive-operator order by $`4^d\exp(\pm o_B(d))`$ times $`hL\mathcal T^*\mathcal T`$. Under the additional assumption $`D^{1/d}\to\infty`$, where $`D=|\mathop{\mathrm{disc}}F|`$, the sharp unweighted theorem gives, for $`\mu_{\rm inv}=hL\|(\mathcal R^\dagger)^{1/2}\mathcal T\|^2`$,

```math
               (D^2\mu_{\rm inv})^{1/d}\longrightarrow
                            \frac1{16\pi}.                             \tag{RF3}
```

This includes arbitrary absolute ramification indices and residue degrees above two. It also extends the inverse-weighted geometric restrictions (11)–(13) of the sharp period estimate to this whole family. The contribution of the marked geodesics isolated by those restrictions is still open. [Sharp period normalization and geometric restrictions](sharp-period-scale-from-the-dyadic-weil-action.md#trace-inverse-weight-and-disjoint-tubes).
