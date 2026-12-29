# The absolute size of the unweighted period operator at growing root discriminant

Fix a Salem measure ceiling $`B`$. Use even trace-field degree $`d\to\infty`$, trace discriminant $`D`$ with $`D^{1/d}\to\infty`$, the quaternion algebra split at every finite place, and the permitted DF choice of the local binary characters. Write $`h`$ for the size of the norm-one ideal class group, $`L`$ for its primitive positive unit period, $`A=hL T^*T`$ for the genus-mean Gram, and $`\mathcal T`$ for the unweighted full joint synthesis. Then
```math
 Z=\frac{2}{L D^2\zeta_F(2)(64\pi)^d},\qquad
 \|A\|=Z\exp(o_B(d)),\qquad hL\|\mathcal T\|^2=Z\exp(o_B(d)).
 \tag{1}
```
In each character space $`X_\omega`$ of the first-frequency subgroup $`H`$ one has, uniformly in the character and in the eigenvalue index,
```math
 \lambda_1(A_\omega)=Z\exp(o_B(d)),\qquad
 \lambda_j(A_\omega)\le Z\exp(o_{B,\epsilon}(d))j^{-2+\epsilon}
 \quad(0<\epsilon<1).
 \tag{2}
```
Writing $`\mu=hL\|\mathcal T\|^2`$, one has $`(D^2\mu)^{1/d}\to1/(64\pi)`$. This determines an absolute scale and a tail inside each character space. The number of spaces can grow with the field. [Coefficient spaces and physical covariance](character-spaces-of-the-genus-mean-period-operator.md). [Permitted dyadic scalar choices DF1–DF2](dyadic-conductor-and-smaller-orthogonal-frame.md). [Joint centered error](squareclass-symmetry-of-the-joint-period-spectrum.md).

## Binary support and the quaternion constant on a finite sheet

Work with the different-adjusted local additive character $`\psi`$ of conductor $`O=O_{F_v}`$. Write $`\pi`$ for a uniformizer, $`q`$ for the residue size, $`e=v(2)`$, and $`\delta=v(\mathfrak d_{E/F})`$. Let $`O_E`$ denote the local quadratic integer algebra, including a product in the split case. For $`k=\left(\begin{smallmatrix}a&b\\ c&d_0\end{smallmatrix}\right)\in\mathrm{SL}_2(O)`$ put $`s=v(c)`$, allowing infinity. The constant of the quaternion factor after removing the cusp-ideal scaling has modulus
```math
                H_v(k)=q^{-2(2e-s)_+}.                               \tag{3}
```
Indeed its relative spherical section is $`q^{-2e}`$ times the determinant-ratio height of $`k\,m(1/2)`$. The norm of the primitive bottom row after that translate is $`\max(|c/2|,|2d_0|)`$ and the height is its inverse square. When $`s>0`$ the entry $`d_0`$ is a unit. The formula holds for $`s=0`$ as well. [Finite section and cusp normalization EGM2–EGM4](global-genus-mean-mass-from-eisenstein-unfolding.md).

For the binary seed $`\phi`$ let $`M_s`$ majorize $`\sup|\rho(k)\phi|`$ on that shell. Choose an integral ideal $`J_s`$ of $`O_E`$ so that the support is contained in $`J_s^{-1}`$. Write $`B_s=|O_E/J_s|`$ for its absolute index. At an unramified or split dyadic place our choices below satisfy
```math
                   M_s B_s\le 2q^{(2e-s)_+}.                         \tag{4}
```
Moreover on $`s\ge2e`$ one may take $`J_s=O_E`$. At all other active places a factor $`q^{O(\delta)}`$ on the right of (4) suffices. At odd unramified places the spherical binary indicator and (3) give $`M_s=B_s=H_v=1`$. The proof uses the actual unit character and unit support at every dyadic place.

For finite $`s`$ the Bruhat decomposition and the Fourier generator of the binary Weil representation give a kernel, up to a phase independent of the variable of integration, of the form
```math
 q^s\int_{O_E}\phi(y)\psi\left((d_0N(y)-\mathrm{Tr}(x\bar y))/c\right)\,dy .
 \tag{5}
```
The omitted factor includes the phase depending on $`x`$. Here $`dy`$ is self-dual measure, with $`\mathrm{vol}(O_E)=q^{-\delta/2}`$. Formula (5) follows by composing the upper unipotent, diagonal and Fourier generators in the open Bruhat cell. The choice of Fourier sign may replace $`x`$ by $`-x`$ without affecting the estimates. For $`c=0`$ the upper triangular action preserves the support and modulus. [Local Weil representation, Popa §2.1](https://doi.org/10.1112/S0010437X06002259a).

Suppose $`\phi`$ is periodic modulo $`\pi^\ell O_E`$. DF permits $`\ell=e`$ at split or unramified dyadic places with even $`e`$, $`\ell=e+1`$ in the corresponding odd case, and we take $`\ell=e+\delta`$ in the ramified dyadic case, enlarging the period exponent when necessary. At odd ramified places $`\ell=1`$ suffices. Put $`b=\ell+\delta`$. For $`s\le2b`$, translate $`y`$ by $`\pi^b t`$, $`t\in O_E`$. The quadratic increment in (5) is integral. Averaging its linear character restricts the integral to $`x-d_0y\in\pi^{s-b}O_E^\#\subseteq\pi^{s-b-\delta}O_E`$, since $`O_E^\#=\mathfrak D_{E/F}^{-1}`$. Take $`J_s=\pi^{(b+\delta-s)_+}O_E`$. For $`s>0`$, $`d_0`$ is a unit, so the allowable $`y`$ have volume at most $`q^{-2(s-b-\delta)_+}`$. This bound is also one when $`s=0`$. Multiplying (5) by $`B_s`$ gives $`M_sB_s\le q^{2(b+\delta)-s}`$. For $`s>2b`$ the lower unipotent fixes $`\phi`$, since its Fourier support lies in $`\pi^{-\ell}O_E^\#\subseteq\pi^{-b}O_E`$. Gauss decomposition then gives $`M_s=B_s=1`$. This proves (4) with constant one when $`\delta=0`$ and $`\ell=e`$, and the claimed $`q^{O(\delta)}`$ loss at ramified places. [Binary line fixer and Fourier support](discriminant-decay-of-the-full-multiplication-packet.md#4-centered-coefficients-and-the-actual-dyadic-level).

## Odd absolute ramification and an unramified quadratic algebra

Suppose $`e`$ is odd and $`\delta=0`$. Put $`\mathbb k=O/\pi`$ and $`K=O_E/\pi O_E`$, an étale quadratic algebra over $`\mathbb k`$. Use the nontrivial additive character of $`\mathbb k`$ induced by $`\psi(\,\cdot\,/\pi)`$. The DF seed is a multiplicative quadratic character $`\lambda`$ on $`O_E^\times`$, extended by zero. Its periodicity modulo $`\pi^{e+1}`$ makes $`t\mapsto\lambda(1+\pi^et)`$ an additive character on $`K`$. By the perfect trace pairing it has a parameter $`\gamma\in K`$, using conjugation in the pairing. One has $`\mathrm{Tr}_{K/\mathbb k}\gamma\ne0`$.

Indeed the character is the Hilbert symbol of an anti-invariant generator $`c_0`$ with $`c_0^2`$ a defining squareclass of the quadratic algebra. On scalar units it restricts by the norm identity to $`(-c_0^2,\,\cdot\,)_F=(-1,\,\cdot\,)_F`$, since the character of the split or unramified algebra is trivial on units. The quadratic character of $`F_v(i)`$ has conductor exponent $`e+1`$. The element $`(i-1)/\pi^{(e-1)/2}`$ satisfies an Eisenstein quadratic with constant term $`2/\pi^{e-1}`$ and linear coefficient $`2/\pi^{(e-1)/2}`$. It generates the local integer ring and its polynomial discriminant has valuation $`e+1`$. The quadratic conductor-discriminant identity proves the assertion. The additive character is therefore nontrivial on scalar $`t\in\mathbb k`$, proving the trace claim. In particular $`\gamma`$ is nonscalar in residue characteristic two. [Hilbert symbols and conductor-discriminant identity CT3–CT7](odd-twisted-km-period.md).

For $`s\le2e`$, average (5) over translations of $`y`$ by $`\pi^e t`$. On unit $`y`$ the multiplicative factor changes by the additive character with parameter proportional to $`1/\bar y`$. The quadratic increment is integral. The resulting restriction is
```math
 x\equiv d_0y+\pi^{s-e-1}u\,\gamma/\bar y
                        \pmod{\pi^{s-e}O_E},                         \tag{6}
```
where $`u`$ is a scalar unit absorbing the sign, and the second term uses only the residue of $`\gamma/\bar y`$. This follows by requiring the product of the linear character from (5) and $`\lambda(1+\pi^et/y)`$ to be trivial for every $`t`$. For $`s\le e`$, multiply (6) by $`\pi^{e+1-s}`$ and reduce modulo $`\pi`$. If $`K`$ is a field, the residue of $`y`$ is uniquely prescribed when a solution exists. If $`K`$ is split, each nonzero component of $`\gamma`$ fixes one component of $`y`$ in the conjugate ordering. Write $`j=2`$ in the field case, and $`j`$ for the number of nonzero components in the split case. The available $`y`$ have volume at most $`q^{-j}`$. The denominator ideal in the field case is $`\pi^{e+1-s}O_E`$. In the split case its exponent is $`e+1-s`$ at the nonzero components of $`\gamma`$ and $`e-s`$ elsewhere. Consequently $`B_s=q^{2(e-s)+j}`$ and $`M_s\le q^{s-j}`$. This proves (4) also for split characters with just one active component.

For $`s=e+1`$ the support is integral. On residue units the equation is $`x=d_0 y+u\gamma/\bar y`$ over $`K`$. Put $`t=N(y)\ne0`$. Then
```math
                   N(x)t=N(d_0t+u\gamma).
```
This is a quadratic in $`t`$ with nonzero leading coefficient. Also $`x=0`$ is impossible by nonscalarity of $`\gamma`$. For each $`t`$, the equation $`x\bar y=d_0t+u\gamma`$ determines $`y`$ uniquely in the field case. If $`K`$ splits, one nonzero component of $`x`$ determines one component of $`y`$, and the prescribed nonzero norm determines the other. At most two residue classes of $`y`$ occur, so $`M_s\le2q^{s-2}=2q^{2e-s}`$ and $`B_s=1`$. If $`e+2\le s\le2e`$, (6) first fixes the residue of $`y`$, then fixes its whole class modulo $`\pi^{s-e}`$. This gives $`M_s\le q^{2e-s}`$ with integral support.

At $`s=2e+1`$, averaging first over $`\pi^{e+1}O_E`$ restricts $`y`$ to $`d_0^{-1}x`$ modulo $`\pi^e`$. Nonzero contributions require a unit class. On such a coset substitute $`y=y_0+\pi^et`$. Both the multiplicative character and the linear phase in $`t`$ descend, up to constants, to additive characters of $`K`$. The remaining phase is a nonzero scalar multiple of the residue norm evaluated by the residue additive character. Its polar pairing is nondegenerate, so the absolute normalized sum over $`K`$ is $`q^{-1}`$, also with a linear term. This follows by squaring the sum and translating one variable, since every nonzero translation gives a nontrivial linear character. The bound in (5) is $`q^{2e+1}q^{-2e}q^{-1}=1`$. For $`s\ge2e+2`$ the line fixer gives modulus at most one on integral support. This proves (4) on every shell.

## Summing the local factors over physical branches

Decompose the Haar probability on the relative maximal compact into the shells above. For $`t\ge1`$ the event $`s\ge t`$ is $`K_0(\pi^t)`$ and has probability $`q^{-t}/(1+q^{-1})`$, by counting primitive bottom rows. In particular the mass of shell $`s`$ for finite $`s`$ is at most $`q^{-s}`$. Combining (3) and (4) gives at each active place
```math
 \int_{\mathrm{SL}_2(O)} H_v(k)^2 M_s^2 B_s^2\,dk\le C q^{-2e+O(\delta)}.           \tag{7}
```
Up to constants and $`q^{O(\delta)}`$ the sum for $`s<2e`$ is bounded by $`\sum_{s<2e}q^{-4e+s}\le q^{-2e}`$. The range $`s\ge2e`$ costs at most its probability times a constant and $`q^{O(\delta)}`$. At odd unramified places the integral equals one. The number of active places is $`o_B(d)`$ and $`N_F\mathfrak d_{E/F}=\exp(o_B(d))`$ by prime sparsity and RC3. Since $`\prod_{v\mid 2}q^e=2^d`$, the product in (7) is at most $`4^{-d}\exp(o_B(d))`$. [Prime sparsity LF6 and discriminant RC3](relative-lvalue-damping.md).

For details of the global normalization, use the positive unrestricted pure-row Gram $`P_{\rm all}`$ and put $`Z_0=4^d Z`$. For each simultaneous shell choice combine the denominator ideals into an integral $`E`$-ideal $`J`$. Its absolute norm is $`\prod_v B_s`$. For a cusp $`m(t)`$ with ordinary ideal $`\mathfrak t`$ and rational positive norm index $`\eta=N_{E/F}x_\eta`$, set
```math
       \mathfrak n=N_{E/F}(J)\mathfrak t^2(\eta),\qquad n=N_F\mathfrak n .
```
On contributing rows this is integral. In the orbital formula each contributing norm-one idèle class $`a`$ gives the integral ideal $`J(t x_\eta/a)`$ of relative ideal norm $`\mathfrak n`$. For each integral $`E`$-ideal of that norm at most one compact torus coset contributes, and there are at most $`\tau_F(\mathfrak n)`$ such ideals. The admissible pairs $`(\mathfrak t,\eta)`$ at fixed $`\mathfrak n`$ modulo scalar rescaling form a torsor under $`\mathcal S`$ when nonempty. For each of the possible integral $`E`$-ideals, the binary input labels across that torsor translate through $`H`$, each with multiplicity at most $`|\ker(\mathcal S\to H)|\le2`$. This argument works for $`J`$ with unequal exponents over a split place. Taking ratios of pairs cancels $`J`$.

Remove $`2/(hL(N_F\mathfrak t)^3)`$ from the rows as in LGM3. Every raw entry from one integral ideal is at most $`\prod_v M_sH_v`$ in modulus. The row and column sums for the entire fixed-ideal matrix are bounded respectively by $`\tau_F(\mathfrak n)`$ and $`2\tau_F(\mathfrak n)`$ times this product. For a trace on a character space, projection bounds the squared row norm by the square of its absolute row sum divided by $`|H|`$, canceling the $`|H|`$ in the number of rows. The full gamma weight on these Euclidean matrices, including conversion to probability norm, is $`Z_0(N_E J)^2/n^2`$. Indeed in LGM4 the old scalar denominator ideal $`\mathfrak b`$ is replaced by $`J`$, and $`|N_F\eta|=n/((N_F\mathfrak t)^2N_E J)`$. Also $`Z_0=\Lambda_0J_d(0)/(\kappa'J_d(D^{-1/d}))`$ by FSH1 and $`J_d(0)=(4\pi)^{-2d}`$. Finite branches carry their actual Haar probabilities. A base unit may permute the finite sheets when reducing the generators modulo unit squares. Conjugation by a diagonal unit preserves the shell, so averaging within it gives the stated bound for one representative per orbit. The pointwise row majorants hold on every sheet of the shell. [Orbital ideal count and weight LGM3–LGM4](critical-low-frequency-mass-of-the-genus-mean.md). [Character projection of a raw row](character-spaces-of-the-genus-mean-period-operator.md#counting-the-independent-rows-within-one-character-space).

Sum (7) and use $`\sum_{\mathfrak n}\tau_F(\mathfrak n)^2/n^2\le\zeta_F(2)^4=\exp(o_B(d))`$. This gives $`\|P_{\rm all}\|\le Z\exp(o_B(d))`$ and the same upper bound on the trace of its compression to every $`X_\omega`$. More generally for each fixed $`0<\alpha<1`$ the pure rows with $`n>U\ge1`$ have total trace on any such space at most
```math
                 Z\exp(o_{B,\alpha}(d))\,U^{-1+\alpha}.             \tag{8}
```
Use the divisor sum at $`1+\alpha`$ and LF7. The cutoff $`n`$ in (8) uses the actual denominator of each shell.

## A matching lower bound on unit-index rows

At each unramified or split dyadic place restrict to $`K_0(\pi^{2e})`$ with its conditional Haar probability. On this group (3) equals one, and the binary translate has integral support and supremum at most two by (4). For $`x\in O_E^\times`$, the conditional mean of $`|(\rho(k)\phi)(x)|^2`$ is constant in $`x`$. Multiplication by a unit $`v\in O_E^\times`$ preserves the seed up to its character, and intertwines $`\rho(k)`$ with $`\rho(D_{Nv}kD_{Nv}^{-1})`$, where $`D_{Nv}=\mathrm{diag}(Nv,1)`$ normalizes this compact group. This follows on generators using the unit Jacobian, the norm similitude and the trivial discriminant character on norms. By unitarity the total squared integral over the norm algebra equals $`\mathrm{vol}(O_E^\times)`$. The integral off its units is at most $`4\,\mathrm{vol}(O_E\setminus O_E^\times)\le8/q`$. The conditional mean on units is therefore bounded below by an absolute positive constant for $`q\ge32`$. For $`q<32`$ restrict further to $`K_0(\pi^{2e+2})`$, a fraction $`q^{-2}`$ of this group, which fixes the binary line and preserves the modulus one on units. [Similitude covariance](character-spaces-of-the-genus-mean-period-operator.md#the-symmetry-on-the-physical-quotient).

At ramified places use $`K_0(\pi^{2(\ell+\delta)})`$, which fixes the binary line and has (3) equal to one. At odd unramified places take the whole compact. The product of the selected Haar masses times the conditional unit lower bounds is at least $`4^{-d}\exp(-o_B(d))`$. On these branches take the indices $`\mathfrak t^2(\eta)=O_F`$. Integral support implies the only possible ideal $`(t x_\eta/a)`$ is the unit ideal. This leaves exactly one compact coset, with class given by FSH4. Its integrand is constant since the norm-one compact character persists under every modular translate. Its squared modulus is the squared value of the finite seed translate at a unit idèle. Averaging therefore contributes at least $`Z\exp(-o_B(d))`$ times the coordinate projection onto $`H`$. Each class in $`H`$ arises from at least one index. Each $`X_\omega`$ contains a unit vector supported on $`H`$ with this lower Rayleigh bound. [Unit-ideal orbit and disjoint labels FSH4–FSH5](two-torsion-in-the-first-cusp-frequency.md).

The full pure Gram approximates $`A`$ in operator norm within $`\Lambda_0D^{-1/2+o_B(1)}`$. Since $`\kappa'\le1`$, FSH1 gives $`\Lambda_0\le Z_0=4^d Z`$. Growing root discriminant makes the absolute error $`Z D^{-1/2+o_B(1)}`$, negligible on the degree-exponential scale. This proves (1) for $`A`$ and the lower bound in (2). The full joint top is between the mean top and that top plus the centered norm in output covariance units. The centered squared synthesis norm relative to the full squared norm is at most $`D^{-1/2+o_B(1)}`$. Thus (1) also applies to the joint top. [Operator comparison (7)](global-period-energy-from-the-maximal-cusp-term.md). [Centered error in the joint spectrum](squareclass-symmetry-of-the-joint-period-spectrum.md).

## How many projected directions suffice?

For fixed $`J,\mathfrak n`$ choose one admissible pair $`(\mathfrak t,\eta)`$. Its entire set of rows over the compact branches with this $`J`$ is supported on the at most $`\tau_F(\mathfrak n)`$ coordinate labels supplied by the integral ideals of relative norm $`\mathfrak n`$. For any other admissible pair these coordinate labels are translates by a single element of $`H`$, as follows by taking ratios in FSH4. Within $`X_\omega`$ the projections of the translated coordinates span the same space. Thus all the projected rows at fixed $`J,\mathfrak n`$ have rank at most $`\tau_F(\mathfrak n)`$, irrespective of the number of finite sheets. At each active place the lists above use $`O(1+e+\delta)`$ denominator ideals. The product of these numbers is $`\exp(o_B(d))`$. Indeed the number of active places is $`o_B(d)`$, $`\sum e\le d`$ and $`\sum\delta=o_B(d)`$, so concavity of the logarithm gives this bound. The span of all projected rows with $`n\le U`$ has dimension at most
```math
                \exp(o_{B,\alpha}(d)) U^{1+\alpha}                  \tag{9}
```
for each fixed $`\alpha>0`$, by $`\sum_{n\le U}\tau_F(\mathfrak n)\le U^{1+\alpha}\zeta_F(1+\alpha)^2`$. In this sum the index ranges over integral ideals of absolute norm $`n\le U`$.

Choose any $`0<\epsilon<1`$ and take $`\alpha>0`$ sufficiently small that $`1+(1-\alpha)/(1+\alpha)>2-\epsilon`$. Denote the subexponential factor in (9) by $`K_d\ge1`$. For $`j\ge2K_d`$, choose $`U=(j/(2K_d))^{1/(1+\alpha)}`$, so at most $`j/2`$ directions are retained. The sum of the eigenvalues after those directions is at most (8), by the variational principle. Division by $`j/2`$ gives the upper bound of (2) for the compression of $`P_{\rm all}`$. For smaller $`j`$ its trace bound suffices. To transfer this to $`A_\omega`$, the additive $`ZD^{-1/2+o_B(1)}`$ error suffices for $`j\le\exp(c d)`$ for any fixed $`c`$. Above that threshold the previous bound $`C_{B,\epsilon}^d\Lambda_0 j^{-2+\epsilon/2}`$ suffices by choosing $`c`$ large enough to absorb $`4^d C_{B,\epsilon}^d`$ into $`j^{\epsilon/2}`$. This proves (2) throughout. [Variational argument and prior sector bound](character-spaces-of-the-genus-mean-period-operator.md).

For fixed relative precision one can use $`\exp(o_B(d))`$ explicitly selected row directions per character. Indeed choose $`U=\exp(o_B(d))`$ growing fast enough to absorb the factors in (8) and the lower bound for the top. Equations (8)–(9) and the pure Gram approximation bound the discarded operator relative to that top. Equivalently, sorting the eigenvalues, (2) gives an exponentially small relative tail after $`\exp(\rho d)`$ directions for every fixed $`\rho>0`$, also in summed eigenvalue mass by using $`\epsilon<1`$. The cutoff and its subexponential constants depend on the family. Uniform finite rank across all degrees would require an additional estimate.


## Trace, inverse weight and disjoint tubes

The trace of $`A`$ divided by its norm is $`|H|\exp(o_B(d))`$. In fact each character contributes at least its top eigenvalue from (2), and summing (2) with $`\epsilon=1/2`$ gives at most $`Z\exp(o_B(d))`$ per character. More generally for every fixed $`p>1/2`$ choose $`\epsilon`$ with $`p(2-\epsilon)>1`$. Then $`\mathrm{tr}(A^p)=|H|Z^p\exp(o_{B,p}(d))`$. Thus even when each individual character has a short tail, the number of leading directions in the full space depends on the arithmetic subgroup $`H`$.

Write the given Salem generator as $`\lambda=\beta^k`$ with $`k\ge1`$ and $`L=\log\beta`$. Since $`\beta\in E=\mathbb Q(\lambda)`$, it also generates $`E`$. It is a norm-one algebraic integer of degree $`2d`$ with conjugates of modulus one away from the primary real pair, so $`M(\beta)=\beta`$. Dobrowolski's lower bound gives $`L\gg(\log\log(2d)/\log(2d))^3`$ for large $`d`$, and $`L\le\log B`$. Thus $`\log L=o_B(d)`$. Together with $`\log\zeta_F(2)=o_B(d)`$ this proves the stated degree-root limit without any lower-gap assumption. [Primitive generator and period](torus-packet-curve-axes.md). [Dobrowolski, Acta Arithmetica 34 (1979)](https://doi.org/10.4064/aa-34-4-391-401).

Use $`\mathcal R`$ for the scalar Rallis operator transported to the probability space containing the output of $`\mathcal T`$, with the convention of AX7. Put $`\mu_{\mathrm{inv}}=hL\|(\mathcal R^\dagger)^{1/2}\mathcal T\|^2`$. Every period vector lies in the positive range and SC5 gives $`\|\mathcal R\|\le4^{-d}\exp(o_B(d))`$. Hence $`\mu_{\mathrm{inv}}\ge4^d Z\exp(-o_B(d))`$. If every absolute dyadic ramification index is even and the binary algebra is relatively unramified or split at all dyadic places, SC8 also bounds the inverse on the period range. In this family,
```math
 \mu_{\mathrm{inv}}=4^d Z\exp(o_B(d)),\qquad
          (D^2\mu_{\mathrm{inv}})^{1/d}\longrightarrow \frac{1}{16\pi}.
 \tag{10}
```
The same conclusion holds with arbitrary absolute indices if every dyadic algebra is relatively unramified, and at every relatively ramified dyadic place by the scalar-frame estimate RF2. Thus (10) and the inverse-weighted bounds below hold on the entire even-degree finite-split family under the standing hypotheses. [Ramified frame and global consequence](the-flat-binary-frame-at-all-ramified-dyadic-places.md). [Exact local eigenvalues](odd-absolute-ramification-in-the-binary-compact-gram.md). [Relatively ramified comparison RG1–RG5](compact-period-weight-at-relatively-ramified-dyadic-places.md). The two-sided scalar bound compares the squared norms for every input and hence their suprema. The normalization here uses the synthesis vector in AX7, with the physical period conversion accounted for separately in that formula. [Finite scalar operator SC5 and SC8](split-quaternion-comparison-with-the-binary-compact-gram.md). [Probability transport and period range AX7](integral-norm-plane-projections-and-explicit-collars.md#5-the-part-of-the-packet-in-a-small-rallis-eigenspace).

There is also an obstruction for geometric amplification of the entire genus mean. Let $`J`$ average the quaternion input at each binary class with probabilities $`\pi_i`$, so the corresponding joint map is $`TJ`$. Give the marked axes simultaneously disjoint open tubes of radii $`s_{a,i}`$ and let $`D_A`$ be diagonal with entries $`A_5(s_{a,i})`$. If $`s_{a,i}=s_{a^{-1},i}`$, then IR1 and IR3 give $`\|JD_AJ^*\|\le C_B^dD^{3/2}`$. This bound also holds after restricting the weights to $`a^2=1`$ with arbitrary admissible radii. In either case all cusps and all Fourier frequencies together satisfy
```math
 hL\|TJ D_A^{1/2}\|^2\le C_B^d D^{3/2}\|A\|\le D^{-1/2+o_B(1)}.    \tag{11}
```
Here (1) and $`\log L=o_B(d)`$ absorb the degree factors since $`D^{1/d}\to\infty`$. On the fields of (10) the same upper bound holds with $`(\mathcal R^\dagger)^{1/2}`$ on the left of $`TJ`$, because its squared norm on the period range is at most $`4^d\exp(o_B(d))`$. In particular these mean contributions are smaller than $`c^d`$ for every fixed $`c>0`$ along such sequences. Unrestricted asymmetric weights on inverse pairs and the contribution from quaternion coefficients of mean zero after weighting can change the comparison. [Inverse-class moment and diagonal average IR1–IR3](paired-tube-radii-and-the-weighted-unit-spectrum.md). [Tube-weighted covariance ER3](explicit-returns-of-the-principal-salem-axis.md).


## Where a tube-weighted period of exponential size would have to occur

For arbitrary admissible radii define $`\Delta_{a,i}=(s_{a,i}-s_{a^{-1},i})_+`$ and $`M_q=\sup_a(\sum_i\pi_i e^{q\Delta_{a,i}})^{1/q}`$ for fixed $`q>1`$, with $`M_\infty=\max_{a,i}e^{\Delta_{a,i}}`$. IR2 bounds $`U_i=\exp(s_{a,i}+s_{a^{-1},i})`$ by $`D^{3+o_B(1)}`$ and its tail by $`D^{3/2+o_B(1)}/u`$ uniformly in $`a`$. Thus for fixed $`p>1`$, integrating $`p u^{p-1}\Pr(U_i>u)`$ up to its maximum gives $`\mathbb E_i U_i^p\le D^{3p-3/2+o_{B,p}(1)}`$. For $`p=1`$ use IR1. Since $`A_5(s_{a,i})\le C U_i e^{\Delta_{a,i}}`$, Hölder's inequality with conjugate indices $`p,q`$ gives
```math
 hL\|TJ D_A^{1/2}\|^2
     \le D^{-1/2+3/(2q)+o_{B,q}(1)} M_q,\qquad 1\lt q\le\infty.        \tag{12}
```
In particular an ordinary genus-mean contribution of at least $`c^d`$ for fixed $`c>0`$ requires $`\max_{a,i}\Delta_{a,i}\ge(1/2-o_B(1))\log D`$. It also requires $`\sup_a\mathbb E_i e^{4\Delta_{a,i}}\ge D^{1/2-o_B(1)}`$. Equation (12) and these two implications carry over to the inverse-weighted comparison on the fields in (10).

The full joint map imposes a second alternative. Fix $`0<\eta<1/2`$ and let $`D_{\rm low}`$ retain the original weights on just the records satisfying both
```math
 s_{a,i}\le(5/4-\eta)\log D,\qquad
 \Delta_{a,i}\le(1/2-\eta)\log D .
```
The mean part then satisfies $`hL\|TJ D_{\rm low}^{1/2}\|^2\le D^{-\eta+o_B(1)}`$. This follows by bounding each retained $`A_5(s)`$ by $`C D^{1/2-\eta}U_i`$ and using IR1 for the original radii. For the projection $`P_{\rm c}`$ onto quaternion coefficients of mean zero in each binary class, the centered estimate used in (1) gives $`hL\|\mathcal T P_{\rm c}\|^2\le D^{-5/2+o_B(1)}`$. On the retained records $`\|D_{\rm low}\|\le C D^{5/2-2\eta}`$. Adding the mean and centered maps by the triangle inequality gives
```math
 hL\|\mathcal T D_{\rm low}^{1/2}\|^2\le D^{-\eta+o_B(1)}.          \tag{13}
```
The same bound holds with the inverse on the fields in (10). Since the output covariance is additive in the diagonal weights, for any full weighted top at least $`c^d`$ the complementary records must carry a fraction tending to one of its Rayleigh quotient on a top output vector.

For inversion-invariant radii the complementary records in (13) all have $`s_{a,i}>(5/4-\eta)\log D`$. In each fixed binary class their quaternion probability is at most $`D^{-1+2\eta+o_B(1)}`$, by IR2 applied to $`U_i=e^{2s_{a,i}}`$. Thus in this case a comparison of exponential size must come from a quantitatively sparse set of large-radius geodesics. A lower bound for their actual weighted period energy, or a uniform bound ruling such energy out, remains open. [Joint centered estimate](squareclass-symmetry-of-the-joint-period-spectrum.md). [Uniform tail in each binary class IR2](paired-tube-radii-and-the-weighted-unit-spectrum.md).
