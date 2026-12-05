# Forcing even degree in Lehmer's problem

For every fixed $`k\ge1`$, a uniform Mahler-measure gap for reciprocal monic irreducible integer polynomials of degree divisible by $`2^k`$ implies the full one-variable Lehmer gap. All reciprocal signatures are included in this assertion. For the Salem subproblem one can enforce **even totally real trace degree** if the reduced problem allows two real expanding conjugates. The one-split-place period estimates in this directory impose a stronger signature condition. [Period hypotheses](joint-petersson-interpolation-up-to-the-trace-discriminant.md)

## Reduction of the general gap

For a polynomial without an irreducibility constraint, the reduction is immediate. Each root $`a`$ of $`P`$ gives two roots of modulus $`|a|^{1/2}`$ in $`P(X^2)`$, counted with multiplicity, while the leading coefficient stays the same. Thus $`M(P(X^2))=M(P)`$. The following argument enforces irreducibility as well.

Write $`\theta=1.324717\ldots`$ for the real root of $`X^3-X-1`$. For any nonzero integer polynomial of measure strictly between one and $`\theta`$, the leading coefficient has absolute value one and each noncyclotomic irreducible factor with nonzero constant coefficient has measure in the same interval, by multiplicativity and Kronecker's theorem. Factors $`X`$ and cyclotomic factors can be removed. By Smyth's theorem each remaining irreducible factor is reciprocal. Its roots pair under inversion without a fixed point, so its degree is even. The original reducible polynomial can have odd degree, since multiplication by $`X-1`$ preserves measure. [Smyth, *On the Product of the Conjugates outside the unit circle of an Algebraic Integer*](https://doi.org/10.1112/blms/3.2.169)

For higher divisibility begin with any algebraic integer $`\alpha`$ of measure strictly between one and $`\theta`$. Put $`\beta_0=\alpha`$ and choose $`\beta_{j+1}^2=\beta_j`$. These are algebraic integers. Write $`n_j=[\mathbb Q(\beta_j):\mathbb Q]`$. We have $`n_{j+1}/n_j\in\{1,2\}`$. Counting extensions of the embeddings in each step gives
```math
       \log M(\beta_j)=\frac{n_j}{2^j n_0}\log M(\alpha)>0.              \tag{DP1}
```
In particular $`M(\beta_j)\le M(\alpha)`$ for every $`j`$. The degrees must be unbounded. Otherwise there would be only finitely many possible minimal polynomials: a coefficient of a monic degree-$`n`$ polynomial is bounded by $`\binom{n}{\ell}M`$ for its corresponding elementary symmetric function of order $`\ell`$. But $`\log M(\beta_j)/n_j=2^{-j}\log M(\alpha)/n_0`$ takes infinitely many distinct positive values. Thus the degree doubles arbitrarily often, and eventually is divisible by $`2^k`$. Smyth applies to every step. If the restricted gap is $`M\ge c>1`$, the unrestricted lower bound is $`\min(c,\theta)`$. This also transfers any proposed sharp lower bound below $`\theta`$, including Lehmer's number. One can even require a polynomial of the form $`R(X^2)`$ in the restricted class. Choose a doubling step after the divisibility target is attained. Its minimal polynomial is the previous minimal polynomial evaluated at $`X^2`$, since the degrees agree.

## One polynomial with every power substitution irreducible

For every nonzero algebraic integer $`\alpha`$ of measure greater than one, its field $`K=\mathbb Q(\alpha)`$ has an integral generator $`\beta`$ with $`\alpha=\pm\beta^a`$ for some positive integer $`a`$. Its minimal polynomial $`P`$ satisfies $`M(\alpha)=M(P)^a`$, and $`P(X^m)`$ is irreducible over $`\mathbb Q`$ for every positive integer $`m`$. If $`1<M(\alpha)<\theta`$, then $`P`$ is reciprocal of even degree. [Strong irreducibility terminology](https://arxiv.org/abs/1105.2590).

Start with $`b=\alpha`$. Whenever $`b=\pm c^p`$ for a prime $`p`$ and $`c\in K`$, replace $`b`$ by $`c`$. The element $`c`$ is integral, and $`\mathbb Q(c)=K`$ since a signed power generates $`K`$. Its absolute logarithmic height is $`h(b)/p`$. The strict decrease and finiteness of bounded-height integers in the fixed field give a terminal $`\beta`$. Composing the steps gives the claimed signed power identity. Equality of the degrees gives the measure identity.

To prove simultaneous irreducibility, induct on prime factors. Suppose $`\gamma^k=\beta`$ and $`[K(\gamma):K]=k`$, starting with $`k=1`$. The norm of $`\gamma`$ equals $`(-1)^{k+1}\beta`$, by the constant term of $`X^k-\beta`$. If $`\gamma`$ were a $`p`$th power in $`K(\gamma)`$, taking norms would express $`\beta`$ as a signed $`p`$th power in $`K`$, contrary to termination. For any $`\delta^p=\gamma`$, its relative degree $`r`$ over $`K(\gamma)`$ must therefore be $`p`$. Indeed, if $`r<p`$, the norm equation $`N(\delta)^p=\gamma^r`$ and Bézout for $`r,p`$ would make $`\gamma`$ a $`p`$th power there. This proves the induction step since $`K(\delta)`$ contains $`\gamma`$. As $`\beta`$ generates $`K`$, any root of $`X^m-\beta`$ has absolute degree $`m\deg P`$. It is also a root of $`P(X^m)`$, proving the claim.

Consequently, for any prescribed positive integer $`m`$, the infimum above one for all integer polynomials equals the infimum for reciprocal irreducibles of the form $`P(X^m)`$ with $`P`$ strongly irreducible. The substitution preserves the measure, and Lehmer's example already puts the unrestricted infimum below Smyth's threshold. Thus any uniform gap for this family with $`m=2`$ solves the entire conjecture, and likewise for any fixed $`m`$. The degree of $`P`$ ranges freely.

One can also require a common signed-coefficient presentation at every power. From any input with $`1<M(P)<\theta`$, the binary word bound and degree descent yield one reciprocal $`H`$ with $`1<M(H)\le M(P)`$. For every positive integer $`k`$, $`H(X^k)`$ is irreducible and is the sole noncyclotomic factor, simple, in the gcd of two polynomials with coefficients in $`\{-1,0,1\}`$. Thus arbitrary divisibility conditions on the degree and this restriction on the factors apply together, including throughout the range below Lehmer's number. [Binary word bound and simultaneous power substitutions](the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#simultaneous-power-substitutions-and-units-on-the-same-rational-line).

## The equivalent lower bound on trace conjugates

For $`t\in\mathbb C`$, define
```math
 g(t)=\mathop{\mathrm{arcosh}}\!\left(\frac{|t-2|+|t+2|}{4}\right).
```
If $`t=z+z^{-1}`$ with $`r=|z|\ge1`$, then $`|t\pm2|=|z\pm1|^2/r`$. Adding gives $`2(r+r^{-1})`$, so $`g(t)=\log r`$. In particular $`g`$ vanishes exactly on $`[-2,2]`$.

Write a monic reciprocal polynomial of degree $`2d`$ as $`P(X)=X^d Q(X+X^{-1})`$. The polynomial $`Q`$ is monic integral since each $`X^j+X^{-j}`$ is an integral polynomial in $`X+X^{-1}`$ by the two-term recurrence. If $`P`$ is irreducible, any factorization of $`Q`$ would lift to one of $`P`$, so $`Q`$ is irreducible as well. Counting the two reciprocal roots above each trace, with multiplicity, gives
```math
 \log M(P)=\sum_{Q(t)=0}g(t).
```

For a monic irreducible trace polynomial $`Q`$ of degree $`d`$, the lift is automatically irreducible whenever $`0<\sum g(t)<2\log\theta`$. To see this, fix one trace root $`t`$ and put $`K=\mathbb Q(t)`$. If $`X^2-tX+1`$ is irreducible over $`K`$, either root has degree $`2d`$ over the rationals. If it splits, take a root $`z\in K`$. Both $`z`$ and $`z^{-1}`$ generate $`K`$ since their sum is $`t`$. Unless $`z=\pm1`$, their monic minimal polynomials are distinct. A conjugation taking $`z`$ to $`z^{-1}`$ would fix $`t`$ and hence all of $`K`$. They are nonreciprocal unit polynomials of equal measure and their product is the lift. Smyth's theorem gives $`\sum g(t)\ge 2\log\theta`$ in this case. The split threshold is attained. For $`Q(Y)=Y^3+Y^2-4Y-5`$, the rational root test gives irreducibility, while its lift factors as $`(X^3-X-1)(X^3+X^2-1)`$.

Thus Lehmer's conjecture is equivalent to a uniform positive lower bound on this sum whenever it is positive, over all monic irreducible integer $`Q`$ of unbounded degree. In fact one may restrict further to **even trace polynomials** of the form $`Q(Y)=q(Y^2-2)`$. To see this, apply the preceding construction with $`m=2`$. If $`P_0(X)=X^e q(X+X^{-1})`$ is the reciprocal polynomial obtained by descent, its irreducible lift satisfies
```math
 P_0(X^2)=X^{2e}q\big((X+X^{-1})^2-2\big).
```
Its measure equals $`M(P_0)`$. Conversely every such trace polynomial gives an integer polynomial by reciprocal lifting, so an unrestricted Lehmer gap bounds its positive sum. The sum includes contributions from nonreal traces and from every real trace outside $`[-2,2]`$. In the Salem case only one term is positive before lifting.

### A bound using only the imaginary parts of conjugates

The fourth-power substitution gives an equivalent question about ordinary imaginary parts of algebraic integers. For any monic integer polynomial $`q`$, set
```math
 Q_4(Y)=q(Y^4-4Y^2+2),\qquad
 L=\sum_{q(t)=0}g(t),\qquad S_4=\sum_{Q_4(u)=0}|\Im u|.
```
With all roots counted with multiplicity, the following bounds hold in every degree.
```math
 L\ \le\ S_4\ \le\ 4\sqrt{2}\sinh(L/4).
```

Indeed, above a trace $`t=z+z^{-1}`$ choose $`z=e^{\ell+i\varphi}`$ with $`\ell=g(t)\ge0`$. The four roots above $`t`$ are $`u_j=w_j+w_j^{-1}`$, with $`w_j=\exp((\ell+i\varphi)/4+i\pi j/2)`$ for $`0\le j<4`$. This follows by expanding $`w_j^4+w_j^{-4}=u_j^4-4u_j^2+2`$. The identity with multiplicities at $`t=\pm2`$ follows by continuity. Their contribution to $`S_4`$ is
```math
 4\sinh(\ell/4)\bigl(|\sin(\varphi/4)|+|\cos(\varphi/4)|\bigr).
```
The parenthesis lies between one and $`\sqrt{2}`$. Use $`\sinh s\ge s`$ and $`\sinh(s+t)\ge\sinh s+\sinh t`$ for nonnegative arguments and sum over $`t`$.

Consequently the full Lehmer gap is equivalent to a positive lower bound for $`S_4`$ on the monic irreducible integer polynomials $`Q_4`$ of this form having a nonreal root. For the forward direction $`L`$ is the logarithmic measure of the integer reciprocal lift of $`q`$, and $`S_4>0`$ forces $`L>0`$. For the reverse direction choose the strongly irreducible seed above, with $`m=4`$. Its fourth-power lift is irreducible, so its trace polynomial $`Q_4`$ is irreducible. Its $`L`$ is positive and at most the logarithmic measure of the original candidate. A lower bound $`S_4\ge c>0`$ then gives $`L\ge4\mathop{\mathrm{arsinh}}(c/(4\sqrt{2}))`$.

## A uniform gap with all roots nonreal would also suffice

Suppose every monic reciprocal irreducible integer polynomial with only even powers, no real roots and measure greater than one has measure at least $`C>1`$. Then every integer polynomial of measure greater than one has measure at least $`\min(\sqrt C,\sqrt\theta)`$.

It suffices to start with a monic irreducible of measure $`1<M<\sqrt\theta`$. As long as its polynomial is $`Q(X^2)`$, replace it by $`Q`$. Irreducibility passes to $`Q`$, its degree halves and its measure stays the same. Let $`\alpha`$ be a root after the last such step. No conjugate of $`\alpha`$ is purely imaginary. Indeed, a purely imaginary root and its complex conjugate are negatives of one another. The irreducible polynomial and its reflection then have a common root, forcing equality up to sign. The nonzero constant term fixes the sign and gives a polynomial in $`X^2`$, contrary to termination.

Put $`\gamma=i\alpha`$. All conjugates of $`\gamma`$ are nonreal. Multiplication by a root of unity preserves absolute height, and $`[\mathbb Q(\gamma):\mathbb Q]\le 2[\mathbb Q(\alpha):\mathbb Q]`$. Thus $`1<M(\gamma)\le M^2<\theta`$. Take successive square roots of $`\gamma`$ until the first field doubling, which exists by (DP1). Every field along the way contains the totally imaginary field $`\mathbb Q(\gamma)`$ and hence has no real embedding. At the doubling the minimal polynomial is of the form $`R(X^2)`$. Its measure is at most $`M^2`$, and Smyth gives reciprocity. Applying the assumed bound gives $`M\ge\sqrt C`$. This transfers a uniform gap for the full problem. The sharp infimum for the narrower all-nonreal family remains undetermined. One degree-twenty measure below the plastic number requires four distinct real roots in every integer polynomial attaining it. [Exact-value obstruction](a-small-mahler-measure-forcing-real-roots.md).

## The first doubling of an odd-trace-degree Salem number

For a Salem number $`\lambda`$, the reciprocal minimal polynomial has degree $`2d`$ and the totally real field $`\mathbb Q(\lambda+\lambda^{-1})`$ has degree $`d`$. This follows directly from the quadratic equation for $`\lambda`$ and the conjugation $`\lambda\mapsto\lambda^{-1}`$. Lehmer's degree-ten example has $`d=5`$. [The Lehmer polynomial](https://www.math.fsu.edu/~hironaka/papers/salem.pdf)

Take positive square roots in (DP1) starting from a Salem number of odd trace degree. As long as the field remains unchanged, taking the square is a bijection on conjugates. There is still exactly one conjugate outside the unit circle, its positive reciprocal inside, and the remaining conjugates on the circle. Indeed the unit-circle conjugates force reciprocity by complex conjugation. Let $`\sigma`$ be the last Salem number before the first degree doubling. It exists by (DP1), has the same trace degree $`d`$, and $`1<\sigma\le\lambda`$.

Let $`\beta=\sqrt{\sigma}`$ and let $`P_\sigma`$ be the minimal polynomial of $`\sigma`$. The minimal polynomial of $`\beta`$ is exactly $`P_\sigma(X^2)`$ by its degree $`4d`$. Its Mahler measure equals $`\sigma`$. Its outside roots are precisely $`+\sqrt{\sigma},-\sqrt{\sigma}`$, with their reciprocals inside. All remaining roots have modulus one. The new trace field is
```math
   F'=\mathbb Q(\beta+\beta^{-1})
      =\mathbb Q\!\left(\sqrt{2+\sigma+\sigma^{-1}}\right).
      \tag{DP2}
```
All its embeddings are real, it has degree $`2d`$, and exactly two of its real embeddings send the generating trace outside $`[-2,2]`$. They send it to opposite numbers. The extension $`\mathbb Q(\beta)/F'`$ splits at exactly those two real places. The same first-doubling construction applies to a Salem number of **any** trace degree. Thus the Salem infimum is exactly the infimum on this one family of irreducible doubled polynomials: every lift has measure equal to a Salem number, and every Salem number gives a lift with no larger measure. On the two split places the exterior absolute values coincide. Positive powers of a Salem number preserve its degree, since an embedding fixing a positive power has to preserve its unique exterior conjugate. [Emery, Ratcliffe and Tschantz, Lemmas 7.1–7.2](https://arxiv.org/pdf/1506.03727#page=14)

For Lehmer's number the first square root already doubles the degree. Its degree-five trace polynomial is $`T(Y)=Y^5+Y^4-5Y^3-5Y^2+4Y+3`$. Any factor of $`T(Z^2-2)`$ over the rationals must have degree divisible by five because its root squares to a generator plus two. Over $`\mathbb F_3`$ its irreducible factor degrees are two and eight, so a rational factor of degree five is impossible. The factors are
```math
 (Z^2+1)(Z^8+2Z^6+Z^4+Z^2+2).
```
The octic's irreducibility can be checked by $`Z^{3^8}=Z`$ modulo the octic and $`\gcd(Z^{3^4}-Z,\mathrm{octic})=1`$. Hence the new trace field has degree ten. The minimal polynomial of the lifted number has degree twenty: it contains this totally real field, and it has a nonreal conjugate above a unit-circle conjugate of Lehmer's number. Its measure is exactly Lehmer's number, and eight of its ten trace conjugates lie in $`(-2,2)`$.

For general reciprocal irreducibles there may be more expanding pairs or nonreal traces. Formula (DP1) imposes high divisibility of the polynomial degree while retaining those possibilities. It gives no reduction of full Lehmer to the one-split-place Salem period.

## Preserving each individual measure when forcing even powers

For odd-degree irreducibles there is also a direct proof preserving the individual measure, at any height. Let $`P`$ be a monic irreducible of odd degree other than $`X`$. Choose a nonzero real root $`\alpha`$ and $`\varepsilon\in\{1,-1\}`$ such that $`\varepsilon\alpha<0`$. The real field $`\mathbb Q(\alpha)`$ contains no square root of $`\varepsilon\alpha`$. Thus adjoining one gives degree exactly $`2\deg P`$ over the rationals. Its monic minimal polynomial is $`P(\varepsilon X^2)`$ up to sign, and its measure equals $`M(P)`$. Below the plastic number, the factor reduction above already gives even degree before taking any square roots.

For every nonzero algebraic integer $`\alpha`$ with $`M(\alpha)>1`$, there is a monic irreducible integer polynomial $`Q(X^2)`$ with $`M(Q(X^2))=M(\alpha)`$. When $`M(\alpha)<\theta`$, both $`Q`$ and $`Q(X^2)`$ are reciprocal and the latter has degree divisible by four. Thus within this interval exactly the same individual irreducible measures occur even after imposing both constraints.

Partition the distinct conjugates of $`\alpha`$ into classes according to whether their ratio is a root of unity. The classes have equal size $`s`$ by Galois transitivity. Within a class represented by $`a`$, its product equals $`\xi a^s`$ with $`\xi`$ a root of unity. Products from different classes have nontorsion ratio. Thus the class products constitute one Galois orbit of distinct algebraic integers. Write $`x`$ for the product in the class of $`\alpha`$. The product of the exterior absolute values over the class products is exactly $`M(\alpha)`$. Also $`\mathbb Q(x^h)=\mathbb Q(x)`$ for every positive integer $`h`$, since their conjugates are in bijection.

Let $`K=\mathbb Q(x)`$. A generator $`\zeta`$ of the finite cyclic group of roots of unity in $`K`$ is a nonsquare in $`K`$. Indeed any square root in $`K`$ would be a root of unity there, and the group has even order $`h`$ since it contains minus one. Therefore at least one of $`x,\zeta x`$ is a nonsquare. Choose that element $`b`$. Its $`h`$th power equals $`x^h`$, so $`\mathbb Q(b)=K`$. Each embedding preserves the absolute value under this twist, giving $`M(b)=M(x)`$. If $`Q`$ is the minimal polynomial of $`b`$, a square root of $`b`$ now generates a quadratic extension of $`K`$. Its absolute degree is $`2\deg Q`$, proving that $`Q(X^2)`$ itself is irreducible. The substitution preserves the measure. Below the plastic number Smyth applies to $`Q`$, and its even degree supplies the claimed divisibility by four.

The same argument gives a useful alternative for higher powers of two. Either $`Q(X^{2^k})`$ is irreducible for every $`k\ge1`$, with the original measure throughout, or $`\sqrt{M(\alpha)}`$ itself occurs as an irreducible measure. Indeed, if neither sign of $`b`$ is a square in $`K`$, the norm induction above applies for all powers of two. In the remaining case $`-b=c^2`$ in $`K`$. The algebraic integer $`c`$ generates $`K`$ because its square already does, and $`M(c)^2=M(b)`$. In particular any irreducible measure whose square root does not occur admits exact representatives at every dyadic level.

## An even trace polynomial with one purely imaginary conjugate pair for every Salem number

Let $`S`$ be a Salem minimal polynomial of degree $`2d\ge4`$, with exterior root $`\lambda`$ and trace polynomial $`p`$. There is an exact correspondence with monic irreducible integer polynomials of degree at least four that have one purely imaginary conjugate pair and all remaining roots in $`(-2,2)`$. Their degrees are even. Under the correspondence
```math
 Q(Y)=(-1)^d p(2-Y^2),\qquad
 |\Im u|=\sqrt{\lambda}-1/\sqrt{\lambda}
        =2\sinh((\log\lambda)/2)
```
for the exceptional conjugate $`u`$ of $`Q`$. A uniform positive lower bound for that imaginary part is therefore equivalent to the Salem gap.

Indeed the trace field $`F=\mathbb Q(t)`$, $`t=\lambda+\lambda^{-1}`$, is totally real. Since $`2-t<0`$ in the distinguished embedding, $`2-t`$ has no square root in $`F`$. Thus $`u=\sqrt{2-t}`$ has degree $`2d`$ and minimal polynomial $`Q`$. At each other embedding $`-2<t_i<2`$ gives two real roots $`\pm\sqrt{2-t_i}\in(-2,2)`$. The reciprocal polynomial above $`Q`$ is $`S(-X^2)`$. It too is irreducible, because $`-\lambda`$ is negative in the real embedding of $`\mathbb Q(\lambda)`$ and its square root has degree $`4d`$. Its two exterior roots are $`\pm i\sqrt{\lambda}`$, so its measure is exactly $`\lambda`$.

Conversely, conjugation pairs the exceptional roots of $`Q`$ as $`\pm ia`$ with $`a>0`$. Thus $`Q(Y)`$ and $`Q(-Y)`$ share a root. Irreducibility and the nonzero constant term force $`Q`$ to be even. Write it uniquely as $`(-1)^d p(2-Y^2)`$ with $`p`$ monic integral and irreducible. The exceptional pair gives a trace $`2+a^2>2`$, and every other pair gives a trace strictly between minus two and two. This makes the trace field totally real. At a compact embedding $`t_i^2-4<0`$, proving that $`X^2-tX+1`$ is irreducible over the trace field. Hence $`S=X^d p(X+X^{-1})`$ is an irreducible Salem polynomial and inverts the construction. This signature characterizes the Salem subproblem. The full parity reduction above allows every reciprocal signature.
