# From powers to greedy orbits in several Pisot bases

OpenAI Codex and Cinna Davis · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3465)

A Pisot number is a real algebraic integer $`b>1`$ all of whose other conjugates have modulus strictly below one. This includes the integers greater than one. Put
```math
 T_b z=bz-\lfloor bz\rfloor,\qquad v(b)=(1,b,\ldots,b^{d-1}),\qquad d=[\mathbb Q(b):\mathbb Q].
```
Write $`P_b`$ for the Rényi–Parry probability of the greedy map, with density given below. We allow arbitrary real starting points, using the displayed formula even at the first step.

## Criterion

Let $`b_1,\ldots,b_s`$ be Pisot numbers and $`y_1,\ldots,y_s`$ real. The following two assertions are equivalent.

1. The vectors $`(T_{b_i}^n y_i)_{i=1}^s`$ equidistribute for $`\bigotimes_i P_{b_i}`$.
2. The vectors $`(b_i^n y_i v(b_i)\bmod 1)_{i=1}^s`$ equidistribute for Haar probability on the product of the corresponding tori.

Here equidistribution means weak convergence of the empirical probabilities, starting at $`n=1`$. In the first assertion we work on $`[0,1]^s`$. No independence of the bases is needed for the equivalence. For one base this is [Annie Bertrand-Mathis, Théorème VIII, p. 284](https://www.numdam.org/item/10.24033/bsmf.2058.pdf#page=15). We give a proof for the product. Separate marginal tests would not determine the joint law.

## The invariant probabilities

We record the needed ergodicity of the product, including when some bases are powers of others. This paragraph works for every real $`b>1`$. Set $`s_0=1`$ and $`s_j=T_b^j1`$. With $`m`$ Lebesgue measure on the unit interval, the probability $`P_b`$ has density proportional to
```math
 h_b=\sum_{j\ge0} b^{-j}\mathbf{1}_{[0,s_j)} .
```
It is bounded above and bounded away from zero almost everywhere. Indeed, the operator sending a density to the density of its image under $`T_b`$ sends $`\mathbf{1}_{[0,u)}`$, for $`0\le u\le1`$, to
```math
 b^{-1}\big(\lfloor bu\rfloor\mathbf{1}_{[0,1)}+\mathbf{1}_{[0,T_bu)}\big).
```
Since $`\sum_{j\ge0} b^{-j-1}\lfloor b s_j\rfloor=1`$ by telescoping, the displayed density is invariant.

For each $`z\in[0,1)`$ there are arbitrarily long initial digit cylinders containing $`z`$ on which the corresponding iterate maps affinely onto $`[0,1)`$. To see this, compare the digits of $`z`$ with those obtained from $`1`$ by the same floor rule. As long as their first $`j`$ digits agree the remainders differ by $`b^j(1-z)`$, so the first mismatch occurs and the digit at the mismatch is smaller. After the matching prefix the possible remainders comprise $`[0,s_j)`$, by induction using the last, possibly empty, branch in that interval. If the next digit is $`a\lt\lfloor b s_j\rfloor`$, the entire interval $`[a/b,(a+1)/b)`$ is available. Thus the mismatching digit completes a full cylinder. Restart with the new remainder and concatenate. This also treats a terminating expansion of $`1`$.

Suppose a tail event $`E`$ of positive probability equals $`T_b^{-n}E_n`$ modulo null sets for each $`n`$. Take a Lebesgue density point in $`E`$. On the full cylinders just constructed at this point, of lengths $`b^{-n}`$ for a subsequence of $`n`$, the fraction occupied by $`E`$ equals $`m(E_n)`$. It tends to one, since intervals containing a density point and shrinking to it have this property. Boundedness of the density now gives $`P_b(E)=P_b(E_n)\to1`$. This proves triviality of the completed tail.

Consequently the map is mixing. Indeed the conditional expectation of a bounded test function given the inverse image sigma field at time $`n`$ tends in $`L^1(P_b)`$ to its integral by reverse martingale convergence. Test this against any bounded function of $`T_b^n z`$. Multiplication of the mixing limits on rectangles and approximation give mixing for the finite product. In particular the product probability is ergodic. Any invariant probability absolutely continuous with respect to it must equal it, by the pointwise ergodic theorem applied to continuous functions.

## The trace decomposition

For one coordinate write $`x_0=y`$, $`x_j=T_b^j y`$ and $`a_j=\lfloor b x_{j-1}\rfloor`$. The digits are uniformly bounded for fixed $`y`$, including the first. Define
```math
 D_k=\sum_{\beta\ne b} \beta^k(1,\beta,\ldots,\beta^{d-1})\quad (k\ge0),
```
where the sum is over the other conjugates of $`b`$. There is a real subspace $`W`$ of dimension $`d-1`$ complementary to the real line spanned by $`v(b)`$ and containing every $`D_k`$. Indeed take the real vectors for the real conjugates and the real and imaginary parts for one from each complex pair. The Vandermonde determinant gives independence together with $`v(b)`$. For an integer base take $`W=\{0\}`$. With some $`0\lt\rho\lt1`$ we have $`\|D_k\|\le C_b\rho^k`$.

The vector $`b^k v(b)+D_k`$ has integer entries, the traces of algebraic integers. Expanding the recurrence for $`x_n`$ therefore gives
```math
 b^n y v(b)\equiv x_n v(b)-\sum_{j=1}^n a_j D_{n-j}\pmod{\mathbb Z^d}. \tag{1}
```
The correction stays in a fixed ball in $`W`$. This bounded transverse displacement will control limiting densities.

## From the second assertion to the first

If $`x_n\in I`$ for a relatively open interval in $`[0,1]`$, (1) puts the vector modulo one in the projection of
```math
 \overline I\,v(b)+\{w\in W:\|w\|\le C_{b,y}\}.
```
This set is compact and has volume at most $`C'_{b,y}|I|`$ by the linear change of coordinates along $`v(b)`$ and $`W`$. Its projection to the torus has Haar measure at most that volume, by partitioning into unit cubes before projecting. The constants are independent of the interval.

Let $`\nu`$ be any subsequential limit of the empirical probabilities of the greedy vectors. For any relatively open rectangle $`R=\prod I_i`$, its $`\nu`$-measure is bounded above by the lower limit of its observed frequencies along the subsequence. Their upper limit is at most the Haar measure of the product of the compact projections, by assertion 2. Thus
```math
 \nu(R)\le C \prod_i |I_i|.
```
Covering null sets by such rectangles shows absolute continuity, including zero mass on the boundary. In the empirical averages, applying one more greedy step only shifts the index. The discontinuities of the product map are in finitely many coordinate hyperplanes, now $`\nu`$-null, so passing to the limit proves invariance. The preceding ergodicity argument identifies $`\nu`$ with the product of the $`P_{b_i}`$. Compactness gives convergence of the entire sequence.

## From the first assertion to the second

Fix a positive integer $`L`$. For $`n>L`$, expansion only up to time $`n-L`$ gives
```math
 b^n y v(b)\equiv b^L x_{n-L}v(b)-\sum_{j=1}^{n-L}a_j D_{n-j}\pmod{\mathbb Z^d}.
```
The correction now has norm at most $`C'_{b,y}\rho^L`$, uniformly in $`n`$. Write $`e(t)=\exp(2\pi\mathrm i t)`$. For any fixed nontrivial character specified by integer vectors $`k_i`$, the limiting average in assertion 2 differs, in upper limit of absolute error, from
```math
 \prod_i\int e\big(b_i^L(k_i\cdot v(b_i))u\big)\,dP_{b_i}(u)
```
by at most $`C\max_i\rho_i^L`$. Indeed, for fixed $`L`$, the truncated expression is a continuous test of the greedy vector at time $`n-L`$, so assertion 1 applies. In at least one factor $`k_i\ne0`$, hence $`k_i\cdot v(b_i)\ne0`$ by the minimal degree of $`b_i`$. The integral in this factor tends to zero by the Riemann–Lebesgue lemma as $`L\to\infty`$. This proves assertion 2 by the character criterion. In particular greedy normality in a Pisot base implies uniform distribution of the scalar powers modulo one, as in [Corollaire IX](https://www.numdam.org/item/10.24033/bsmf.2058.pdf#page=15).
