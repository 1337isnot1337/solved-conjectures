# Detecting a denominator in reciprocal power traces

Fix a prime $`q`$ and a monic reciprocal polynomial of degree $`2d`$ over $`\mathbb Q`$. Write $`s_j`$ for the sum of the $`j`$th powers of its roots, with multiplicity. Define
```math
 B_q(d)=\max_{1\le r\le d} r(1+v_q(r)).
```
Integrality of $`s_1,\ldots,s_{B_q(d)}`$ at $`q`$ implies integrality of the polynomial at $`q`$. The cutoff is sharp even among rational irreducibles integral away from $`q`$ with one positive real inverse pair off the unit circle and all other roots on it. For $`d\ge2`$, testing just the first $`d-1`$ ordinary traces allows the positive exterior root to approach one in that fixed degree.

The upper bound follows from Bart de Smit's power-trace theorem applied to the roots of negative valuation. His theorem also allows a late window of consecutive powers. The sharpness constructions below impose reciprocity, global irreducibility, the single exceptional archimedean pair, and a prescribed denominator prime simultaneously. [De Smit, *Algebraic numbers with integral power traces*](https://pub.math.leidenuniv.nl/~smitbde/papers/1993-de_Smit-Power_traces.pdf).

## A certificate at a single prime

Suppose $`r>0`$ roots $`\alpha_i`$ have negative valuation at $`q`$. Inversion gives an equal number of positive valuation, hence $`r\le d`$. The negative-valuation multiset is stable under local Galois automorphisms. Thus
```math
 V(X)=1-\prod_{i=1}^r(1-X/\alpha_i)\in qX\mathbb Z_q[X].
```
At every one of these $`r`$ roots, $`V(\alpha_i)=1`$. Write $`u_j`$ for the power sum over just those roots. For $`k>v_q(r)`$, expand $`V(X)^k`$ and sum over the roots. The result is $`r`$, a $`\mathbb Z_q`$-linear combination of $`q^k u_j`$ for $`k\le j\le rk`$. Thus some $`u_j`$ has valuation at most $`v_q(r)-k<0`$. The omitted roots contribute an element of $`\mathbb Z_q`$ to $`s_j`$, giving the same negative valuation there. Taking $`k=1+v_q(r)`$ gives the cutoff. A monic polynomial is integral at $`q`$ exactly when every root is integral there.

## Sharpness with just one exterior pair

Fix $`1\le r\le d`$ and begin with
```math
 F_0(X)=(X^{2r}-q^{-1}X^r+1)(X^2+1)^{d-r}.
```
The first factor contributes zero to a power sum unless $`r\mid j`$. For $`j=rm`$ it contributes $`rD_m(1/q)`$, where $`D_m(z+z^{-1})=z^m+z^{-m}`$. Since $`D_m`$ is monic integral for $`m\ge1`$, the valuation is $`v_q(r)-m`$. The second factor contributes ordinary integers. The first nonintegral trace therefore occurs at exactly $`r(1+v_q(r))`$.

Write $`F_0=X^d Q_0(X+X^{-1})`$, so $`Q_0(Y)=(D_r(Y)-1/q)Y^{d-r}`$. Any prescribed finite list of power sums is continuous in the coefficients of $`Q_0`$ at $`q`$ by Newton's identities. Choose $`L\ge1`$ so that adding coefficients in $`q^L\mathbb Z_q`$ below the leading term preserves those sums modulo $`\mathbb Z_q`$ through the first failure. Fix a prime $`\ell\ne q`$. Choose $`A\in\mathbb Z[Y]`$ of degree less than $`d`$ so that $`Q_0+q^LA`$ is Eisenstein at $`\ell`$. This prescribes residues modulo $`\ell^2`$ for the nonleading coefficients and $`q`$ is invertible there.

Let $`V_j`$ be the monic integer polynomials defined by $`V_0=1`$, $`V_1=Y`$, $`V_{j+1}=YV_j-V_{j-1}`$. For arbitrarily large positive integers $`K`$ take
```math
 Q_K=Q_0+q^L A-Kq^L\ell^2 V_{d-1}.
```
It retains both local conditions. The roots of $`V_{d-1}`$ are simple and strictly in $`(-2,2)`$, by $`V_{d-1}(2\cos t)=\sin(dt)/\sin t`$. After dividing by $`K`$, the sign changes at those roots persist for sufficiently large $`K`$, giving $`d-1`$ compact real roots of $`Q_K`$. The sum of the roots tends to positive infinity, so the last root exceeds two. For $`d\ge2`$, Eisenstein makes the trace field have degree $`d`$, and $`X^2-tX+1`$ is irreducible over it since its discriminant is negative at a compact real embedding. The reciprocal lift is therefore irreducible of degree $`2d`$. Its only possible denominator prime is $`q`$ and the first failed trace test is unchanged. Taking the maximizing $`r`$ proves sharpness. For $`d=1`$ use $`X^2-(2+q^{-a})X+1`$ with $`a`$ positive and even, since its discriminant has numerator $`4q^a+1`$ strictly between consecutive squares.

## Near one in fixed degree with the first half minus one traces integral

For $`d\ge2`$ and any prescribed prime $`q`$, use
```math
 H(Y)=(Y-2)V_{d-1}(Y),\qquad
 F_a(X)=X^d\big(H(X+X^{-1})-q^{-a}\big),
 \qquad a\equiv1\pmod d.
```
As $`a`$ tends to infinity, the $`d-1`$ simple compact trace roots persist. The last root moves just above two since $`H'(2)=V_{d-1}(2)=d`$. The exterior logarithm satisfies $`\log\lambda_a\sim q^{-a/2}/\sqrt d`$, from $`2\cosh(\log\lambda_a)-2\sim(\log\lambda_a)^2`$. Only the middle coefficient of the reciprocal lift changes from its value at $`q^{-a}=0`$. Thus the first $`d-1`$ ordinary traces agree exactly with those of that integral polynomial, all of whose roots are roots of unity. The $`d`$th trace changes by $`d q^{-a}`$ and fails integrality when $`a>v_q(d)`$.

For irreducibility observe that all coefficients of $`F_a`$ are integral at $`q`$ except its middle coefficient, of valuation $`-a`$. A root of valuation zero is impossible because the middle term alone would have smallest valuation. At a root of negative valuation the leading and middle terms must tie, so the valuation is $`-a/d`$. Inversion gives $`d`$ roots of each sign. Since $`(a,d)=1`$, each root has local ramification index divisible by $`d`$. Thus there is exactly one irreducible local factor of each sign, of degree $`d`$. Over $`\mathbb Q`$ any irreducible factor containing a nonreal unit-circle root also contains its inverse by complex conjugation. It is reciprocal and must contain both local factors. This proves global irreducibility for all sufficiently large $`a`$. Clearing denominators gives leading coefficient $`q^a`$, so the measured integer polynomials stay well away from one. [Comparison with exact zero traces and capacity tests](how-many-initial-newton-sums-can-hide-a-salem-pair.md).

At zero perturbation the reciprocal polynomial simplifies to $`(X-1)(X^{2d}-1)/(X+1)`$. Indeed $`V_{d-1}(X+X^{-1})=(X^d-X^{-d})/(X-X^{-1})`$. Its root multiset consists of all $`2d`$th roots of unity, with minus one replaced by a second copy of one. Thus the common first $`d-1`$ traces have the particularly simple values $`s_j=1-(-1)^j`$, independent of the trace degree. Every integral Laurent polynomial supported on exponents from $`1-d`$ to $`d-1`$ consequently has the same root sum in the perturbed and cyclotomic configurations, by reciprocity.

## The half-degree threshold for a fixed-degree bound

In the same one-pair signature, integrality of the first $`d`$ ordinary traces already gives an explicit positive lower bound in fixed degree, even when some later trace has a denominator. Newton's identities give $`j`$ times the $`j`$th elementary symmetric function as an integer linear combination of earlier elementary symmetric functions times the given power sums. By induction the denominator of that coefficient divides $`j!`$ for $`j\le d`$. Reciprocity supplies the other half of the coefficients, so $`d!\,F(1)`$ is a nonzero integer. If $`F`$ is integral away from $`q`$, the smaller multiplier $`D=q^{v_q(d!)}`$ suffices. Use $`D=d!`$ without that assumption.

Write $`h=\log\lambda`$ and $`t_i`$ for the $`d-1`$ compact traces. Factoring the value at one gives
```math
 \frac1D\le |F(1)|
   =4\sinh^2(h/2)\prod_{i=1}^{d-1}|2-t_i|
   \le 4^d\sinh^2(h/2).
```
Thus $`h\ge2\mathop{\mathrm{arsinh}}(2^{-d}/\sqrt D)`$. Here the compact traces are strictly between minus two and two, as holds for the irreducibles above. Together with the perturbations this gives the exact number of initial ordinary traces needed to force *some* positive archimedean gap at fixed degree in this signature. It is $`d`$ even when exactly one prime may be missing. The estimate tends to zero with $`d`$.

## A uniform integral gap for the same trace pattern

Suppose a monic reciprocal integer polynomial $`P`$ of degree $`2d`$ satisfies $`s_j=1-(-1)^j`$ for $`1\le j<d-k`$, with $`0\le k<d`$. Newton's identities and reciprocity give
```math
 (X+1)P(X)=(X-1)(X^{2d}-1)+X^{d-k}(X+1)A(X),
 \qquad A\in\mathbb Z[X],\quad \deg A\le2k,
```
allowing $`A=0`$. The polynomial on the right has at most $`2k+6`$ nonzero terms and has the same Mahler measure as $`P`$. Therefore for every fixed $`k`$ there is a degree-independent positive gap above one in this integral family, in every reciprocal signature. This uses the bounded-monomial gap of Dobrowolski, Lawton and Schinzel. [Dobrowolski and Smyth, Theorem 2 and its references](https://www.maths.ed.ac.uk/~chris/papers/Dobrowolski_Smyth_revision_submit0816.pdf).

For $`k=0`$, the only possible degrees $`2d\ge4`$ of an irreducible with this trace pattern and the one-positive-pair signature are four and six. Indeed the trace polynomial must be $`H-c`$ for an integer $`c`$. A root above two requires $`c\ge1`$, since $`H(t)>0`$ there. On putting $`u=d\theta`$, the first positive lobe has $`\pi<u<2\pi`$ and
```math
 H(2\cos(u/d))=-2\tan(u/(2d))\sin u .
```
It vanishes at the endpoints. For $`d\ge6`$ its maximum is strictly less than one. On $`u\le5\pi/3`$ use $`2\tan(5\pi/36)<1`$, which follows from $`\sin x\le x`$, $`\cos x\ge1-x^2/2`$ and $`\pi<22/7`$. On the remaining interval use $`-\sin u\le\sqrt3/2`$ and $`\tan(u/(2d))<\tan(\pi/6)=1/\sqrt3`$. The interior local maximum of $`H-c`$ is then negative. A polynomial with only real simple roots is positive at each of its local maxima by interlacing with its derivative, excluding the required signature.

For $`d=4,5`$ the same positive lobe has height strictly less than $`2\tan(\pi/d)\le2`$. Thus only $`c=1`$ can qualify. But $`V_{d-1}(1)=\sin(d\pi/3)/\sin(\pi/3)=-1`$ for both degrees, so $`H(1)=1`$ and the trace polynomial is reducible. For $`d=2,3`$, the respective examples with $`c=1`$ are $`Y^2-2Y-1`$ and $`Y^3-2Y^2-Y+1`$. Both are irreducible with a root above two and the other roots strictly between minus two and two. Each has an irreducible reciprocal lift by its compact embedding. By comparison the rational perturbations realize this same trace pattern in every degree $`2d\ge4`$ with exterior logarithm arbitrarily small.

The entire integral polynomial still has a degree-independent measure gap for any signature if the middle block width grows up to a sufficiently small multiple of $`\sqrt d`$. [Several-block torus comparison and the growing trace window](a-mahler-gap-for-growing-blocks-in-arbitrary-reciprocal-signatures.md).
