# Mahler measures on a rational line of algebraic units

Let $`u`$ be an algebraic unit of infinite order. Its division hull consists of the units $`v`$ for which $`v^n=u^a`$ for some integers $`n\ge1`$ and $`a\ne0`$. This includes every root-of-unity multiple of a rational power, since one may raise both sides to a further power. There is a unit $`\eta`$ in this hull with the following properties.

* The complete set of measures on the hull is $`\{M(\eta)^j:j\ge1\}`$.
* If $`\mathbb Q(\eta)`$ has real embeddings of both signs on $`\eta`$, the measures of elements having no real conjugate are exactly $`\{M(\eta)^{2j}:j\ge1\}`$.
* In all other cases the no-real-conjugate restriction retains every measure on the hull.

In particular the square loss in the all-nonreal reduction is exact on each mixed-sign line even when all root-of-unity twists and all rational powers are allowed. The alternatives describe individual lines. Measures may coincide between different lines. The minimal field up to powers and torsion also occurs in Fili and Miner's reduction of Lehmer's problem. [Fili and Miner, section 3](https://web.ma.utexas.edu/users/zminer/norms.pdf). [All-nonreal reduction](forcing-even-degree-in-lehmers-problem.md#a-uniform-gap-with-all-roots-nonreal-would-also-suffice).

## A generator and a norm certificate

Choose $`N`$ divisible by the orders of all roots of unity occurring as quotients of conjugates of $`u`$. Set $`K=\mathbb Q(u^N)`$. For every $`k\ge1`$, two embeddings give the same value of $`u^{Nk}`$ exactly when they give the same value of $`u^N`$. It follows by degree that $`\mathbb Q(u^{Nk})=K`$. Moreover $`K\subseteq\mathbb Q(v)`$ for every element of the hull, by using a nonzero multiple of $`N`$ in the relation $`v^n=u^a`$.

The free abelian group $`\mathcal O_K^\times/\mu(K)`$ contains $`[u^N]`$. Divide its exponent vector by the greatest common divisor of its coordinates and choose a unit representative $`\eta`$ of the resulting primitive vector. Thus $`u^N=\zeta\eta^b`$ for a root of unity $`\zeta\in K`$ and an integer $`b\ge1`$. In particular $`\eta`$ belongs to the hull, and every nonzero power of $`\eta`$ generates $`K`$. This also shows that changing $`N`$ as above changes neither $`K`$ nor the primitive generator modulo torsion and inversion.

For any $`v`$ in the hull choose $`n\ge1`$ and nonzero $`a`$ with $`v^n=\eta^a`$. Set $`E=\mathbb Q(v)`$, $`r=[E:K]`$ and $`w=N_{E/K}(v)`$. The identity $`w^n=\eta^{ar}`$ in the free group forces $`k=ar/n`$ to be integral and gives $`w=\xi\eta^k`$ with $`\xi\in\mu(K)`$. From the absolute logarithmic height one obtains
```math
    \log M(v)=[E:\mathbb Q]\,h(v)
             =|k|[K:\mathbb Q]\,h(\eta)=|k|\log M(\eta).
```
Every positive exponent occurs since $`\eta^j`$ generates $`K`$.

If $`E`$ has no real place, its norm $`w`$ is positive at every real place of $`K`$, since embeddings above that place pair as complex conjugates. If the signs of $`\eta`$ are mixed, then $`\mu(K)=\{\pm1\}`$ and the identity for $`w`$ forces $`k`$ even. Conversely $`v=i\eta^j`$ generates $`K(i)`$, since $`-v^2=\eta^{2j}`$ generates $`K`$ and $`K`$ has a real place. This is a totally imaginary field, and $`M(v)=M(\eta)^{2j}`$.

If $`K`$ already has no real place use $`\eta^j`$. Otherwise suppose all signs are the same and choose $`\delta=\pm1`$ so that $`\delta\eta^j`$ is negative at every real place. Its square root generates a quadratic extension of $`K`$, since its square generates $`K`$ and is negative at a real embedding. The extension is totally imaginary, and the factor of two in degree cancels the halving of height. This gives $`M(\eta)^j`$ as required.

## Two infima control the exact transfer

Let $`A`$ be the infimum of $`\log M(\eta)`$ over lines whose primitive generator has constant sign at the real places or whose minimal field has no real places. Let $`B`$ be the corresponding infimum over mixed-sign lines. The sign condition is independent of the choice of $`\eta`$, because a field with a real embedding has only the two rational roots of unity. With $`L`$ the unrestricted infimum of positive logarithmic measures and $`L_{\mathrm{nr}}`$ the infimum for monic reciprocal irreducibles with no real roots,
```math
       L=\min(A,B),\qquad L_{\mathrm{nr}}=\min(A,2B).
```
Indeed Lehmer's example lies below Smyth's threshold and has a single expanding conjugate. Its irreducible negative square-root lift is reciprocal, entirely nonreal and has exactly the same measure. Hence only units below Smyth's threshold can affect either infimum. Every such unit is reciprocal by Smyth, including any hull representative below the threshold. General integer polynomials reduce to their irreducible factors by multiplicativity. This proves the formulas. For positive $`L`$, equality of the infima is therefore equivalent to $`A\le B`$. If either infimum is zero they both vanish. [Smyth's theorem](https://doi.org/10.1112/blms/3.2.169). [Negative square-root lift](half-turn-lengths-in-compact-arithmetic-three-orbifolds.md).

## A mixed-sign example below the plastic number

Mossinghoff's degree-twenty entry of measure $`1.253635565709\ldots`$ has minimal polynomial
```math
 P(X)=X^{20}+X^{19}+X^{18}+X^{17}
          -\sum_{j=6}^{14}X^j+X^3+X^2+X+1.
```
Its two exterior conjugates lie in $`(-1.180,-1.179)`$ and $`(1.062,1.063)`$ and all nonreal roots have modulus one. These statements follow from irreducibility and Sturm counts on the trace polynomial and on $`P`$. The largest absolute value occurs only once. Thus every nonzero power of a root generates its field, by embedding multiplicity at that largest conjugate. [Mossinghoff's table](https://github.com/mossinghoff/Mahler-Measure-Database/blob/main/AllSmallMeasures_200.txt).

The root $`\alpha`$ is already primitive in $`K^\times/\mu(K)`$. An even exponent is impossible by the two signs. If $`\alpha=\pm b^p`$ for an odd prime, $`b`$ generates the same degree-twenty field. Voutier gives $`\log M(b)>(\log\log20/\log20)^3/4>1/108`$. Since $`M(\alpha)<1.26`$, one has $`p<108\cdot0.26<29`$. For the eight remaining odd primes the verifier supplies a prime $`q`$ and a simple root of $`P`$ modulo $`q`$ which is not a $`p`$th power there. Hensel lifting embeds $`K`$ into $`\mathbb Q_q`$ at that root, ruling out the proposed power in $`K`$. The sign can be absorbed into $`b`$ since $`p`$ is odd. Thus the smallest measure of an element without real conjugates in this entire division hull is $`M(\alpha)^2=1.57160213\ldots`$. [Voutier's explicit height bound](https://arxiv.org/abs/1211.3110). [Exact trace and finite-field checks](verify_mixed_sign_mahler_sections.gp).
