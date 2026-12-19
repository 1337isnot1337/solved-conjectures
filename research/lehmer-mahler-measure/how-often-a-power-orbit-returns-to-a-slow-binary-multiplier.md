# How often a power orbit returns to a slow binary multiplier

Let $`X\lt p\le 2X`$ be prime, $`Q=\ln X`$ and $`n=\lceil\log_2p\rceil`$. Write $`E_n(y)=-\ln\Pr(S_n=S'_n)`$ for two independent fair binary sums of $`1,y,\ldots,y^{n-1}`$ in $`\mathbb F_p`$. Given $`x`$ of order greater than $`\sqrt p`$, call an index $`j`$ slow if $`E_n(x^j)\le\delta Q`$. Suppose $`1/Q\le\delta\le c_0`$ for a sufficiently small absolute $`c_0`$. All constants below are absolute unless indicated. Set $`F(t)=(\ln(3+t)/\ln\ln(5+t))^3`$.

Fix integers $`1\le A\le J\le\sqrt X/Q^3`$. Remove at most
```math
           \exp(C(1+\delta^2Q))(1+Q)^C A J^2                         \tag{1}
```
primes. On every remaining prime the following statements hold simultaneously for all $`x`$.

* If a slow index $`a\le A`$ exists, there is one nontorsion algebraic unit $`\gamma`$ reducing to $`x`$ for which every slow $`j\le J`$ satisfies $`H(\gamma^j)\le C\delta`$. Here $`H(\beta)=\ln M(\beta)`$ is logarithmic Mahler measure. The degree of $`\gamma`$ is at most $`Ca\delta Q`$. In particular every such $`j`$ is at most $`Ca\delta^2Q`$.
* If $`A\le Q^{C_0}`$ for fixed $`C_0`$ and such an $`a`$ exists, the number of slow indices is $`Q^{o(1)}`$. This includes the orbit starting at a slow $`x`$ by taking $`A=1`$.
* Take $`A=J`$ to allow arbitrary starting multipliers. The total number of slow indices is at most $`1+C\delta^2 QF(Q)`$. Any two slow indices $`a,b\le J`$ satisfy
```math
             \frac{\max(a,b)}{\gcd(a,b)}\le C\delta^2 QF(Q).          \tag{2}
```
In particular at most one prime stride above the right side of (2) can be slow. The strides can be close in magnitude.

For any prescribed $`\delta=\delta_X\to0`$, these two counting conclusions hold on a set of relative prime density one, to widths $`J=X^{1/2-o(1)}`$ with a polynomially bounded first hit and $`J=X^{1/3-o(1)}`$ without that condition. In the first case take $`J=\lfloor X^{1/2}\exp[-C_1(\delta^2Q+\sqrt Q)]\rfloor`$ and in the second use $`X^{1/3}`$ in place of $`X^{1/2}`$. Formula (1) then costs $`O(Xe^{-c\sqrt Q})`$ primes per dyad, for $`C_1`$ sufficiently large. Fixed sufficiently small positive $`\delta`$ also gives a fixed positive collision exponent at every index outside the indicated list, with any fixed range exponent strictly below $`1/2-C_2\delta^2`$ or $`1/3-C_2\delta^2`$, respectively. These conclusions permit an exceptional starting multiplier on each prime.

## Simultaneous lifting at a single prime ideal

Let $`b_n(y)`$ be the greatest size of a dissociated set of sites. Its independent bits give an endpoint peak at most $`2^{-b_n(y)}`$, also an upper bound on collision probability. Each $`x^j`$ has order at least $`\sqrt p/J\ge Q^3`$. The every-prime inverse theorem and its uniform polynomial count therefore supply a single catalogue $`\mathcal P`$ of irreducible monic nontorsion unit polynomials covering the slow marks on the dyad. Its parameters are
```math
      d_P\le C\delta Q,\qquad H(P)\le C\delta,\qquad
      |\mathcal P|\le \exp(C(1+\delta^2Q)).
```
Indeed one may take all eligible degree-and-measure polynomials in the catalogue argument, for the bounded number of possible widths. This step uses no exceptional primes. [Dissociated-rank inverse and catalogue](how-many-algebraic-sources-can-explain-a-small-dissociated-rank.md#a-lattice-cutoff-from-the-measured-rank)

For $`P,P'\in\mathcal P`$ with respective sets of conjugates $`\{\alpha_i\},\{\beta_h\}`$, form
```math
       \Delta_{a,b}(P,P')=
         \prod_{\alpha_i^b\ne\beta_h^a}(\alpha_i^b-\beta_h^a).
```
This nonzero rational integer is a Galois-invariant product of algebraic integers, with value one for an empty product. The logarithm of its absolute value is at most
```math
          d_Pd_{P'}\ln 2+b\,d_{P'}H(P)+a\,d_PH(P').
```
This follows by majorizing each factor by twice the product of the larger of one and each of the two moduli. Deleting all its dyadic prime divisors for every ordered polynomial pair and every $`a\le A,b\le J`$ costs (1), even when some conjugate powers agree in characteristic zero.

Embed the normal closure in $`\overline{\mathbb Q}_p`$ and reduce all units there. At a slow $`a\le A`$ choose a catalogue root $`\alpha`$ reducing to $`x^a`$, then a root $`\gamma`$ of $`T^a-\alpha`$ reducing to $`x`$. The reduced binomial is separable since $`a\lt p`$. At any slow $`b\le J`$ choose a catalogue root $`\beta`$ reducing to $`x^b`$ in the same residue field. Now $`\alpha^b,\beta^a`$ have the same residue. If they differed, the common prime ideal would divide a factor in $`\Delta_{a,b}`$, forcing $`p\mid\Delta_{a,b}`$. Hence $`\gamma^b/\beta`$ is an $`a`$th root of unity reducing to one, so equals one. This proves the simultaneous lifting assertion for every marked candidate, including when the two powered polynomials already share another conjugate. We have $`d_\gamma\le a d_\alpha`$ and $`H(\gamma)\le H(\alpha)`$ by the power rule for absolute logarithmic height. Dimitrov's house bound gives $`d_\gamma\ln\max_\sigma|\sigma\gamma|\ge(\ln2)/4`$. Applied to the height constraint on $`\gamma^j`$ this gives $`j\le C\delta d_\gamma`$. [Dimitrov's theorem](https://annals.math.princeton.edu/articles/22975)

## Which powers have small Mahler measure

For a nontorsion unit $`\gamma`$ of degree $`d`$ let $`K=\mathbb Q(\gamma)`$. Let $`t`$ count the conjugates $`\gamma_i`$ with $`\gamma_i/\gamma`$ a root of unity. The least common multiple $`m`$ of their orders satisfies $`[K:\mathbb Q(\gamma^m)]=t`$. The norm of $`\gamma`$ to this subfield is $`\zeta\gamma^t`$ for a root of unity $`\zeta\in K`$. Applying any embedding fixing $`\gamma^m`$ shows that $`(\gamma_i/\gamma)^t=\zeta/\sigma_i\zeta`$ has order dividing $`w=|\mu(K)|`$. Thus every such ratio has order dividing $`N=tw\le 2d^3`$, using $`\varphi(w)\le d`$ and $`\varphi(w)\ge\sqrt{w/2}`$. If $`K`$ has a real embedding then $`\zeta=\pm1`$ and $`N=t`$ suffices.

Writing $`e_j=[K:\mathbb Q(\gamma^j)]`$, this counts the ratios whose order divides $`j`$. Thus for $`g=\gcd(j,N)`$ we have $`e_j=e_g\le g`$, and $`H(\gamma^j)=jH(\gamma)/e_g`$. In particular the number of positive powers, of unrestricted index, with $`H(\gamma^j)\le B H(\gamma)`$ is exactly
```math
       \sum_{g\mid N}
       \#\{v\ge1:(v,N/g)=1,\ v\le B e_g/g\}
       \ \le\ \lfloor B\rfloor\,\tau(N).                            \tag{3}
```
Equality $`H(\gamma^j)=H(\gamma)`$ occurs precisely when the minimal polynomial belongs to $`\mathbb Z[T^j]`$. Indeed $`e_j=j`$ means all $`j`$th-root rotations of $`\gamma`$ are conjugate, and the whole root set is invariant under those rotations. The nonzero constant term gives the polynomial assertion and its converse.

For $`A\le Q^{C_0}`$, the degree and $`N`$ are polynomially bounded in $`Q`$. Dobrowolski gives $`1/H(\gamma)\ll F(d)`$, and the divisor bound $`\tau(N)=\exp[O(\ln(2N)/\ln\ln(3N))]`$ makes (3) at most $`Q^{o(1)}`$ for $`B=C\delta/H(\gamma)`$. Thus composing further power maps on a slow input produces few slow indices in the tested range. This does not rule out a slow input at index one. [Dobrowolski's lower bound](https://doi.org/10.4064/aa-34-4-391-401)

## A bound independent of the first hit

At any two slow indices let $`g=\gcd(a,b)`$ and $`a'=a/g,\ b'=b/g`$. The unit $`\eta=\gamma^g`$ belongs to the compositum of the fields of $`\alpha=\gamma^a`$ and $`\beta=\gamma^b`$ by Bézout. Its degree is at most $`d_\alpha d_\beta`$. Its absolute logarithmic height is $`H(\alpha)/(a'd_\alpha)=H(\beta)/(b'd_\beta)`$. Dobrowolski in this possibly smaller field now gives $`a'\ll H(\alpha)d_\beta F(d_\alpha d_\beta)`$ and $`b'\ll H(\beta)d_\alpha F(d_\alpha d_\beta)`$. Both fields have degree $`O(\delta Q)`$, proving (2). The theorem of Balasubramanian and Soundararajan on Graham's gcd problem gives two indices in any set of $`k\ge2`$ distinct positive integers with reduced ratio $`\max(a,b)/\gcd(a,b)\ge k`$. This proves the stated count, including starting multipliers for which the first slow index is large. [Balasubramanian and Soundararajan, Theorem 1.1](https://matwbn.icm.edu.pl/ksiazki/aa/aa75/aa7511.pdf#page=1)
