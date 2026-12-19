# The least Fourier cost of small Salem marks at a fixed set of primes

Fix a Salem number $`\lambda`$ of degree $`n`$ with minimal polynomial $`P`$, field $`E=\mathbb Q(\lambda)`$, order $`O=\mathbb Z[\lambda]`$ and trace dual $`O^\vee`$. Fix a nonempty finite set $`S`$ of rational primes. For $`0\ne A\in E`$ let $`M`$ be the smallest positive integer for which $`MA\in O^\vee`$. Suppose every prime divisor of $`M`$ lies in $`S`$. Define the periodic function
```math
 f_A(k)=\exp(2\pi i\,\mathrm{Tr}_{E/\mathbb Q}(A\lambda^k)).
```
Write $`\|f_A\|_{\mathrm W}`$ for the sum of the absolute values of its normalized Fourier coefficients on one period. There are effective constants depending only on $`\lambda,S`$ for which
```math
               c_{\lambda,S}\sqrt M\le\|f_A\|_{\mathrm W}
                         \le C_{\lambda,S}\sqrt M.                     \tag{PM1}
```
The lower bound holds for every primitive residue at its actual denominator. It allows several places above the same rational prime, including ramification, and imposes no maximal-order condition. In particular, as $`\epsilon\downarrow0`$,
```math
  \inf_{\substack{0\ne A\in E,\ \max_{\sigma}|\sigma A|\le\epsilon
             \\ \text{prime divisors of }M\,\text{ in }S}}\|f_A\|_{\mathrm W}
                 \asymp_{\lambda,S}\epsilon^{-1/2}.                  \tag{PM2}
```
By the [mandatory torsion-atom bound](the-cost-of-cyclotomic-corrections-to-a-salem-mark.md#forced-atoms-of-a-general-correction), any finite measure $`\nu`$ with $`A\lambda^k+\widehat\nu(k)\in\mathbb Z`$ for $`k\ge0`$ therefore has torsion-atom variation at least $`(4\pi)^{-1}\log(1/\epsilon)-O_{\lambda,S}(1)`$ under the size condition in PM2. The matching upper bound in PM2 is for the phase norm.

## Finite arithmetic constants and a progression of times

Put $`s=\prod_{p\in S}p`$ and take a common exponent $`T`$ with $`z=\lambda^T\equiv1\bmod s^2 O`$. Such a positive $`T`$ exists since $`\lambda`$ is a unit of the finite ring $`O/s^2O`$. Distinct conjugates of $`\lambda`$ have no torsion quotient: if a quotient were torsion, applying an automorphism of the splitting field sending its numerator to $`\lambda`$ would give a second conjugate of modulus $`\lambda`$. Hence $`z`$ has degree $`n`$. Set
```math
 I=[O:\mathbb Z[z]],\qquad N=|\mathrm N_{E/\mathbb Q}(z-1)|,\qquad
 C_p=v_p(I)+2v_p(N),\quad \ell_p=C_p+1,\quad t=\prod_{p\in S}p^{\ell_p}.
```
One can take $`c_{\lambda,S}=1/(s I^{3/2}N^3)`$ and $`C_{\lambda,S}=\sqrt T`$ in PM1. Indeed $`z^M\equiv1\bmod MO`$, prime by prime using $`z\equiv1\bmod p^2O`$ and the binomial expansion. Thus $`TM`$ is a period, and Cauchy–Schwarz and Parseval for a function of modulus one give the stated upper bound.

Fix a prime $`p\mid M`$ and write $`m=v_p(M)`$. Let $`O_p=O\otimes\mathbb Z_p`$, with trace to $`\mathbb Q_p`$ also denoted by $`\mathrm{Tr}`$. The Chinese remainder decomposition of the character $`x\mapsto\mathrm{Tr}(Ax)\bmod\mathbb Z`$ gives a local factor $`e_{p^m}(\mathrm{Tr}(B_p x))`$. Here $`e_{p^m}(u)=\exp(2\pi i (u\bmod p^m)/p^m)`$ and $`B_p\in O_p^\vee\setminus pO_p^\vee`$. Indeed the character has order $`M`$ since the least denominator of its trace values on $`O`$ is $`M`$. The trace dual of the free $`\mathbb Z_p`$-module $`O_p`$ identifies all its characters of exponent dividing $`p^m`$ with $`O_p^\vee/p^mO_p^\vee`$, and exact order is primitivity.

Write $`w=(z^t-1)/t`$. For any positive integer $`a`$ and any $`u\in p^2 O_p`$, the binomial formula yields
```math
 \frac{(1+u)^a-1}{au}
   =1+\sum_{j=2}^{a}\binom{a-1}{j-1}\frac{u^{j-1}}{j}.
```
More precisely, if $`u\in p^h O_p`$ for an integer $`h\ge2`$, every term after one belongs to $`p^{h-1}O_p`$, because $`h(j-1)-v_p(j)\ge h-1`$. The quotient denotes this polynomial expression, also when $`O_p`$ has several components. Applying it first to $`u=z-1`$ shows that $`w/(z-1)`$ is a unit in $`O_p`$ and $`z^t-1\in p^{\ell_p+2}O_p`$. Applying it a second time with $`u=z^t-1`$ gives, for every positive integer $`y`$,
```math
        (z^{ty}-1)/(ty)\equiv w\pmod {p^{\ell_p}O_p}.                 \tag{PM3}
```
The conclusions hold at two.

The matrix for multiplication by $`z-1`$ on $`O`$ has determinant of absolute value $`N`$; its adjugate gives $`N O\subset(z-1)O`$. Also $`I O\subset\mathbb Z[z]`$. Since $`w/(z-1)`$ is a local unit, these inclusions give
```math
             p^{C_p}O_p\subset w^2\mathbb Z_p[z].
```
Primitivity of $`B_p`$ implies that some $`0\le k_p<n`$ satisfies $`v_p(\mathrm{Tr}(B_p z^{k_p}w^2))\le C_p`$. Otherwise the same stronger divisibility would hold on all of $`w^2\mathbb Z_p[z]`$, contradicting primitivity on $`p^{C_p}O_p`$. Choose a single nonnegative $`k_0`$ agreeing with each $`k_p`$ modulo $`p^{C_p+1}`$. The binomial formula and $`z\in1+p^2O_p`$ ensure $`z^{k_0}\equiv z^{k_p}\bmod p^{C_p+1}O_p`$; negative exponent differences can be inverted. Therefore each
```math
                  c_p=v_p(\mathrm{Tr}(B_p z^{k_0}w^2))\le C_p
```
is finite. The class of $`B_p`$ modulo $`p^mO_p^\vee`$ determines the character. If $`m`$ is small the chosen lift can affect $`c_p`$, which will give the same trivial local lower bound.

## The exact absolute Fourier coefficients on the progression

Restrict the original sequence to times $`T(k_0+t j)`$. Its $`p`$-component is $`g_p(j)=e_{p^m}(G(j))`$ for $`G(j)=\mathrm{Tr}(B_p z^{k_0+t j})`$. It is periodic modulo $`p^m`$. For positive $`y`$ put $`H_y(j)=G(j+y)-G(j)`$. If $`j>j'\ge0`$, then
```math
 \frac{H_y(j)-H_y(j')}{t^2 y(j-j')}
  =\mathrm{Tr}\left(B_p z^{k_0}z^{tj'}
      \frac{z^{ty}-1}{ty}\frac{z^{t(j-j')}-1}{t(j-j')}\right)
  \equiv\mathrm{Tr}(B_p z^{k_0}w^2)\pmod {p^{\ell_p}} .
```
Here PM3 and $`B_p\in O_p^\vee`$ justify taking traces, with no assumption on the different. Since $`c_p<\ell_p`$, the exact valuation of the difference on the left before division is $`d_y+v_p(j-j')`$, where $`d_y=2\ell_p+c_p+v_p(y)`$.

Consider the normalized correlation of $`g_p(j+y)`$ and $`g_p(j)`$, averaging over $`j\bmod p^m`$. For $`d_y<m`$ the map $`j\mapsto (H_y(j)-H_y(0))/p^{d_y}`$ preserves valuations of differences, hence induces a permutation on residues modulo $`p^{m-d_y}`$. Orthogonality of the nontrivial additive character makes the correlation zero. For $`d_y\ge m`$ the phase difference is independent of $`j`$. Its value then has modulus one, and the constant differences multiply under addition of such shifts. Including the zero shift, the correlation is a character on the subgroup
```math
                 J=p^{(m-2\ell_p-c_p)_+}\mathbb Z/p^m\mathbb Z
```
and vanishes outside it. The normalized Fourier transform of the correlation gives the squared absolute Fourier coefficients of $`g_p`$. They are supported precisely on the characters extending that character of $`J`$, and each has squared magnitude $`1/[\mathbb Z/p^m\mathbb Z:J]`$. In particular
```math
             \|g_p\|_{\mathrm W}=p^{(m-2\ell_p-c_p)_+/2}.              \tag{PM4}
```
This computation uses cancellation in the actual finite phase. Analytic estimates for curved phases over a local field are treated more generally by [Cluckers, Proposition 3.3](https://arxiv.org/abs/1001.2013).

The product of the local phase sequences on this progression has coprime periods dividing the respective $`p^m`$, so the Fourier coefficients tensor under the Chinese remainder theorem. Restricting a periodic function to an affine progression cannot increase its Wiener norm: each Fourier character restricts to a character multiplied by a unit scalar, after which coincident frequencies are added. Therefore
```math
 \|f_A\|_{\mathrm W}\ge\prod_{p\mid M}\|g_p\|_{\mathrm W}
       \ge\sqrt M\prod_{p\mid M}p^{-(2\ell_p+C_p)/2}
       \ge\frac{\sqrt M}{s I^{3/2}N^3}.
```
The empty product covers $`M=1`$. This proves PM1.

## Field-independent bounds at a norm-circle prime

First let $`H`$ be any subgroup of order $`T_0`$ of the norm-one circle of $`\mathbb F_{q^2}/\mathbb F_q`$. Fix a nontrivial additive character $`\psi`$ on $`\mathbb F_{q^2}`$, and set $`S(b)=\sum_{x\in H}\psi(bx)`$. For every $`b\ne0`$,
```math
 \left\|\psi(b\,\cdot)\big|_H\right\|_{\mathrm W}^2
       \ge \frac{T_0^3}{T_0^2+2q^2}.                                  \tag{PM5}
```
Indeed, if $`c_\chi`$ are its normalized Fourier coefficients, correlation followed by Parseval gives
```math
 \sum_{\chi}|c_\chi|^4=T_0^{-3}\sum_{y\in H}|S(b(y-1))|^2 .
```
The $`y=1`$ term in the latter sum is $`T_0^2`$. On the other terms $`S`$ is constant on multiplicative $`H`$-cosets. Each coset of $`(y-1)H`$ occurs for at most two $`y`$: its norm determines $`2-y-y^{-1}`$ and hence the unordered pair $`\{y,y^{-1}\}`$. Additive Parseval gives $`\sum_a|S(a)|^2=q^2 T_0`$. Each nonzero coset has $`T_0`$ elements, so the total contribution from $`y\ne1`$ is at most $`2q^2`$. Finally $`\sum|c_\chi|^2=1`$ and interpolation gives $`(\sum|c_\chi|)^2\ge1/\sum|c_\chi|^4`$. For the full circle $`T_0=q+1`$, the lower bound is $`\|f\|_{\mathrm W}\ge\sqrt{T_0/3}`$ for every nontrivial residue. Parseval and Cauchy–Schwarz give $`\|f\|_{\mathrm W}\le\sqrt{T_0}`$. This strengthens the [earlier sumset bound](the-cost-of-cyclotomic-corrections-to-a-salem-mark.md#a-bound-for-each-nonzero-mark-on-a-residue-norm-circle).

Now allow the Salem field to vary. Suppose $`p`$ is an odd rational prime with $`O/pO=\mathbb F_{q^2}`$, the reduction of $`\lambda`$ has order $`T_0=q+1`$, and $`z=\lambda^{T_0}=1+p u`$ with $`u\in O_p^\times`$. For every mark of exact rational denominator $`p^m`$, $`m\ge2`$, one has the absolute bounds
```math
 \|f_A\|_{\mathrm W}\ge
    \max\left\{\frac{p^{m/2}}6,\left(\frac{q+1}{3}\right)^{1/4}\right\}. \tag{PM6}
```
Take $`B\in O_p^\vee\setminus pO_p^\vee`$ giving its local character. Modulo $`p`$, $`L(v)=\mathrm{Tr}(Bv)`$ is a nonzero linear functional on $`O/pO`$. The shift by $`T_0 p^{m-2}`$ has multiplicative phase difference $`e_p(L(\bar u\bar\lambda^k))`$ because $`z^{p^{m-2}}\equiv1+p^{m-1}u\bmod p^mO_p`$. The Wiener norm of this difference is at most $`\|f_A\|_{\mathrm W}^2`$, giving the second bound by PM5.

For the first bound, $`T_0p^{m-1}`$ is a period. Group its Fourier characters by their value on the subgroup of order $`p`$ generated by the shift $`T_0p^{m-2}`$. Let $`F_s`$ be the Fourier component on which that shift acts by $`e_p(s)`$. Its value at $`k`$ is the projection obtained by averaging the $`p`$ shifted values against that character. The shift formula gives $`F_s(k)=f_A(k)`$ when $`s=L(\bar\lambda^k\bar u)`$, and zero otherwise. Distinct components have disjoint Fourier support.

For a residue $`r\bmod T_0`$ call $`r`$ good if $`L(\bar\lambda^r\bar u^2)\ne0`$. On times $`k=r+T_0j`$ for a good $`r`$, the same correlation computation as in PM4 gives Wiener norm $`p^{(m-2)/2}`$. Indeed for all positive integers $`j`$,
```math
                   (z^j-1)/(jp)\equiv u \pmod {pO_p}.
```
For odd $`p`$ the binomial expansion gives this congruence since $`i-1-v_p(i)\ge1`$ for $`i\ge2`$. The division of the mixed difference by $`p^2y(j-j')`$ now gives the trace of $`B\lambda^r u^2`$ modulo $`p`$, a unit. Its valuation before division is exactly $`2+v_p(y)+v_p(j-j')`$. On averaging the same constant-difference and isometry argument applies over $`\mathbb Z/p^{m-1}\mathbb Z`$, since the number of periods of any nontrivial additive sum is integral. The full final-subgroup character on this branch is the single value $`s=L(\bar\lambda^r\bar u)`$. Therefore $`\|F_s\|_{\mathrm W}\ge p^{(m-2)/2}`$ whenever at least one good $`r`$ has slope $`s`$.

For any nonzero linear functional on $`\mathbb F_{q^2}`$ over $`\mathbb F_p`$, the size of each fiber on $`H`$ is at most $`2q/p`$. Write the functional as $`\mathrm{Tr}_{q/p}\mathrm{Tr}_{q^2/q}(b x)`$ with $`b\ne0`$. A specified value of the inner trace determines at most two $`x\in H`$ because $`b x`$ has fixed norm $`b^{q+1}`$. The outer trace has fibers of size $`q/p`$. This applies to both functionals defining goodness and slope. At most $`2q/p`$ classes are bad, so good classes yield at least $`pT_0/(2q)-1\ge p/2-1`$ distinct slopes. Adding their disjoint component norms proves the first bound of PM6 since $`p/2-1\ge p/6`$.

For $`m=1`$, PM5 already gives order $`\sqrt q`$, without a hypothesis about $`u`$. In this family $`q=p^{n/2}`$. Thus in unbounded degree no choice of mark of these exact prime-power denominators can have bounded torsion-correction variation. This excludes the indicated method of choosing a denominator, including at fixed odd $`p`$. It does not assert that such primes exist for every Salem field, or give a bound for marks having unrestricted denominators.

For an exact finite check, use $`P=X^4-X^3-X^2-X+1`$ at $`p=5`$. In $`O/25O`$, the residue $`X^{26}`$ has ascending coefficients $`(16,20,10,20)`$, giving $`\bar u=3+4X+2X^2+4X^3`$. The residue of $`X`$ has order 26 in $`\mathbb F_{625}`$. For the functional extracting the $`X^3`$ coefficient, multiply its argument by each of the 624 nonzero field residues to obtain all nonzero functionals. Enumerating the 26 powers for each gives at least 16 good branches and at least three distinct slopes among them. For $`A=P'(\lambda)^{-1}/5^m`$ the trace numerator $`\mathrm{Tr}(\lambda^k/P'(\lambda))`$ is exactly the $`X^3`$ coefficient of $`X^k\bmod P`$ by Lagrange interpolation. Direct cyclic differences on each good branch then give flat Fourier supports of sizes one, five and twenty-five for $`m=2,3,4`$. This last computation uses only residues: at each shift form the histogram of the differences modulo $`5^m`$. The corresponding character sum vanishes precisely when the five counts above each class modulo $`5^{m-1}`$ are equal, by divisibility of the histogram polynomial by $`\Phi_{5^m}`$.

## Optimizing over actual marks

The monogenic dual is $`O^\vee=P'(\lambda)^{-1}O`$. Thus $`M A P'(\lambda)`$ is a nonzero algebraic integer. Taking all absolute values in its norm yields, with $`\Delta=|\mathrm{disc}(P)|`$,
```math
           M\ge\frac{1}{\Delta^{1/n}\max_\sigma|\sigma A|}.
```
This gives the lower bound of PM2. For its upper bound fix $`p\in S`$ and take $`A=P'(\lambda)^{-1}p^{-j}`$. Its exact denominator is $`p^j`$. Choosing the least nonnegative $`j`$ with all conjugate magnitudes at most $`\epsilon`$ gives $`p^j\ll_{\lambda,p}\epsilon^{-1}`$ for small $`\epsilon`$. PM1 applies to this actual sequence of marks.

At fixed $`\lambda,S`$, bounded torsion-atom variation therefore bounds $`M`$. Adding a fixed bound on all conjugates leaves only finitely many marks, since they then lie in finitely many lattices $`M^{-1}O^\vee`$ in Minkowski space. The constants contain the index of the power order and the norm of $`\lambda^T-1`$. Controlling them as the Salem field or the allowed primes vary is the unresolved step in this approach.
