# Removing every prescribed prime from the terminal multiplicative order

Fix an integer $`k`$ with an odd prime divisor. Set $`s=1`$ if $`v_2(k)`$ is even and $`s=2`$ if it is odd. For every depth $`h\ge1`$ and lower bound $`Y`$, there are odd squarefree cores $`m`$ with $`h`$ prime factors exceeding $`Y`$ with the following property. **After fixing the core**, choose **any** finite set of primes $`S`$. A positive-density set of terminal primes $`t`$ satisfies
```math
sm\mid 2^{smt}-k,\qquad
\gcd\left(\mathrm{ord}_t(2^{smt}/k),\prod_{\ell\in S}\ell\right)=1.
```
The quotient is taken in the multiplicative group modulo $`t`$. The core can run along an infinitely branching family. Thus every prime of $`n=smt`$ except possibly $`t`$ satisfies the original congruence, and the error at $`t`$ has trivial component at every prime in $`S`$, to its **full** order in the local group. The set $`S`$ can depend on $`m`$.

**A radical field calculation.** Let $`x`$ be a nonzero rational with $`v_2(x)`$ odd and let $`M\ge1`$. There is a root $`\alpha`$ of $`X^M-x`$ such that the largest abelian extension of the rationals inside $`E=\mathbb Q(\alpha)`$ is trivial for odd $`M`$ and is $`\mathbb Q(\sqrt{x})`$ for even $`M`$.

Indeed let $`d`$ be the gcd of $`M`$ and all nonzero valuations of $`x`$, using absolute values. Then $`d`$ is odd. Write $`N=M/d`$ and choose the signed rational $`c`$ with $`c^d=x`$. The gcd of $`N`$ and all the valuations of $`c`$ is one. Put $`\beta=|c|^{1/N}>0`$. Work in the Galois extension $`K=\mathbb Q(\zeta_{2N},\beta)`$. Take $`\alpha=\beta`$ for positive $`c`$ and $`\alpha=\zeta_{2N}\beta`$ otherwise. Then $`\alpha^N=c`$. Both $`\alpha`$ and $`\beta`$ have degree $`N`$. If either has degree $`j`$, the absolute value of its rational norm is $`|c|^{j/N}`$, since all conjugates have the same complex absolute value. Rational valuations imply $`N\mid j`$, and the defining binomial gives the reverse bound.

Let $`z`$ be complex conjugation. By irreducibility choose $`g`$ with $`g\beta=\zeta_N\beta`$. The commutator $`(zg)(gz)^{-1}`$ fixes the roots of unity in $`\mathbb Q(\zeta_{2N})`$ since the cyclotomic Galois group is abelian. It takes $`\zeta_N\beta=gz\beta`$ to $`\zeta_N^{-1}\beta=zg\beta`$, hence acts on both $`\beta`$ and $`\alpha`$ by multiplication by $`\zeta_N^{-2}`$. Its orbit on $`\alpha`$ has size $`N/\gcd(N,2)`$. Every abelian subfield of $`E`$ is fixed pointwise by this commutator. By the tower law its degree is at most $`\gcd(N,2)`$. For even $`N`$, the element $`\alpha^{N/2}`$ generates $`\mathbb Q(\sqrt c)=\mathbb Q(\sqrt x)`$, which has degree two by the odd valuation. This proves the calculation, including negative $`x`$ and reducible $`X^M-x`$.

**The core and its quadratic character.** Write $`x_0=2^s/k`$, let $`F`$ be the conductor of $`\mathbb Q(\sqrt{x_0})`$, and let $`\chi`$ be its quadratic character. Start the [two-exponent construction](two-exponents.md) with the base $`2^s`$ and the reduced total cofactor class one modulo $`\mathrm{lcm}(2,F)`$. That proof applies verbatim to this base: its only base properties are that it is a power of two and is at least two. Avoid the primes dividing $`2kF`$. At each depth it supplies a core $`m`$ and a reduced class $`b\bmod H`$, with $`\mathrm{lcm}(2,F)\mid H`$, such that for every prime $`t`$ in the class,
```math
m\mid 2^{smt}-k,\qquad mt\equiv1\pmod F.
```
If $`s=2`$, two also divides the difference since $`k`$ is even. For each $`p\mid m`$, use any odd prime in the terminal class. Then $`2^{smt}/k`$ is one modulo $`p`$, and differs from $`x_0`$ by a rational square. Thus $`\chi(p)=1`$ for all such $`p`$, giving $`\chi(m)=\chi(b)=1`$.

**The terminal group.** At a terminal prime $`t\nmid 2km`$, Fermat identifies the local error with the fixed rational
```math
x=2^{sm}/k\pmod t.
```
Its 2-adic valuation is odd by the choice of $`s`$, and $`\mathbb Q(\sqrt x)=\mathbb Q(\sqrt{x_0})`$ since $`m`$ is odd. Take one prime $`t_0\equiv b\pmod H`$ outside $`S`$. For each $`\ell\in S`$ set $`e_\ell=v_\ell(t_0-1)`$. Refine the progression to $`t\equiv t_0\pmod{H'}`$ with $`H'=\mathrm{lcm}(H,\prod_{\ell\in S}\ell^{e_\ell+1})`$. It is reduced and $`M=\prod_{\ell\in S}\ell^{e_\ell}`$ is the exact $`S`$-part of $`t-1`$ throughout.

Take $`E`$ from the radical calculation for this $`x,M`$ and put $`D=\mathbb Q(\zeta_{H'})`$. The cyclotomic automorphism with exponent $`t_0`$ fixes $`E\cap D`$, since this intersection is abelian and $`\chi(t_0)=1`$. Thus the automorphism lifts to $`ED`$ fixing $`E`$: the restrictions of $`\mathrm{Gal}(ED/E)`$ to $`D`$ form exactly $`\mathrm{Gal}(D/(D\cap E))`$, by their fixed field in $`D`$. Lift again to a normal closure over the rationals. [Chebotarev’s theorem](https://www.jmilne.org/math/CourseNotes/CFT.pdf) gives a positive-density conjugacy class of primes $`t`$. Its cyclotomic restriction gives the required arithmetic progression. Its action fixes a conjugate of $`\alpha`$, so the reduction of $`X^M-x`$ has a root modulo $`t`$ outside the finite bad primes. In a cyclic group of order $`t-1`$, being an $`M`$th power means precisely that the element has order prime to every $`\ell\in S`$, because $`M`$ is the full $`S`$-part. This proves the assertion.

**One exact check.** At $`k=3`$, take $`s=1`$, $`m=12673=19\cdot23\cdot29`$, and $`t=454297`$. Direct modular exponentiation gives $`2^{mt}\equiv3\pmod m`$. The order of $`2^m/3`$ modulo $`t`$ is $`18929=23\cdot823`$, coprime to every prime at most eleven. This terminal prime still fails the original congruence.

**Where the argument stops.** Once $`m`$ is fixed, exact closure at $`t`$ forces $`t\mid 2^{sm}-k`$. This nonzero integer has finitely many prime factors. The prime supplied for each finite $`S`$ can change with $`S`$; no single prime satisfying all the tests follows. Infinitude for a fixed outstanding $`k`$ remains open.
