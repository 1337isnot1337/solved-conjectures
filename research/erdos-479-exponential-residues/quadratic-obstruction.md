# A global character can rule out the whole cone above a local core

For residue three, [Peter L. Montgomery (1999)](https://web.cs.ucla.edu/~klinger/newno.html) explicitly applied the quadratic character of discriminant 24 to the prime factors of his terminal difference. His choice of core 485 yielded a 65-digit solution. Here the same character detects an entire branch without a solution.

Suppose $`k`$ is odd, has an odd prime divisor, and $`n\in A(k)`$. Then $`n`$ is odd and coprime to $`k`$. Each prime $`p\mid n`$ satisfies $`(2k/p)=1`$, since $`2k\equiv2^{n+1}\pmod p`$ is a nonzero square. Consequently $`\chi(n)=1`$, where $`\chi`$ is the primitive quadratic character of $`\mathbb Q(\sqrt{2k})`$, of conductor $`F`$. This extension is quadratic since $`k`$ is odd. The same argument gives $`\chi(m)=1`$ at any admissible odd core $`m`$, by taking an odd prime cofactor in its admissible class.

Let $`m`$ be such a core, with exponent class $`r`$ and period $`L`$ as in the [extension theorem](prime-cofactor.md). If $`F\mid L`$ and $`\chi(r)=-1`$, **no multiple of $`m`$ is a full solution**. Indeed $`n=mt\in A(k)`$ would require $`t\equiv r\pmod L`$ even for composite $`t`$, so $`\chi(n)=\chi(m)\chi(t)=-1`$.

For $`k=3`$, take $`m=1489`$, a prime. The order of two is $`744=2^3\cdot3\cdot31`$, and $`2^{637}\equiv3\pmod{1489}`$, with $`\gcd(637,744)=1`$. Because $`2^{1489}\equiv2`$, this prime is locally admissible. Yet every multiple satisfying the local exponent condition is $`13`$ modulo $`24`$: $`1489\equiv1`$, $`637\equiv13`$, and $`24\mid744`$. The quadratic character of $`\mathbb Q(\sqrt6)`$ is negative at $`13`$. Thus a whole cone is excluded even though the local logarithm generates the full subgroup.

The excluded core has infinitely many distinct admissible prime extensions. The proof of [the extension theorem](prime-cofactor.md) only needs $`\mathrm{ord}_N(2^m)>2L`$, where $`N`$ is the odd part of $`2^m-k`$. At $`1489`$ this is directly certified by $`3^j\not\equiv1\pmod{2^{1489}-3}`$ for $`1\le j\le1488`$. Choose a first extension large enough for the general theorem, and iterate. Thus some infinite, infinitely branching families of locally admissible cores have **no** multiples solving the original question, at any depth.

A contrasting application starts from the Lehmers’ actual solution $`m=4700063497=19\cdot47\cdot5263229`$ at $`k=3`$. One can preserve the necessary quadratic condition along infinitely branching families extending this seed. In the extension proof replace the old modulus $`L`$ by $`L'=\mathrm{lcm}(L,24)`$ and require the old cofactor to be $`1`$ modulo $`L'`$. This holds as a permissible local class since $`m`$ is already a solution. At each extension carry the total exponent class $`n\equiv m\pmod{24}`$ forward: if $`p`$ is adjoined, its factor in the old class is absorbed by replacing the target cofactor class by $`p^{-1}r`$ modulo the old enlarged modulus, exactly as in the CRT step. The prime $`p`$ is coprime to the enlarged modulus and, since it divides $`2^{mq}-3`$ with $`mq`$ odd, it satisfies $`\chi(p)=1`$. Every prime cofactor in the resulting class therefore passes the quadratic test. At subsequent nodes the modulus is the lcm of the natural period with $`24`$. Indeed the old natural order modulo the old core is unchanged after raising the base to the new prime, and the new prime contributes the order $`d`$ of the old base modulo that prime. The enlarged modulus is at most $`24`$ times the growing core, so the general large-order estimate dominates it after the first extension.

For this first extension, Euler gives $`L\mid2493108`$: the lcm of the three $`p-1`$ is $`47369052`$, whose gcd with $`m`$ is $`19`$. Thus $`2L'\le9972432`$. Meanwhile $`\mathrm{ord}_{2^m-3}(3)>m/2`$, since $`3^{m/2}<2^m-3`$ at this $`m`$. This supplies the auxiliary-order condition without constructing the billion-digit difference. The argument preserves the character condition; the existence of a prime divisor in the full terminal class remains open.

Exact checks for the small certificate are:
```python
from math import gcd, isqrt
p = 1489
assert all(p % d for d in range(2, isqrt(p) + 1))
assert pow(2, 744, p) == 1
assert [pow(2, 744 // d, p) for d in (2, 3, 31)] == [1488, 1005, 653]
assert pow(2, 637, p) == 3 and gcd(637, 744) == 1
assert all(pow(3, j, 2**1489 - 3) != 1 for j in range(1, 1489))
```
