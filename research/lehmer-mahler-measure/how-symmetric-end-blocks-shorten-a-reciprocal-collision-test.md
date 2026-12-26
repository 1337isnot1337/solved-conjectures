# How much can symmetric end blocks shorten a collision test?

Let $`p`$ be an odd prime and $`x\in\mathbb F_p^\times`$. A signed word has coefficients in $`\{-1,0,1\}`$. Trim its zero ends before recording its width, denote its reversal by $`U^*(T)=T^{\deg U}U(1/T)`$, and let $`C(U)`$ be the monic noncyclotomic part of $`\gcd(U,U^*)`$. Call a nonzero word a return when it vanishes at $`x`$. Write $`L(p,x)`$ for the least width of a return with $`C=1`$. [The reversal criterion for Lehmer](one-signed-return-and-its-reversal-at-a-high-order-multiplier.md)

Suppose $`U,U^*,V`$ are returns, $`U`$ has width $`b`$, $`V`$ has width $`m`$, and $`\gcd(C(U),C(V))=1`$. Set $`J=\ln(2+\ln(2m))`$. There is a return with $`C=1`$ of width at most
```math
                 m+1+O\!\left(bJ^2[\ln(2+bJ)]^3\right).                 \tag{1}
```
The constant is absolute. The width cost for a fixed short $`U`$ is $`o(\ln m)`$. Either orientation of every end block is already a modular return. This hypothesis holds, for example, if $`U`$ vanishes at a reciprocal algebraic unit and $`x`$ is a residue root of its minimal polynomial.

## Choosing the end blocks

Write $`v=m-1`$, choose a positive integer $`q`$, set $`D=2bq+v+1`$ and put
```math
 F(T)=T^{bq}V(T)+\sum_{j=0}^{q-1}\epsilon_j
       \left(T^{bj}U(T)+T^{D-bj}U(1/T)\right),
 \qquad \epsilon_j\in\{0,1\}.
```
All the blocks have disjoint supports. The middle has one empty site on its right. Every choice is signed and returns at $`x`$. If $`z,z^{-1}`$ are roots of $`F`$, subtracting $`T^D F(1/T)`$ shows that $`z`$ is a root of the fixed polynomial
```math
                        A(T)=V(T)-T^{v+1}V(1/T).
```
The extra site ensures that $`A`$ has degree $`m`$ and extreme coefficients $`\pm1`$, even when $`V`$ is palindromic. Its Mahler measure is at most $`\|A\|_2\le2\sqrt m`$. Dobrowolski's lower bound and multiplicativity give at most $`C\ln^4(2m)`$ distinct noncyclotomic irreducible factors. [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401)

Fix such a factor of degree $`d`$ and logarithmic Mahler measure $`H`$. Take a root $`z`$ of largest modulus, so $`\ln|z|\ge H/d>0`$. If $`U(z)=U(1/z)=0`$, then $`V(z)\ne0`$. Indeed $`A(z)=0`$ makes both orientations of $`V`$ vanish if either does, contradicting the gcd hypothesis. This factor is already excluded. Otherwise put $`w=z^b`$. At $`z`$, the independent fair bits $`\epsilon_j`$ have coefficients
```math
 c_j=a w^j+a' w^{-j},\qquad a=U(z),\quad a'=z^D U(1/z).
```
At least one of $`a,a'`$ is nonzero. Two estimates bound the probability of any prescribed value of their sum.

First, with $`y=w+w^{-1}`$ we have $`yc_j=c_{j-1}+c_{j+1}`$. At most one $`c_j`$ is zero since $`|w|>1`$. Choose a nonzero central $`c_i`$ within one site of the midpoint. Its multiples by $`1,y,\ldots,y^k`$ lie in the rational span of the listed coefficients whenever $`k\le\min(i,q-1-i)`$. The field degree of $`y`$ is at least $`d/(2b)`$, because $`z^{2b}-yz^b+1=0`$. Thus the rational rank is at least $`c\min(q,d/b)-O(1)`$. Condition on all bits outside a linearly independent set of that size. Its binary sums are distinct.

Second, take every $`\ell`$-th site, with $`\ell=\lceil\ln(16)/\ln|w|\rceil`$. If both coefficients are nonzero, the magnitude ratio of the two terms of $`c_j`$ grows by at least $`256`$ per selected site. At most one selected ratio lies strictly between $`1/4`$ and four. Among the others keep the larger of the two classes according to which term dominates. Each coefficient there has magnitude between $`3/4`$ and $`5/4`$ of its dominant term. In order of increasing magnitude, successive weights grow by a factor at least $`16(3/5)>2`$. If one term is identically zero use the whole progression. The largest weight in any difference dominates all its predecessors, so the corresponding binary sums are distinct. This gives at least $`cq\min(1,bH/d)-O(1)`$ such bits.

For $`d>bq`$ the rank estimate alone saves $`cq-O(1)`$ independent bits. Otherwise $`H\gg[\ln(2+bq)]^{-3}`$. Taking the better estimate and using $`\max(t,qH/t)\ge\sqrt{qH}`$ at $`t=d/b`$, the probability that $`F(z)=0`$ is at most
```math
             C\exp\!\left(-c\frac{\sqrt q}{[\ln(2+bq)]^{3/2}}\right).
```
Put $`q=\lceil C'J^2[\ln(2+bJ)]^3\rceil`$. Choosing $`C'`$ sufficiently large pays for all $`C\ln^4(2m)`$ factors, with positive probability left over. Indeed $`\ln(2+bq)\ll (1+\ln C')\ln(2+bJ)`$ while $`\sqrt{C'}/(1+\ln C')^{3/2}`$ grows without bound. Every new nontorsion inverse pair would yield one of these irreducible factors. The resulting width is at most $`m+1+2bq`$, proving (1).

## The width at reductions of a signed Salem polynomial

Suppose $`1<\lambda<2`$ is a Salem number with minimal polynomial $`P`$ of degree $`d`$. Assume there is a fixed signed multiple $`U`$ of $`P`$ whose only noncyclotomic factor shared with its reversal is $`P`$, allowing multiplicity. Write $`H=\ln\lambda`$, $`Q=\ln p`$, and let $`x`$ be any residue root of $`P`$. As $`p\to\infty`$, uniformly over those roots,
```math
 \frac{Q-(d-2)\ln Q}{H}-O_P(1)
   \ \le\ L(p,x)\ \le
 \frac QH+ O_U\!\left([\ln(2+\ln Q)]^2
                       [\ln(2+\ln(2+\ln Q))]^3\right).                 \tag{2}
```
For the lower bound a passing word $`F`$ cannot vanish at $`\lambda`$. Its nonzero norm is divisible by $`p`$. At width $`m`$ the values at $`\lambda,\lambda^{-1}`$ are bounded by $`O_P(\lambda^m),O_P(1)`$. Each of the other $`d-2`$ conjugates is on the unit circle and contributes at most $`m`$. Thus $`p\le C_P m^{d-2}\lambda^m`$, which proves the lower bound by considering $`m\le Q/H`$.

For the upper bound the interval $`I=[0,(\lambda-1)^{-1}]`$ is the union of $`I/\lambda`$ and $`(1+I)/\lambda`$. Iteration covers $`I`$ by one interval of length $`|I|/\lambda^m`$ for each distinct ordinary binary endpoint at $`\lambda`$. There are at least $`\lambda^m`$ such endpoints. At $`m=\lfloor Q/H\rfloor+1`$ two distinct native endpoints agree at $`x`$, giving a modular return $`V`$ not divisible by $`P`$. Both orientations of $`U`$ return, and $`\gcd(C(U),C(V))=1`$. Applying (1) gives (2). [The first modular collision outside a fixed factor](how-much-padding-a-signed-return-needs-to-remove-accidental-inverse-roots.md)

Lehmer's degree-ten polynomial is signed and reciprocal, so it supplies its own $`U`$. In this case $`1/H=6.15924309\ldots`$, and the lower correction is $`8\ln Q/H+O(1)`$. Consequently $`L(p,x)=Q/H+O(\ln Q)`$ while the one-sided upper error in (2) is $`o(\ln Q)`$. This gives the width at each individual reducing root. Establishing an absolute upper bound for $`L(p,x)/\ln p`$ over arbitrary high-order multipliers remains open. [Lehmer's Salem polynomial](https://www.math.fsu.edu/~hironaka/papers/salem.pdf#page=3)
