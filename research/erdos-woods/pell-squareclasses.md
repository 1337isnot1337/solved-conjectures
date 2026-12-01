# Square classes at three consecutive offsets

**Partial theorem.** Put $`F(z)=z^2-1`$ for integers $`z\ge2`$. The pair consisting of the radical of $`F(z)`$ and its rational square class determines $`z`$ uniquely. Consequently in any three-term Erdős–Woods match the three ratios of aligned terms have pairwise different rational square classes. In particular at most one is a rational square.

The distinction matters because equal radicals alone allow different exponents. This is an application of Størmer’s fundamental-solution lemma, stated by Lehmer on p. 58. The intermediate injectivity statement is a consequence of that classical lemma. We include an elementary proof and apply it to aligned ratios in a matching block. [Lehmer, *On a problem of Størmer*](https://doi.org/10.1215/ijm/1256067456) · [Erdős problem 850](https://www.erdosproblems.com/850)

## A lemma about Pell multiples

For an integer $`t\ge2`$ set $`U_0(t)=0`$, $`U_1(t)=1`$ and $`U_{j+1}(t)=2tU_j(t)-U_{j-1}(t)`$. For every $`j\ge2`$, some prime of $`U_j(t)`$ does not divide $`t^2-1`$.

Write $`\alpha=t+\sqrt{t^2-1}`$, so that $`U_j=(\alpha^j-\alpha^{-j})/(\alpha-\alpha^{-1})`$. The addition identity or this expression shows that $`U_l`$ divides $`U_j`$ whenever $`l`$ divides $`j`$. Choose a prime $`l\mid j`$. For $`l=2`$ any prime of $`t`$ works. For odd $`l=2s+1`$ use

```math
U_l=(U_{s+1}-U_s)(U_{s+1}+U_s).
```

Both factors exceed one since $`t\ge2`$ and $`s\ge1`$. They are odd since the $`U_j`$ alternate parity. Consecutive terms are coprime by the recurrence, so the two odd factors are coprime. In particular $`U_l`$ has at least two distinct prime factors. For every prime $`p\mid t^2-1`$ the recurrence gives $`U_l\equiv l t^{l-1}\pmod p`$ by induction. Such a $`p`$ can divide $`U_l`$ only when $`p=l`$. At least one prime of $`U_l`$ therefore lies outside $`t^2-1`$.

## Injectivity

Suppose $`2\le X<Y`$ have $`F(X)`$ and $`F(Y)`$ in the same rational square class. They have the same squarefree part $`s>1`$ since $`z^2-1`$ lies strictly between two consecutive squares for $`z\ge2`$.

Write $`R=\mathrm{rad}(F(Y))`$. Set $`D=R^2/s`$. At each prime of $`R`$ the integer $`F(Y)`$ has exponent at least one if the prime divides $`s`$ and at least two otherwise. Hence $`F(Y)=Dw^2`$ for a positive integer $`w`$ with all its primes in $`D`$. If the prime support of $`F(X)`$ contains that of $`F(Y)`$, the same exponent comparison gives $`F(X)=Du^2`$ with $`u`$ integral.

Thus $`Y+w\sqrt D`$ would be a nonfundamental positive solution of the Pell equation with coefficient $`D`$, having the smaller solution $`X+u\sqrt D`$. Write the fundamental solution as $`t+v\sqrt D`$. The larger solution is its $`j`$th power for some $`j\ge2`$, so $`w=vU_j(t)`$. The lemma supplies a prime of $`w`$ outside $`t^2-1=Dv^2`$, contradicting its prime support. This is Størmer’s fundamental-solution argument.

The proof used only inclusion of the prime support of the larger value in that of the smaller one. For a fixed radical $`R`$, at most $`2^{\omega(R)}-1`$ integers can have $`\mathrm{rad}(F(z))=R`$, since the squarefree part must be a divisor of $`R`$ greater than one.

## Consequences for a matching block

Write $`q_i=(y+i)/(x+i)`$ and let $`[q_i]`$ be its class modulo squares of positive rationals. If $`[q_i]=[q_j]`$, their product is a square. Since the two blocks match prime supports termwise, the products of the terms at offsets $`i,j`$ also have the same radical.

For $`j=i+2`$, the products have the form $`F(x+i+1)`$ and $`F(y+i+1)`$. For $`j=i+1`$, four times each product has the form $`F(2(x+i)+1)`$ and $`F(2(y+i)+1)`$. Multiplication by four preserves equality of radicals and of square classes. Injectivity rules out equality of the two ratio classes in both cases.

There are at most $`\lceil k/3\rceil`$ square ratios in a matching block of length $`k`$. In each three consecutive positions the nonidentity classes are linearly independent over the two-element field. To see the last assertion when all three are nonidentity, any prime with odd valuation at the middle position is absent from both neighboring supports. The two outer classes are themselves distinct and nonidentity.

The argument still permits a triple with three different square classes. Its primes with odd exponent changes are the subject of the next obstruction.
