# The only possible positive exterior root of a six-term Salem factor

Let $`P(X)=X^m B(X)\pm B^*(X)`$, where $`B`$ is a monic signed trinomial of degree $`D`$, with nonzero constant term, and is nonreciprocal up to sign. Consider a sequence with $`m/D\to\infty`$ in which $`P`$ has a Salem factor, meaning the minimal polynomial of a positive Salem number $`\alpha`$. Write $`d=[\mathbb Q(\alpha):\mathbb Q]`$. Then eventually
```math
                       B(X)=X^D-X^r-1,\qquad 0\lt r\lt D .
```
Let $`\beta>1`$ be the unique real zero of this trinomial and put $`\mu=\log M(B)`$. Uniformly along the sequence,
```math
      |D\log(\alpha/\beta)|\le \exp(-c d),\qquad
      \frac{d}{m}=\frac{\log\beta}{\mu}(1+o(1))
```
for an absolute $`c>0`$. For $`m\ge4D`$ each sign gives exactly one real root above one in this family. In particular there is at most one positive Salem factor, and the two signs put their candidates on opposite sides of $`\beta`$.

## Forcing the trinomial

For every noncyclotomic factor the uniform mass formula gives $`m\log M(f)/d=\mu+o(1)`$, where $`\log\theta\le\mu\le\log3`$ and $`\theta`$ is the plastic number. For a Salem factor $`M(f)=\alpha`$. Its height is $`O(1/m)`$, so Northcott's theorem forces $`d\to\infty`$. At the positive root the equation gives
```math
  |B(\alpha)|\le 3\alpha^{D-m}
     = 3\exp\big(-(1-D/m)(\mu+o(1))d\big).
```
In particular $`|B(\alpha)|\to0`$. On the positive real axis above one, each of the other three monic choices $`X^D\pm X^r\pm1`$ is at least one. This leaves the stated trinomial. [Uniform factor mass formula](the-mahler-mass-of-each-factor-in-reciprocal-trinomial-pairs.md).

Set $`q=(D-r)/D`$ and $`F_q(u)=e^u(1-e^{-qu})`$. This function increases from zero to infinity for $`u>0`$, and
```math
      1+B(\alpha)=F_q(D\log\alpha),\qquad
      F_q(D\log\beta)=1,\qquad
      (\log F_q)'(u)=1+\frac{q}{e^{qu}-1}\ge1.
```
The mean value theorem thus bounds $`|D\log(\alpha/\beta)|`$ by $`|\log(1+B(\alpha))|`$, which is at most $`\exp(-cd)`$ eventually for any fixed $`0<c<\log\theta`$. Also $`D\log\beta\ge\log2`$ because $`\beta^D=1+\beta^r>2`$. This gives the relative error in the degree formula.

## Counting the positive roots for both signs

Write $`C(X)=-B^*(X)=X^D+X^{D-r}-1`$. For $`X=e^t`$ with $`t\ge0`$, $`C(e^t)\ge1`$, and its logarithmic derivative in $`t`$ is at most $`2D`$ since both $`e^{Dt}`$ and $`e^{(D-r)t}`$ are bounded by $`C(e^t)`$. Thus $`e^{-mt}C(e^t)`$ strictly decreases when $`m\ge4D`$, whereas $`B(e^t)`$ strictly increases. For $`X^mB+B^*`$ the equation is $`B(e^t)=e^{-mt}C(e^t)`$, giving exactly one root above $`\beta`$.

For $`X^mB-B^*`$ put $`G(t)=B(e^t)+e^{-mt}C(e^t)`$. One has $`G(0)=0`$, $`G'(0)=3D-2r-m<0`$, and $`G(\log\beta)>0`$. The second derivative of $`B(e^t)`$ is strictly positive. The second derivative of the remaining term is
```math
 e^{-mt}\big((m-D)^2e^{Dt}+(m-D+r)^2e^{(D-r)t}-m^2\big)>0
```
because $`2(m-D)^2>m^2`$ for $`m\ge4D`$. Strict convexity gives exactly one positive zero in $`t`$, corresponding to a root in $`(1,\beta)`$.

## How large the middle exponent must be

Let $`W`$ be the positive real Lambert function, the inverse of $`v\mapsto ve^v`$ on the positive axis, and put $`u=D\log\beta`$. The identity $`\beta^{D-r}=1+\beta^{-r}\le2`$ gives $`qu\le\log2`$. Hence $`qu/2\le1-e^{-qu}\le qu`$ and $`F_q(u)=1`$ gives
```math
                 W(1/q)\le u\le W(2/q).
```
Voutier gives $`\log\alpha>\tfrac14(\log\log d/\log d)^3`$ for Salem numbers. In conjunction with the preceding estimate, it follows that
```math
 \frac{D}{W(2D/(D-r))}
       \le (4+o(1))\left(\frac{\log d}{\log\log d}\right)^3 .
```
Since $`d\le m+D`$ and $`W(2D)\le\log(2D)`$ for large $`D`$, no such Salem factors can occur along a sequence with $`D\to\infty`$ and $`\log m=o(D^{1/3}(\log D)^{2/3})`$. Indeed the displayed inequality forces $`\log d\gg(D/\log D)^{1/3}\log D`$ by first dropping $`\log\log d`$ and then substituting the resulting lower bound for it. The estimates leave open sequences with $`m`$ sufficiently large relative to $`D`$ and the exceptional sign pattern. [Voutier’s height bound](https://arxiv.org/abs/1211.3110).
