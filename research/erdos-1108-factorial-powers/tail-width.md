# How wide a tail must follow a fixed prefix?

Fix a nonempty factorial prefix of value $C>0$. Let $m$ and $N$ be the least and largest indices selected after that prefix, allowing **any** subset of the intervening indices. Consider a sequence of such sums $S=x^h$ with $m$ tending to infinity, for a fixed $h>1$.

First, $C$ itself must be an $`h`$th power. Otherwise choose $p$ with $h$ not dividing $v_p(C)$. As soon as $v_p(m!)>v_p(C)$, the divisibility $m!\mid S-C$ forces $v_p(S)=v_p(C)$. Write $C=c^h$ in the surviving case.

* For a prime power $h=\ell^a$, the largest index satisfies $\liminf N/m\ge\ell(1-1/\varphi(h))$. For instance, a cube requires $N/m\ge 3/2-o(1)$, and an eighth power requires the same ratio. A power with a composite exponent can be tested at each of its prime-power divisors.
* A fourth power requires $\liminf (N-m)\log m/m\ge\kappa$, where $\kappa>\log 2$. Thus a tail of width $o(m/\log m)$ cannot complete a fixed prefix to a fourth power. Together with the first bound this excludes such tails for **every fixed exponent greater than two**.

These are size inequalities for arbitrary tails. The one-factorial equation $1+n!=x^h$ already has a classical resolution for $h>2$. We adapt the cyclotomic allocation and the bias modulo four in Erdős and Obláth, §§2–5. Berend and Harmse give the first-order factorial prime mass for general regular prime sets in Proposition 4.1. [Erdős and Obláth](https://combinatorica.hu/~p_erdos/1937-09.pdf) · [Berend and Harmse](https://doi.org/10.1090/S0002-9947-05-03780-3)

## The prime-power ratio

Put $r=h/\ell$. If $p\nmid c\ell$, $p\not\equiv1\pmod h$ and $p$ divides $x^h-c^h$, the order of $x/c$ modulo $p$ divides $r$. The quotient $(x^h-c^h)/(x^r-c^r)$ is congruent to $\ell c^{h-r}$ modulo $p$. Hence all of $p^{v_p(m!)}$ divides $x^r-c^r$ for every such $p\le m$.

By equidistribution of the reduced residue classes and the factorial prime mass result cited above, the logarithm of the product of these factorial prime powers is $(1-1/\varphi(h)+o(1))\log(m!)$. Omitting the fixed primes dividing $c\ell$ costs $O_{c,h}(m)$. Since $x^r-c^r<S^{1/\ell}$ and the sum of all factorials through $N!$ is at most $2N!$, the claimed ratio follows from Stirling's formula. In detail, on every subsequence with bounded $N/m$, the ratio of factorial logarithms is $N/m+o(1)$.

## The fourth-power boundary case

Let $F(m)$ be the logarithm of the part of $m!$ supported on 2 and primes $p\equiv3\pmod4$, counting multiplicities. Let $\chi$ be the nonprincipal character modulo four and let $\beta(s)=L(s,\chi)$. Then
```math
2F(m)-\log(m!)=(\kappa+o(1))m,\qquad
\kappa=\log 2+\frac{\beta'(1)}{\beta(1)}
+\sum_{p\equiv3\ (4)}\frac{2\log p}{p^2-1}.
```

Indeed the left side equals $v_2(m!)\log 2-\sum_{p\text{ odd}}\chi(p)v_p(m!)\log p$. To evaluate the second term, put $g(p^j)=\chi(p)\log p$ for $j\ge1$ and $g(n)=0$ otherwise. The prime number theorem in the fixed progressions modulo four gives $G(t)=\sum_{n\le t}g(n)\ll_A t/(\log(2t))^A$ for every fixed $A$. Prime powers of exponent at least two cost $O(\sqrt t\log^2(2t))$. For $n\le\sqrt m$, replacing $\lfloor m/n\rfloor$ by $m/n$ in the sum against $g(n)$ costs $O(\sqrt m\log m)$. For $n>\sqrt m$, the original sum is $\sum_{j\le\sqrt m}(G(m/j)-G(\sqrt m))=o(m)$ by the displayed bound with $A=3$. The series $\sum g(n)/n$ converges by partial summation. Consequently $m^{-1}\sum_n g(n)\lfloor m/n\rfloor\to\sum_p\chi(p)\log p/(p-1)$. Summing the absolutely convergent higher prime-power terms separately justifies this last grouping. [Prime number theorem in arithmetic progressions](https://kskedlaya.org/ant/chap-errorbounds2.html)

The logarithmic derivative of the Euler product at $s\downarrow1$ gives
```math
\sum_p\frac{\chi(p)\log p}{p-1}
=-\frac{\beta'(1)}{\beta(1)}-\sum_{p\equiv3\ (4)}\frac{2\log p}{p^2-1}.
```
We have $v_2(m!)=m+O(\log m)$. Also $\beta(1)=\pi/4>0$, and $\beta'(1)>0$ follows by pairing $\log(4j+3)/(4j+3)-\log(4j+5)/(4j+5)$ for $j\ge0$. This proves the formula and its strict lower bound. Erdős and Obláth use the same sign of the logarithmic derivative in §4.

For every odd $p\equiv3\pmod4$ one has $v_p(x^2+c^2)\le2v_p(c)$, by dividing by the square of the common $p$-part and using that $-1$ is a nonresidue. At 2 the corresponding bound is $2v_2(c)+1$, since two odd squares sum to 2 modulo 8. Thus the part supported on these primes of $x^2+c^2$ is at most $2c^2$. As $m!\mid(x^2-c^2)(x^2+c^2)$, we obtain $x^2-c^2\ge e^{F(m)}/(2c^2)$. Squaring and using $x^4\le2N!$ yields
```math
\log(N!/m!)\ge 2F(m)-\log(m!)-\log(8c^4).
```
If $(N-m)\log m/m$ stays bounded along a subsequence, then $N/m\to1$ and $\log(N!/m!)\le(N-m)\log N=(N-m)\log m+o(m)$. This proves the asserted lower bound.

**Open step.** Widely separated indices can still satisfy these inequalities. For squares the factorization has the two factors $x-c$ and $x+c$, and every odd prime outside the divisors of $c$ can contribute to either one. The residue-class argument gives no comparable imbalance for that case.
