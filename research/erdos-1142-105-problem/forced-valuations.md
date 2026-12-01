# Forced primes that divide a candidate exactly once

Let $n>8$ satisfy the all-prime condition in Erdős #1142. Put $K=\lfloor\log n/\log2\rfloor$ and let $F$ be the product of the odd primes $p\le K$ for which 2 is a primitive root. Write $T$ for the product of the primes dividing $F$ that occur exactly once in $n$. Empty products are 1.

**Finite inequalities.** We have
```math
F\mid n,\qquad T\ge F^2/n.
```

Indeed, if one of those primes did not divide $n$, some $1\le k\le p-1$ would give $2^k\equiv n$ modulo $p$. The difference is at least $n/2>p$, which contradicts primality. Each prime of $F/T$ divides $n$ at least twice, so $F^2/T$ divides $n$. The forcing step is the classical primitive-root test discussed by Uchiyama–Yorinaga and Elsholtz. [Uchiyama–Yorinaga](https://www.math.okayama-u.ac.jp/mjou/mjou1-46/mjou_pdf/mjou_19/mjou_19_129.pdf) · [Elsholtz, pp. 34–35](https://www.math.tugraz.at/~elsholtz/WWW/papers/papers07ktuplelogN.pdf)

Under the generalized Riemann hypotheses in Hooley's theorem, $\log F=(A+o(1))K$, where $A=0.3739558\ldots$ is Artin's constant. This follows by partial summation from the asymptotic count of primes with primitive root 2. Hence on any unbounded sequence of candidates
```math
T\ge n^{2A/\log 2-1-o(1)},\qquad
\#\{p:p\mid T\}\ge(2A-\log 2-o(1))\frac{K}{\log K}.
```

The first exponent is about 0.0790. The second bound uses $p\le K$ for every factor of $T$. The finite inequalities are unconditional; the asymptotic estimates in this note use the quantitative Artin theorem under GRH. A dyadic lower bound of order $x/(\log x)^2$ alone would not give the positive coefficient used here. [Moree, Theorems 1–3 and §5(1)](https://arxiv.org/pdf/0707.3062)

## Several prescribed quadratic forms

Fix nonzero squarefree integers $D_1,\ldots,D_r$ whose classes are independent modulo rational squares. Thus no nonempty product is a rational square. Let $S$ be the product of those primes of $F$ which either divide $2D_1\cdots D_r$ or satisfy $(D_i/p)=1$ for every $i$. The parentheses denote Legendre symbols. The remaining primes of $F$ are nonresidues for at least one of the specified classes.

Let $U$ be the product of the primes of $T$ outside $S$. Unconditionally,
```math
U\ge \frac{F^2}{nS}.
```
Indeed $T/U$ divides $S$. This test uses the actual primes of order $p-1$ and the actual square classes. It is valid even when the classes were chosen using $n$.

For the asymptotic consequence, the classes are **fixed**. Outside the finitely many primes dividing $2D_1\cdots D_r$, every prime in $S$ satisfies $(2/p)=-1$ and $(D_i/p)=1$ for all $i$. The first sign follows from Euler's criterion for a primitive root. If the square class of 2 lies in the span of the specified classes, the signs are inconsistent, and $\log S=O_D(1)$. Otherwise the $r+1$ quadratic characters are independent. On the reduced residue classes modulo a common multiple of their conductors their joint sign map is onto: a proper image would be killed by a nontrivial product character, whereas a nonsquare rational class has a nonprincipal quadratic character. The prime number theorem for fixed arithmetic progressions therefore gives, unconditionally,
```math
\log S\le (2^{-(r+1)}+o_D(1))K .
```

In the independent-of-2 case, under Hooley's hypotheses,
```math
\log U\ge(2A-\log 2-2^{-(r+1)}-o_D(1))K.
```
If the span contains 2, omit $2^{-(r+1)}$. The coefficient is strictly positive for $r\ge4$, since $2A-\log 2>1/32$. The same strict positivity holds in every rank if the span contains 2.

Consequently, under these hypotheses, sufficiently large candidates cannot simultaneously be represented in the form
```math
n=\lvert x_i^2-D_i y_i^2\rvert\quad(1\le i\le r)
```
when either condition holds. A prime of $U$ would have valuation one in $n$ and be a nonresidue for some $D_i$. Divisibility of that norm by $p$ forces both $x_i$ and $y_i$ to vanish modulo $p$, giving a second factor of $p$. The same argument allows separate nonzero rational coordinates after clearing denominators: the valuation of a nonzero rational norm at an inert unramified prime is even.

For a single class $D=2$, every prime of $T$ has $(2/p)=-1$. In particular, if $mn=\lvert x^2-2y^2\rvert$ with positive integer $m$, then $T\mid m$ unconditionally. Under Hooley's hypotheses a large candidate therefore requires a multiplier at least $n^{0.079008\ldots-o(1)}$ to be such a norm.

**Remaining gap.** The original conjecture allows arbitrary odd $n$. The argument gives no representation of a hypothetical candidate as a norm in the necessary fixed fields. In particular the fields obtained by adjoining square roots of its own prime differences vary with $n$; applying the fixed-progression asymptotic to those fields would be unjustified.
