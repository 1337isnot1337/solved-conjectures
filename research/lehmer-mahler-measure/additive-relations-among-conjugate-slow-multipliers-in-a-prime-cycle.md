# Additive relations among conjugate slow multipliers in a prime cycle

Let $`P`$ be the minimal polynomial of a nontorsion algebraic unit of degree $`d`$ and logarithmic Mahler measure $`H`$. Consider **all** roots of $`P`$ in $`\mathbb F_p`$, even if just one root was identified from a binary walk. Write $`M_W=\prod_{\ell\le W,\ \ell\ {\mathrm{prime}}}\ell`$. For bounded $`H`$, fixed $`0<\eta<1`$, and $`d`$ sufficiently large, every short relation at these roots satisfies

```math
 \sum_{i=1}^s c_i x_i=0,\quad W=\sum_i|c_i|\le(1-\eta)\ln d
 \quad\Longrightarrow\quad
 \sum_{i:\,x_i^{M_W}=z}c_i x_i=0\quad\text{for each }z.               \tag{1}
```

Here the $`c_i`$ are nonzero rational integers. The implication holds **at every prime** if $`d\le\exp(\sqrt{\ln\ln p})`$. At higher degrees it holds simultaneously outside a single small set of primes for the entire list of polynomials detected by slow binary walks, as quantified below.

For example, take $`K=\lfloor(1-\eta)\ln d\rfloor`$ and choose one root from each occupied coset of $`\{\zeta\in\mathbb F_p^\times:\zeta^{M_K}=1\}`$. All multiset sums of $`h=\lfloor K/2\rfloor`$ elements of this set are distinct. Indeed subtract two representations and cancel their common terms. Each surviving coefficient has absolute value at most $`2h<p`$, each occupied $`M_W`$-class contains at most one remaining element, and (1) forces every coefficient to vanish.

## Propagation by prime powers

Take nonzero algebraic integers $`u_1,\ldots,u_s`$ in a common number field $`L`$, and let $`h(u)`$ denote absolute logarithmic Weil height. Define $`Z_j=\sum_i c_i u_i^j`$, $`S=\sum_i h(u_i)`$, and $`R=1+(s-1)M_W`$. Then

```math
 Z_1=0,\qquad RS<\ln(1+1/W)
 \quad\Longrightarrow\quad
 \sum_{i:\,u_i^{M_W}=z}c_i u_i=0\quad\text{for each }z.              \tag{2}
```

Indeed for a prime $`\ell>W`$ and $`Z_b=0`$, reduction in $`O_L/\ell O_L`$ gives $`Z_{b\ell}\equiv Z_b^\ell=0`$, since $`c_i^\ell\equiv c_i\bmod\ell`$. If $`Z_{b\ell}\ne0`$, its absolute norm is at least $`\ell^{[L:\mathbb Q]}`$. On the other hand the triangle inequality at every embedding gives

```math
 \frac{\ln|N_{L/\mathbb Q}Z_{b\ell}|}{[L:\mathbb Q]}
 \le \ln W+b\ell S.
```

Thus $`Z_{b\ell}=0`$ whenever $`b\ell\le R`$. Each integer $`1+jM_W`$, $`0\le j<s`$, has only prime factors larger than $`W`$. Inducting along its prime factors gives $`Z_{1+jM_W}=0`$. Collecting by the distinct values of $`u_i^{M_W}`$ gives a Vandermonde system whose unknowns are the sums in (2). Its first as many rows as unknowns are invertible.

For conjugates of one unit take $`S=sH/d`$. The prime number theorem gives $`\ln M_W=(1+o(1))W`$, so $`W R sH/d=o(1)`$ uniformly for bounded $`H`$ and $`W\le(1-\eta)\ln d`$ as $`d\to\infty`$. This proves the native assertion of (1), including bounded $`W`$. For powers $`u_i=\alpha_i^{a_i}`$ of conjugates one can use the exact condition $`RH\sum_i|a_i|/d<\ln(1+1/W)`$. In particular all fixed-weight relations admit exponents of order $`d/H`$ with a sufficiently small constant depending only on the weight. A constant term can be treated as another input $`u_i=1`$. A nondegenerate zero sum, meaning no nonempty proper subsum vanishes, then forces all entries to lie in a single class. Actual roots of unity can occur in the quotients: for any prime $`\ell`$, multiply the relation $`1+\zeta_\ell+\cdots+\zeta_\ell^{\ell-1}=0`$ by an arbitrarily small positive-height unit, for instance a high-order radical of the golden ratio.

## The cost of passing to a prime

Fix $`P`$ and a form $`F(X_1,\ldots,X_s)=\sum_i c_i X_i^{a_i}`$ with integral exponents. Form the product $`D_F`$ of its **nonzero** values over all ordered $`s`$-tuples of conjugate roots, with repetitions and with the empty product one. These values are algebraic integers because the roots are units. The selected multiset is Galois invariant, so $`D_F`$ is a nonzero rational integer. Its size satisfies

```math
 \ln|D_F|\le d^s\ln W+d^{s-1}H\sum_i|a_i|.                            \tag{3}
```

In fact each conjugate occurs $`d^{s-1}`$ times in every argument. For either sign of the exponent the sum, over the conjugates, of the positive parts of the logarithms of their absolute values equals $`H`$, since the constant term of $`P`$ has absolute value one. The triangle inequality bounds the positive part of the logarithm of each nonzero evaluation by $`\ln W+\sum_i |a_i|\ln^+|\alpha_i^{\mathrm{sgn}(a_i)}|`$, proving (3).

Fix one prime of the splitting field above $`p`$. Every root of $`P\bmod p`$ lifts at that prime by reducing the complete monic factorization. If $`p\nmid D_F`$, every tuple of lifts of a modular zero of $`F`$ is an actual native zero. Apply (2) and reduce the class sums modulo the same prime. Native classes can merge, in which case their zero sums add. This proves (1) whenever the bound in (3) is below $`\ln p`$. For $`d\le\exp(\sqrt{\ln\ln p})`$ one has $`d^s\le(\ln p)^{1-\eta}`$ in (1); the remaining logarithmic factor fits strictly inside the norm margin. This argument requires no splitting or simplicity assumption on $`P\bmod p`$.

If distinct conjugates of $`P`$ have nontorsion quotient, **the entire set of residue roots** has distinct $`h`$-term multiset sums in the range of (1) and (3). Fix one lift of each distinct residue root. All native classes of these chosen lifts are singletons, so an equality after cancellation would force a nonzero integer coefficient times one native root to vanish. The condition on conjugates is equivalent to $`\mathbb Q(\alpha^m)=\mathbb Q(\alpha)`$ for every positive integer $`m`$: equality of two conjugate $`m`$th powers decreases the number of distinct conjugates, and a degree drop gives precisely such an equality. The same argument applies in the sieved range below.

## One list of slow binary multipliers

Fix $`C,\kappa>0`$, $`n=\lceil C\ln p\rceil`$, and set $`E_n(x)=-\ln\max_y\Pr(\sum_{j<n}\xi_jx^j=y)`$ for independent fair bits. At each sufficiently small fixed $`\delta>0`$, every $`x`$ of order at least $`\kappa n`$ with $`E_n(x)\le\delta n`$ is a root of a nontorsion unit polynomial of degree $`O_C(\delta n/\ln(2+1/\delta))`$ and logarithmic Mahler measure $`O_C(\delta)`$. On each dyad $`X<p\le2X`$ the number of candidate polynomials is at most $`X^{\gamma_C(\delta)+o(1)}`$, where $`\gamma_C(\delta)\ll_C\delta^2/\ln(2+1/\delta)`$. [Lifting from an observed atom](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom) and [counting the candidate polynomials](binary-growth-when-two-powers-hit-a-plane-curve.md#a-polynomial-horizon-outside-a-power-saving-set-of-primes).

Fix $`B>0`$. Outside at most $`X^{\gamma_C(\delta)+o(1)}`$ primes of the dyad, the following holds **for every candidate and all its residue roots simultaneously**. Every relation $`\sum_i c_i x_i^{a_i}=0`$ of weight $`W\le B\ln(2+n)`$ and $`|a_i|\le n^B`$ splits into zero sums on the classes of equal $`(x_i^{a_i})^{M_W}`$ whenever the exact height hypothesis of (2) holds. In particular (1) applies at every growing degree on this list, enlarging $`B`$ to one if necessary for the stated full range of weights.

To see this, remove the prime divisors of the integers in (3) for the candidate list and all the indicated forms. Per candidate the number of forms and the logarithm of each product are $`\exp(O_{B,C}((\ln\ln X)^2))=X^{o(1)}`$. Thus all powers and all ordered tuples for that candidate cost only $`X^{o(1)}`$ primes. The exponent for the whole sieve contains the cost of just one polynomial list regardless of the number of inputs.

For a fixed weight bound $`W_0`$ one can also take inputs from **different** slow multipliers. Let $`\epsilon>0`$. For a sufficiently small fixed $`\delta=\delta(C,\kappa,W_0,\epsilon)>0`$, outside $`O(X^\epsilon)`$ primes, any nondegenerate integer relation of weight $`W\le W_0`$ among eligible multipliers with some quotient of order not dividing $`M_W`$ forces at least one of them to have $`E_n(x)>\delta n`$. Indeed there are at most $`X^{W_0\gamma_C(\delta)+o(1)}`$ ordered lists of their labels. Form the same invariant product over the roots of the respective polynomials. Each product has logarithm polynomial in $`\ln X`$ at fixed $`W_0`$, and $`S\ll_C W_0\delta`$ gives (2) on choosing $`\delta`$ small. This implication gives exponential ordinary binary support at one of the listed multipliers. The multiset-sum conclusion in (1) concerns choices among different roots and alone gives no corresponding lower bound at any individually prescribed root.
