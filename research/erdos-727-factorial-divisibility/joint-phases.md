# Joint carry phases when the marked prime product is small

**Scope.** A joint distribution for finitely many marked prime factors, possibly at different shifts, in [Erdős problem 727](README.md). The bound is on the product of the primes and separately on each marked prime power. The product of the prime powers can exceed the counting interval.

## Statement

Fix a positive integer $`r`$, integers $`H_i\geq1`$, and constants $`0<a_i<b_i`$ satisfying

```math
\sum_{i=1}^r b_i\lt1,\qquad H_i b_i\lt1\quad(1\leq i\leq r).
```

Let $`\boldsymbol p`$ range over ordered tuples of distinct primes with $`p_i\in(X^{a_i},X^{b_i}]`$. Set $`P=\prod_i p_i`$, and assign an arbitrary residue class $`A(\boldsymbol p)\bmod P`$ to each tuple. In particular, one can prescribe $`p_i\mid n+j_i`$ with fixed and possibly different shifts, using the Chinese remainder theorem. Set $`\boldsymbol\theta(n,\boldsymbol p)=(\{n/p_i^h\})_{i,\ 2\leq h\leq H_i}`$, a vector on a torus, and let $`\mu`$ be normalized Lebesgue measure on that torus.

For any fixed continuous function $`g`$ on the torus, and uniformly over all choices of residue classes and tuple weights $`w_X`$ of modulus at most one, one has

```math
\frac{1}{X}\sum_{\boldsymbol p} w_X(\boldsymbol p)
 \sum_{\substack{X\leq n<2X\\ n\equiv A(\boldsymbol p)\bmod P}}
 g(\boldsymbol\theta(n,\boldsymbol p))
=\left(\int g\,d\mu\right)\sum_{\boldsymbol p}\frac{w_X(\boldsymbol p)}{P}+o(1).
```

The same holds for a fixed rectangle indicator. With all weights one, the last sum tends to $`\prod_i\log(b_i/a_i)`$ by Mertens' theorem. The restriction to distinct primes changes this limit by $`o(1)`$ since all primes tend to infinity as a positive power of $`X`$.

## Reduction to a real-variable spacing bound

Fix a nonzero integral character $`\boldsymbol c=(c_{i,h})`$. Write $`e(t)=e^{2\pi i t}`$ and $`\Vert t\Vert`$ for distance to the nearest integer. The sum over $`n`$ on its residue class is a geometric sum of length $`X/P+O(1)`$ with phase increment

```math
\Theta(\boldsymbol p)=P\sum_{i,h}\frac{c_{i,h}}{p_i^h}.
```

Its modulus is at most the lesser of its length and $`1/(2\Vert\Theta\Vert)`$, with the latter bound interpreted as infinite if the distance is zero. The initial phase depends on the residue class and has modulus one. Choose $`\eta>0`$ so that throughout the windows $`p_i\geq X^{2\eta}`$, $`p_i^{H_i}\leq X^{1-2\eta}`$, and $`P\leq X^{1-2\eta}`$.

Choose an index with a nonzero mark and write its prime as $`q`$. Fix the other primes, put $`R=P/q`$, and consider a dyadic interval $`Q<q\leq2Q`$ with at least one allowable prime. Then $`Q\geq X^\eta`$ for large $`X`$. We count exceptional integers $`q`$ in the whole interval, which bounds the number of exceptional primes. With $`b_h`$ the marks at the chosen index and $`h_0`$ the first index with $`b_{h_0}\ne0`$, the increment has the form

```math
F(q)=\alpha q+R\sum_{h\geq h_0} b_h q^{1-h},\qquad
B=\frac{R|b_{h_0}|}{Q^{h_0-1}}.
```

For allowable $`q`$, set $`L=X/(Rq)`$. We have $`L\geq X^{2\eta}`$ and $`LB\gg X/Q^{h_0}\geq X^{2\eta}`$, since $`Q^{h_0}\leq X^{1-2\eta}`$. We will show that all but $`O(QX^{-c})`$ integers $`q`$ have $`L\Vert F(q)\Vert\gg X^c`$ whenever they are allowable. Here and below $`c>0`$ may depend on the character and the margins.

## Many oscillations in the reciprocal term

Suppose $`B>Q^{1/4}`$. Put $`\delta=X^{-\eta/4}`$. For each positive integer $`m\leq X^{\eta/8}`$ apply [Ford–Konyagin, Lemma 3.2](https://doi.org/10.1090/tran/8183) to $`mF(q)`$ over the integers. With their parameter $`A=Q^{1/4}`$, the leading reciprocal coefficient $`mR b_{h_0}`$ has modulus greater than $`Q^{h_0-1}A`$ and every ratio of higher coefficients to it is bounded independently of $`X`$. The derivative order in that lemma is bounded independently of $`X`$ since $`Q\geq X^\eta`$, $`R\leq X`$, and $`m\leq X^{\eta/8}`$. Their estimate gives $`\sum_{Q<q\leq2Q} e(mF(q))=O(QX^{-c})`$ uniformly in this range.

For $`M=\lfloor X^{\eta/8}\rfloor`$, the Fejér kernel $`M^{-1}|\sum_{s=0}^{M-1}e(st)|^2`$ is bounded below by an absolute constant times $`M`$ for $`\Vert t\Vert\leq\delta`$. Its Fourier coefficients have modulus at most one and vanish at frequencies of magnitude at least $`M`$. Summing the kernel and dividing by $`M`$ bounds the number of exceptional integers by $`O(Q/M+QX^{-c})`$. For other integers, $`L\Vert F(q)\Vert\geq L\delta\geq X^{7\eta/4}`$ on the allowable part of the interval.

## Few oscillations in the reciprocal term

Suppose $`B\leq Q^{1/4}`$. By Dirichlet approximation write $`\alpha=a/s+\zeta`$ with $`1\leq s\leq Q^{1/2}`$ and $`|\zeta|\ll (s Q^{1/2})^{-1}`$. On each class of $`q\bmod s`$ the rational linear term is constant modulo one. Put $`u=q/Q`$, $`\rho=\max(Q|\zeta|,B)`$. The remaining term is $`\rho\Phi(u)`$, where

```math
\Phi(u)=t_0 u+\sum_{h\geq h_0} t_h u^{1-h}.
```

The coefficients are uniformly bounded, and at least one of $`|t_0|,|t_{h_0}|`$ is one. In this range $`s(\rho+1)\ll Q^{3/4}`$.

We use the following elementary fact on $`[1,2]`$. The set where the modulus of a polynomial of degree at most a fixed $`d\geq1`$ is at most $`v`$ has measure $`O_d(v^{1/d})`$ if at least one coefficient has modulus at least one. The set has a bounded number of components, by counting roots of the two equations at the boundary of the sublevel set. For the measure bound, if the set has measure $`m_0>0`$, one can select $`d+1`$ points in it separated by $`m_0/(2d+2)`$. Lagrange interpolation bounds every coefficient by $`O_d(v/m_0^d)`$. We apply the same bound to rational functions after multiplication by a bounded positive power of $`u`$.

Set $`\delta=X^{-\eta/4}\min(1,\rho)`$. If $`\rho\leq1`$, then, in each residue class, only a bounded number of integer levels can occur. After dividing by $`\rho`$, the sublevel fact shows that the set in $`u`$ within $`\delta`$ of those levels has measure $`O(X^{-c})`$ and a bounded number of components. Multiplying the rational function by $`u^{\max H_i}`$ leaves its normalized nonconstant coefficients at distinct degrees, also distinct from the coefficient arising from a constant level. Counting points with spacing $`s/Q`$ in these components gives $`O(QX^{-c}+s)`$ integers after summing the residue classes.

If $`\rho>1`$, put $`\tau=X^{-\eta/8}`$. The derivative $`\Phi'`$ obeys the same sublevel bound after clearing a power of $`u`$. Its low-derivative set $`|\Phi'|\leq\tau`$ therefore contributes $`O(QX^{-c}+s)`$ integers. On each remaining interval $`\Phi'`$ has constant sign and modulus above $`\tau`$. At most $`O(\rho+1)`$ integer levels occur, with an interval of length $`O(\delta/(\rho\tau))`$ for each. The total length is $`O(\delta/\tau)`$ and the total lattice count is $`O(Q\delta/\tau+s(\rho+1))=O(QX^{-c})`$. For all nonexceptional allowable integers in either subcase, $`L\Vert F(q)\Vert\geq L\delta\gg X^{7\eta/4}`$ since $`L\rho\geq LB`$.

## Summing and interpreting the bound

In every dyadic box, and for every choice of the primes other than $`q`$, the exceptional integers contribute $`O(X^{-c}/R)`$ to the sum of $`1/P`$, since there are $`O(QX^{-c})`$ of them and $`q>Q`$. This sums to $`O(X^{-c})`$ in a box, since the reciprocal sums for the other variables in their dyadic intervals are bounded even over all integers. There are $`O((\log X)^r)`$ boxes. On other tuples the geometric sum divided by $`X`$ is $`O(X^{-c}/P)`$. The total contribution of the nonzero character is therefore $`o(1)`$ with absolute values over tuples, and the result is uniform in the weights.

For the constant character the passage from $`X/P+O(1)`$ costs $`o(X)`$ before normalization, since $`P\leq X^{1-2\eta}`$ and $`\sum 1/P=O(1)`$. Trigonometric approximation now proves the stated limit for continuous tests and by upper and lower approximation for rectangles.

For example, suppose each window lies strictly between $`1/(H_i+1)`$ and $`1/H_i`$ and mark the event $`p_i\mid n+j_i`$. The normalized contribution of tuples with some $`p_i^2\mid n+j_i`$ is $`o(1)`$, since an extra lift changes $`P`$ to $`p_iP`$ in the count and the same tuple-count error applies. On the remaining tuples, there is the one units carry and no carry above $`H_i`$. The probability in the limiting phase measure that all marked primes are obstructions is $`\prod_i2^{1-H_i}`$. In particular, this gives the joint second moment for arbitrary fixed windows strictly below the square-root threshold, beyond the range of directly counting residues modulo the product of the prime powers.

The major remaining range involves marked prime products comparable to or above $`X`$. Across several shifts this happens even with a few marked primes. Then the residue class can contain a single candidate in $`[X,2X)`$ and the above geometric-sum argument has no averaging on that class. Proving the conjecture still requires a lower bound for the joint success event that takes those products into account.
