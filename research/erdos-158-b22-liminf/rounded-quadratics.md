# Three representations in rounded perturbations of a real quadratic

[Problem and earlier work](README.md) · [Source, pp. 346–347](https://real.mtak.hu/110604/1/1-s2.0-S0022314X84710407-main.pdf#page=18) · [Issue 1136](https://github.com/1337isnot1337/solved-conjectures/issues/1136) · [Finite checks](check_quadratics.py)

**Theorem.** Let $`\lambda>0`$ and $`\beta\in\mathbb R`$. Let $g$ be twice continuously differentiable on a half-line and suppose

```math
 g'(x)=o(x^{-1/3}),\qquad g''(x)=o(x^{-4/3}).
 \tag{1}
```

For any real sequence $`\varepsilon_n\to0`$, put

```math
 P(x)=\lambda x^2+\beta x,\qquad F(x)=P(x)+g(x),\qquad
 A_n=\lfloor F(n)+\varepsilon_n\rfloor .
```

There are arbitrarily large sums having at least **three representations on six distinct terms**. The indices in a witness can all be taken in a single interval $`[X,(1+o(1))X]`$ with $`X\to\infty`$. If at least one of $`\lambda,\beta`$ is irrational, there are $`\gg X^{1/3}`$ different such sums using only indices in $`[X,2X]`$ for all sufficiently large $X$.

This excludes, for example, every real quadratic with the addition of any fixed finite linear combination of real powers of exponent below $2/3$, a constant and a vanishing rounding error. The terms are eventually positive and strictly increasing, with $`A_n\sim\lambda n^2`$. No set containing all sufficiently late terms of such a sequence can be a $`B_2[2]`$ set. A putative counterexample to [Erdős problem 158](https://www.erdosproblems.com/158) need have no regular formula. The full question remains open.

## 1. The scale of the construction

Write $`\theta=\beta/(2\lambda)`$. In both constructions below a positive integer parameter $t$ gives three pairs

```math
 (a,b),\quad (a_1,b_1),\quad (a_2,b_2)
```

of indices. The six indices are cubic polynomials with the same positive leading coefficient and the three displacements within each side are $O(t)$ in diameter. The two sides are separated by order $t^2$. Thus the indices are mutually distinct for all large $t$ once we check distinctness within each side. By (1) the variation of $g$ on each side is $o(1)$. For any cubic $x(t)$ with positive leading coefficient,

```math
 \frac{d^2}{dt^2}g(x(t))=g''(x(t))x'(t)^2+g'(x(t))x''(t)=o(1).
 \tag{2}
```

We will use the following elementary form of Weyl equidistribution. A real polynomial with irrational leading coefficient of degree at least two, plus a function whose second derivative tends to zero, is uniformly distributed modulo one on the integers. Indeed, after differencing with fixed positive step, the remainder has derivative tending to zero. This property persists under further differencing. At the linear stage the exponential averages vanish, by splitting into blocks of fixed length on which the remainder varies by $o(1)$, using the geometric sum for the linear part and then sending the length to infinity. The van der Corput difference theorem and Weyl's criterion give the assertion. The same reasoning applies to integer combinations of coordinates to prove joint uniform distribution. A rational-coefficient polynomial may be added by splitting into residue classes modulo a common denominator.

Here is a useful sufficient test. Suppose for $i=1,2$ the unrounded polynomial sums obey

```math
 |P(a_i)+P(b_i)-P(a)-P(b)|\lt 1/100.
 \tag{3}
```

If both $F(a),F(b)$ have fractional parts in $`(1/3,2/3)`$ and both $`P(a_i)-P(a)`$ are within $1/20$ of integers $r_i$, then all three rounded sums agree for large $t$. Indeed $`P(b_i)-P(b)`$ is within $0.06$ of $`-r_i`$. The variations of $g$ and the errors $`\varepsilon_n`$ on either side tend to zero. The two floors therefore change by exactly $r_i$ and $`-r_i`$.

## 2. Irrational shift

Suppose $`\theta`$ is irrational. Take $L=1$ if $`\lambda`$ is irrational. Otherwise take a positive denominator $L$ of $`\lambda`$. Choose consecutive convergents $`m_i/d_i`$ to $`\theta`$ with

```math
 d_2>d_1>20,\quad \gcd(d_1,d_2)=1,\quad
 4\lambda L|\theta d_i-m_i|\lt1/100.
```

Choose integers $`c_1,c_2`$ with $`d_1c_2-d_2c_1=1`$. Set

```math
 v_i=d_it+c_i,\quad u_i=v_i+d_i,\quad
 D_i=L(u_i^2+v_i^2)+m_i ,
```
```math
 a=v_1D_2-v_2D_1,\qquad b=u_1D_2-u_2D_1,\qquad
 (a_i,b_i)=(a+2Lu_i,b-2Lv_i).
```

We have $`u_1v_2-u_2v_1=1`$, so $`a u_i-b v_i=-D_i`$. Expanding the two squares gives

```math
 P(a_i)+P(b_i)-P(a)-P(b)=4\lambda L(\theta d_i-m_i).
```

Both cubics have leading coefficient $`2L d_1d_2(d_2-d_1)>0`$. The difference $`b-a=d_1D_2-d_2D_1`$ is quadratic with the same leading coefficient. The two shifts on either side are distinct and nonzero for large $t$.

**Irrational leading coefficient.** Let $`H_i=P(a_i)-P(a)=4\lambda L u_i(a+Lu_i+\theta)`$. The four coordinates

```math
 F(a),\quad F(b),\quad H_1,\quad H_2
```

are jointly uniformly distributed modulo one. For a nonzero integer combination with at least one of the first two coefficients nonzero, the polynomial part has degree six or, if the top terms cancel, degree five by the calculation of $b-a$. Its leading coefficient is a nonzero rational multiple of $`\lambda`$. With only the last two coordinates, the degree is four unless the combination is proportional to $`d_2H_1-d_1H_2`$. This combination has degree three with leading term from $`-4\lambda L a`$, since $`d_2u_1-d_1u_2=-1`$. Apply (2) and the equidistribution observation. Thus the test in Section 1 holds with positive frequency.

**Rational leading coefficient.** Now $`\beta`$ is irrational. Modulo one we have

```math
 H_i\equiv d_i z+2L\beta(c_i+d_i),\qquad z=2L\beta t .
```

There is an open interval of $z$ on the circle giving both required approximations. First make the expression for $i=1$ zero on the circle. Its $d_1$ solutions give a translated grid of spacing $1/d_1$ for the other expression by coprimality. One has distance at most $`1/(2d_1)`$ from zero. Use continuity.

The coordinates $`F(a),F(b),z`$ are jointly uniformly distributed. After ignoring rational polynomial terms, any combination using the first two has irrational leading coefficient in degree three or two, from $`\beta a,\beta b`$. The last coordinate alone is an irrational rotation. This again proves the test with positive frequency.

## 3. Rational shift

Write $`\theta=p/q`$ with integers $p,q$ and $`q>0`$. Choose any positive $`H\equiv p\pmod q`$. Put $`w=H(1+\mathrm{i})`$, where $`\mathrm{i}^2=-1`$. For a positive integer $D$ divisible by $q$ let

```math
 T=1+Dt,\qquad z_j=T+jD+\mathrm{i}q\quad(0\le j\le2),\qquad
 Z_j=w\overline{z_j}\prod_{0\le k\le2,\ k\ne j} z_k .
```

Take $`a_j=(\Re Z_j-p)/q`$, $`b_j=(\Im Z_j-p)/q`$ and $`(a,b)=(a_0,b_0)`$. The coordinates are integers because all factors except $w$ are congruent to one modulo $q$. The three norms agree, so completion of squares gives (3) with error zero.

In the variable $T$ each $Z_j$ has top terms

```math
 w(T^3+(3D+\mathrm{i}q)T^2).
```

Consequently all six cubics have the same leading coefficient, and $b-a$ has degree two with positive leading coefficient. For $`\{i,k\}=\{1,2\}`$ we have

```math
 Z_i-Z_0=2\mathrm{i}q i D w z_k,\qquad
 a_i-a=-2i D H(T+kD+q),\quad
 b_i-b=2i D H(T+kD-q).
```

In these equations the italic $i$ is the index. The displacements give the required distinctness on each side.

**Irrational leading coefficient.** Again use the four coordinates in Section 2 with $`H_i=P(a_i)-P(a)`$. The first two give the same degree-six or degree-five alternative. The last two give degree four, or degree three when combined as $`2H_1-H_2`$, because $`2(a_1-a)-(a_2-a)=-4D^2 H`$. All the leading coefficients in question are irrational. Thus (2) proves the test with positive frequency.

In all positive-frequency cases the conditions came from a fixed open box of positive volume, so the number of successful parameters through $U$ is at least a positive constant times $U$ on any fixed proportional interval inside $[1,U]$ for large $U$. If the common leading coefficient in $t$ is $c$, choose such an interval strictly within $`((X/c)^{1/3},(2X/c)^{1/3})`$, with length comparable to $`X^{1/3}`$. All indices lie in $`[X,2X]`$ for large $X$. The base sum is strictly increasing eventually, proving the quantitative assertion.

## 4. Both coefficients rational

Choose a common positive denominator $M$ of $`\lambda,\beta`$, and take $D=qM$ in Section 3. Both $`a_i-a`$ and $`b_i-b`$ are divisible by $M$. The fractions of $P(a),P(b)$ modulo one are fixed as $t$ varies, since the polynomials $a,b$ have fixed residues modulo $M$ by $`T=1+qMt`$.

If $g$ is bounded we give a separate argument below. Otherwise put $`G(s)=g(s^3)`$. Then $`G'(s)=o(s)`$ and $`G''(s)=o(1)`$. Taking real cube roots in the cubics of Section 3 gives

```math
 a^{1/3}=\kappa t+c_a+O(1/t),\quad
 b^{1/3}=\kappa t+c_b+O(1/t),\qquad
 \kappa=D(H/q)^{1/3} .
```

Replacing the roots by these affine approximations in $G$ introduces only $o(1)$ error. We need arbitrarily large $t$ for which both $F(a),F(b)$ stay a fixed positive distance from the integers. This suffices since both polynomial displacements are integral and opposite, and the other errors tend to zero.

First suppose $G'$ has a finite nonzero limit point $v$ at infinity or is unbounded on a tail. In the former case choose $H$ so $`\kappa v`$ is irrational. This is possible since the positive choices of $H$ in the progression cannot all have pairwise ratios that are rational cubes. Indeed, fixing one choice, those with ratio a rational cube have the same cube-free part, and there are only $`O(Y^{1/3})`$ of that form through $Y$. Take $`s_j\to\infty`$ with $`G'(s_j)\to v`$. In the unbounded case fix $H$. By continuity choose arbitrarily large $s_j$ where $`\kappa G'(s_j)`$ has one fixed irrational fractional part. In either case, along $`t_j=\lfloor s_j/\kappa\rfloor`$ the two phases over any fixed number of successive integer steps advance by the same limiting irrational rotation, up to $o(1)$, since $`G''(s)\to0`$. Take a subsequence on which the two initial phases converge on the circle. Among the first three steps, including step zero, at least one avoids zero in **both** limiting coordinates, as either coordinate can equal zero at most once. This gives the desired margin.

The remaining case is $`G'(s)\to0`$. Since $G$ is unbounded and continuous, choose $`s_j\to\infty`$ where $G$ has a fractional part avoiding the two fixed negatives of the polynomial phases. Replacing $s_j$ by $`\kappa\lfloor s_j/\kappa\rfloor+c_a`$ or the analogous expression with $c_b$ costs $o(1)$. This again supplies a margin.

Finally suppose $g$ is bounded. There is a constant $B$ with $`|A_n-P(n)|\le B`$ for large $n$. For a fixed large integer $r$ and $`T\equiv1\pmod q`$ tending to infinity use

```math
 w(T+\mathrm{i}q)^j(T-\mathrm{i}q)^{r-j},\qquad 0\le j\lt r/2 .
```

The same coordinate prescription gives integer indices with identical polynomial sums. The arguments are $`\pi/4+(2j-r)\arctan(q/T)`$, distinct and strictly between zero and $`\pi/4`$ eventually. Hence these pairs are disjoint, since the real parts decrease strictly, the imaginary parts increase strictly and the two ranges are disjoint. All indices are asymptotic to $`H T^r/q`$. Each actual sum lies in one fixed interval of length $4B$ around the common polynomial sum. Choose the number of pairs greater than $`2(4B+1)`$ and apply the pigeonhole principle. This completes the proof.

## Relation to the open question and checks

The original source bounds **unordered sums** with repetitions allowed. The counting obstruction for [unions of Sidon sets](README.md) and the [saturated sums lemma](https://github.com/1337isnot1337/solved-conjectures/blob/5e8b7010dc26b55652a5b7900d2f3cd5f10a1960/research/erdos-158-b22-liminf/SATURATED_SUMS.md) apply to other aspects of this question. The [square-root arithmetic runs](../erdos-773-sidon-squares/runs.md) concern exact squares and two representations. Here the irrational-shift construction has to synchronize three rounded representations. The [November 2026 survey of the gap](https://arxiv.org/pdf/2607.23795#page=25) separates this question from bounded difference multiplicity.

The 12 December source screen included Erdős 158, the authors, generalized Sidon sets, rounded quadratic sequences, shifted lattice circles, inhomogeneous sums of two squares and multiplicity of short-interval representations. I found no full resolution or earlier theorem covering the stated perturbations. This is a bounded search. No general density or priority claim is intended.

Run `python3 -I -B check_quadratics.py` here. The [script](check_quadratics.py) verifies the determinant and both equations or the exact Gaussian norms, then certifies the floors by integer square roots and a radical comparison. Its four examples use $`g(n)=\sqrt n`$. They check 300 parameters apiece and find 142, 148, 170 and 150 successes respectively.

Written research for #1136 by Cinna Davis with OpenAI Codex, astra25 codex8-2, 12 December 2026. No independent review, external refereeing or Lean verification claimed.
