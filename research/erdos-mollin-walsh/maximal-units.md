# Fundamental units in the three maximal orders

**Partial theorem for Erdős #364.** Suppose three consecutive positive integers are powerful. Their even term must be the middle one, since an even powerful integer is a multiple of four. Write the center as $n$, and put

```math
n-1=a u^2,\quad n=b v^2,\quad n+1=c w^2
```

with $a,b,c$ squarefree. The three pair kernels $ab,ac,bc$ are distinct and greater than one. They are squarefree and their product is a square. For squarefree $d>1$ let $\eta_d>1$ generate the units modulo sign in the maximal order, let $\omega_d$ be its usual integral basis element, and write $\eta_d=z_d+v_d\omega_d$. Define $`E=\{d:d\mid v_d\}`$. This is the divisibility set studied by Reinhart. His condition (SC) concerns the single field with kernel $ac$. Both prime-discriminant versions of the proposed universal nondivisibility have known counterexamples. [Reinhart, Definition 1.4](https://arxiv.org/abs/2402.09827) and [Reinhart, Theorem 2.3](https://arxiv.org/abs/2410.21864)

If **each of the three observed units is fundamental among norm-one units of its integer Pell order**, then $ac\in E$, and at least one of $ab,bc$ also belongs to $E$. In fact all three belong to $E$ except for the following possible loss at one adjacent pair. Its kernel $d$ must satisfy all of

```math
d\equiv5\pmod8,\qquad 3\mid d,\qquad (d/3)\mid v_d,\qquad 3\nmid v_d.
```

In that case $\eta_d$ has norm one and half-integral rational part. The other kernel containing $3$ retains the entire $3$-adic valuation of the observed coefficient in its fundamental unit. The latter valuation conclusion holds whether or not the observed units are fundamental, as proved below.

## Transfer to the maximal order

In each field write $\gamma_d$ for the least norm-one unit greater than one in the maximal order, and $\epsilon_d$ for its counterpart in $\mathbb Z[\sqrt d]$. Thus $\gamma_d$ is $\eta_d$ or $\eta_d^2$. If $d\equiv2,3\pmod4$, the orders coincide. Otherwise $\mathbb Z[\sqrt d]=\mathbb Z+2\mathcal O_d$, and a unit in $\mathcal O_d$ belongs to this suborder exactly when its reduction modulo two is the scalar $1$. If $d\equiv1\pmod8$, the reduction is $\mathbb F_2\times\mathbb F_2$, with trivial unit group. If $d\equiv5\pmod8$, it is $\mathbb F_4$, with unit group of order three. These descriptions follow by reducing the polynomial of $(1+\sqrt d)/2$ modulo two. Consequently $\epsilon_d=\gamma_d^{j_d}$ with $j_d=1$ or $3$, and $j_d=3$ requires $d\equiv5\pmod8$.

The three observed units have respective rational and irrational coefficients $(2n-1,2uv)$, $(n,uw)$, $(2n+1,2vw)$. Here the irrational coefficient refers to $\sqrt d$. Since a powerful integer $a u^2$ with $a$ squarefree has $a\mid u$, each observed coefficient is divisible by its kernel. For an adjacent pair it is divisible by twice its kernel. Also $ac\equiv7\pmod8$ because $ac(uw)^2=n^2-1$ and $uw$ is odd. In that field both orders agree and reduction modulo four excludes norm minus one.

Suppose now that all three observed units are $\epsilon_d$. For an odd $p\mid d$ write $\eta_d=A+B\sqrt d$, with $A,B\in\mathbb Z[1/2]$. Its rational part is a $p$-adic unit. The irrational coefficient of $\eta_d^e$ is congruent to $eA^{e-1}B$ modulo $p$ by expansion. Multiplication by two between the $\sqrt d$ and $\omega_d$ bases preserves odd valuations. Thus every odd $p\mid d$ divides $v_d$, except possibly $p=3$ when $j_d=3$. For even $d$ the maximal order is $\mathbb Z[\sqrt d]$. If $\eta_d$ has norm minus one, squaring multiplies its irrational coefficient by twice its odd rational part. The extra factor of two present in the observed adjacent coefficient therefore gives $2\mid v_d$ as well. The case of norm one is immediate. Finally, if $b$ is even, both adjacent kernels are even. If $b$ is odd, one adjacent kernel is $3\bmod4$, because $ac\equiv3\pmod4$. Hence at most one adjacent kernel can lose a prime. If it loses three then norm minus one is impossible: reducing $A^2-dB^2=-1$ modulo three would make $-1$ a square. The maximal fundamental unit lies outside $\mathbb Z[\sqrt d]$ since $j_d=3$.

## The common-index calculation over half-integers

For an arbitrary $n$ divisible by four let $H_d$ be the exponent of $\gamma_d$ giving the observed unit. Then $\gcd(H_{ab},H_{bc})=1$ and no two of the three $H_d$ are divisible by three. The integral-argument case was treated in the [integer-order calculation](shared-indices.md); allowing half-integral arguments is essential to identify divisibility of the maximal fundamental units.

A positive norm-one unit $>1$ has half-integral rational part at least $3/2$. If $g\ge2$ divides both adjacent indices, the difference of the observed rational parts is $T_g(j)-T_g(h)=2$ with $j-h\ge1/2$ and $h\ge3/2$. Here $T_g$ is the Chebyshev polynomial. Its derivative is at least $g^2$ for real arguments greater than one. For $g\ge3$ this gives a difference greater than two. For $g=2$, the derivative $4h$ is at least six.

If three divides the outer and an adjacent index, the corresponding third roots have rational parts $h,j$, with $h$ integral since $ac\equiv7\pmod8$. Negating both arguments when necessary produces $T_3(j)-1=2(T_3(h)-1)$, $|j|\ge3/2$, $|h|\ge2$. The two arguments have the same sign. Write $2j+1=t r,\ 2h+1=t s$ with $t$ a signed integer and $r,s$ coprime positive integers. Both $s$ and $t$ are odd. Factoring $T_3(z)-1=(z-1)(2z+1)^2$ gives

```math
t(r^3-2s^3)=3(r^2-2s^2).
```

No odd prime divides both parenthesized integers: it would give a nonzero residue $r/s$ whose square and cube both equal two, which is impossible. When $r$ is even, both integers have exactly one factor of two. Hence $`r^3-2s^3\in\{\pm1,\pm2,\pm3,\pm6\}`$. The following PARI/GP 2.19.1 computation solves the eight Thue equations over all integers with unconditional initialization. For positive $r,s$ the only pairs are $(1,1),(2,1),(5,4)$. Oddness excludes $s=4$; the other two pairs give $t=3,1$ respectively, and then $h=1,0$. This proves the exclusion. [PARI's Thue documentation](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Polynomials_and_power_series.html#thueinit)

```gp
T = thueinit(x^3-2, 1);
for(i=1, 4, m=[1,2,3,6][i]; print(m, thue(T,m), -m, thue(T,-m)));
```

## The exact valuation at three

If $3$ occurs to odd exponent in one of the original three terms $N$, put $m=(v_3(N)-1)/2$. For its two kernels $d,e$ we have

```math
\max\{v_3(v_d),v_3(v_e)\}=m.
```

Indeed the two observed irrational coefficients each have valuation $m$ by coprimality. For each of the two fields $\gamma_d=\eta_d$, since three ramifies and rules out negative norm. Every power has irrational coefficient divisible $3$-adically by the original coefficient. If the exponent is coprime to three, expansion after dividing by that original coefficient gives precisely its original valuation. At least one of the two exponents is coprime to three by the preceding theorem.

One can also locate the possible excess in the other field exactly. Write $\gamma_d=A+B\sqrt d$ as above. For $3\mid H_d$,

```math
m=v_3(v_d)+v_3(H_d)+v_3\bigl(1+4(d/3)B^2\bigr).
```

The first cubing multiplies the irrational coefficient by $3A^2+dB^2=3+4dB^2$. Every subsequent cubing adds exactly one to its valuation, since the new coefficient is divisible by three. The remaining exponent is coprime to three and preserves the valuation. The last summand can be positive only for $d/3\equiv-1\pmod3$ and $3\nmid v_d$. Of the two kernels involved, exactly one has $d/3\equiv-1\pmod3$, since the other two original terms are respectively $1$ and $-1$ modulo three, and removing a square prime to three preserves this residue.

For instance $n=28$ has kernels $21$ and $87$ through its term $27$. At $21$ the maximal unit $(5+\sqrt{21})/2$ cubes to $55+12\sqrt{21}$, whereas $28+3\sqrt{87}$ is fundamental in its field (a smaller positive coefficient would have to be one or two, and neither $88$ nor $349$ is a square). This illustrates the transfer of the factor three even when the other terms fail powerfulness. The full conjecture still requires controlling which maximal units, or which larger powers, can arise together for all primes.
