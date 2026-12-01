# Classification of two-coordinate rational replacement formulas

Fix a positive integer $c$. The [rational-formula theorem](rational-replacements.md) forces one coordinate of any two-prime formula with infinitely many integral successes to equal $p+d$ for a fixed positive integer $d$. Substitution determines the other coordinate uniquely:

```math
Q(p)=\frac{(cp-1)(p+d)+1}{m},\qquad m=1+cd .
```

The terminal prefix is $R=cp-1$. The identity follows directly from $c(p+d)Q-R(p+d+Q)=1$. For large positive $p$ both outputs exceed $p$ and are distinct.

**Classification.** There exists an arithmetic progression with integral output on which the three polynomials $p,p+d,Q(p)$ are admissible for the one-variable Bateman–Horn conjecture precisely under the following conditions:

- $c$ is odd and $d$ is even.
- For every prime divisor $l$ of $m$, the number $d$ is a nonzero square modulo $l$.
- The two conditions $3\mid c$ and $d\equiv2\pmod3$ do not hold together.

Failure of any condition precludes arbitrarily large simultaneous prime values. Under these conditions the usual Bateman–Horn conjecture predicts infinitely many simultaneous prime values. Admissibility alone supplies no such infinitude theorem.

**Necessity.** At large prime inputs both $p$ and $p+d$ must be odd, forcing even $d$. Then $m$ is odd, and, when integral, the output $Q(p)$ has the parity of $c$ at odd inputs. For integrality, multiply its numerator by $d$, which is a unit modulo $m$. Reduction using $cd\equiv-1\pmod m$ gives

```math
d\big((cp-1)(p+d)+1\big)\equiv d-(p+d)^2\pmod m .
```

This proves the square condition, with nonzero residue since $(d,m)=1$. Finally if $3\mid c$ and $d\equiv2\pmod3$, requiring both linear forms to be units at 3 forces $p\equiv2\pmod3$. Then the quadratic numerator vanishes modulo 3 while $m$ is a unit.

**Sufficiency.** At each prime power $l^e$ exactly dividing $m$, lift a nonzero square root of $d$ to that power. There are two distinct signs modulo the odd prime $l$, so we may select a root different from $d$ modulo $l$. Using CRT, choose $a$ with $a+d$ equal to the selected roots modulo the prime powers. Both $a$ and $a+d$ are units at every divisor of $m$. Writing $p=a+mn$ now gives three integer-coefficient polynomials in $n$.

At $l\mid m$ the two linear forms are fixed units. If $N(p)=(cp-1)(p+d)+1$, then $N'(a)=2ca+cd-1\equiv2c(a+d)\pmod l$ is a unit. Consequently $Q(a+mn)=Q(a)+N'(a)n+cmn^2$ assumes nonzero residues there. At primes $l\nmid m$ choose $p$ directly. For $l\ge5$ the two linear numerators and $N$ have total degree at most four and none is identically zero modulo $l$. In particular when $l\mid c$ the quadratic becomes linear with coefficient $-1$. Thus there is an input avoiding all roots.

At 2 take any odd input. At 3 outside $m$, if $d=0\pmod3$, the choices $p=1,2$ are both allowed by the linear forms and the numerator becomes $c-p+1$, so one works. If $d=1\pmod3$ take $p=1$, giving $N=2c-1\pmod3$, which could vanish only if $3\mid m$. If $d=2\pmod3$ take $p=2$, giving $N=2c\pmod3$, nonzero by the last condition. This exhausts the local tests.

The numerator discriminant is $m^2-4c$, strictly between $(m-1)^2$ and $m^2$ for $d\ge2$. The quadratic is thus irreducible over the rationals even after the progression substitution. The other two forms are distinct linear polynomials. Local admissibility also rules out any common content prime for any individual polynomial.

## One choice of gap works locally at every odd residual numerator

Take $d=4$ and $m=4c+1$. The progression $p=mn-2$ gives the triple

```math
mn-2,\qquad mn+2,\qquad cmn^2-n-1 .
```

At every odd prime the input $n=0$ gives three unit residues. At 2 take $n=1$, using odd $c$. The discriminant of the last polynomial is $16c^2+4c+1$, strictly between $(4c)^2$ and $(4c+1)^2$. Thus a single fixed gap yields a classical Bateman–Horn-admissible construction for every odd $c$. Yet [the recurrence obstruction](recurrent-gaps.md) proves that this very gap cannot be iterated indefinitely from $c_0=1$. Choosing fresh primes in a progression separately for each $c$ gives no control over the specific terminal prime inherited from a previous step, or over whether $cp-1$ is an actual prefix. [Full infinitude question](README.md)
