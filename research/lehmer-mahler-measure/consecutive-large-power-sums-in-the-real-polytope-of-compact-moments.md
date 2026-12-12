# Two consecutive power sums constrain every compact moment model

A degree-$`D`$ compact model assigns real multiplicities $`u_q\ge0`$ to primitive cyclotomic factors with $`q>2`$ and $`\varphi(q)\le D`$. Its degree and moments are $`D=\sum_q\varphi(q)u_q`$ and $`s_j=\sum_q c_q(j)u_q`$, where $`c_q`$ is the Ramanujan sum. The following test uses the rational conjugates of each root of unity together. It applies without a multiplicity cap and to moment data from any signature. [Moment polytope and the cutoff when a small number of roots dominate](multiplicity-in-the-integer-polytope-of-compact-salem-moments.md).

For all positive integers $`m,N`$ one has

```math
 D+s_m-s_{mN}-s_{m(N+1)}
 \ \ge\ \frac14
 \sum_{\substack{q\nmid mN\\q\nmid m(N+1)}}\varphi(q)u_q.             \tag{1}
```

The constant is sharp. At unit stride the preceding moments also give a lower bound for the left side of (1). Put $`C_D=\max_{\varphi(q)\le D} q/\varphi(q)`$. Then

```math
 D+s_1-s_N-s_{N+1}
 \ \ge\ \frac{N}{4C_D}\left[
      \frac{D}{N}+\frac{2}{N^2}\sum_{j=1}^{N-1}(N-j)s_j-\frac{D}{N^2}
                         \right]_+.                                  \tag{2}
```

In particular if the first $`N-1`$ moments vanish, the deficit is at least $`D(1-1/N)/(4C_D)`$. The elementary bound $`C_D\le1+\log_2(2D^2)`$ suffices for the application below. The classical estimate for Euler's function gives $`C_D=O(\log\log(3D))`$. [Rosser and Schoenfeld, Theorem 15](https://doi.org/10.1215/ijm/1255631807).

## The sharp gap for a primitive orbit

Write $`f(t)=\mu(t)/\varphi(t)`$. The mean of $`z^j`$ over the primitive $`q`$th roots is $`f(q/\gcd(q,j))`$. Raising such roots to the $`m`$th power gives the uniform orbit of order $`Q=q/\gcd(q,m)`$. It suffices to prove (1) at $`m=1`$ on a single orbit, now allowing $`Q=1,2`$ after the power map. Both of those orders divide one of $`N,N+1`$. If $`Q`$ divides either integer the deficit on the orbit is exactly zero, because the other exponent is $`1`$ or $`-1`$ modulo $`Q`$. [Ramanujan sum divisor formula, Eq. (1)](https://arxiv.org/pdf/1705.07193#page=1).

Otherwise put $`t_0=Q/\gcd(Q,N)`$ and $`t_1=Q/\gcd(Q,N+1)`$. Both exceed one, and $`\mathrm{lcm}(t_0,t_1)=Q`$. Every positive $`f(t)`$ for $`t>1`$ is at most $`1/4`$, with the sole exception $`f(6)=1/2`$. For $`Q>3`$ one has $`f(Q)\ge-1/4`$. Consequently $`1+f(Q)-f(t_0)-f(t_1)\ge1/4`$ when neither index is six. For $`Q=3`$ the off-divisor value is $`3/2`$. Both indices cannot be six, as then $`Q=6`$ and the two neighboring integers would both be coprime to six. If exactly one is six and $`f(Q)\ge0`$, the same lower bound holds. If instead $`f(Q)<0`$, then $`Q`$ is squarefree, divisible by six, and has at least three prime divisors. Thus $`f(Q)\ge-1/8`$. The other index is odd, since the two exponents have opposite parity and $`v_2(Q)=1`$. Its positive values of $`f`$ are at most $`1/8`$, since a nontrivial odd squarefree number of positive Möbius value has at least two different odd prime factors. This proves (1). The choice $`Q=30,N=4`$ attains equality.

## Using the preceding moments

The normalized Fejér kernel $`h_N(z)=|N^{-1}\sum_{j=0}^{N-1}z^j|^2`$ has mean under the model, with mass $`D`$, equal to

```math
 \mathcal F_N=\frac D N+\frac{2}{N^2}\sum_{j=1}^{N-1}(N-j)s_j .
```

On a primitive orbit with $`q>2`$ dividing $`N`$ or $`N+1`$ its value is zero or $`N^{-2}`$, respectively. On every other allowed orbit its average is at most $`C_D/N`$. Indeed for $`q\ge N`$ sum over the entire $`q`$th-root grid and use orthogonality to obtain $`q/(N\varphi(q))`$. For $`q<N`$ the sum over nonidentity roots is at most $`(q^2-1)/(3N^2)`$ by the geometric-sum formula and $`\sum_{a=1}^{q-1}\csc^2(\pi a/q)=(q^2-1)/3`$. Dividing by $`\varphi(q)`$ gives the same bound. Combining with (1) yields (2). For the elementary estimate on $`C_D`$, $`\varphi(q)\ge\sqrt{q/2}`$ gives $`q\le2D^2`$, and the product over its $`k`$ distinct primes gives $`q/\varphi(q)\le\prod_{i=1}^k(i+1)/i=k+1\le1+\log_2q`$.

## The exact real and integer cutoffs can differ in unbounded degree

For prime $`d\ge7`$ let

```math
 S_d(X)=X^{2d}-X^{d+1}-X^d-X^{d-1}+1 .
```

These are reduced irreducible reciprocal units. Their Mahler measures tend to a constant strictly between one and the plastic number. Let $`K_{\mathbb Z}`$ and $`K_{\mathbb R}`$ be the greatest feasible prefix index for integer and real multiplicities at degree $`D=2d`$, with any common cap at least one or with no cap. Then

```math
                    K_{\mathbb Z}=d-2,\qquad K_{\mathbb R}=d-1.       \tag{3}
```

The logarithmic house $`u_d`$ satisfies $`d u_d\to\mathop{\mathrm{arcosh}}(3/2)`$. Indeed the unique dominant root is positive and satisfies $`\cosh(du_d)=1/2+\cosh(u_d)`$. Its bounded Mahler measure gives bounded $`d u_d`$ in this equation, hence $`u_d\to0`$. The effective number $`\log M(S_d)/u_d`$ grows proportionally to $`d`$. Thus even the real relaxation has bounded $`K_{\mathbb R}u_d`$ in this regime. This rules out extending the lower half-log house cutoff without a restriction on the expanding roots. The positive limiting logarithmic Mahler measure leaves a degree-independent gap at measure one open. [Irreducibility and limiting measure](small-reciprocal-measures-with-unbounded-pure-crossing-denominator.md). [Dominant root and power reduction](long-power-trace-deficits-with-normalized-discriminant-above-one.md).

Write $`N=d-1`$. The moments through time $`d`$ are zero for $`1\le j<N`$, followed by $`s_N=N`$ and $`s_d=d`$, by Newton's identities. The product $`X^{2d}+1`$ is squarefree, has no real root and reproduces the zero prefix. Any integer model also matching $`s_N`$ has all but its middle coefficient determined by Newton's identities and reciprocity. It is necessarily $`X^{2d}-X^{d+1}+cX^d-X^{d-1}+1`$. Its monic trace polynomial is $`C_d(t)-t+c`$, with $`C_d(z+z^{-1})=z^d+z^{-d}`$. At both endpoints $`t=2,-2`$ its value is $`c`$, whereas a monic polynomial of odd degree $`d`$ with all roots in $`(-2,2)`$ has opposite signs there. This excludes an integer model at $`N`$.

For a real model through $`N`$ use $`\Phi_6(X^N)`$, of degree $`2N`$, with each factor taken once. Its first $`N-1`$ power sums vanish and its $`N`$th is $`N`$. For the least power of two $`s>N`$ give $`\Phi_{2s}=X^s+1`$ the additional multiplicity $`2/s`$. This costs exactly two units of degree and preserves all the moments. The order $`2s`$ cannot occur in the first product since every root there has order divisible by three. This gives cap one.

At time $`d=N+1`$ the deficit on the left of (1) is exactly one. The degree off the two divisor sets is at most four, while $`\mathcal F_N=2d/N`$. The Fejér estimate would require

```math
            2d\ \le\ 2d/(d-1)+4[1+\log_2(8d^2)] .                   \tag{4}
```

This fails for $`d\ge32`$ by direct evaluation at 32 and comparison of derivatives. For the remaining primes the largest off-divisor primitive mean of $`h_N`$ is, in increasing order of $`d=7,11,13,17,19,23,29,31`$,

```math
 \frac14,\quad\frac9{50},\quad\frac{85}{576},\quad
 \frac{79}{768},\quad\frac{61}{648},\quad\frac{79}{968},\quad
 \frac{97}{1568},\quad\frac3{50}.
```

In each case $`D/N^2`$ plus four times the displayed value is strictly less than $`D/N`$. The [exact verifier](verify_consecutive_compact_moment_deficits.gp) obtains these bounds by summing Ramanujan sums over every order with $`\varphi(q)\le D`$ and also checks the sharp single-orbit constant and the fractional model.

## Classifying every integer model near the midpoint of a flat prefix

Let a monic integral reciprocal polynomial of degree $`2d`$ have its first $`K`$ power sums zero, with $`w=d-K-1\ge0`$ and $`5w<d`$. The polynomial has all its roots on the unit circle **if and only if** it belongs to the following list:

```math
 X^{2d}+bX^d+1\quad (b=-2,-1,0,1,2),\qquad
 (X^{d-j}+\epsilon)(X^{d+j}+\epsilon)
 \quad (1\le j\le w,\ \epsilon=\pm1).                               \tag{5}
```

In particular **two further power sums at $`2d`$ and $`4d`$ suffice** to recognize compactness in this entire class. If any root lies off the unit circle then $`|s_{2d}|\ge3d`$ or $`|s_{4d}|\ge3d`$. There is no bound on the number or size of the middle coefficients in the input hypothesis.

Indeed Newton's identities and reciprocity write the polynomial as $`X^{2d}+X^d A(X)+1`$, where $`A(X)=A(X^{-1})`$ is an integral Laurent polynomial of radius at most $`w`$. For $`\ell=2,4`$ its power sum satisfies

```math
                  s_{\ell d}=d\,[X^0]\,C_\ell(-A(X)).                \tag{6}
```

Use the formal identity $`-\log(1+yA+y^2)=\sum_{h\ge1}C_h(-A)y^h/h`$. After $`y=X^d`$ its $`h`$th summand has exponents between $`h(d-w)`$ and $`h(d+w)`$. For $`\ell=2,4`$ the hypothesis gives $`(\ell-1)(d+w)<\ell d<(\ell+1)(d-w)`$, so only $`h=\ell`$ contributes. Multiplying the coefficient by $`\ell d`$ gives (6).

If $`|s_{2d}|,|s_{4d}|\le2d`$, the formulas $`C_2(t)=t^2-2`$ and $`C_4(t)=t^4-4t^2+2`$ imply $`\int A^2\le4`$ and $`\int A^4\le4\int A^2`$ under normalized circle measure. Writing $`A=a_0+\sum_{j>0}a_j(X^j+X^{-j})`$, its second moment is $`a_0^2+2\sum_{j>0}a_j^2`$. With two nonzero pairs this must equal four. Equality in the variance inequality for $`A^2`$ then forces $`A^2`$ to be constant, which is impossible. With one pair its coefficient is $`\pm1`$. A nonzero constant term in this case is $`\pm1`$ and yields $`\int A^2=3`$ and $`\int A^4=19`$, contradicting the second inequality. This leaves exactly the forms in (5), all products of unit-circle factors. Finally (6) gives divisibility of each test sum by $`d`$, yielding the stated quantitative separation.

For odd $`d`$ the compact products in (5) with no real roots are all squarefree. Three constants $`b=-1,0,1`$ survive. Among the nonconstant cases exactly $`\epsilon=1`$ and odd $`j`$ survive. Then $`d-j,d+j`$ are both even with different 2-adic valuations, so their two binomials have disjoint root sets. Therefore for the above $`S_d`$ family, throughout its flat window with $`1\le w=d-K-1<d/5`$, the number of feasible integer models at every cap at least one is exactly $`3+\lceil w/2\rceil`$. There are four at the last integer-feasible time. This count concerns a linear-length prefix, beyond the short prefixes with [full leading partition entropy](counting-compact-products-with-prescribed-salem-power-sums.md).
