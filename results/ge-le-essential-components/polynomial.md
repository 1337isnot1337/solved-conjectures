# One set that resists every finitely generated polynomial semigroup

Fix a prime power $q$ of characteristic $p$. Let $V_n$ be the polynomials of degree less than $n$ in $\mathbb F_q[t]$, including zero. Put $`V_0=\{0\}`$ and $A_n=A\cap V_n$.

**Theorem.** For every $0<\alpha<1$ there is a single set $A\subseteq\mathbb F_q[t]$ with the following property. Choose any finitely generated multiplicative semigroup $S$ of polynomials, any positive integer $k$, and any nonempty subset $H$ of the sums of at most $k$ members of $S$. Then
```math
 \lim_{n\to\infty}\frac{|A_n|}{q^n}
 =\lim_{n\to\infty}\frac{|A_n+H_n|}{q^n}
 =\lim_{n\to\infty}\frac{|(A+H)_n|}{q^n}
 =\alpha .
```
In fact the errors decay as a power of $n$, with an exponent allowed to depend on $S,k,q$.

For [Ge and Lê's final Problem](https://home.olemiss.edu/~leth/papers/essential_components.pdf#page=16) take $q=2$, $k=1$ and the two generators $t,t+1$. The answer is **no**. Their [definition](https://home.olemiss.edu/~leth/papers/essential_components.pdf#page=2) uses the lower limit of the middle expression. In the last expression the summands can have arbitrarily large degrees.

The proof changes coordinates so that every permitted shift has few nonzero coordinates. In these coordinates a Hamming ball keeps nearly the same size after all the shifts together. The last step makes the balls at different dimensions compatible and prevents cancellation from very high degrees.

## The shifts to control

Enumerate the nonconstant polynomials with constant coefficient one as $P_1,P_2,\ldots$ in order of nondecreasing degree, breaking ties arbitrarily. Let $S_i$ consist of zero and all
```math
 c\,t^a\prod_{\nu=1}^i P_\nu^{b_\nu},
 \qquad c\in\mathbb F_q^\times,\qquad a,b_1,\ldots,b_i\ge0 .
```
Let $F_i$ be the sums of $i$ members of $S_i$. These sets are nested and contain zero. Dividing each nonzero generator by its initial power of $t$ and its first nonzero coefficient shows that every $H$ in the theorem lies in some $F_i$.

Write $\pi_n$ for reduction modulo $t^n$, taking values in $V_n$. For fixed $i$ we have
```math
 |\pi_n F_i|\le \bigl(1+(q-1)(pn)^{i+1}\bigr)^i=:C_i(n).
```
Indeed take the least power $N$ of $p$ with $N\ge n$. By Frobenius, $P_\nu^N\equiv1\bmod t^n$. Reduce the exponents $b_\nu$ modulo $N$ and discard terms with $a\ge n$. In particular $|F_i\cap V_n|\le C_i(n)$, since projection fixes $V_n$. This handles even sums with large cancellations.

## A triangular map that makes the shifts sparse

We will choose polynomials $M_j$ with constant term one, for all $j\ge0$, and use the coordinates
```math
 T_j x=[t^j]\,M_j(t)x(t), \qquad
 W_n(x)=\#\{0\le j\lt n:T_j x\ne0\}.
```
The first $n$ coordinates depend only on $\pi_n x$. On $V_n$ they give an invertible linear map since its matrix is lower triangular with ones on the diagonal. We claim that for each fixed $i$ there is $\eta_i>0$ such that
```math
 \sup_{h\in F_i} W_n(h) \ll_{q,i} n^{1-\eta_i}. \tag{1}
```

### Assigning digit positions

For each $i$ set $D_i=\sum_{\nu\le i}\deg P_\nu$ and let $B_i=p^{d_i}$ be the least power of $p$ strictly greater than $D_i+1$. Read the base-$`p`$ digits of the row index $j$ from the least significant end, padding with zeros forever. Divide the positions into consecutive blocks. Block number $s=1,2,\ldots$ has type $i=1+v_2(s)$, where $v_2(s)$ is the exponent of two in $s$. Thus the types start $1,2,1,3,1,2,1,4$.

A block of type $i$ has $(i+2)d_i$ positions. For every fixed $i$, the first $m$ positions contain at least $c_i m$ complete blocks of type $i$ for all large $m$, for some $c_i>0$. Indeed $\deg P_\nu\le\nu$ by considering $1+t,\ldots,1+t^\nu$, so $d_i=O(\log(i+1))$. The first $s$ blocks occupy at most
```math
 s\sum_{i\ge1}2^{1-i}(i+2)d_i=O(s)
```
positions, since at most $s/2^{i-1}$ of them have type $i$. The number of type $i$ among them is $\lfloor s/2^{i-1}\rfloor-\lfloor s/2^i\rfloor$.

In a block of type $i$ starting at position $v$ abbreviate $B=B_i$, $d=d_i$ and put $R=p^v B^i$. Treat the block as $i+2$ base-$`B`$ digits of $\lfloor j/p^v\rfloor$. Call its first $i$ digits $x_1,\ldots,x_i$. This block contributes to $M_j$ the factor
```math
 \prod_{\nu=1}^i P_\nu^{R x_\nu}.
```
Take the product over all blocks. For fixed $j$ only finitely many factors differ from one.

The next digit, at place value $R$, will test for a zero coefficient. The final digit leaves room for the degree of the product. Indeed the factor has degree at most $D_i R(B-1)< RB^2-p^v$. This last difference is the place value immediately after the block minus the place value at its start. Summing these bounds, all factors **before** this block have product of degree less than $p^v$, including the empty product.

### Why a positive fraction of rows vanish at each block

Fix $`h=c\,t^a\prod_{\nu\le i}P_\nu^{b_\nu}`$ in $S_i$. Take a row $j$ uniform in $[0,p^m)$ and expose its digits in block order. For each complete block of type $i$, use the two simultaneous conditions below.
```math
 x_\nu\equiv-\lfloor b_\nu/R\rfloor\pmod B\quad(1\le\nu\le i),
 \qquad
 (j-a)\bmod(RB)\ \ge\ (D_i+1)R . \tag{2}
```
Regardless of all previously exposed digits, the probability of both conditions is
```math
 \rho_i=B^{-i}\left(1-\frac{D_i+1}{B}\right)>0 .
```
The first $i$ digits have prescribed values. Given them and all lower positions, subtraction of $a$ rotates the next digit by a fixed amount, including any borrow. The digit is still uniform. This calculation uses the least nonnegative residue even if $j<a$.

Whenever (2) holds, $T_j h=0$. This is immediate for $j<a$. Otherwise consider the coefficient of degree $j-a$ after removing $ct^a$. The exponent $b_\nu+R x_\nu$ is the sum of $b_\nu\bmod R$ and a multiple of $RB$. Every later block contributes only exponents divisible by $RB$. By Frobenius the whole remaining polynomial therefore has the form
```math
 U(t)V(t^{RB}),\qquad
 \deg U< p^v+D_i(R-1)\le (D_i+1)R .
```
Here $U$ includes the earlier block factors. The coefficients of $V$ can be Frobenius powers, which causes no problem over a nonprime field. The second condition in (2) excludes the required exponent.

Conditional multiplication of the failure probabilities now bounds the proportion of nonzero rows by $(1-\rho_i)^{c_i m}$, uniformly in all the exponents. This gives (1) for $S_i$ at $n=p^m$. Round up to the next power of $p$ for arbitrary $n$ and use subadditivity of support for the $i$ summands of $F_i$. This proves (1) with one fixed map for all $i,n$.

## A ball with small total expansion

For uniform $y\in V_n$, the variable $W_n(y)$ has the binomial law with parameters $n,1-1/q$. Its largest atom is $O_q(n^{-1/2})$ by Stirling's formula at the mode. Let $r_n$ be the least integer with $\Pr(W_n(y)\le r_n)\ge\alpha$. Coupling successive binomials by adding one trial shows
```math
 r_n\le r_{n+1}\le r_n+1 .
```

Fix $i$ and take $s_n=O_{q,i}(n^{1-\eta_i})$ positive and large enough to bound (1). For $h\in\pi_n F_i$, the difference $W_n(y)-W_n(y-h)$ is a sum of at most $s_n$ independent centered variables in $[-1,1]$. The transformed coordinates are independent and uniform, and each fixed shift permutes the field. By convexity the moment generating function of each summand at $u>0$ is at most $\cosh u\le e^{u^2/2}$. With $\Delta_n=\sqrt{s_n}\log n$ and $u=\Delta_n/s_n$ we get
```math
 \Pr\{W_n(y)-W_n(y-h)>\Delta_n\}
 \le \exp\bigl(-(\log n)^2/2\bigr).
```
Thus outside a set of proportion at most $C_i(n)\exp(-(\log n)^2/2)$ this difference is at most $\Delta_n$ **for all the shifts at once**. For every $E\ge0$ it follows that
```math
 \frac{|\{x\in V_n:W_n(x)\le r_n+E\}+\pi_n F_i|}{q^n}
 \le
 \alpha+O_q\left(\frac{1+E+\Delta_n}{\sqrt n}\right)
 +C_i(n)\exp\bigl(-(\log n)^2/2\bigr). \tag{3}
```
Indeed a sum outside the exceptional set has weight at most $r_n+E+\Delta_n$. The square root of the support bound in $\Delta_n$ matters here. The support bound itself need not be $o(\sqrt n)$.

## One infinite witness

Define the height of a nonzero polynomial to be one plus its degree. For each height $l\ge1$ take $g_l=\lfloor l^{1/4}\rfloor$. Let $j_l$ be the largest $i\le l$ for which $C_i(l)\le q^{g_l/2}$. If there is none use $j_l=0$ and $`F_0=\{0\}`$. For any fixed $i$, the bound $C_i(l)$ is polynomial in $l$, so $j_l\to\infty$.

A polynomial $x$ of height $l$ belongs to $A$ exactly when
```math
 W_l(x)\le r_l,\qquad x\notin V_{l-g_l}-\pi_l F_{j_l}.
```
Leave zero out of $A$. The second condition rules out shifts back into much smaller dimensions.

For uniform $x$ of height $l$, the first $l-1$ coefficients are uniform. Resampling the leading coefficient uniformly in the whole field couples $x$ to a uniform point of $V_l$ and changes $W_l$ by at most one. Thus the first condition has probability $\alpha+O_q(l^{-1/2})$. The second condition removes at most $q^{l-g_l/2}$ points. It follows that $|A_n|/q^n=\alpha+O_q(n^{-1/2})$, by separating the heights below $n/2$ from the rest.

Finally take $x\in A$ of height $l$ and $h\in F_i$ with $x+h\in V_n$. There are three possibilities.

* For $l\le n-g_n$, the shift has to belong to $V_n$. All such sums together contribute at most $q^{n-g_n}C_i(n)$ points.
* For $n-g_n<l\le n$ we have $W_n(x)\le r_l+n-l\le r_n+g_n$.
* For $l>n$ we have $h\in V_l$. For large $n$ we also have $j_l\ge i$. The second defining condition for $A$ forces $n>l-g_l$, since otherwise $x\in V_{l-g_l}-\pi_l F_{j_l}$. Hence $l<2n$ for large $n$ and $W_n(x)\le r_l\le r_n+(2n)^{1/4}$.

In the last two cases the sum itself equals $\pi_n x+\pi_n h$, so (3) with $E=(2n)^{1/4}$ applies. This proves $`\lvert (A+F_i)_n\rvert/q^n\le\alpha+O_{q,i}(n^{-\delta_i})`$ for some $\delta_i>0$. For nonempty $H\subseteq F_i$ fix $h_0\in H$. For all large $n$,
```math
 A_n+h_0\subseteq A_n+H_n\subseteq (A+H)_n\subseteq (A+F_i)_n .
```
Together with the density of $A$ this proves the theorem.
