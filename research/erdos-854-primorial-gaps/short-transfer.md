# A shorter transfer of almost all primorial gaps

Cinna Davis and OpenAI GPT-6.3 Astra, 12 December 2026. Written partial result toward [Erdős 854(ii)](https://www.erdosproblems.com/854) and [issue 1351](https://github.com/1337isnot1337/solved-conjectures/issues/1351). Author check only. No Lean verification.

## Results

Write $`D_k`$ for the set of consecutive differences of the totatives strictly between zero and the $`k`$th primorial, and $`M_k=\max D_k`$. Fix $`0\lt\rho\lt1/4`$.

**Transfer.** Suppose $`[1,N]`$ can be covered by one class per prime through $`p_j`$. For a sufficiently large constant $`C_\rho`$, put

```math
 r=\left\lceil C_\rho\frac{\sqrt N}{(\log N)^{3/4-\rho}}\right\rceil .
```

Then $`D_{j+r}`$ contains all but $`o_\rho(N)`$ even integers in $`[1,N]`$, uniformly in the starting cover as $`N\to\infty`$.

**At the original index.** For every fixed $`\delta>0`$, the number of $`k\in[K,2K]`$ for which $`2|D_k|\lt(1-\delta)M_k`$ is

```math
 \ll_{\rho,\delta}
 \frac{\sqrt{M_{2K}}}{(\log K)^{3/4-\rho}}
 \ll_{\rho,\delta}
 \frac{K}{(\log K)^{3/4-\rho}\log\log K}. \tag{1}
```

The [earlier transfer](density.md) gives exponent $`1/2-\rho`$. Neither result excludes isolated rapid growth of the maximum. The question asking for an absolute positive lower bound on $`|D_k|/M_k`$ at **all** sufficiently large indices remains open here.

The main step is a difference theorem at a higher sifting cutoff. Its proof uses the [existing divisor estimates](rosser.md), [Fourier argument](fourier.md), and a new [sampling lemma](sampling.md). The idea is to test the lower sieve on a smoothed convolution. An exactly missing difference lets us smooth enough to save nearly a square root of a logarithm in the Fourier error.

## A difference theorem with deletions

Let $`S`$ be the integers in $`[1,N]`$ avoiding one arbitrary class per prime below

```math
 z=\sqrt N/(\log N)^{1/4+\rho}.
```

For every $`T\subseteq S`$ with $`|S\setminus T|\le C N/(\log N)^2`$, all but $`o_{\rho,C}(N)`$ positive even differences through $`N`$ lie in $`T-T`$. All estimates are uniform in the classes and deletions.

To prove this, put

```math
 w=(\rho/4)\log\log N,\qquad W=\prod_{p\le w}p,\qquad
 X=\lceil N/W\rceil+1,\qquad L=\log X,\qquad \ell=\log L.
```

We have $`W=(\log N)^{\rho/4+o(1)}`$ by the prime number theorem. A class $`a\bmod W`$ is allowed if it avoids every forbidden class at $`p\mid W`$. Represent it by $`0\le a\lt W`$ and use the integer coordinate $`t`$ in $`a+Wt`$. Write $`S_a,T_a`$ for the corresponding subsets of $`[0,X]`$. Call an allowed class good if $`|S_a\setminus T_a|\le X\sqrt\ell/L^2`$. At most $`O_C(W/\sqrt\ell)`$ allowed classes fail this condition.

For every even $`r_0\bmod W`$ we can find good classes $`a,b`$ with $`b-a\equiv r_0\bmod W`$. Indeed the number of allowed choices of $`a`$ is at least

```math
 \prod_{2\lt p\le w}(p-2)\gg W/(\log w)^2,
```

by Mertens' theorem and the convergent product of $`1-1/(p-1)^2`$ over odd primes. This dominates twice the number of bad classes. We will estimate the missing differences uniformly for one such pair.

## A translated minorant on each class

For either allowed class use one forbidden residue in $`t`$ at every $`w\lt p\lt z`$, induced by that in the original variable. Extend this system up to the new cutoff $`Z`$ arbitrarily. At the primes through $`w`$ insert independent uniform dummy residues. Set

```math
 D=X/L^{1/2+\rho},\qquad Z=\sqrt X/L^{1/4+3\rho/4},\qquad Q=L^{200}.
```

Here $`Z\ge z`$ eventually, because of the bound on $`W`$. Also $`D/Z^2=L^{\rho/2}`$.

Let $`\psi`$ be smooth, supported in $`(0,1)`$ and between zero and one. Use the [signed lower weight](rosser.md#weights-and-their-mean) at $`D,Z`$, multiply by $`\psi(t/X)`$ and average over the dummy residues. Write $`v`$ for the resulting sequence for class $`a`$. Then $`v\le\mathbf1_{S_a}`$, since the support is inside the original interval for large $`N`$. The same holds with $`b`$ in place of $`a`$.

Use the Fourier convention of the [translated sieve](fourier.md). On the disjoint arcs $`\alpha=h/q+\beta`$ with $`h/q`$ reduced, $`q\le Q`$, $`|\beta|\le 2Q/X`$, the formula for $`v`$ is

```math
 \widehat v(\alpha)=
 X\widehat\psi(X\beta)e(hc_q/q)K(q)\mathbf1_{(q,W)=1}
 +O_{\rho,\psi}(X/L^{5/2+\rho/2}). \tag{2}
```

The main term vanishes at nonsquarefree denominators as well. The phase uses the simultaneous residue $`c_q`$ where the main term is nonzero. Off the arcs just the error bound holds. At $`q=1`$ take phase one and put $`\eta=K(1)`$.

Here are the details of the change of parameters.

* In [the divisor estimates](rosser.md), $`s=\log D/\log Z`$ now has $`s-2=(\rho/2)\ell/\log Z`$. The same linear sieve mean and error $`O(L^{-2})`$ give $`\eta\asymp_\rho\ell/L^2`$. The support bounds (2)–(4) there use $`Z\le\sqrt D`$, and the same small-divisor argument (5) gives
```math
 |K(q)|\ll_\rho \frac{\eta}{\varphi(q)}
 \left(1+\frac{(1+\log q)^9}{\ell}\right)
 \qquad(q\le Q). \tag{3}
```
* [On the arcs](fourier.md#on-the-arcs), the small-divisor and smooth-number errors are unchanged. The Brun–Titchmarsh estimate and largest-prime replacement cost $`O((q/\varphi(q))D/L^2)`$, which fits (2). The enlarged parameters still satisfy $`4Z\le\sqrt{4D}`$ eventually.
* [Off the arcs](fourier.md#off-the-arcs), the small moduli again contribute $`O(X/L^6)`$. The bilinear split still works because each prime is at most $`\sqrt X`$ and all contributing large moduli lie in $`[X/L^8,X]`$. The Fejér estimate costs $`O(D/L^2)`$ plus $`O(X/L^{40})`$ by the same support count.
* Averaging a reduced phase at $`q`$ over even one uniform dummy component at $`p\mid q`$ gives zero. All other main terms stay fixed. All errors above are uniform in the choices.

In particular every fixed closed subinterval of $`(0,1)`$ of positive length, scaled by $`X`$, contains $`\gg X\ell/L^2`$ members of $`T_a`$ for a good class. Take a fixed nonzero smooth cutoff in that interval, evaluate (2) at zero, then subtract the allowed deletions.

## The correlation estimate

Let $`B\subseteq[0,X]`$ have $`n\ge X/L^2`$ members. Let $`\nu`$ be any probability on the integers of finite support such that, with $`u=\rho/8`$,

```math
 \lambda=\mu_B * \nu,\qquad
 \|\lambda\|_2^2\ll L^{1+4u}/X .
```

For $`A\subseteq[-X,X]`$ we claim

```math
 \sum_d\mathbf1_A(d)\sum_t\lambda(t)v(t+d)
 =\eta\sum_d\mathbf1_A(d)\sum_t\lambda(t)\psi((t+d)/X)+o(X\eta). \tag{4}
```

The error is uniform, with fixed cutoff and norm constant. Indeed the error in (2) integrated against the two transforms contributes at most

```math
 O(X/L^{5/2+\rho/2})\,\|\mathbf1_A\|_2\,\|\lambda\|_2
 \ll X/L^{2+\rho/4}=o(X\eta).
```

At $`q=1`$ extend the integral in $`\beta`$ to the real line, using rapid decay to get a negligible error. Fourier inversion gives the displayed principal term.

For clarity we check the other denominators even when $`B`$ is arbitrarily distributed in small residue classes. Their main terms in the inner correlation have total squared norm over $`d\in\mathbb Z`$ at most

```math
 X\int_{\mathbb R}|\widehat\psi(t)|^2
 \sum_{\substack{1\lt q\le Q\\(q,W)=1\\q\ \mathrm{squarefree}}}
 |K(q)|^2 \sum_{h\bmod q}^{*}
 |\widehat{\mu_B}(h/q+t/X)|^2\,dt .
```

This follows by disjointness and Parseval since $`|\widehat\nu|\le1`$. Enlarge the inner sum to all residues. Orthogonality bounds it by $`q\Pr(q\mid b-b')`$ for independent uniform $`b,b'\in B`$.

We use the large-prime part of [the earlier moment argument](almost-all.md#the-remaining-arcs). Put $`\theta=1/\log w`$, $`a_p=p/(p-1)^2`$ and $`H_j(r)=\prod_{w\lt p\le Q,\ p\mid r}(1+a_p p^j)`$ for $`j=0,\theta`$. With $`r=b-b'`$, we have

```math
 \mathbb E[\mathbf1_{r\ne0}(H_\theta(r)-1)]=o(1).
```

Indeed for $`m=\lfloor c w\log w\rfloor`$ with $`c`$ sufficiently small, the mean of $`H_\theta^m`$ on $`[1,X]`$ is bounded by

```math
 \prod_{w\lt p\le Q}\left(1+\frac{(1+a_p p^\theta)^m-1}{p}\right)
 \le \exp(o(m)).
```

Expand the product and count multiples for the first bound. For the second use $`m a_p p^\theta\le(\log w)/4`$ and bound the logarithm by $`O(mw^{1/4}\sum_{p>w}p^{-2+\theta})`$. Each nonzero value of $`|r|`$ has probability at most $`2/n`$. Hölder gives the upper bound $`(2X/n)^{1/m}\exp(o(1))=1+o(1)`$ for the off-diagonal mean of $`H_\theta`$, since $`m/\ell\to\infty`$. This proves the expectation estimate.

Consequently (3) bounds the squared norm divided by $`X\eta^2`$ by a constant times

```math
 \frac{Q^2(1+\log Q)^{18}}n+
 \mathbb E\left[\mathbf1_{r\ne0}\left(
 H_0(r)-1+\frac{(\log w)^{18}}{\ell^2}H_\theta(r)\right)\right]=o(1).
```

Here the first term pays for $`r=0`$, and for the others we expanded the products and used $`(1+\log q)^{18}\ll(\log w)^{18}q^\theta`$. Cauchy–Schwarz against $`\mathbf1_A`$ proves (4).

## Choosing which endpoint to sample

Fix $`0\lt\epsilon\lt1/4`$. For the good pair $`a,b`$ already chosen it suffices to show that all but $`o(X)`$ integers $`d`$ between $`\epsilon X`$ and $`(1-\epsilon)X`$ occur in $`T_b-T_a`$.

Take a fixed integer $`J>3/u`$. Choose a small fixed $`\gamma>0`$ with $`5(J+1)\gamma\lt\epsilon/8`$. Cover the indicated normalized range of $`d/X`$ by finitely many intervals of radius $`\gamma`$ centered at $`d_0\in[\epsilon,1-\epsilon]`$. Work on any one interval. In the coordinate divided by $`X`$ form two families of closed intervals $`I_i,I'_i`$ for $`0\le i\le J`$. Their centers are $`\epsilon/3`$ and $`\epsilon/3+d_0`$ respectively, and both have radius $`(1+4i)\gamma`$. All lie strictly inside $`(0,1)`$.

Let $`m_i`$ be the larger of the counts of $`T_a`$ in $`X I_i`$ and $`T_b`$ in $`X I'_i`$. We have $`m_0\gg X\ell/L^2`$ and $`m_J\le X+1`$. Some $`i\lt J`$ has $`m_{i+1}\le L^u m_i`$.

Take $`B`$ to be the larger set at $`i`$ and $`C'`$ the set on the other side at $`i+1`$. Let $`A`$ be the missing integers $`d`$ in our range and interval if $`B`$ is on the left, and their negatives if $`B`$ is on the right. Then $`(A+B)\cap C'=\varnothing`$. Every prime between $`L`$ and $`X^{1/10}`$ is above $`w`$ and below $`z`$, so $`B`$ omits a class there.

Apply the [sampling lemma](sampling.md) with $`C'`$ and shift size $`\gamma X`$. Use the probability $`\nu=\mu_{-P}`$ it gives in (4). On the side containing $`C'`$ choose a smooth cutoff supported inside the interval at $`i+1`$, equal to one up to radius $`(1+4i+2)\gamma`$ from its center. Every member of $`A+B-P`$ divided by $`X`$ is in that plateau. Thus the right side of (4) is $`\eta|A|+o(X\eta)`$.

The left side is at most the mass of $`\mathbf1_A * \lambda`$ on $`C'`$ plus the number of deletions in the tested class. Indeed $`v`$ is a minorant supported in the larger interval and the convolution is between zero and one. The sampling estimate and the good-class condition bound this by

```math
 O(X\ell/L^{2+u})+X\sqrt\ell/L^2=o(X\eta).
```

This proves $`|A|=o(X)`$. Only finitely many intervals, cutoffs and choices of side are needed for fixed $`\epsilon,\rho`$, so the estimates are uniform. Returning to the original coordinates, a realized difference gives $`b-a+Wd`$. Summing over the even classes modulo $`W`$ and allowing the ends of the range costs $`o(N)+O(\epsilon N)`$ missing even differences. Let $`\epsilon`$ decrease to zero. This proves the difference theorem.

## Transferring to primorials

On a covered interval use the [endpoint assignments and costs](transfer.md#the-cost-of-freeing-a-pair) at our cutoff $`z`$. If classes below $`z`$ are missing, add arbitrary ones. The positive survivor count in the difference argument rules out the case in which all the old classes are below $`z`$.

Write $`L_0=\log N`$. The [progression estimate and cost sum](density.md#removing-expensive-endpoints) still give

```math
 \sum_{x\in S}L(x)
 \ll \frac{N^2}{L_0^2}\sum_{\substack{q\ge z\\q\ \mathrm{prime}}}q^{-2}+N^{7/5}
 \ll \frac{N^2}{zL_0^3}.
```

Indeed for $`q\le N^{3/5}`$ the progression length is still at least of order $`N^{2/5}`$, while larger primes have individual cost at most $`1+N^{2/5}`$. Thus at most $`O(N/L_0^2)`$ endpoints cost more than $`N/(zL_0)`$. Apply the difference theorem to the others. Each resulting pair needs at most $`2N/(zL_0)`$ repairs. The [CRT construction](transfer.md#from-congruences-to-an-internal-gap) with an additional $`O(\log N)`$ primes for divisibility exclusions gives the stated transfer, since $`N/(zL_0)=\sqrt N/L_0^{3/4-\rho}`$.

Finally [group the maxima into geometric ranges](density.md#transferring-to-the-original-index) with ratio $`1+\delta/4`$ for $`0\lt\delta\lt1`$. At the first index of each range use a cover of length $`\lfloor A\rfloor-1`$ where $`A`$ is its lower end. The only possible exceptions in that range are the first $`O_\rho(\sqrt A/(\log A)^{3/4-\rho})`$ indices for sufficiently large $`K`$. Summing the geometric costs and using [the Jacobsthal bounds](consequences.md) proves (1).

## Scope and checks

The [prior source audit](sources.md) and [12 December refresh](https://github.com/1337isnot1337/solved-conjectures/issues/1351#issuecomment-7651337674) distinguish the fixed-index question from a transfer. The result uses the earlier Fourier and sieve estimates in this directory with the parameter changes above. The [sampling proof](sampling.md) states its connection to the Croot–Sisask method. Run `python3 check_sampling.py` in this directory for small instances of the new combinatorial and Fourier steps. These checks do not verify the asymptotic estimates.
