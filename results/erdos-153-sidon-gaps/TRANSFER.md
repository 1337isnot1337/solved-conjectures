# A discrepancy bound for nonlinear images of Sidon sets

[Question and related results](README.md) · [Modular extensions](https://github.com/1337isnot1337/solved-conjectures/blob/7e151056b364e90b2e51eb04faaea5e29559e904/research/erdos-153-sidon-gaps/MODULAR-EXTENSIONS.md) · [Finite checks](check_transfer.py) · [Issue 783](https://github.com/1337isnot1337/solved-conjectures/issues/783)

## What this excludes

[Erdős, Sárközy and Sós, Problem 2, p. 345](https://real.mtak.hu/110604/1/1-s2.0-S0022314X84710407-main.pdf#page=17) ask whether every sequence of finite integer Sidon sets of growing size satisfies

```math
 Q(A)=\frac1t\sum_{i=1}^{t-1}(s_{i+1}-s_i)^2\longrightarrow\infty,
 \qquad A+A=\{s_1\lt\cdots\lt s_t\}.
```

Unordered sums include doubles. For a Sidon set of size $n$ we have $`t=n(n+1)/2`$.

**Corollary.** Let $C$ be a Sidon set of size $k$ in a finite abelian group of order $`k(k-1)+1+o(k^2)`$. Take any subset $X$ of $C$ of size $`n\ge c k`$, with $c>0$ fixed and $n$ tending to infinity. Map $X$ bijectively onto an integer Sidon set $A$. If the map takes equal sums of three elements in $X$ to equal sums of three integers, then $`Q(A)\to\infty`$. If there are at most $`O(k^{2-\gamma})`$ missing nonzero differences in $C$ for a fixed $`\gamma>0`$, then $`Q(A)\gg\log n`$.

No extension of the map to the group is assumed. The map may be nonlinear. We require preservation of the relations in only one direction. In contrast, preservation of equal two-term sums out of a Sidon set imposes no constraint at all.

The divergence conclusion persists if the integer totals on the two sides differ by $`o(n^2)`$, apart from $`o(n^4)`$ exceptional ordered relations. In particular even the removal of a vanishing fraction of the relations cannot produce a bounded-cost family by this method. Below we also allow relations in the target to hold modulo a period, subject to a separate energy bound. The [earlier discrepancy argument](https://github.com/1337isnot1337/solved-conjectures/blob/7e151056b364e90b2e51eb04faaea5e29559e904/research/erdos-153-sidon-gaps/MODULAR-EXTENSIONS.md) uses the original cyclic coordinates and covers some larger hosts as well.

## 1. A quantitative statement

Let $G$ have order $M$, and let $`X\subset G`$ have $`n\ge2`$ elements. Here and below $G$ is abelian. Write $`a:X\to\mathbb Z`$ for an injection with image $A$. In testing the relations use $`Y=\mathbb Z`$ or $`Y=\mathbb Z/\ell\mathbb Z`$ with $`\ell\ge1`$. Write $f$ for $a$ followed by the natural map to $Y$, and use $`\|z\|_Y`$ for the least absolute value of an integer representing $z$. In particular $`\|z\|_{\mathbb Z}=|z|`$.

Let $E_G$ count the ordered quadruples in $X$ with $`u+v=w+z`$ in $G$. Let $E_Y$ count those with $`f(u)+f(v)=f(w)+f(z)`$ in $Y$. Assume

```math
 E_Y\le Jn^2,\qquad \Lambda=\frac{M E_G}{n^4}.
```

When $A$ is Sidon and $`Y=\mathbb Z`$, one can always take $J=2$. The count for a finite target includes all multiplicities.

Let $`\nu:G\to[0,\infty)`$ have total mass at most $Kn$, with $K\ge1$. Suppose it is at least one on all but at most $`\rho n`$ points of $X$. For every nontrivial character $`\chi`$ of $G$ suppose

```math
 \left|\sum_{g\in G}\nu(g)\chi(g)\right|\le \eta n .
```

For an integer $`\Delta\ge0`$, count the ordered sextuples in $X$ satisfying

```math
 u+v+b=w+z+x,\qquad
 \|f(u)+f(v)+f(b)-f(w)-f(z)-f(x)\|_Y>\Delta .
```

Write $B$ for their number and $`\beta=MB/n^6`$. Repetitions are allowed throughout.

**Theorem.** For any integer interval $I$ of diameter $h\ge1$,

```math
 \frac{|A\cap I|}{n}
 \le \rho+\frac{4KJ(h+\Delta)}{n^2}+2\eta\Lambda+\sqrt\beta .
 \tag{1}
```

If $A$ is Sidon, put

```math
 U=\frac1n+\rho+\frac{4KJ\Delta}{n^2}+2\eta\Lambda+\sqrt\beta .
```

Then

```math
 Q(A)\ge \frac{1}{82(KJ)^2}
 \max\left(0,\log_2\frac{1}{32U}\right).
 \tag{2}
```

The source $X$ need not be Sidon in this statement. The hypotheses quantify the uniformity required of a majorant on $G$ and the cost of any violations of the order-three relations.

## 2. Counting relations through a short interval

Let $`H=\{x\in X:a(x)\in I,\ \nu(x)\ge1\}`$, $m=|H|$ and $`\delta=m/n`$. We can assume $m>0$. Let $`L=2(h+\Delta)`$. Use the nonnegative triangular weight on $Y$

```math
 W(y)=\frac1L\#\{0\le i,j\lt L:i-j=y\text{ in }Y\}.
```

It has total mass $L$ and is at least $1/2$ when $`\|y\|_Y\le L/2`$. In a finite target we sum all the contributions to each residue. Its Fourier representation is

```math
 W(y)=\int \psi(y)\,d\sigma(\psi),\qquad
 d\sigma(\psi)=\frac1L\left|\sum_{j=0}^{L-1}\psi(j)\right|^2\,d\psi ,
 \tag{3}
```

where $d\psi$ is the uniform probability measure on the dual, the unit circle for the integer target. If $Y$ is finite with $`\ell\lt L`$, the mass of $`\sigma`$ can exceed one. We address this case separately below.

Consider the nonnegative average

```math
 P=\frac{M}{m n^5}
 \sum_{\substack{b\in H\\u,v,w,z\in X}}
 \nu(b+u+v-w-z)\,
 W(f(u)+f(v)-f(w)-f(z)).
```

First keep only the terms with $`x=b+u+v-w-z\in H`$. Their number is

```math
 \frac1M\sum_\chi
   \left|\sum_{b\in H}\chi(b)\right|^2
   \left|\sum_{u\in X}\chi(u)\right|^4
 \ge \frac{m^2 n^4}{M}.
```

This is character orthogonality, retaining the trivial character in a nonnegative sum. Except for at most $B$ of the terms, the argument of $W$ has norm at most $`h+\Delta`$. Indeed $`a(b),a(x)`$ are both in $I$. Consequently

```math
 P\ge\frac12\left(\delta-\frac{\beta}{\delta}\right).
 \tag{4}
```

In fact the error here needs only those exceptions with $`b,x\in H`$.

## 3. Upper bound from the majorant

If $Y$ is finite and $`\ell\lt L`$, Cauchy–Schwarz on the $`\ell`$ possible two-term sums gives $`Jn^2\ge E_Y\ge n^4/\ell`$. Thus the interval term alone in (1) is bigger than one. We need consider only the other cases, where $W(0)=1$ and $`\sigma`$ has mass one.

Expand $`\nu`$ by Fourier inversion on $G$. The trivial character gives

```math
 \frac{\sum_g\nu(g)}{n^5}
 \sum_{u,v,w,z\in X} W(f(u)+f(v)-f(w)-f(z))
 \le \frac{KJL}{n^2}.
```

For this inequality the number of quadruples yielding any one prescribed difference in $Y$ is at most $E_Y$, by Cauchy–Schwarz applied to two translates of the pair-sum counts.

For a character $`\chi`$ on $G$ and $`\psi`$ on $Y$, put

```math
 F_\psi(\chi)=\sum_{u\in X}\chi(u)\psi(f(u)).
```

In the nontrivial terms of the expansion of $P$, the $b$-sum is bounded by $m$. By (3), the quadruple sums are integrals of $`|F_\psi(\chi)|^4`$. For each $`\psi`$,

```math
 \sum_\chi |F_\psi(\chi)|^4
 = M\sum_{\substack{u,v,w,z\in X\\u+v=w+z}}
 \psi(f(u)+f(v)-f(w)-f(z))\le M E_G .
```

The sum on the right is real by the identity. The total absolute contribution of the nontrivial characters is at most $`\eta n\,M E_G/n^5=\eta\Lambda`$. Thus

```math
 P\le\frac{KJL}{n^2}+\eta\Lambda .
 \tag{5}
```

Equations (4) and (5) imply $`\delta\le 2P+\sqrt\beta`$, for example by solving the quadratic inequality. Adding at most $`\rho`$ for uncovered points proves (1).

## 4. From concentration to gaps

Translate the minimum of $A$ to zero. Its diameter is at least $`n(n-1)/2\ge n^2/4`$ by distinct positive differences. For each power of two $D$ with $`n^2U\le D\le n^2/16`$, bound the number of points in $[0,2D]$ by (1). There are at most

```math
 (8KJ+1)D/n\le 9KJ D/n
```

such points, since $J\ge1$. Every sum in $[D,2D]$ uses only these points. Clipping all the consecutive gaps to this window gives at most $`82(KJ)^2D^2/n^2`$ positive-length pieces, using $`D\ge n`$. Their total length is $D$, so their squared lengths sum to at least $`n^2/(82(KJ)^2)`$.

The windows have disjoint interiors. Splitting one gap across windows can only decrease its squared cost. The number of eligible powers is at least $`\log_2(1/(32U))`$ when this is positive. Divide by $`t\le n^2`$ to get (2).

## 5. Application and scope

For the corollary take $`\nu=1_C`$, $`K=k/n`$ and $`\rho=0`$. Write $`r=M-1-k(k-1)`$. For a nontrivial character, summing over distinct differences gives

```math
 \left|\sum_{x\in C}\chi(x)\right|^2
 = k-1-\sum_{\substack{d\ne0\\ d\notin C-C}}\chi(d)
 \le k-1+r .
```

Hence $`\eta\le\sqrt{k-1+r}/n`$, and $`\Lambda\le2M/n^2=O(1)`$ since $X$ is Sidon. Take $J=2$ for the integer target. Exact preservation gives $`\beta=\Delta=0`$. For the approximate version, $`B=o(n^4)`$ gives $`\beta=o(1)`$. The full count of ordered triple relations in $X$ lies between $`n^6/M`$ by Cauchy–Schwarz and $`n^2 E_G`$ by fixing $b,x$ and bounding each shifted quadruple count by $E_G$. Thus the allowed error has the asserted relative meaning. This proves the corollary.

One can also first map the labels to another cyclic Sidon set preserving triple relations there and then take arbitrary integer representatives. This gives $J\le2$ for the cyclic target. In either version (2) applies to all the gaps, including the two ends of the true sum span.

This rules out a class of constructions, leaving open whether arbitrary Sidon sets obey the conjecture. No representation theorem supplying the required labels for such sets is asserted. In particular one cannot start with an arbitrary bijection of Sidon sets and assume order-three preservation from order-two preservation.

## Sources, credit and checks

The [source and prior-work record](transfer-review.md) compares this argument with results about cyclic lifts and the endpoint profile. The [finite check](check_transfer.py) tests the transfer inequalities for integer and cyclic targets, including inexact relations. The proof is the counting argument above.

OpenAI Codex and Cinna Davis wrote this argument on 12 December 2026. [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) later formalized the finite bounds for integer labels with Claude Sonnet 5.5 ([#4008](https://github.com/1337isnot1337/solved-conjectures/pull/4008)). The asymptotic deductions and the modular target case remain written proofs. See the [Lean statements](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-153-sidon-gaps/FORMALIZATION.md). No independent review or refereeing is claimed.
