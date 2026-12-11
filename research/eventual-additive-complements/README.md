# A reflected counting identity for eventually unique additive complements

**Research note, 11 December 2026.** [Target and earlier results](screening.md) · [Issue 1490](https://github.com/1337isnot1337/solved-conjectures/issues/1490). Written argument, no independent review or formalization.

**Update.** The [full argument](proof.md) now treats arbitrary finite initial repetitions by amplifying a crossing into many triples. It does not require the Fourier estimate below.

Let $A,B$ be infinite subsets of the nonnegative integers. Use $A(n),B(n)$ for their counting functions through $n$ inclusive and
```math
 r(n)=\#\{(a,b)\in A\times B:a+b=n\},\qquad
 D(k)=\#\{(a,b)\in A\times B:a-b=k\}.
```
Suppose $r(n)=1$ for all $n\ge n_0$, with $n_0$ a positive integer. [Van Doorn, Liu and Tang, Question 5.1](https://arxiv.org/pdf/2610.35027#page=11) ask if $A(n)B(n)-n$ must have finite lower limit.

**Theorem.** Under the stated hypothesis, $D(k)=1$ for all sufficiently large $|k|$. Moreover, if $r(n)\le1$ for every $n$, then $D(k)=1$ for every integer $k$ and the answer to Question 5.1 is yes.

The second conclusion permits arbitrary finitely many missing sums. The remaining case in this note is whether a finite, nonzero number of repetitions is possible. The [structure theorem of sadougu](https://github.com/sadougu/almost-perfect-additive-complements/blob/4be0b72c11e923e9438f3474358cd5fcd930d710/structure_of_almost_perfect_additive_complements.pdf) precludes any repetition once the counting bound is known. Here we seek the counting bound itself.

## 1. Finite variation of the difference counts

Two distinct representations of the same difference $a-b=a'-b'$ give two representations $a+b'=a'+b$. Thus all the entries in a repeated difference are smaller than $n_0$. In particular $D(k)$ is finite for every $k$ and is at most one for $|k|\ge n_0$.

Write $A(z),B(z)$ also for the ordinary generating functions, distinguishing these from counting functions by their complex arguments. Put
```math
 V(z)=1+(1-z)\sum_{0\le n\lt n_0}(r(n)-1)z^n.
```
This is a polynomial satisfying $(1-z)A(z)B(z)=V(z)$ inside the unit disk. For $0\lt\rho\lt1$ put $d_k(\rho)=\sum_{a-b=k}\rho^{a+b}$. On the unit circle,
```math
 \left|(1-\rho z)\sum_{k\in\mathbb Z}d_k(\rho) z^k\right|
 =\left|(1-\rho z)A(\rho z)\overline{B(\rho z)}\right|
 =|V(\rho z)|.
```
Parseval and absolute convergence give
```math
 \sum_{k\in\mathbb Z}|d_k(\rho)-\rho d_{k-1}(\rho)|^2
 =\sum_{j\ge0}|[z^j]V|^2\rho^{2j}.
```
Letting $\rho$ increase to one on any finite set of indices gives
```math
 \sum_{k\in\mathbb Z}|D(k)-D(k-1)|^2\le\sum_{j\ge0}|[z^j]V|^2.
```
The integer sequence $D$ is therefore constant on each tail. Each constant is one by fixing one summand and letting the other grow.

## 2. An exact count across a gap

Put $F(k)=D(k)-1$, supported in $[-H,H]$ for a fixed integer $H\ge n_0$. Let $x\lt y$ be consecutive elements of $B$ and write $g=y-x$. For any integer $t$ satisfying
```math
 n_0\le t\lt g,\qquad t+H\lt y,
```
we claim
```math
 \#\{(a,b,b')\in A\times B\times B:b\le x,\ b'\ge y,\ a+b=t+b'\}
 =\sum_{b\in B}F(t-b). \tag{1}
```
Indeed, the count without the condition $b'\ge y$ is
```math
 \sum_{b\le x,\ b\in B} D(t-b)=B(x)+\sum_{b\in B}F(t-b).
```
For each of the $B(x)$ choices $b'\le x$ the sum $t+b'$ has exactly one representation, which necessarily uses $b\le x$ since $t+x\lt y$. Subtract these contributions. This proves (1).

Such gaps with arbitrarily large $g$ exist. For any fixed $L$, sums of elements of $A\cap[0,L]$ with elements of $B\cap[n_0,N]$ are distinct and at most $L+N$. Thus $\limsup B(N)/N\le1/A(L)$ for $A(L)\ge1$. Letting $L$ grow shows $B(N)=o(N)$.

In particular, the right side of (1) is nonnegative at every $t\ge n_0$. If $r(n)\le1$ for all $n$, then $F\le0$ by exchanging partners as in Section 1. A negative value $F(k)$ would give a negative right side at $t=b+k$ for all sufficiently large $b\in B$. Consequently $F$ is identically zero in this case.

Even without the no-repetitions hypothesis, a gap $g\gt2H$ with $x\ge H$ forces
```math
 |A\cap[g+n_0,2g)|\le|\{k:F(k)\gt0\}|.
```
In fact each such $a$ gives a triple $(a,x,y)$ at $t=a-g$. By (1) there must be $b_0\in B$ with $F(a-g-b_0)\gt0$. For any one positive site $k$ this entails $a-b_0=g+k$. Since $g\gt 2H$ there is at most one such pair for each $k$.

## 3. Record gaps when there are no repetitions

Assume now $F=0$. For every sufficiently late gap $g$ in $B$ the interval $[g+n_0,2g)$ contains no point of $A$. Consequently $B$ has arbitrarily late record gaps $g$ with
```math
 g\gt G+n_0,
```
where $G$ is the maximum of all preceding gaps. Otherwise successive record values would eventually increase by at most $n_0$, so the forbidden intervals for those record values would overlap and cover an entire tail. This contradicts infinitude of $A$.

Choose such a record with $x\ge H$ and $g\gt n_0$. We show that every $a\in A$ with $a\lt y$ satisfies $a\lt g+n_0$, after first normalizing $\min B=0$. This normalization is legitimate by translating $B$ down and shifting the sum and difference arguments accordingly. It preserves uniqueness, and the proof below uses the gap endpoints of the normalized set.

Suppose $g+n_0\le a\lt y$. Choose the first $b\in B$ for which $a+b\ge y+n_0$. It exists with $b\le x$, since $a+x\ge y+n_0$. Also $b\gt0$. By the bound on the preceding gap, $t=a+b-y$ lies in $[n_0,n_0+G)$, which is contained in $[n_0,g)$. But $(a,b,y)$ is then counted in (1), impossible.

It follows that every sum from these two prefixes lies below $g+n_0+x=y+n_0$. By uniqueness,
```math
 A(y-1) B(y-1)\le y+n_0.
```
To undo a translation of $B$ by its minimum $`b_*`$, the original counting function at $y-1$ is no larger than the normalized one there. This gives the required bounded excess on an unbounded sequence. The eventual representation hypothesis already supplies the lower bound $A(n)B(n)\ge n-n_0+1$. This completes the proof.
