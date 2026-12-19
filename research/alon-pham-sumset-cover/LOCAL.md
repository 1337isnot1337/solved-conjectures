# A cover when many input pairs lie in a known relation

This is a partial theorem toward [Alon–Pham, Conjecture 15](https://arxiv.org/pdf/2509.02561v1#page=17), on [issue #1376](https://github.com/1337isnot1337/solved-conjectures/issues/1376). The hypothesis concerns the input pairs. Containment in the output sumset is exact.

Let $G$ be a finite abelian group of order $n$, fix $1\le s\le n$, and put $L=1+\lfloor\log_2(2n)\rfloor$. Fix $D\ge1$, $0\lt\delta\le1$ and a symmetric relation $H\subseteq G^2$ of maximum degree at most $Ds$. We count ordered pairs and allow loops, each contributing one to the degree.

**Theorem.** There are families $\mathcal F_q$ for dyadic integers $q\ge1$, independent of $A$ and $K$, satisfying

```math
\log(1+|\mathcal F_q|)\le C D q L^3/\delta^2,\qquad
|F|\ge \delta q s/(4L)\quad(F\in\mathcal F_q).
```

If $|A|=s$, $|A+A|\le Ks$ and $|H\cap A^2|\ge\delta s^2$, then some $q\le K$ and $F\in\mathcal F_q$ satisfy $F\subseteq A+A$. The same conclusion holds for a restricted sumset when $H$ has no loops.

For the last statement the doubling hypothesis still refers to $A+A$. For example, with $H=B^2$ for a fixed $B$ of size at most $Ds$, it is enough that $|A\cap B|\ge\sqrt\delta s$. The set $B$ can have large doubling. More generally for a fixed set of shifts $J=-J$ of size at most $Ds$, we may count pairs of $A$ whose difference belongs to $J$. Taking a union over any prescribed finite list of relations with these parameters increases the logarithmic bound by at most the logarithm of the list size.

The bound is linear in $q$ up to logarithms for polylogarithmic $D,1/\delta$. In the unrestricted case taking $H=G^2$ gives $D=n/s$, which need not be small. This argument does not supply a short list of useful relations for arbitrary inputs.

## Charging a prediction to the number of possible partners

Let $M_x$ be the matrix with entry one at $(a,b)\in H$ if $a+b=x$ and zero elsewhere. It is a symmetric partial permutation, so $M_x^2$ is diagonal with ones at the participating vertices. Write $v=1_A/\sqrt s$ and

```math
r_x=s v^\top M_xv,\qquad
a_x=v^\top M_x^2v
=\frac{|\{u\in A:(u,x-u)\in H\}|}{s}.
```

Here $r_x$ counts retained representations of $x$. The quantity $a_x$ also counts possible partners outside $A$. We have $0\le r_x/s\le a_x\le1$ and $\sum_x a_x\le Ds$.

Fix a dyadic integer $1\le h\le s$ and a number $1/h\le\theta\le1$. Suppose the decoder knows a set $I$ on which $a_x\le\theta$. A fixed family of log cardinality at most $C\theta h^2 L^2$ suffices to produce a set $F$ satisfying

```math
\{x\in I:r_x>s/(2h)\}\subseteq F
\subseteq\{x\in I:r_x>0\}.
```

Here is a direct proof by matrix prediction. Start with the zero matrix $X$ and define $\rho=e^X/\mathrm{tr}(e^X)$. Include $x\in I$ when $\mathrm{tr}(\rho M_x)\ge 1/(4h)$. On failure of either inclusion, some $Y=\pm M_x$ with $x\in I$ satisfies

```math
v^\top Yv-\mathrm{tr}(\rho Y)\ge 1/(4h).
```

With $\eta=1/(8h\theta)$ replace $X$ by $X+\eta Y-\eta^2Y^2$. For $|z|\le 1/2$, $\log(1+z)\ge z-z^2$, by differentiation. Thus $e^{\eta Y-\eta^2 Y^2}\preceq 1+\eta Y$ with the identity matrix on the right. The [Golden–Thompson inequality](https://www.math.uci.edu/~rvershyn/papers/golden-thompson.pdf) and $\log(1+u)\le u$ show

```math
\log\mathrm{tr}(e^{X+\eta Y-\eta^2Y^2})-\log\mathrm{tr}(e^X)
\le \log\mathrm{tr}(\rho e^{\eta Y-\eta^2Y^2})
\le \eta\,\mathrm{tr}(\rho Y).
```

The potential $\log\mathrm{tr}(e^X)-v^\top Xv$ starts at $\log n$ and stays nonnegative by the largest eigenvalue bound. Each update reduces it by at least

```math
\eta/(4h)-\eta^2 v^\top Y^2v
\ge 1/(64h^2\theta).
```

Record just the signed colors in order. The choices of $X$ and the final set can be reconstructed from the list, independently of $A$. Counting all lists of length at most $64 h^2\theta\log n$ gives the claimed bound, also for $n=1$. In contrast with a constant second-order charge, the quadratic penalty here is evaluated **on the input** even when the predicted color is absent.

## Making the restriction known

Use $\theta=\min(1,16DL/(\delta h))$. If $\theta=1$, take $I=G$. Otherwise sample $m=\lceil 64\log(4n)/\theta\rceil$ elements independently and uniformly from $A$. For every $x$ we can estimate $a_x$ by the sample fraction with partner $x-u$ in the relation. Put $x\in I$ if that fraction is at most $\theta/2$.

For any $x$ with $a_x>\theta$, the chance of including it is at most $e^{-m\theta/8}$ by the binomial lower tail. When $a_x\le\theta/4$, stochastic domination by the binomial with parameter $\theta/4$ and the doubling upper tail give exclusion probability at most $e^{-m\theta/12}$. A union bound gives a sample for which all $a_x\le\theta/4$ survive and no $a_x>\theta$ survives. Thus when any colors are excluded their number is at most

```math
4Ds/\theta=\delta h s/(4L).
```

The sample list costs $O(L^2/\theta)$ in log cardinality, at most $O(\theta h^2 L^2)$ because $\theta\ge 1/h$. In particular the test does not require a description of $A$.

## Choosing the level

Partition the positive $r_x$ into at most $L$ bands $s/(2h)\lt r_x\le s/h$. Those with $h>2K/\delta$ carry at most $\delta s^2/2$ pairs altogether, since there are at most $Ks$ colors. Some $h\le 2K/\delta$ therefore carries at least $\delta s^2/(2L)$ pairs and at least $\delta hs/(2L)$ colors. After the restriction at least $\delta hs/(4L)$ such colors remain, and the successful prediction keeps all of them.

For every $h$ in advance assign its sample and update lists to the largest dyadic integer $q\le\max(1,\delta h/2)$, discarding outputs of size below $\delta hs/(4L)$. For the selected $h$ we have $q\le K$, since $K\ge1$. Always $q\le h$ and $h\le4q/\delta$. The log count at this $h$ is at most

```math
C\theta h^2 L^2\le C' D h L^3/\delta\le 4C'Dq L^3/\delta^2.
```

The union over at most $L$ values of $h$ costs at most $\log L$ more. This proves the theorem.

## Scope and checks

This uses the dyadic choice of popular sums from [Alon and Pham](https://arxiv.org/abs/2509.02561) and a second-order version of matrix prediction, related to [Aaronson, Chen, Hazan, Kale and Nayak](https://arxiv.org/abs/1802.09025). See the [original reduction](README.md) and its [source screen](PRIOR-ART.md). The estimate above avoids an appeal to the disambiguation theorem. It does not establish the unrestricted dimension bound proposed in that reduction. The argument has been checked by the authoring session only. There is no independent review or Lean verification.
