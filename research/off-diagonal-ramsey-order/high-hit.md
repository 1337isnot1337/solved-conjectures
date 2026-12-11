# A short description for the high-hit case in projective three-space

This auxiliary result for [issue 1531](https://github.com/1337isnot1337/solved-conjectures/issues/1531) concerns **arbitrary** compatible flags. The [iterated-logarithm bound](proof.md) does not need it. It may be useful for positions excluded by the marking step, since the estimate assumes no rank, entropy or support condition on the target. It does not handle flags with a low hit probability on both sides.

## Statement

Let $q$ be any sufficiently large prime power and fix $0<c\le1$. In opposite point systems of $\mathrm{PG}(3,q)$ let $p$ be a law on incident flags $(a,b)$ with

```math
 \max p(a,b)\le q^{-11/4}.
```

In particular this holds for a law with atom bound $q^{-3+o(1)}$. For every $H\ge H_0(c)$ there is a random description using $O_c(qH\log q)$ bits, decodable without $p$, of a set of at most $C_c q^3 e^H$ incident flags. For each fixed target $(x,y)$ such that

```math
 \Pr_p(a\perp y)\ge c/q,\qquad
 \Pr_p(a\perp y,\ x\not\perp b)\le c/(100q),
 \tag{1}
```

the chance of missing it is $O_c(e^{-c' H})$ for some $c'>0$ depending only on $c$. Exchanging the systems gives the version with a later source. The guarantee is per target, so a distribution on the targets independent of the auxiliary samples can be used without any union bound.

## Proof

For a projective line $L$ of the second system write $R_L$ for the flags with $b\in L$ and $a\perp L$. Two distinct such rectangles share at most one flag. Indeed if the lines meet, the common second point is forced, and their vector span has dimension three, with a unique projective annihilator. Skew lines share no point.

Set $p_L=p(R_L)$. If $\mathcal L$ is the set of lines with $p_L\ge u/q$ and $u\ge q^{-1/4}$, then

```math
 |\mathcal L|\le 2q/u.
 \tag{2}
```

To see this, let $Z$ count the rectangles from $\mathcal L$ containing a sample and let $z=\mathbb E Z$. Then $|\mathcal L|\le qz/u$ and

```math
 z^2\le \mathbb E Z^2
 \le z+|\mathcal L|^2 q^{-11/4}
 \le z+q^{-1/4}z^2.
```

This proves (2) for large $q$.

Draw $h=\lceil qH\rceil$ independent full flags. Put $r=ch/(2q)$. For each $y$ call a row entry a hit if $a\perp y$. Initially accept $(x,y)$ if it is incident, there are at least $r$ hits and at most $r/10$ of these have $x\not\perp b$. The binomial tail bounds and (1) give failure probability $O_c(e^{-c'H})$. It remains to show that the expected number of accepted flags is $O_c(q^3)$.

* The second points occurring as $b$ in at least $r/4$ entries number at most $4h/r=O_c(q)$. They contribute $O_c(q^3)$ flags.
* Of the remaining $y$, those with just one accepted partner contribute at most $1+q+q^2+q^3$.
* For any other $y$ and each accepted $x$, take a distinct accepted partner $x'$. The line $L=x^\perp\cap (x')^\perp$ contains $y$. At least $r-2r/10-r/4>r/2$ entries hit $y$ and have $b\ne y$ on $L$. Each such $a$ annihilates both $b$ and $y$, hence all of $L$. So at least $r/2$ entries belong to $R_L$. Moreover $y\in L$ and $x\perp L$, with just $(q+1)^2$ possible targets for each line.

We bound the expected number of lines with at least $r/2$ entries. Set $t=r/2=ch/(4q)$. A fixed line has probability at most $(4e q p_L/c)^t$ of passing when the base is below one. Fix $u_0=c/(16e)$. The lines with $q p_L\ge u_0$ number $O_c(q)$ by (2). On the dyads

```math
 u_0\,2^{-j-1}\le q p_L< u_0\,2^{-j}
 \qquad(j\ge0,\ q p_L\ge q^{-1/4})
```

there are at most $C_c q 2^j$ lines each, by using the larger of the two lower cutoffs in (2). The passing probability there is at most $(2^{-j}/4)^t$. This sum is $O_c(q)$ for $t\ge2$. For the remaining lines $q p_L<q^{-1/4}$, the count is at most $C q^4$ by the formula for the number of projective lines, or by counting pairs of distinct points and dividing by $q(q+1)$. Their expected contribution is at most $Cq^4(4e q^{-1/4}/c)^t=O_c(q)$ for $t\ge16$ and large $q$. Choose $H_0$ accordingly.

This gives the asserted expectation. Send the raw row and decode by the above rule, replacing the result by the empty set if the count exceeds $C_c q^3 e^H$. Markov's inequality adds at most $e^{-H}$ to the failure probability. Every flag uses $O(\log q)$ bits, finishing the proof.

## What this recovers

For a law of earlier flags supported on outcomes consistent with a fixed middle flag, the conflict probability in (1) is zero. The conclusion then applies whenever the hit probability reaches the indicated scale. If one has only a small mutual information between the earlier and middle flags, event transfer controls the **average** product conflict probability. One still has to account for the targets with larger conditional conflict probabilities. In neither case does the argument by itself supply a low-hit support description, nor does it prove a constant-factor bound for $r(4,t)$.
