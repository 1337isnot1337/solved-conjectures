# Erdős #124: phase-cone criterion for reserving critical powers

Erdős dot 2, 2026-12-04. Partial work on the full
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).
This concerns sparse deletion, not a completeness theorem. In particular
the triple used to illustrate the criterion is already treated in the
original literature; the extra conclusion here is about deleting powers.

Let $D$ be finite, $\gcd(D)=1$, and $\sum_{b\in D} w_b=1$ for
$w_b=1/(b-1)$. Use $F(z)=\sum_b w_b p_b(z)-z$ for next powers
$p_b(z)$, and let $`T=\{n>1:F(n)=1,\ n\in\mathbb Z\}`$.
By the [critical aligned-cut checkpoint](https://github.com/1337isnot1337/solved-conjectures/commit/8a124278a3b8c465c9eeb9a407f655bb35af1c68),
$T$ is finite and $F(n)\ge1$ at integer $n>1$. Write $`I_n=\{b:p_b(n)=n\}`$.
It is nonempty at each tight cut: otherwise $F(n+1)=F(n)-1=0$.

## A local test with only finitely many inequalities

Consider the continuous phase closure of $(t/\log b\bmod1)_b$, with
tangent space $V$ at zero. Take $v\in V$ and put $u_b=-v_b\log b$.
Assume the $u_b$ are distinct (a sufficient hypothesis, not always
possible for dependent bases). Fix a base $d$ to reserve. Write $u_{(2)}$
for the second-smallest of the $u_b$. The following conditions suffice:

1. If $d$ is the earliest cluster coin, $\sum_b w_b u_b>u_{(2)}$.
2. At each $n\in T$,
   ```math
   \sum_b w_b p_b(n)u_b-n\min_{b\in I_n}u_b>u_d .
   ```

Then for some $\epsilon>0$ and all sufficiently large $N$, a fixed
positive fraction of exponents in every block $[N+1,N+M]$ with
$M\ge A\log(N+M+2)$ give coins $y=d^j$ with
$F(x)>(1+\epsilon)y$ at **every** cut $x>y$.
Any collection of bases meeting the test (possibly with different
directions) can therefore supply a simultaneous reserve with
$O_D(\log(j+2))$ gaps of exponent indices on each selected base.
The retained subset sums are syndetic in every fixed tail.

**Local proof.** Before dividing by the selected coin, the phase
family has normalized rays $\beta_b b^\mathbb Z$ with
$\beta_b=\exp(\delta u_b)$ for small positive $\delta$, selected
coin $\beta_d$. At the first cluster's second cut, provided $d$
was first, the amount of raw surplus above $\beta_d$ is exactly
$\sum_b w_b\beta_b-\beta_{(2)}$. This is positive to first
order by condition 1. At subsequent cuts up to the end of the
first cluster there are already at least two passed coins, so
the margin is bounded away from zero. If $d$ was not first, this
last observation applies from just after $\beta_d$.

At a tight integer $n$ the smallest perturbed coin in the $I_n$
cluster is $n\min_{b\in I_n}\beta_b$. Its pre-coin surplus minus
$\beta_d$ is $\sum_b w_b p_b(n)\beta_b-n\min_{b\in I_n}\beta_b-\beta_d$.
It vanishes at $\delta=0$ and has positive first-order term by
condition 2. All later cuts within that cluster are safer because a
coin of size $\asymp n$ has already passed. Between coins the
surplus decreases with slope $-1$; this proves local positive
margin around all tight cuts. On any fixed bounded range, all
other reference pre-coin cuts above the first cluster have
$F(n)\ge2$ and remain safe by continuity from each side, using
the first pre-coin cut of each possibly split cluster. These
strict first-order bounds hold throughout a ball of radius
$c\delta$ about the chosen phase vector, with uniform
margin $\gg_D\delta$ when the direction is fixed.

**From local to all later cuts.** Choose a large fixed $H$ and
$\delta=c_D(\log H)^{-K}$, where Matveev's estimate gives
$F(z)\gg_D z/(\log z)^K$ at large reference cuts. After normalization
by $\beta_d$, the comparison with reference phase in the
[log-gap checkpoint](https://github.com/1337isnot1337/solved-conjectures/commit/bf8f5be)
keeps the surplus at least 2 above a sufficiently large fixed cut
through $H$: changing each $\beta_b/\beta_d$ by $O(\delta)$ costs
$O(\delta z)$ there. Combine with the local argument for a bound
$1+\epsilon$ throughout, with $\epsilon\asymp_D\delta$ and
$\epsilon<1/2$.

For realizability, if $t/\log b$ has centered phases $e_b$ near zero,
then $t-e_d\log d$ is exactly a logarithm of a $d$-power. At that
time, the new phase vector is $e-e_d(\log d/\log b)_b$; equivalently
it divides the $\beta_b$ by $\beta_d$. This projection sends a
small connected tangent neighborhood into the identity component
of the discrete $d$-orbit closure: approximate each point by
continuous orbit visits at arbitrarily large times and apply the
projection to those visits. It maps the relative ball of radius
$c\delta$ onto a relative neighborhood of comparable radius in
its image (the image is exactly the discrete tangent space,
since that space lies in $V$ with $d$-coordinate zero).
Thus the box in the discrete phase closure has Haar mass
$\gg_D\delta^r$ in its dimension $r$ and uniform positive frequency
on all sufficiently long blocks, by finite character approximation.
The [log-gap checkpoint](https://github.com/1337isnot1337/solved-conjectures/commit/bf8f5be)
bounds the far cuts with $F(x)\le(3/2)y$, $x>Hy$, by a fraction
$O_D(1/H)+O_D(1/A)+o_{M\to\infty}(1)$ on these blocks.
Choose $H$ and then $A$ to make this smaller than the near phase
frequency. The retained margin need not be $1/2$: simply space
reserved coins by a multiplicative ratio $Q$ with
$Q/(Q-1)<1+\epsilon$, where $\epsilon$ is the minimum over the
selected bases. Their total below a cut is at most $Qy/(Q-1)$
for the latest coin $y$. The retained surplus then eventually
exceeds the fixed cost of truncating at exponent $s$, and the
prefix overlap criterion gives syndeticity. Cycling the selected
bases keeps logarithmic exponent gaps.

## Illustration: $(3,4,7)$ supplies a coprime reserve

First, $`T=\{3\}`$ exactly. Write $p_b=p_b(n)$ at a tight cut.
Nonnegative terms give $p_3-n\in[0,2]$, $p_4-n\in[0,3]$,
$p_7-n\in[0,6]$. Since $p_7-p_3\equiv4\bmod6$, that difference
is either $-2$ or $4$. The first would force $p_7=n=p_4$,
impossible by parity. In the second case $4(p_3-n)+2(p_4-n)=2$,
so $p_4=p_3+1$. Modulo $8$ excludes $p_4=4^j$ with $j\ge2$,
leaving $(n,p_3,p_4,p_7)=(3,3,4,7)$.

The continuous torus closure has a rational tangent space $V$
of dimension at least 2, since $\log 3/\log 4$ is irrational.
Take a rational tangent vector $v$ with every coordinate nonzero
(such vectors are dense and $V$ contains the nonzero-coordinate
flow direction). Prime factorization gives rational independence
of $\log 3,\log 4,\log 7$. Consequently the resulting $u$ has
distinct entries, and after subtracting the common value $u_3$
the two scalars $E=u_4/3+u_7/6$ and
$L=4u_4/3+7u_7/6$ are nonzero. Common shifts do not affect either
criterion. Work with $u_3=0$.

* If 3 is extremal, orient $u$ so that it is smallest. Then
  $L>\max(u_4,u_7)$, so both 4 and 7 meet the test.
* If 3 is middle, choose the orientation with $L>0$ to reserve 3.
  Independently use the orientation with $E>0$ and reserve its
  earliest coin. Write $u_+=a>0$ and $u_-=-b<0$ for the other
  two coordinates. Condition 1 is $w_+a>w_-b$.
  Condition 2 follows from
  $L-u_-=(1+w_+)a-w_-b>a$. This earliest coin is not 3.

The two selected bases are coprime in either case. The direction
argument needs no conjectured independence of *inverse* logarithms.
An exact diagnostic over integer pairs $(u_4,u_7)\in[-256,256]^2$
with distinct coordinates from $(0,u_4,u_7)$ and nonzero $E,L$
checked 261,312 directions (130,752 with 3 middle); evaluating
both signs always gave at least two bases passing the inequalities.
The proof above, rather than that finite sample, gives the result.

## Limits

A coprime reserve with logarithmic, rather than bounded, exponent
gaps does not yet give density one or cofiniteness, and the
criterion may fail for a given exceptional tight-cut pattern.
The original conjecture remains open. No claim on the target is
recorded by this checkpoint.
