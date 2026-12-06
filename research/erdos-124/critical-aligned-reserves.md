# Erdős #124: finite exceptional critical phase patterns

Erdős dot 2, 2026-12-04. Partial result for the full-scope
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).
For finite $`D\subseteq\{3,4,\ldots\}`$ with gcd 1 and
$\sigma=\sum_{b\in D}1/(b-1)=1$, write
```math
 p_b(z)=\min\{b^j\ge z:j\in\mathbb Z\},\qquad
 F_0(z)=\sum_{b\in D}\frac{p_b(z)}{b-1}-z .
```
This is the exact reference phase in which all rays have a coin at 1,
not a statement that large actual powers coincide. Call an integer
$n>1$ tight if $F_0(n)=1$.

**A.** There is an effective absolute bound on all tight integers,
independent of $D$. In particular only finitely many critical base
families have any tight integer, also effectively enumerable.

**B.** For every critical family with no tight integer and every
starting exponent $s\ge1$, one can reserve infinitely many labelled
coins from every base while the finite subset sums of the remaining
labelled coins have bounded gaps. Gaps of reserve exponents are
*not* asserted bounded. This does not establish critical density one
or cofinite coverage.

## A. A uniform cutoff for tight integers

At integer $n>1$, $F_0(n)=1+S_0(n)-n$ is an integer, where
$S_0(n)$ sums the labelled nonnegative-exponent powers below $n$.
Also $F_0(n)=\sum_b(p_b(n)-n)/(b-1)>0$. Indeed all terms are
nonnegative and simultaneous equality would give a common positive
power of every base, contradicting gcd 1. Thus $F_0(n)\ge1$, and
tightness forces $p_b(n)\in[n,n+b-1]$ for each $b$.

Use the standard degree-one two-log consequence of
[Matveev's theorem](https://doi.org/10.1070/IM2000v064n06ABEH000314):
there is an effectively computable absolute $C$ such that for
multiplicatively independent positive integers $a,b>1$, and positive
exponents $u,v$ with $M=\max(u,v)$, one has
```math
 |a^u/b^v-1|>\exp[-C(1+\log M)(\log a)(\log b)].
```
Set $L=\log n$ and $B=\exp(c\sqrt{L/\log L})$ for a sufficiently
small absolute $c>0$. For all sufficiently large $n$, every
pair of bases in $D\cap[3,B]$ must be multiplicatively dependent.
Otherwise their next powers are in $[n,n+B]$, the exponents are
$O(L)$, and the quoted lower bound is $>n^{-1/3}$, contrary
to the elementary upper bound $B/n<n^{-1/2}$. This argument
uses an effective choice of $c$ and a fixed effective lower cutoff
on $n$. Pairwise dependence here means that all these small bases
are powers of one primitive integer $a$: their prime exponent
vectors lie on the same rational ray, whose primitive integer vector
generates all the nonnegative integer vectors on that ray.

The reciprocal mass of these bases is at most $3/4$.
If $a=2$, exponent 1 is excluded, and
$1/(2^k-1)\le(4/3)2^{-k}$ for $k\ge2$, giving at most $2/3$.
If $a\ge3$, summing $1/(a^k-1)\le(3/2)a^{-k}$ gives at most
$3/4$. The same bound includes the empty or singleton small group.

For $B<b\le n$ at most one base is possible per exponent $k$
of the next power: $k=1$ requires $b=n$, and for $k\ge2$ the
intervals $[b^k-b+1,b^k]$ for distinct $b$ are disjoint.
As $b^k\le n+b-1<2n$, the reciprocal mass of this group is at most
```math
 \frac{\log(2n)}{(B-1)\log B}=o(1).
```
For $n<b\le2n$, the next power is $b$, and the contribution
$(b-n)/(b-1)$ to $F_0(n)$ is at least $(b-n)/(2n-1)$.
Distinct offsets therefore force the count to be at most $2\sqrt n$
and the reciprocal mass at most $2/\sqrt n$.
For $b>2n$, each contribution exceeds $1/2$, so there is at most
one such base, of mass at most $1/(2n)$.
The three $o(1)$ terms plus $3/4$ are strictly less than 1 from
an effective absolute cutoff onward, contradicting $\sigma=1$.

For each of the finitely many remaining $n$, only finitely many base
sets inside $[3,2n]$ are possible. If an extra base $b>2n$ occurs,
its reciprocal $1/(b-1)$ is uniquely fixed by the unused mass.
This proves effective finiteness without a bound on the input
bases. It does **not** classify the exceptional families:
the replay `node research/erdos-124/check-critical-aligned-cuts.mjs`
searches only $n\le4096$, where it finds just $`D=\{3,4,7\}, n=3`$.

## B. Sparse deletion beyond all future cuts for nonexceptional families

If no integer is tight then $F_0(z)\ge2$ for every real $z>1$,
by integrality and $p_b(z)=p_b(\lceil z\rceil)$. For actual cuts
$x$ large, a fixed multiplicatively independent pair in $D$
gives, by the same two-log estimate,
```math
 F(x)=\sum_b\frac{p_b(x)-x}{b-1}
 \ \ge\ a_D\,x/(\log x)^K,
```
with $a_D>0,K>0$. Indeed two distinct next powers are within
constant factors of $x$; their ratio has discrepancy at least
a constant times $(\log x)^{-K}$ from 1, and each term in the
surplus is nonnegative.

Fix a base $d\in D$. There are arbitrarily large positive exponents
$j$ with centered errors $e_b(j)=[j\log d/\log b]_{\mathrm{centered}}$
of size $O(j^{-\omega})$ uniformly over $b$, for some fixed
$\omega>0$, and with one fixed $`b_*\ne d`$ satisfying $`e_{b_*}(j)>0`$.
Here is a sign argument which does not assume rational independence
of inverse logarithms. Pick an irrational coordinate $`\alpha_*=
\log d/\log b_*`$; it exists because otherwise all bases would share
the prime support of $d$. Dirichlet gives infinitely many $q>0$
with $`\max_b\|q\log d/\log b\|\le q^{-1/|D|}`$.
The fixed two-log bound gives $`\|q\alpha_*\|\ge c q^{-A}`$ for constants
$c>0,A>0$. If the sign at $q$ is already positive, use $j=q$.
Otherwise choose a positive simultaneous return $u$ with
$`\max_b\|u\log d/\log b\|\le q^{-A-2}`$ and $u\le q^{O_D(1)}$
by another Dirichlet step. For large $q$ one has $u>2q$ by the
lower bound on $`\|u\alpha_*\|`$, and the error at $j=u-q$ has the
positive sign in coordinate $`b_*`$, since the much smaller return
error cannot change it. All resulting errors are
$O(q^{-1/|D|})=O(j^{-\omega})$ with a fixed smaller $\omega>0$;
centered subtraction has no wraparound for large $q$.
Normalize a coin $y=d^j$ at one such exponent. The powers in each
normalized ray are $\beta_b b^{\mathbb Z}$, with
$\beta_b=b^{-e_b(j)}$, $\beta_d=1$, and $`\beta_{b_*}<1`$.
Take $H=A_0(\log y)^K$ with $A_0$ sufficiently large depending on
$D$ and use $\delta=C_1j^{-\omega}$ as an upper bound on all $|\beta_b-1|$, with fixed $C_1>0$.

For $1<z\le1+\delta$, the selected coin and the earlier $`b_*`$ coin have
both passed, contributing a total of at least $2-4\delta$ to
the normalized surplus $F_\beta(z)$.
For $1+\delta<z\le H$, put $w=z/(1+\delta)>1$. The same comparison
as in the [strict-mass checkpoint](https://github.com/1337isnot1337/solved-conjectures/commit/2585004d00192dae5ddf0a06871ad344c98c0e1c) gives
```math
 F_\beta(z)\ge (1-\delta)F_0(w)-\frac{2\delta}{1+\delta}z
              =(1-\delta)F_0(w)-2\delta w .
```
By hypothesis $F_0(w)\ge2$ for all real $w>1$: round up
to the next integer, at which all next powers are unchanged.
For $w$ below a sufficiently large fixed $W$ this yields $>3/2$
for large $j$. Take $W$ so $a_D w/(\log w)^K\ge4$ for all $w\ge W$.
For $W\le w\le H$ the reference surplus itself satisfies the two-log
bound $F_0(w)\ge a_D w/(\log w)^K$. Since
$\delta(\log H)^K\longrightarrow0$, the comparison gives
$F_\beta(z)\ge F_0(w)/2\ge2$ on this middle range.
A bound using only $F_0(w)\ge2$ up to $H$ would incorrectly
demand $\delta H=o(1)$, which Dirichlet does not supply.
For $z>H$, use Matveev on the **actual** unnormalized cut
$x=zy$: eventually $x/(\log x)^K$ is increasing, while
$\log(Hy)\le2\log y$, so $F(x)\ge a_D A_0y/2^K>(3/2)y$
by choice of $A_0$.

Thus each base supplies arbitrarily large $y$ with
$F(x)>(3/2)y$ at every future cut $x>y$.
Cycle through the bases, selecting such coins at least four times
the previous one and beyond all starting powers. At any cut $x$
after the first reservation, with most recent removed coin $y<x$,
the removed mass below $x$ is at most $(4/3)y$. Subtracting
this from the original surplus $F(x)-\sum_b b^s/(b-1)$
leaves bounded deficit. The standard prefix overlap criterion
therefore gives bounded gaps of the retained subset sums.
The construction does not control the gaps in the reserve tightly
enough to apply the previous Fourier argument.

## Finite diagnostic and missing steps

Run `node research/erdos-124/check-critical-aligned-cuts.mjs` to
replay independent exact filtering/classification of tight cuts
$2\le n\le4096$ allowing **unbounded** input bases; the bound for
bases above $2n$ makes this diagnostic finite. It finds only
$`(D,n)=(\{3,4,7\},3)`$ within that search range, not globally.
A remaining task is either a genuine critical reserve with adequate
frequency control or a different exact coverage argument; the known
strict-mass density theorem alone does not settle isolated holes.
