# The balanced case and the first large change

[Statement](../../README.md) · [Limiting orders](orders.md) · [Anchor test](density.md)

Assume that both probabilities in [the preceding step](density.md)
are identically one half. We prove a contradiction without assuming
that every exceptional integer can be tested by a typical reflected
pair.

## 1. Fourier uniformity

Write $`g(n)=c(n)-1/2`$ for the red indicator minus one half. For every fixed bounded real interval
$`I`$ away from zero on the positive axis,

```math
\sup_{\theta\in\mathbb R/\mathbb Z}
\left|\sum_{n\in NI}g(n)e(-n\theta)\right|=o(N).
\tag{1}
```

It suffices to use rational endpoints. If this fails, pass to
a subsequence of offending frequencies. At bounded rescaled
distance from zero take a convergent rescaled frequency and use
the limiting red proportion. Otherwise pass to rescaled distances
tending to infinity. The constant term is negligible by geometric
summation. The red peak lies at bounded rescaled distance from a
centre in a fixed slot of the Fourier extraction. Pass to a
convergent difference in rescaled units. Fourier convergence
at the centre's nontrivial character, with that fixed real offset,
gives zero since the colour probability is constant. Perturbations
of the rescaled offset by $`o(1)`$ are harmless on a bounded window.
This proves (1). Restriction to any fixed residue class preserves
(1) by expanding the residue indicator.

We use two consequences. First, put $`I_0=[1,2]`$ and

```math
D_N(t)=\frac1N\#\{n\in NI_0:C(n)\ne C(n+t)\},\qquad t\ge0.
```

For every fixed $`0<\gamma\lt1`$, all but $`o(N)`$ integers
$`0\le t\le\gamma N`$ have $`D_N(t)>1/3`$. Indeed use the identity
$`1_{C(n)\ne C(n+t)}=1/2-2g(n)g(n+t)`$ and Parseval. The correlation
of $`g`$ on $`NI_0`$ with $`g`$ on $`[N,3N]`$ has sum of squared
absolute values over shifts $`o(N^3)`$ by (1) and the $`O(N)`$
squared norm of the second sequence.

Second, let $`V`$ be a single fixed dyadic residue class modulo
$`Q`$. For a colour $`C`$ put

```math
W_{C,V}(w)=\#\{j:\ j\in V,\ 2j-w\in NI_0,\ C(j)=C(2j-w)=C\}.
```

On $`N/2\le w\le10N`$, for every fixed $`\epsilon>0`$, all but
$`o(N)`$ integers satisfy

```math
\left|W_{C,V}(w)-\frac{N}{8Q}\right|\le\epsilon N .
\tag{2}
```

In fact all relevant $`j`$ belong to $`[N/2,7N]`$. Write
$`1_{C(2j-w)=C}=1/2\pm g(2j-w)`$. For the error term, correlate the
sequence at indices $`2j`$ given by the first two restrictions on
$`j`$ (its fixed window and its class), times $`1_{C(j)=C}`$, with
$`g1_{NI_0}`$. The sum of squares over $`w`$ is $`o(N^3)`$ by
(1). The term with $`1/2`$ is half the count of the colour in
$`V`$ on $`[(w+N)/2,(w+2N)/2]`$. The fixed-residue counts give
$`N/(8Q)+o(N)`$ uniformly, by approximating the endpoints by a
fixed fine mesh and then refining it. This proves (2).

## 2. Bad scores force small counts

Use $`q,r,h,\eta`$ and the finite family of maps of the
[anchor test](density.md#2-a-fixed-finite-test-for-a-colour-change).
Refining $`q`$ and the anchor choices **at the time of constructing
the test**, take the interval of $`r`$ strictly inside $`(0,1)`$
in red order, with at least one class strictly below and one
strictly above it with gaps. This is possible in either construction
by choosing interior points, since endpoints have measure zero and
the comparisons are open. We insist on $`2q\mid h`$ by the congruences detailed below.
We can also take $`q\ge16`$ and the
red interval of $`r`$ inside $`(2/q,1-2/q)`$.

There is a fixed finite collection of dyadic classes $`V`$ such
that for every bad $`w`$ in $`[N/2,10N]`$,

```math
W_{C(w),V}(w)=o(N)\qquad\text{for some such }V,
\tag{3}
```

with a uniform error. Indeed consider the compact set of possible
triples consisting of a colour $`C`$, a 2-adic coordinate $`u`$
and a limiting changed score $`s\in[0,1]`$ with
$`|s-F_C(u)|\ge\eta`$. For each triple choose a dyadic class of
middle residues $`v`$ as in
[the exceptional point argument](density.md#3-when-the-profile-varies).
Then $`s,F_C(v),F_C(2v-u)`$ are strictly monotone with positive
gaps throughout that class. By continuity this works on an open
neighbourhood of the triple with uniform positive gaps. Take a
finite subcover. The corresponding open neighborhoods also cover
all actual bad triples for large scales, since the changed finite
scores have distance tending uniformly to zero from $`[0,1]`$ and
the badness inequality is closed. At an actual bad point every pair counted by the
resulting $`W`$ must have a score error at one of its two entries
at least a fixed positive amount, by avoidance. There are only
$`o(N)`$ such entries in the relevant windows by the
[typical score estimate](orders.md#4-the-group-order), and each
entry is used at most once in either position for fixed $`w`$.
This proves (3). In particular choose a fixed $`\kappa>0`$ so
small that (2) for this finite collection gives

```math
W_{C,V}(w)\ge\kappa N\quad\text{for all these tests}
\tag{4}
```

outside a single set of $`o(N)`$ integers in the window.

## 3. Transferring agreements between classes

We will control changes on the whole interval from changes in
the single residue $`r`$. For every class $`s`$ modulo $`q`$ one
can split it into at most two classes modulo $`2q`$ if needed,
and on each resulting part choose a fixed shift $`b`$ taking it
into $`r`$ modulo $`q`$ such that

```math
C(n)=C(n+b)
\tag{5}
```

for all but $`o(N)`$ of its integers on $`[N/2,3N]`$.

Here is the reason the probabilities one half are important.
Suppose a fixed red anchor $`a`$ sends a residue of $`y`$ by
$`y\mapsto2y-a`$ to a class strictly higher in red order with a
gap. At all but $`o(N)`$ positions of this residue in a compact
rescaled window, the two colours must be **opposite**. They cannot
both be red off the score exceptions. Each position separately is
red with limiting proportion one half, using the image class
modulo twice the modulus for the second position. Hence both being
blue also costs only $`o(N)`$. The same reasoning applies to any
further fixed subdivision.

If there is a class $`t`$ strictly above both $`s,r`$ with gaps,
choose fixed red anchors $`a,a'`$ congruent to $`2s-t,2r-t`$
respectively modulo $`2q`$, using the same representative of $`t`$.
Put $`b=(a'-a)/2`$. The common point
$`2n-a=2(n+b)-a'`$ has the opposite colour to both starts off
$`o(N)`$ exceptions. Otherwise the top class is not separated
above $`s`$ and there is a class $`t`$ strictly **below** both
$`s,r`$ with gaps. For each lift $`s'`$ modulo $`2q`$, choose
fixed red anchors $`a,a'`$ congruent to $`2t-s',2t-r`$ modulo
$`2q`$. For $`n`$ in this lift the common start $`y=(n+a)/2`$
in $`t`$ sends to $`n,n+b`$ with $`b=a-a'`$. This proves (5)
by the same opposite-colour property. Negative fixed shifts
do not matter on the stated windows.

## 4. The first distance with many changes

Fix $`0<\varepsilon\lt\min(1/3,\kappa/8)`$. Let $`t`$ be the
smallest positive multiple of $`h`$ with $`D_N(t)\ge\varepsilon`$.
For large $`N`$ it exists and $`t=o(N)`$ by Section 1, since every
fixed interval $`[0,\gamma N]`$ contains a positive proportion
of multiples of $`h`$.

For $`0\le i h\lt t`$ and $`d\in\{1,2,4\}`$, telescoping and
shifting the endpoints of $`NI_0`$ gives

```math
D_N(dih)\le d D_N(ih)+O(t/N)\le4\varepsilon+o(1).
\tag{6}
```

This includes $`i=0`$. Uniformly for $`w`$ in the range used here
and $`s=dih`$ we have

```math
|W_{C,V}(w+s)-W_{C,V}(w)|\le N D_N(s)+O(s+1).
\tag{7}
```

Indeed hold $`j`$ fixed and compare the two second entries. Terms
entering or leaving the interval cost $`O(s+1)`$. The others can
differ only at a colour change of length $`s`$, counted injectively
by the smaller second entry in $`NI_0`$.

For all but $`o(N)`$ starting points $`n\in NI_0`$ in $`r`$,
every one of the finitely many $`w=dn+b`$ satisfies (4), by
injectivity. Throughout the step sequence $`n+ih`$ with
$`0\le ih\lt t`$, the corresponding images $`w+dih`$ are still
in $`[N/2,10N]`$ for large $`N`$. By (6) and (7), **every**
tested count at all these images is at least
$`(\kappa-4\varepsilon-o(1))N`$. None can be bad by (3).
The anchor test therefore forbids a red-to-blue step throughout
that sequence. This argument charges exceptions only at the
starting points and uses no union bound over a growing number
of steps.

It follows that only $`o(N)`$ starts in $`r`$ are red with $`n+t`$
blue. The opposite changes differ in count by at most $`O(t+1)`$
by subtracting the red counts in the two translated intervals,
since $`q`$ divides $`t`$. Thus there are only $`o(N)`$ changes
in $`r`$ at distance $`t`$.

To apply (5) at both endpoints we may ensure that $`2q`$ divides
$`h`$. In the first anchor construction take $`b\equiv a\pmod{4q}`$
there, and in the second take
$`a_1\equiv2a+b_1-2b\pmod{8q}`$. Make this choice before defining
$`t`$. Each part in (5) then contains $`n+t`$ whenever it contains
$`n`$. Both integers are in the enlarged window. Apart from
$`o(N)`$ failures of (5), a change on that part gives a change in
$`r`$ at the same distance, up to $`O(1)`$ boundary positions
from the fixed shift. Summing the finitely many parts gives
$`D_N(t)=o(1)`$, the final contradiction.

This excludes the last possibility when both binary orders exist.
