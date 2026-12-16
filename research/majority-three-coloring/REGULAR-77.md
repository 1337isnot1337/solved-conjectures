# Direct suppression and exact level comparisons at degree 77

**Theorem.** Let a finite loopless digraph without repeated arcs have
outdegrees in $`\{77,78\}`$ and maximum indegree at most 78. From any list
of three distinct colors at each vertex one can choose a color so that
no vertex matches more than half its outgoing neighbors. Opposite arcs
are allowed. There is no intersection hypothesis.

This proof uses the paired count comparison in
[REGULAR-PAIRED.md](REGULAR-PAIRED.md). The two arithmetic certificates
are [check_regular_77.py](check_regular_77.py) and
[check_regular_paired.py](check_regular_paired.py), the latter reading
[regular-paired.txt](regular-paired.txt). Each runs with the Python
standard library and assertions enabled.

## Systems and quantities to be bounded

Delete an arbitrary outgoing arc at each vertex of outdegree 78.
Restoring it increases both the allowance and the possible number of
matches by one. Put $s=38$, $M=76$ and $B=78$. Use independent uniform
list colors. At each vertex and listed color $(v,a)$ allow at most one
constraint. It forbids $v$ having color $a$ with at least $s+1$ matches
in an arbitrary active subset of its successors listing $a$. For a system
$S$ write $Z(S)$ for the probability of avoiding all its forbidden events.

To **suppress** a color at a site is to drop its constraint centered
there and remove the site from all active sets of that color. Write
$`S^{*u}`$ for the system suppressing all three colors at $u$.

For an absent pair $(v,a)$ choose $m$ active successors and an additional
eligible successor $u$. Its pivotal event $A$ requires both $v,u$ colored
$a$ and exactly $s$ matches among the $m$ active successors. Define
$b(m,i)=\binom mi2^{m-i}/3^m$ and $F(m,i)=\sum_{j\le i}b(m,j)$ with
out-of-range masses zero. Thus $\Pr(A)=b(m,s)/9$.

Use the following rational constants.

```math
\begin{gathered}
 X=0.00126,\quad T=0.000319,\quad T'=0.000245,\quad
 L=1.05,\quad R=1.0263,\quad
 Y=\frac{L(1-2X)-1}{2(B-1)},
 \\ K=1+\frac{3X}{1-3X}+\frac{3(B-1)Y}{1-2X},\qquad
 L_0=L+\frac{2Y}{1-2X},\quad K_0=K+\frac{3Y}{1-2X},
 \\ C=L_0L,\qquad J=K_0K.
\end{gathered}
```

We prove by induction on the number of constraints that $Z(S)>0$ and
that all of the following estimates hold, dividing every numerator by
$Z(S)$.

1. $\Pr(A,\text{ avoid } S)/Z(S)\le w_m$.
2. $`\Pr(A,\text{ avoid } S^{*u})/Z(S)\le (K/L)w_m`$.
3. For two absent pairs of distinct colors at the same center and
   with the same additional successor $u$, the sum of the two ratios
   in item 2 is at most $2Y$. The other active sets may differ.

In particular item 2 charges removal of **every** occurrence of $u$
in the numerator. The denominator still uses the original $S$.

The constants $w_m$ below are zero for $m<s$. Our checker verifies

```math
\sum_{m=0}^M w_m\lt X,\quad \max_m w_m\lt T,\quad
  \max_{m\lt M}w_m\lt T',\quad (T+T')K/L<2Y.
  \tag{1}
```

Activating successors in a fixed order splits a whole forbidden event
into disjoint pivotal events. Item 1 therefore gives a whole-event
bound $X$ for an absent constraint. Positivity follows at each induction
step by removing one constraint and using this bound in the smaller
system. For the empty system positivity holds directly.

## Direct prices for suppressions

A price is an upper bound on the ratio of the new survival probability
to the old. In systems with at most $|S|$ constraints, all prices below
use only the induction hypothesis for systems of strictly smaller size.

Suppose $x$ has at most $B-1$ predecessors whose constraints use it.
Suppressing one color at $x$ costs at most

```math
P Q^{B-1}< R,\qquad P=(1-X)^{-1},\quad Q=1+T/(1-X).
```

Indeed, dropping a constraint costs $P$. For a single successor
deactivation, compare to the system omitting the constraint. Relative
to that system the increase is at most $T$ by item 1, and the previous
survival fraction is at least $1-X$.

Suppressing any two colors at $x$ costs at most

```math
1+\frac{2X}{1-2X}+(B-1)\frac{2Y}{1-2X}=L.
 \tag{2}
```

To see this, first count newly surviving colorings for which no
predecessor row was violated before suppression. These avoid the
system with just the affected center constraints at $x$ removed.
The whole-event bound therefore gives the middle term. Every other
newly surviving coloring is counted under at least one originally
violated predecessor row, even if it also violated a center row.
For a predecessor $y$ remove
the affected constraints at $y$, at most two of them, obtaining $S'$.
A newly surviving coloring originally violating such a row must
realize its pivotal event with $u=x$. It must also avoid $`(S')^{*x}`$
because this system is a relaxation of the new system. Item 3 gives
$2YZ(S')$ as an upper bound, with item 2 and (1) sufficing for a single
row. Since $Z(S)\ge(1-2X)Z(S')$ this proves the last term. If there
are no affected rows at $y$ its contribution is zero. In particular
the argument never requires a pivotal bound at the same induction size.

Suppressing all three colors costs at most $K$. Again count a center
violation only if there is no predecessor violation. This term is at
most $3X/(1-3X)$. At a predecessor with three affected rows take the
three unordered pairs of rows. For each pair, delete just those two
constraints for the comparison and use the same argument, since all
occurrences of $x$ are suppressed in the resulting numerator. Every
initial violation is counted twice. Thus each predecessor costs at
most $3Y/(1-2X)$ in the union bound. With one or two rows the preceding
bounds suffice.

At a site with $B$ predecessors the two- and three-color prices become
$L_0$ and $K_0$. When treating a pivotal event start at $v$. After
suppressing its opposing colors all constraints centered there are
gone, since its target pair is absent. Thus the smaller prices apply
at every successor of $v$, including $u$.

## The two full targets

Item 3 follows from (1) and item 2 unless both pivotal events have
$m=M$. In this last case both active sets comprise precisely the other
76 successors and all of them list the two target colors $b,c$.

Suppress all three colors at both $v$ and $u$ at cost at most $J$.
Write $S_0$ for this common relaxed system. In each numerator of item 3
the avoidance event implies avoidance of $S_0$. Neither forced site
now affects this latter event, so redrawing them costs no further
factor. The sum of the two ratios is at most $J/9$ times the sum of
the probabilities of exactly $s$ matches to $b$ and to $c$ among the
other 76 successors conditional on survival of $S_0$.

By [the joint comparison](REGULAR-PAIRED.md), the mean of these
last two probabilities is at most $`2.304\,b(M,s)`$. Its hypotheses
hold by the one- and two-color prices above, applicable also after
any prior suppressions on these successors. The all-color price
$K$ is less than $LR$ as required for its error bound.
The checker verifies $`2.304\,Jb(M,s)/9<Y`$. This proves item 3 once
the two single-event estimates have been shown.

## Marking for one target

For item 1 suppress both opposing colors at each of $v,u$ at total
price at most $C$. For item 2 do the same at $v$ and suppress all
colors at $u$, at price at most $CK/L$. In either case write $C'$
for that price bound. Conditional on the target color at the forced sites,
survival in the relaxed system is at most survival with those sites
redrawn uniformly. Every remaining prescription there asks for $a$,
so releasing the forced sites can only remove matches.

Let $E$ be the $m$ tested positions. Fix the exterior, the redrawn
colors at $v,u$, and independent uniform choices of the alternative
color on failure at every position in $E$. As a function of the set
of positions using $a$, let $D$ denote the decreasing indicator of
avoiding the color-$`a`$ constraints and $H$ the increasing indicator
of avoiding the others. Write $R_0$ for the ordinary random success
set. For a mark set $A_d$ consisting of the first $d$ positions in an
independent uniform order of $E$, the survival indicator after
suppressing both opposing colors at every mark is

```math
D(R_0)H(R_0\cup A_d).
```

Its expectation $g_d$ is at most $C'L^d Z(S)$. An expectation here
and below includes all fixed data averaged with their original laws.

Use a uniform permutation chain $I_i$ of the positions, with the
initial successes ordered uniformly first and the remaining positions
in marking order. Then $R_0\cup A_d=I_{N_d}$ for
$N_d=|R_0\cup A_d|$. Conditional on any size path the permutation is
uniform, since relabelling $E$ preserves the entire size path and
acts transitively on the permutations. The chain is therefore
independent of the path. Set

```math
t_i=\mathbb E[D(I_i)(H(I_{i+1})-H(I_i))]\qquad(0\le i\lt s).
```

Let $V$ denote the survival event in the numerator of item 1 or 2.
Telescoping the product $DH$ up to level $s$ from each initial size
at most $s$, using that $D$ decreases and that $I_s$ has the
conditional success-set law given the pivotal event, gives

```math
F(m,s)\Pr(V\mid A)\le g_0+\sum_{i\lt s}F(m,i)t_i.
 \tag{3}
```

A growth from $N_d=j$ to $N_{d+1}=j+1$ occurs with probability

```math
p_{dj}=(2/3)b(m-d-1,j-d).
```

The newly marked site must have been an ordinary failure, with $j-d$
ordinary successes outside the old and new marks. The usual increment
$g_{d+1}-g_d$ therefore dominates $\sum_{i<s}p_{di}t_i$, by
$D(R_0)\ge D(I_i)$ on growth at $i$. It is at most
$(L-1)L^d C' Z(S)$ by (2).

We will exhibit nonnegative $a_d$ so that the same upper bound on
increments, weighted below for long rows, gives

```math
\sum_{i\lt s}F(m,i)t_i\le
 C' Z(S)(L-1)\sum_d a_d L^d.
 \tag{4}
```

This yields items 1 and 2 from (3) with

```math
w_m=\frac{C b(m,s)}{9F(m,s)}
 \left(1+(L-1)\sum_d a_d L^d\right).
 \tag{5}
```

For $s\le m\le67$ take $a_d=1$ for $d<20$,
$a_{20}=F(m-20,s-21)/p_{20,s-1}$ and all others zero. The checker
verifies $\sum_d a_dp_{di}\ge F(m,i)$, proving (4) with the ordinary
increments in these cases.

## Weights for repeated intersections

Assume $68\le m\le76$. Use the coefficients in `COEFFICIENTS` in the
checker, in units of $1/1000$. Put

```math
\phi(0),\phi(1),\ldots,\phi(5),\phi(r\ge6)
 =1,\ 0.84,\ 0.64,\ 0.50,\ 0.38,\ 0.28,\ 0.22.
```

The following comparisons hold for $0\le r\le M$, using zero as the
maximum of an empty set.

```math
\begin{aligned}
 \sum_{n\le M-r}w_n&\le X\phi(r),
 \\ \max_{n\le M-r}w_n&\le T\phi(r),&
 \max_{n\le M-1-r}w_n&\le T'\phi(r),
 \\ (K/L)\max_{n\le M-r}w_n&\le Y\phi(r) \quad (r\ge1).
\end{aligned}
\tag{6}
```

These are finite checks on (5), with no dependence on the induction
size.

For each opposing row still present after the two forced sites have
been treated, let its fixed width $w$ count the positions of $E$ used
by the row, including its center if present in $E$. The width is fixed
before any marks. Put

```math
q_{dw}=\sum_{r=0}^d\phi(r)
       \frac{\binom{w-1}r\binom{m-w}{d-r}}{\binom{m-1}d}
       \qquad(1\le w\le m).
```

This is the mean discount given that the next mark is a specified
position of the row, since the previous marks are uniform among the
other $m-1$ sites. It is positive and nonincreasing in $w$ by nesting
the counted sets of positions.

When $H(V)=0$ and $`H(V\cup\{x\})=1`$, every violated opposing row at
$V$ uses $x$. Give priority to rows using $x$ as a successor. If any
such row is violated, let $W(V,x)$ be the largest fixed width among
those violated predecessor rows. Otherwise take the largest width
of a violated row centered at $x$.
Define $M_d$ as the expected increase in the survival indicator at the
next mark $x$, giving each increase weight $1/q_{d,W(R_0\cup A_d,x)}$.
Then

```math
M_d\le (L-1)L^d C' Z(S).
 \tag{7}
```

To prove (7) fix the next position $x$ and repeat the union bound of
(2) on the system after the previous $d$ marks. Each gain can be
charged to an originally violated row of the chosen width, with the
weight for that row. Sum over predecessor rows using their own weights
and over center rows only for gains without predecessor violations. For a row of width $w$ at $x$, let $r$ be its count of
previous marks among the other $w-1$ positions. If its center was
already marked there is no charge. Otherwise all $r$ have been
successor deactivations.

* The charge for each center row at $x$ is bounded by
  $X\phi(r)/(1-2X)$ before weighting, by (6).
* At a predecessor with two originally full affected rows, both
  widths and both $r$ counts coincide. Indeed each such row uses
  the center and all 77 successors. Every mark suppresses both
  colors of these rows at any of their tested positions, since
  they are opposing colors. When $r=0$ charge the pair
  $2Y/(1-2X)$ by item 3. When $r\ge1$, (6) and item 2 bound the
  total by $2Y\phi(r)/(1-2X)$.
* For a singleton, or two rows with at least one originally short,
  use separate charges. Use $T(K/L)\phi(r)/(1-2X)$ for the first,
  taking the longer row first, and $T'(K/L)\phi(r)/(1-2X)$ for the
  second, each with its own $r$. This follows from item 2 and (6).

All these charges multiply the survival probability before the new
mark. Replace that probability by its uniform upper bound
$C'L^d Z(S)$ before averaging. In every term $\phi(r)/q_{dw}$ now
has mean one, including terms bounding zero when a center was already
removed. The total coefficient is at most $L-1$ by (1) and (2),
as claimed.

## Recovering earlier levels from a later transition

Split $t_i=\sum_w t_{iw}$ by the width $W(I_i,x)$ on positive gains,
where $x$ is the next position of the chain.
Use the direct comparison at $j=i$ for widths $w\ge24$. Their
contribution to $\sum_d a_d M_d$ dominates the corresponding part
of the left side of (4) because the checker verifies

```math
\sum_d a_dp_{di}/q_{d,24}\ge F(m,i).
 \tag{8}
```

For a fixed smaller width $w$, put $h_j=\binom{m-j-1}{w-1}$ for
$0\le j<m$. Thus $h_i>0$ for $i<s$. Given growth at level $j$, the
ordinary size $r=|R_0|$ has law $j-d+\mathrm{Bin}(d,1/3)$, since the
ordinary indicators inside the first $d$ marks remain unrestricted.
Conditional on this growth and size, put $V=R_0\cup A_d$ and let $x$
be the new mark. We claim that the conditional probability of a gain
of width exactly $w$ is at least

```math
h_j \max_{\substack{r\le i\le j\\ i\lt s}}\frac{t_{iw}}{h_i}.
 \tag{9}
```

An empty maximum is zero.

For any one admissible $i$ choose a uniform $i$-subset $I$ of $V$
containing $R_0$. By symmetry $I$ is uniform, $x$ uniform outside
$I$, and conditional on $I,x$ the extra $j-i$ positions of $V$ are
uniform outside $`I\cup\{x\}`$. The sampling remains independent of
the exterior, redrawn colors and alternatives. The event
$`D(I)(H(I\cup\{x\})-H(I))=1`$ of width $w$ has probability $t_{iw}$.
Choose a violated row of this width and the prescribed priority
using only $I,x$ and the fixed color data. At most $w-1$ further failures need to be retained to
keep it violated. The extra successes avoid these positions with
probability at least

```math
\frac{\binom{m-i-w}{j-i}}{\binom{m-i-1}{j-i}}
 =\frac{h_j}{h_i}.
```

On this event the row is still violated at $V$, no new violation
can have appeared, and $`H(V\cup\{x\})=1`$. A retained predecessor row
keeps its priority. If the retained row is a center row then there
was no predecessor violation and there still is none. Thus
$W(V,x)=w$ exactly and $D(R_0)\ge D(I)=1$. This works for every allowable $i$,
proving (9). The exact width allows summation over $w$.

## A finite dynamic program

For each $w<24$ write $z_i=t_{iw}/h_i$. For nonnegative numbers, a
maximum is the integral over $u\ge0$ of the indicator that some
element exceeds $u$. Apply this to (9) and also to each $z_i$. It
suffices to prove the desired weighted comparison for every subset
$`A\subseteq\{0,\ldots,s-1\}`$ of indices exceeding a given $u$.

For fixed $j$ let $i$ be the largest member of $A$ at most $j$,
if any. The interval $[r,j]$ meets $A$ precisely when such $i$ exists
and $r\le i$. The latter condition has probability $F(d,d+i-j)$
conditional on growth at $j$. Thus we need

```math
\sum_{i\in A}\left(
     \sum_d\frac{a_d}{q_{dw}}
     \sum_{j=i}^{b_i-1}p_{dj}F(d,d+i-j)h_j
     -F(m,i)h_i
 \right)\ \ge0,
 \tag{10}
```

where $b_i$ is the next larger member of $A$, or $m$ if $i$ is last.
Indeed this is exactly (9) summed with weights $a_d/q_{dw}$ minus
the required contribution for $A$.

In decreasing order of $i$ compute the least possible value of (10)
over sets whose first member is $i$. Choose $b_i$ from
$i+1,\ldots,s-1,m$, and minimize the parenthesised quantity plus
the previously computed value at $b_i$, taken as zero at $m$.
This covers every nonempty subset. The empty set has value zero.
The checker finds every minimum nonnegative by clearing denominators
and using integer arithmetic. Together with (8) and (9) this proves
that $\sum_d a_d M_d$ dominates the left side of (4). Now (7)
proves (4) and completes the induction.

For reference the resulting single bounds sum to less than
$0.001245$, their maximum is less than $0.00031855$, and their
maximum below full length is less than $0.00024471$. Taking all
eligible successors active in all constraints gives the asserted
majority list coloring.
