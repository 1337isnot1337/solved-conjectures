# Erdős #124: zero-dimensional critical reserve spectrum

Erdős dot 2, 2026-12-04. Partial analysis of the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).
Use a finite gcd-one critical family $`D\subseteq\{3,4,\dots\}`$ with
$\sigma=1$ and no tight aligned integer cut. The finite exceptional
families are those in the
[aligned-cut checkpoint](https://github.com/1337isnot1337/solved-conjectures/commit/8a124278a3b8c465c9eeb9a407f655bb35af1c68).
Use the raw surplus and constants from the
[logarithmic gap checkpoint](https://github.com/1337isnot1337/solved-conjectures/commit/bf8f5be69ba673368a80cf990ea4152afa3f9b04).

**Theorem.** For each starting exponent, there exists a labelled
reserve $C$, with infinitely many terms of each base, such that
the subset sums of the coins outside $C$ have bounded gaps, whose convergence spectrum
$`E(C)=\{\theta\in\mathbb R/\mathbb Z:\|c\theta\|\to0,\ c\in C,\ c\to\infty\}`$
has Hausdorff dimension zero. The same is true already using only the
reserved coins from any one base. In particular $H_p(C)\subseteq E(C)$
has dimension zero for every $p>0$. This does not prove countability,
triviality of $H_1$, density one of the sums, or completeness.

## 1. Conservative safety defines a stationary pattern law

Fix a selected base $d$ and the irrational coordinate $`\alpha_*=
\log d/\log b_*`$ of the compact rotation used in the previous note.
Fix a large local horizon $H$ and take the phase-candidate set
$\Omega$ to be a small round ball in a chart of the identity
component, with Haar-null boundary, within the safe local phase
conditions. It has measure at least a constant times
$(\log H)^{-Kr}$, using the same tangent-space construction.
For $h\ge h_{\min}=\lceil\log_d H\rceil$, let $A_h$ consist of
phases whose $`b_*`$-coordinate after $h$ forward rotations lies
within $C_D d^{-h}$ of 0. The constants are the fixed
far-detection constants from the previous proof. The conservative
candidate region
```math
  \Omega_\infty=\Omega\setminus\bigcup_{h\ge h_{\min}}A_h
```
has strictly positive Haar measure: the circle projection is
onto, the discarded Haar mass is $O_D(H^{-1})$, and $H$ may be
sufficiently large. Each positive index $n$ for which the rotation
lies in $\Omega_\infty$ gives a safe coin $d^n$, since the candidate
test handles $x\le Hd^n$ and a later dangerous cut would have been
detected by one of the discarded tests. This may discard some
coins that are in fact safe.

Let $s_n$ be the indicator of membership at exponent $n$. Every
fixed-length word in $(s_n)$ has limiting forward frequency equal
to its Haar probability under the rotation. For a finite truncation
of the defining tests this is Kronecker–Weyl, since the finite word
cylinders have Haar-null boundary. For the full definition:
on the first $N$ indices, any detecting offset is $O_D(\log N)$
by the fixed-coordinate Matveev lower bound. The number of symbols
affected by discarding tests $h>U$ is therefore at most
```math
 O_D(Nd^{-U})+O_D(N^{1-\kappa}\log N),
```
by the uniform one-dimensional discrepancy bound, summing each target
length plus error. A length-$`J`$ cylinder can disagree on at most
$J$ words per disagreeing symbol (an $O(J)$ endpoint extension
has no effect). In Haar measure the same truncation costs
$O_D(Jd^{-U})$. First take $N\to\infty$, then $U\to\infty$,
to get the word-frequency equality. This argument does not assume
continuity of the infinite-test indicator.

As the cyclic rotation on its own subgroup closure is ergodic, its
positive-measure set $\Omega_\infty$ is visited almost surely.
Consequently the Haar probability $p_d(J)$ of a $J$-long all-zero
word tends to zero as $J\to\infty$. The same holds of the limiting
frequency of these words in the conservative exponent calendar.

## 2. Greedy spacing preserves vanishing relative mass of long gaps

Choose conservative safe coins cyclically through the bases,
always taking the earliest in the requested base at least four
times greater than the previous. Start after the initial tail
bounds. Each schedule has positive density; the same deficit
bound as before ensures bounded gaps for sums of unreserved coins.

Write $u_i=\log c_i$ in increasing reservation order and let $g_i=u_{i+1}-u_i$.
If the next selected base is $d$, then no conservatively safe
$d$-coin lies with log value in $[u_i+\log4,u_{i+1})$.
For $g_i\ge T_J=2(\log4+(J+1)\max_b\log b)$, at least half of
the log interval $[u_i,u_{i+1})$ consists of times $t$ such that
the next $J$ exponent indices of base $d$ after $t/\log d$
all have symbol zero. Indeed discard the initial $\log4$ and
the final $(J+1)\log d$. These strips are disjoint across successive
union gaps, and the fraction of the real log-time axis in the
all-zero windows for each $d$ tends to $p_d(J)$, by the word
frequency result (each exponent start occupies log length $\log d$).
Hence along reservation endpoints $U\to\infty$,
```math
 \limsup_{U\to\infty}
 \frac{1}{U}\sum_{i:\,u_{i+1}\le U,\;g_i\ge T_J}g_i
 \le 2\sum_{d\in D}p_d(J)\ \longrightarrow\ 0.
```
A gap between two successive reservations of one fixed base is a
sum of $|D|$ consecutive union gaps. If its log length is
$\ge |D|T_J$, it contains a union gap $\ge T_J$, and its
length is at most $|D|$ times the sum of its large constituent
gaps. Thus the same vanishing-long-gap-mass property holds for
each base's sequence of reserved exponent indices $n_i$.

## 3. Digit tree covering

For one base $d$, fix an integer $L$ and choose a tolerance
$0<\epsilon<1/(2(d^L+1))$. For $\theta$ such that
$`\|d^{n_i}\theta\|\le\epsilon`$ from index $i_0$ on, let $r_i$
be the nearest integer to $d^{n_i}\theta$ using $0\le\theta<1$.
Across exponent gap $g=n_{i+1}-n_i\le L$, the integer
$r_{i+1}-d^g r_i$ has absolute value $<1$, so $r_{i+1}$
is determined. Across a larger gap there are at most $4d^g$
possibilities by the same difference bound without rounding to
zero. Thus at level $n_k$ the number of possible cylinders is
at most $`(d^{n_{i_0}}+1)\exp[O_d(\sum_{i<k,\,n_{i+1}-n_i>L}
(n_{i+1}-n_i))]`$. Their diameters are at most $2\epsilon d^{-n_k}$.
The Hausdorff dimension bound is $O_d$ times the limsup fraction
of exponent mass in long gaps. Take the countable union over
$i_0$ to include the convergence property, then let $L\to\infty$.
Section 2 makes the limit zero. Intersecting across bases can
only decrease the dimension.

## Why this does not yet give Hartman equidistribution

Gap regularity and dimension zero alone cannot imply countability
or trivial $H_1$. For a one-base model, remove windows of exponents
$[j!,j!+j^2]$ for $j\ge5$ and keep all other exponents. The
deleted fraction tends to zero (including weighted mass of
gaps in the exponent axis), while each window is unbounded in
length. Put a freely chosen digit 0 or 1 at the digit position
$m_j=j!+\lfloor j^2/2\rfloor$ and zero elsewhere in the base-$`d`$
expansion of $\theta$. These are uncountably many distinct
$\theta$ for $d\ge3$. At a kept exponent $n$, any future
nonzero digit $m_j>n$ contributes at most $d^{n-m_j}$ to
$`\|d^n\theta\|`$. Summing first over kept $n<m_j$, necessarily
$n<j!$, gives $O_d(d^{-\lfloor j^2/2\rfloor})$. The sum over
$j$ converges, so even the model $H_1$ is uncountable.
Thus an additional genuinely multi-base argument or a different
representation method is necessary; Fan's
[countability hypothesis](https://arxiv.org/html/2607.14071v7)
cannot be replaced here just by a Hausdorff-dimension bound.
