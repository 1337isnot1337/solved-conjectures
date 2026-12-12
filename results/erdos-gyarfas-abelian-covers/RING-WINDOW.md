# Mixed-seam ring certificates for Erdős–Gyárfás

**Completed partial theorem. The general conjecture remains open.** The
conditional construction below does not establish that an input block
exists. The sharpness statement concerns the integer interval test only,
not the minimum possible size of a graph counterexample.

[Original problem: Erdős (1997)](https://doi.org/10.1016/S0012-365X(96)00173-2)
· [Tracking issue #296](https://github.com/1337isnot1337/solved-conjectures/issues/296)
· [Sources and checks](RING-WINDOW-AUDIT.md)

## Theorem

Let $`H`$ be a finite simple graph of order $`h`$, with distinct
degree-two terminals and minimum degree at least three elsewhere. Assume
that $`H`$ has no simple cycles of length $`2^k`$ for integers $`k\ge2`$,
and that its nonempty simple terminal-path spectrum is contained in the
positive integer interval $`[m,M]`$. All lengths count edges.

For $`r\ge3`$ copies and $`0\le d\le r`$, identify consecutive terminal
pairs around the ring at $`r-d`$ seams and join them by an edge at the
other $`d`$ seams. The result is simple, has minimum degree at least
three, and has order $`rh-r+d`$. Every simple cycle not contained in an
input copy has length in $`[rm+d,rM+d]`$. For a power of two $`P\ge2`$,
the whole interval is strictly between $`P`$ and $`2P`$ if and only if
the following integer inequalities hold:

```math
\max(0,P+1-rm)\le d\le \min(r,2P-1-rM).
```

In particular, if $`M\le2m`$ and $`m\ge2`$, there is such a
certificate with at most $`2m+3`$ copies. The bound is optimal uniformly
for this interval test: when $`m=2^a-1`$ for any integer $`a\ge2`$ and
$`M=2m`$, no fewer copies work. If $`m=1`$ and $`M\le2`$, five copies
suffice.

## Proof

Use disjoint copies numbered cyclically. Each terminal participates in
exactly one seam, so no identification collapses vertices of one copy
or creates a loop. Two copies share at most one vertex, since there
are at least three copies. Consequently there are no duplicate edges,
even if the two terminals of a copy are adjacent. An identified
terminal has degree four; each terminal at an edge seam has degree
three. Each identification reduces the vertex count by one.

For a simple cycle not internal to a copy, the nonseam edges in each
used copy must form exactly one path between its two terminals:
an excursion cannot enter and leave at the same terminal without
revisiting it, and a simple cycle cannot use either terminal twice.
Thus the used copies and seams make the entire ring. The path lengths
sum with exactly $`d`$ additional units. This proves the cycle-length
interval and, by integer endpoints, the displayed test. Equivalently
a permissible $`d`$ exists exactly when

```math
r(m+1)\ge P+1,\qquad rM\le2P-1,\qquad r(M-m)\le P-2.
```

For each fixed $`P`$ the least candidate is
$`r=\max(3,\lceil(P+1)/(m+1)\rceil)`$. If it fails either upper
constraint no larger $`r`$ can work at that $`P`$.

For the uniform bound it suffices to handle $`M=2m`$. The criterion
becomes $`rm+2\le P\le r(m+1)-1`$: the residue $`P-rm`$ must lie
between 2 and $`r-1`$.

* If $`m`$ is a power of two, take $`P=2m^2`$ and $`r=2m-1`$; the
  residue is $`m`$.
* Otherwise take the first power $`P\ge m^2`$ and write $`P=km+t`$,
  so $`m\le k\le2m-1`$ and $`1\le t\le m-1`$. The remainder cannot
  vanish since $`m`$ is not a power of two. For $`t\ge2`$, choose
  $`r=k`$.
* If $`t=1`$, both $`m`$ and $`k`$ are odd. The possibility $`k=m`$ is
  impossible since $`m^2+1`$ is 2 modulo 8 and greater than 2. If
  $`k\ge m+4`$, replace $`P`$ by $`P/2`$ and take $`r=(k-1)/2`$;
  the residue $`(m+1)/2`$ is at most $`r-1`$. The remaining case
  $`k=m+2`$ gives $`P=(m+1)^2`$. Replace $`P`$ by $`2P`$ and take
  $`r=2m+3`$; the residue is $`m+2\le r-1`$.
* For $`m=1`$, take $`r=5`$, $`P=8`$, and $`d=4`$.

To check sharpness, suppose $`m=2^a-1`$, $`a\ge2`$. Powers below
$`m`$ are too small. The powers from $`m`$ up to but not including
$`(m+1)^2`$ have the form $`(m+1)2^b`$ with $`0\le b<a`$.
The lower inequality forces $`r\le2^b`$ (the quotient and remainder
on division by $`m`$ are both $`2^b`$); the upper inequality then
fails. At $`P=(m+1)^2`$, the quotient is $`m+2`$ and the remainder
is one, so the lower inequality requires $`r\le m+1`$ whereas the
upper inequality requires $`r\ge m+2`$. For all powers at least
$`2(m+1)^2`$, the upper inequality requires $`r\ge2m+3`$,
attained above at the first such power.

This result reduces the worst-case copy bound at $`M=2m`$ from
$`4m+3`$ in the [all-edge certificate of iis:2612.00582](https://isitsolved.com/journal/2612.00582/a-lean-formalization-of-iis-2611-00573-and-a-path-length)
to $`2m+3`$ and saves one vertex per identified seam. It is not
an assertion that the bound is uniformly better for all $`M<2m`$
or that every input graph realizes each length in its interval.
