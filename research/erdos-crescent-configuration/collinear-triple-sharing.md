# Equally spaced collinear clouds require extensive three-way length sharing

**Erdős #217, issue #1188. Partial obstruction.** In the balanced collinear progression template left by [the center-gap reduction](collinear-center-reduction.md), all three adjacent cloud pairs must share linearly many *exact* lengths, with linear multiplicity in each pair. It is not enough to have equal coarse center gaps, or sharing between only two pairs at a time.

## Statement

Suppose the cloud sizes are in $`[0.998m,1.002m]`$, $`n=4m`$, where $`m\to\infty`$. Allow $`o(m)`$ outliers. After scaling by the common center gap, the cloud radii are $`o(1)`$ and the centers tend to $`0,1,2,3`$ on a line. For an exact length $`\ell`$ in the adjacent band, let $`E_a(\ell),E_b(\ell),E_c(\ell)`$ be its retained edge counts on $`a=01,b=12,c=23`$, respectively. Then eventually
```math
\sum_\ell \min\{E_a(\ell),E_b(\ell),E_c(\ell)\}\ge 10^{-9}m^2.
```
In particular, at least $`10^{-9}m/8`$ distinct lengths each occur at least $`10^{-9}m/8`$ times in *every* adjacent cloud pair (asymptotically, allowing integer rounding).

## Purification and exact certificate

The coarse distance bands are: internal only; the unit band on $`a,b,c`$; the double band on $`02,13`$; and the triple-distance band on $`03`$. The words “unit,” “double,” and “triple” distinguish geometric scales, not ranks.

If the displayed inequality fails, for every length in the unit band delete all edges on its least-used adjacent pair. This costs less than $`10^{-9}m^2`$ additional edges and makes every such exact length use at most two of $`a,b,c`$. The relevant rank categories are now internal, double, triple-distance, and the three categories $`ab,ac,bc`$. A rank is placed in just one category; if it uses one pair, any category containing that pair works. The overlapping categories do not double-count ranks. Each cloud pair has a single global mass constraint summing its edges across all categories where it is allowed.

Use the [degree-pattern and isosceles-base relaxation](four-cloud-path-certificate.md), with rank-bin width $`1/24`$ in units of $`m`$, size deviation $`1/500`$, $`m\ge1000`$, and the same deletion allowances. Explicitly, after the first deletions the loss is $`o(m^2)+10^{-9}m^2\le 2\cdot10^{-9}m^2`$ for large $`m`$. Drop every rank losing more than $`m/10000`$ edges. At most $`2\cdot10^{-5}m`$ ranks are dropped. Accounting for at most $`4m`$ edges each, total loss is less than $`m^2/1000`$. This lies inside the verified allowances, which also permit up to $`m/10000`$ dropped ranks. Old multiplicities remain the rank labels after deletion.

The [standard-library verifier](verify-collinear-triple.py) constructs the necessary inequalities using the existing path-band generator, then checks the bundled nonnegative integer weights. The positive exact margin is $`294554752711/30000000`$. Thus the purified bands are impossible.

For the last implication of the statement, put $`\delta=10^{-9}`$. At most $`4m`$ lengths have a minimum strictly smaller than $`\delta m/8`$, contributing at most $`\delta m^2/2`$ to the sum. Every remaining length contributes at most $`4m`$, because its original rank was less than $`4m`$. At least $`\delta m/8`$ such lengths are needed.

As a diagnostic, the same rank-and-base relaxation with its full three-pair unit band did not yield a contradiction. The new certificate rules out pairwise-only sharing, not the equal-spaced collinear geometry itself. The unrestricted [Erdős #217](https://www.erdosproblems.com/217) remains open.
