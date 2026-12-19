# Extending at both ends to protect against a shorter return

**Partial theorem.** Keep the graph, diameter D and girth g of the
[path argument](PATHS.md). Fix an integer h strictly between D and g.
If the graph has no simple cycle of length $`2h`$, **every path of
length $`g-h`$ lies on cycles of at least $`h-D`$ distinct odd lengths**
in the interval $`[g+2,2D+1]`$.

In particular the graph has a simple $`2h`$-cycle whenever
$`D\lt h\lt g`$ and $`2h+g>4D+1`$. In a bipartite graph it has a
simple $`2h`$-cycle for every $`D\lt h\lt g`$. The latter follows
because no odd length is available. The former follows because the
number of available odd lengths is $`\lfloor(2D+1-g)/2\rfloor`$.
A shortest cycle has length at most $`2D+1`$, since otherwise a
$`(D+1)`$-edge arc and a shorter path already give a shorter cycle.

The reason mere extension does not suffice in general is that a shortest
return may follow the constructed path at one or both ends. We keep the
shorter excluded subpaths far enough inside the final path to survive
these shared tails. This also gives a version with no girth assumption.

## General form

Let G be a nonempty connected finite simple graph of minimum degree at
least three, without a simple cycle of length $`2h`$. Put

```math
D\lt h\le 2D,\qquad M=2D+1,\qquad L=D+1,\qquad s=h-D.
```

Start with a path A of positive length $`a\le M-h`$. Suppose A lies
in no cycle of length less than $`a+h`$. Use either of the following
hypotheses.

- The girth is at least $`a+h`$.
- A is a single edge. Write $`R=\max(M-h,\lceil D/2\rceil)`$.
  No vertex at distance less than R from either endpoint of A lies
  on a cycle of length at most h. This implies the starting condition.

Then A lies on cycles of at least s distinct odd lengths in
$`[a+h+2,M]`$. For the initial theorem take $`a=g-h`$. If the girth
condition holds, the inequality $`h\le 2D`$ follows from $`h\lt g\le M`$.

## Construction

Assume that fewer than s of the indicated odd lengths occur through A.
For each m from $`a+h`$ through M in increasing order, the current path
has length $`m-h`$. Use the [two-end rule](PATHS.md#the-two-end-rule)
to extend the path by one edge at one end, so the result $`P_m`$ lies
on no m-cycle. If there is no m-cycle through A then either end works.
When m is odd and the previous step exists, in that case extend at
the **opposite** end from the previous step.

The rule applies in the local setting too. Before each step both
endpoints are within distance at most $`M-h-1`$ of A. They therefore
have local girth exceeding h. Every extension used at this stage is
nonbacktracking and gives a simple path. Indeed, its length is at most
$`M-h+1\le h`$, and a repetition would give a cycle of length at most h
through an internal vertex, which is excluded under either hypothesis.

The constructed path now has length $`M-h+1`$. Exactly $`s-1`$
additional edges will bring it to length L. We will choose how many
to add at each end.

## Counting the two ends

Fix a left and a right end and retain them throughout extension. Let
$`T=M-a-h+1`$ be the number of construction steps. For
$`0\le k\le\lfloor(T-1)/2\rfloor`$, let $`l_k,r_k`$ count left and
right extensions among the **last** $`2k`$ steps. Define
$`b_k=l_k-k=k-r_k`$. Then $`b_0=0`$, and consecutive differences are
in $`\{-1,0,1\}`$. An increment is nonzero only when the two newly
counted steps both used the same end. Those steps were an even m followed
by an odd $`m+1`$. The odd length is at least $`a+h+2`$, since the first
construction step is never counted. By the opposite-end rule, the odd
length must actually occur through A. Different increments refer to
different odd lengths. Hence

```math
\max_k b_k-\min_k b_k\le s-1.
```

Use at least $`-\min b_k`$ of the extra edges on the left and at least
$`\max b_k`$ on the right. This is possible by the range bound. For every
m the resulting L-edge path extends $`P_m`$ by at least
$`\lfloor(M-m)/2\rfloor`$ edges at **each** end. Indeed, the last
$`2\lfloor(M-m)/2\rfloor`$ construction steps all came after $`P_m`$.

For the local hypothesis we can also keep the total number of extensions
at each end at most R. If there were u left extensions during construction,
then $`u-l_k\le T-2k`$, so $`u+k-l_k\le T-k\le R`$ because $`a=1`$
and $`T=M-h`$. Thus the required additions on the left fit. The same
argument works on the right. The combined capacity $`2R`$ is at least
the total number D of extensions, so we can distribute all remaining
additions.

Use arbitrary nonbacktracking edges for these extra steps. Every internal
vertex of the resulting walk P has local girth greater than h, since
in the local case all such vertices are within distance $`R-1`$ of A.
As $`L\le h`$, P is simple.

## The closing path

Take a shortest path Q between the ends of P, of length at most D.
Traverse P and Q in the same direction and trim their common initial
and final segments. They are distinct simple paths, so the remaining
paths have positive length and differ at both ends.

They cannot meet internally. Otherwise, splitting both at such a meeting
gives a cycle in the two prefixes and a cycle in the two suffixes.
The prefix cycle can be chosen to use the first remaining edge of P,
by taking the first meeting along P with that prefix of Q after the divergence. The suffix
cycle can likewise use its last remaining edge. Every edge of P has an
endpoint internal to P, so both cycles have length greater than h.
This would require total length greater than $`2h`$, whereas the original
paths cost at most $`M\lt2h`$.

Thus the remaining paths form one simple cycle of length m, with
$`h\lt m\le M`$. If the total trimmed from P is k, then
$`2k+m\le M`$. In the local case $`a=1`$ and $`m>h`$. In the global case
the girth is at least $`a+h`$. Thus $`m\ge a+h`$ in either case.
Now the padding bound ensures the cycle
contains $`P_m`$, since at most $`\lfloor(M-m)/2\rfloor`$ edges were
trimmed in total. This contradicts its construction.

## A local consequence without a girth bound

If $`D\lt h\le 2D`$ and $`3h>4D`$, the interval $`[h+3,2D+1]`$ has
fewer than $`h-D`$ odd lengths. Hence, in the absence of a $`2h`$-cycle,
**every edge has an endpoint at distance less than R from a cycle of
length at most h**. In particular when D is five and h is eight, every
edge is within two steps of a cycle of length at most eight. In the
Erdős–Gyárfás setting the only such cycles have lengths 3, 5, 6 or 7.

This argument is a self-reviewed research result for
[#296](https://github.com/1337isnot1337/solved-conjectures/issues/296),
12 December 2026. The diameter restriction remains a real limitation.
Neither the counting of odd lengths nor the local consequence alone
settles the conjecture.
