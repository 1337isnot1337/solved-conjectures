# Forcing equations from both sides of a cut

Use the [simultaneous spanning lemma](spanning.md). All logarithms
are binary. We have a finite nonempty ordered list of labels $`v_y`$
in a binary vector space $`V`$ of dimension at most $`d`$. Repeated
labels are allowed. There are either one or two teams, and
$`V`$ is the direct sum of spaces $`V_P`$ indexed by teams. Each
label of team $`P`$ is in $`V_P`$. The order can be arbitrary.

**Lemma.** Fix $`C>0`$. As $`d\to\infty`$, there is a subspace
$`H=\bigoplus_P H_P`$, with $`H_P\le V_P`$, for which the number
$`M`$ of distinct pairs $`(P,v_y+H)`$ satisfies $`\log M=o(d)`$.
Given any list of at most $`C(1+\log M)`$ vectors, each in a specified
$`H_P`$, we can select a total of $`o(d)`$ positions $`Q`$ with the
following property.

For every position $`x\notin Q`$, each requested vector in $`H_P`$
belongs to the span of differences

```math
 v_y-v_z,\qquad y,z\in Q\text{ on team }P,\qquad
 (y,z\lt x)\ \text{or}\ (y,z\gt x).
 \tag{1}
```

The selection may depend on the vector list. It works simultaneously
for all $`x`$. In particular, a linear functional that is constant on
the selected labels of that team on each side of $`x`$, possibly with
different constants, kills the requested vectors of that team.

## One step

Start with $`H_0=0`$. At step $`i`$ suppose the number $`M_{i-1}`$
of team and coset pairs modulo $`H_{i-1}`$ satisfies

```math
 (\log M_{i-1})/d\longrightarrow s_{i-1}>0.
```

Choose a team with the most cosets. Let $`A`$ be its distinct labels
in the quotient of its team space by the part of $`H_{i-1}`$ there.
Keep one actual position per label. Write $`c=s_{i-1}/4`$. Among
affine flats $`F`$ meeting $`A`$, maximize

```math
 \log |A\cap F|-c\dim F.
```

Comparison to the entire team quotient gives $`|A\cap F|\ge 2^{s_{i-1}d/2}`$ for large $`d`$. Also every relative flat of
codimension $`r`$ in $`F`$ contains at most a fraction $`2^{-cr}`$
of $`A\cap F`$, by maximality.

Split $`A\cap F`$ into two nearly equal parts at a cut between positions
in the original order. Each has at least a third of the points.
In each part $`B`$, maximize $`\log |B\cap F'|-(c/2)\dim F'`$ over
affine subflats of $`F`$ meeting $`B`$. If the chosen subflat has
codimension $`r`$ in $`F`$, then

```math
 2^{-cr/2}|B|\le |B\cap F'|\le 3\cdot 2^{-cr}|B|.
```

Thus $`r\le 2(\log 3)/c`$. Inside the chosen flat the selected set
has the mass bound of the spanning lemma with constant $`c/2`$,
after translating the flat to a vector space.

Let $`W_i`$ be the intersection of the two direction spaces of
these subflats in the quotient. Extend $`H_{i-1}`$ in this team only
so $`H_i/H_{i-1}=W_i`$. For large $`d`$,

```math
 r_i=\dim W_i\ \ge\ s_{i-1}d/3.
 \tag{2}
```

On **either** side of the cut one can now span any prescribed list
of vectors of $`W_i`$ by differences of projected labels on that side.
For any fixed $`\varepsilon>0`$, a list of length at most
$`\delta_i d`$ costs at most $`\varepsilon d`$ positions per side for
all large $`d`$, with $`\delta_i>0`$ depending only on $`s_{i-1}`$
and $`\varepsilon`$. This is the simultaneous spanning lemma.
Alternatively the **entire** space $`W_i`$ can be covered at a cost
of at most $`r_i+O_i(1)`$ positions per side, by an affine basis in
each subflat. The mass bound ensures the points affinely span it,
and its dimension exceeds $`r_i`$ by at most $`2(\log 3)/c`$.

## Lifting through a finite number of steps

Fix a prefix of $`L`$ steps. For every position $`x`$, choose at
each step the side of its cut **opposite** to $`x`$. As $`x`$ runs
through the order, these choices form at most $`L+1`$ different
patterns, because each cut changes its choice once.

For a list of $`t`$ requests in $`H_L`$, make a copy for each pattern.
Process the steps from $`L`$ down to 1. At step $`i`$ all pending
vectors lie in $`H_i`$. For each side, simultaneously represent the
images in $`W_i`$ of requests assigned to that side, using projected
differences there. Only the team extended at that step can have
nonzero images. Subtract the corresponding combinations of **actual**
differences from those requests, leaving requests in $`H_{i-1}`$
on the same teams. There are at most $`(L+1)t`$ requests at every
step. Each lift uses one expression per request and creates just
one residual vector, even if the expression has many terms.

At the end the residuals vanish. Take the union of the positions
used, sharing each selected set across all expressions on that side
at that step. For each $`x`$, its copy used only pairs lying entirely
on one side of $`x`$, as required in (1).

## Keeping the total cost sublinear

For precision, suppose there is a fixed $`\eta>0`$ and a sequence
on which no choice of $`H`$ achieves both $`\log M\le\eta d`$ and
cost at most $`\eta d`$ for all the required lists. Pass to a
subsequence so $`s_0=\lim(\log M_0)/d`$ exists. Make the steps
above as long as the current limit is positive, passing after each
step to a further subsequence so both $`s_i=\lim(\log M_i)/d`$ and
$`b_i=\lim r_i/d`$ exist. Only fixed finite prefixes will be used.

If $`s_L=0`$ for some $`L`$, then $`(L+1)C(1+\log M_L)=o(d)`$.
The list bound at each of the finitely many steps gives a total cost
$`o(d)`$, contradicting the assumption. This includes $`L=0`$.

Otherwise $`s_i`$ is nonincreasing and positive. By (2),

```math
 \sum_{i\ge1} s_{i-1}\le 3\sum_{i\ge1}b_i\le 3,
```

since every finite sum of dimension increments is at most $`d`$.
In particular $`(L+1)s_L\to0`$ by monotonicity and summability.

Fix $`J\ge1`$ with $`\sum_{i>J} b_i\lt\eta/8`$. For the first
$`J`$ steps use the list bound with $`\varepsilon=\eta/(8J)`$ and
take $`\delta`$ to be the least of their positive $`\delta_i`$.
Now choose a **fixed** $`L>J`$ so large that $`s_L\lt\eta/2`$
and $`(L+1)Cs_L\lt\delta/2`$. On this finite prefix's subsequence
take $`d`$ sufficiently large.

Use full affine bases at steps $`J+1,\ldots,L`$. Even on both sides
together their cost divided by $`d`$ tends to at most
$`2\sum_{J\lt i\le L}b_i\lt\eta/4`$. At the first $`J`$ steps
we have $`(L+1)t\le \delta d`$ for every permitted list, so both
sides together cost at most $`2J\varepsilon d=\eta d/4`$.
This contradicts the assumption, proving the lemma.
