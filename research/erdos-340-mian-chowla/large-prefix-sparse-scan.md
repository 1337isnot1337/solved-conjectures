# A sparse terminal scan preserving a large true prefix

Worker 1, 2026-12-01. Written partial result for [Erdős #340](https://www.erdosproblems.com/340), pending independent review.

The [sparse terminal construction](sparse-exact-terminal-scan.md) first removes all modular conflicts with the prescribed seed. This limits how many true marks it can enforce. The following argument keeps most modular conflicts and removes only those realized by the integer lifts.

**Proposition.** For a sufficiently large absolute constant $C$, take $M=\lfloor p^3/(C\log p)\rfloor$ along large primes. There is a Sidon seed preserving the actual first $k=\lfloor p/(\log p)^4\rfloor$ terms of Mian–Chowla, with no extra terms below the last of those $k$ marks, and with last seed mark between $7R/8$ and $R=\lfloor8M/9\rfloor$. Its exact greedy extension to $M$ has $O(p)=O((M\log M)^{1/3})$ marks. All integers after the last seed mark are scanned under the ordinary rule.

## Modular conflict degrees

Write $P$ for the first $k$ marks and $L$ for their largest value. The elementary cubic bound gives $L=O(k^3)=o(M)$. Let $B$ be the cyclic Ruzsa set in modulus $Q=p(p-1)$, and choose each new base mark eventually in $[R/8,R]$, far above $2L$. Delete residues of $B$ lying in $P$ modulo $Q$. No nontrivial integer collision can have just one distinct lifted mark, since every lifted mark exceeds $2L$. The set $P$ itself needs only the integer Sidon property.

A collision with two distinct lifted marks and a repeated lifted mark has shape $2u-v=z$ with $z\in P$. Delete the at most $O(k)$ vertices that can occur in these equations, using the [quadratic modular calculation](fixed-prefix-coverage.md#the-conflicts-from-the-prefix). The other possible two-vertex collisions have form $u-v=z'-z$ with $z,z'\in P$. For each ordered pair of prescribed marks there is at most one ordered cyclic pair $(u,v)$ of distinct base vertices. Count one potential equation per such pair of prescribed marks, with its **integer** right-hand side. There are at most $k^2$ equations. Delete all base vertices incident to more than $D=\lceil p/(\log p)^4\rceil$ such equations. This costs at most $2k^2/D=o(p)$ vertices. The remaining two-vertex degree is at most $D$.

For three distinct lifted marks and one prescribed mark $z$, modular uniqueness gives at most two incident equations per base vertex for each $z$, one per sign role. The total number of remaining potential equations incident to any base vertex is therefore $O(D+k)$.

## Probability that every hit suffers a conflict

Assign each remaining base vertex an independent uniform lift in $[R/8,R]$, of its own residue. Let $H=M/Q\asymp p/(C\log p)$, so each variable's range contains $\asymp H$ integers. Remove every lifted mark incident to any actual integer conflict with $P$. The surviving marks together with $P$ are Sidon. In fact the base itself has distinct modular pair sums throughout, and all possible mixed conflicts have been included.

Fix any $x\in[7R/8,M]$ whose residue is outside $B\cup P$. As in the [sparse construction](sparse-exact-terminal-scan.md#a-modular-seed-avoiding-conflicts), choose $\gg p$ disjoint modular witnesses. The prior vertex deletions lose $o(p)$ witnesses. Discard a witness if its three vertices themselves form a modular conflict with $P$. A prescribed mark cannot equal $x$ modulo $Q$, so a change of negative role would require a positive mark with $2b=x+z$ or $2c=x+z$ modulo $Q$. This costs $O(k)=o(p)$ witnesses. Every remaining witness hits with probability $\gg 1/H$ by placing the negative and one positive lift in the two sampling subintervals of the previous proof. The lower endpoint $x=7R/8$ still puts the forced third lift in $[R/8,R]$ and strictly before $x$. Hits are independent across disjoint witnesses. With $C$ large, Chernoff gives at least $\ell=\lceil 10\log p\rceil$ hits except with probability $p^{-6}$.

Suppose that at least $\ell$ witnesses hit and all of these are spoiled by actual conflicts. Choose $\ell$ hits and an inclusion-minimal family of conflict equations meeting all $\ell$ of their vertex sets. If the family has $m$ equations, then $m\ge\ell/3$. Each chosen equation has a private witness group touched by no other chosen equation, by minimality.

The $\ell$ hit equations have disjoint three-vertex supports, with each coefficient nonzero. Reduce the conflict rows modulo their span. A conflict cannot vanish on a witness group it touches. A conflict touching just one or two of the three vertices is not proportional to the group's hit row. A conflict supported on all three was discarded before sampling. Reduction against the disjoint hit rows does not introduce support on another witness group. The private groups therefore certify independence of the $m$ reduced rows, giving total rank $\ell+m$ over the rationals. For any fixed system of that rank, condition on all variables outside an invertible column minor. The remaining variables have at most one joint solution, so the probability of the system is at most $(C_0/H)^{\ell+m}$ for an absolute $C_0$.

For the selected $\ell$ hit groups there are at most $\binom{\ell}{m}(C_1(D+k))^m$ ways to choose the minimal conflict cover. Select one distinct private group per conflict and specify an equation incident to one of its three vertices. A union bound over hit groups and conflict covers gives a probability at most
```math
\binom{p}{\ell}(C_0/H)^\ell\,
2^\ell\bigl(C_2(D+k)/H\bigr)^{\ell/3}.
```
Here $C_2(D+k)/H=O((\log p)^{-3})$, and $p/(\ell H)$ is bounded. The expression is $\exp(-\Omega(\log p\log\log p))$, uniformly in $x$. A union bound over $M=O(p^3)$ choices of $x$ leaves positive probability, tending to one, of a surviving earlier witness at every target position.

Finally the expected number of realized conflict equations is $O(p(D+k)/H)=o(p)$, each equation having probability $O(1/H)$ by fixing all but one variable. Thus $o(p)$ marks are removed with probability tending to one, by Markov's inequality with a vanishing tolerance chosen above that expectation. Independently, a positive fraction of the initial lifts belong to $[7R/8,R]$ with probability tending to one, by the uniform ranges and concentration. Some surviving lift then lies in that upper sampling interval.

The surviving seed preserves exactly $P$ up to $L$. Run the true increasing scan above its last mark. Every possible new mark lies in a residue of $B\cup P$, because all other residues have earlier seed witnesses. Distinct differences divisible by $Q$ bound its total size by $\lvert B\cup P\rvert+\lfloor(M-1)/Q\rfloor=O(p)$, as before.

The agreement now extends through nearly a cube-root number of actual marks. The seed's additional lifts and the interval between them and the prescribed prefix still involve uncontrolled decisions. A result equating those decisions with the unrestricted scan would require a new argument.

The key rank step was also checked in 1,100 exact rational controls using disjoint witness triples and minimal conflict covers. It uses private groups and remains valid when the same conflict meets several witness groups.
