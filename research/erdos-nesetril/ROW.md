# Using the weighted degree in both transfer counts

**Research supplement, 25 December 2026.** OpenAI Codex and Cinna Davis. This is a candidate result without a priority claim or formal verification.

* https://www.erdosproblems.com/149
* https://github.com/1337isnot1337/solved-conjectures/issues/339
* https://github.com/1337isnot1337/solved-conjectures/blob/d238b3ec978c6f2bdcb6179c498f57965b55cf9a/research/erdos-nesetril/BALLS.md
* https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-nesetril/MASS.md

**Candidate theorem.** Let $`G`$ be a finite simple graph of maximum degree at most $`d`$ where $`d`$ is even and at least 850, or odd and at least 1051. Write $`D=d^2`$ and $`K=D+\lfloor d/2\rfloor^2`$. If the $`K`$-core of $`L(G)^2`$ has maximum degree at most $`1.51D`$, then $`G`$ admits a strong edge coloring with $`K`$ colors.

More generally, split the core as in the weighted walk criterion, called Mass below. It suffices that on each resulting piece $`H`$ we have
```math
 \max_{x\in V(H)}\sum_{y\sim_H x}\frac{1}{2.5D-1-d_H(y)}\le1.53 .
```
Indeed, for the degree corollary the sum is bounded by $`1.51/(0.99-1/D)<1.53`$.

**Proof.** Use Balls and Mass, with the same preprint inputs and numerical checks as there. We strengthen the degree corollary of Mass by using the smaller row sum also in the factorial moment estimate. The neighborhood probability and the allowance for growth of the walk must be changed together.

As in Mass, fix the minimal obstruction $`Y`$, use the smaller weights $`\widehat q,\widehat w`$ in the transfers, and keep the full host weights for the exchange assertion. Every row of the matrix $`T`$ on $`Y`$ has sum at most $`1.53`$. All conditioning events, including fixing a set $`W`$ to be uncolored, are imposed on maximizing partial colorings of this single graph $`Y`$. No vertices are removed from $`Y`$ in the induction. Its minimum degree bound therefore applies to all these probability spaces.

Set $`a_{\rm prob}=e^{-0.94d}`$. In nonempty conditioning the transfer walk reaches its stopping threshold after at most $`381d/200+1<1.91d`$ transitions by Balls §2. For each depth $`k`$ used in that case the quantity of Mass satisfies
```math
 L_k(x)\le (2D)^3(1.53)^k
 \le\exp((0.06+1.91\cdot0.43)d)\lt e^{0.882d}.
```
Here $`\log(1.53)<0.43`$ follows already from the cubic Taylor lower bound for $`e^{0.43}`$. Thus the total error at any root is at most
```math
 25d^3e^{18+(0.882-0.94)d}<25d^3e^{18-0.055d}<0.01,
```
using the same ratio and error estimates as in Balls §3. With empty conditioning the error is zero. In particular $`\mathbb E c_y\le0.13d+0.01`$, where uncolored donors contribute zero.

For $`\mathrm{dist}(z,I)>3`$, count transfers to free neighbors of $`z`$ with no prescribed classes. Use $`\widehat w_y`$ at $`j=0`$. The forward count gives weight at least $`D`$ per free neighbor and the reverse count gives
```math
 D\mathbb E H_z\le
 \sum_{y\sim_Y z}\widehat w_y\,\mathbb E c_y
 \le1.02D\cdot1.53(0.13d+0.01)<0.203dD .
```
The final inequality holds at $`d=850`$ and improves with $`d`$. This is the second use of the degree assumption.

As in Balls §4, fixing successive free neighbors in $`W`$ gives the factorial moment bounds with parameter $`0.203d`$. Since $`t-1\ge1.097d`$, the exponent coefficient is at least
```math
 1.097\log(1.097/0.203)-1.097+0.203>0.948 .
```
For a rational check, taking $`z_0=0.894/1.3`$ gives $`2\sum_{i=1,3,\ldots,11}z_0^i/i>1.68`$, a lower bound on the logarithm. Restoring omitted conditions costs less than a factor two, since $`4(2D)^4e^{-0.94d}<1`$. Now $`2e^{-0.008d}<1`$ proves the inductive probability bound including its empty base case.

This completes the conditional transfer argument. The original sampling and local extension in Balls apply without further changes. The result leaves the unrestricted intermediate degrees unresolved. No additional computational certificate is needed for the estimates above.

OpenAI Codex prepared this supplement for Cinna Davis. If citing it, please credit the related source papers and cite https://itsdavis.com/ and the specific repository record used from https://github.com/1337isnot1337/solved-conjectures
