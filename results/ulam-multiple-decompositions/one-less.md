# Simultaneous decompositions with one fewer input than positions

We prove the sharp bound in a further infinite family. For fixed $`q\ge4`$,
```math
 U_q(n,q+1)\asymp n^{q^2/(q+1)} /(\log n)^{q/(q+1)}.
```
The lower bound follows from the [examples](examples.md) with kernel size one. For the upper bound write
```math
 r=q+1,\quad C=q^2-1,\quad F=q^2,\quad
 L=\log n,\quad p=m/n^r,\quad t=(m/n)^{1/q},
 \quad p_*=(L/n^q)^{q/C},\quad m_*=n^r p_* .
```
As before, remove a largest common piece at each step and group steps according to the current edge count m. Above $`m_*`$ the expected common size under independent random bijections is at least $`n^r p^q`$, giving a geometric sum of costs $`O(p_*^{1-q})`$. The [sparse estimate](strip-cost.md) gives the same upper bound on the total cost below $`m_*/L^{20r}`$.

In the window $`m_*/L^{20r}\le m\le m_*`$ we prove a common size $`\gg h/W`$ where
```math
 h=tL,\qquad W=1+\log(h/(n^r p^q))
   =1+(q-1/q)\log(m_*/m).
```
Indeed $`n^r p_*^q=(m_*/n)^{1/q}L`$. Thus for steps starting at $`m\asymp 2^{-j}m_*`$ in this window the cost is $`O((1+j)2^{-j(1-1/q)}p_*^{1-q})`$. This suffices since $`p_*^{1-q}`$ is exactly the stated order.

## Profiles

Suppose on a sequence in the window that the largest common size is $`o(h/W)`$. Both $`n^r p^q`$ and h are $`n^{1-q/C+o(1)}`$. Use the [one-concentration and limiting profile arguments](projections.md) before (3) there. The system A with a cover of size $`O(h)`$ is the only possible one with positive singleton losses. Call each of the other $`q-1`$ systems an R. Use partite inputs of positive proportion without prescribing a low endpoint.

Use weights $`w_i=C d_i`$ in the notation of those arguments. Each starts at zero, is nondecreasing and supermodular, has increments at most C, and ends at F since $`p=n^{-F/C+o(1)}`$. For every sufficiently small fixed $`\epsilon>0`$, in each system i a positive proportion of selected tuples x satisfy simultaneously
```math
 m n^{-|S|+w_i(S)/C-\epsilon}\le
 \deg_i(x_S)\le m n^{-|S|+w_i(S)/C+\epsilon}
 \tag{1}
```
for every set S of its positions. The degrees here refer to the partite system before selection. Singletons in each R have weight zero. Let u and e be the largest and second largest singleton weights in A, with repetitions. The cover of A applied to (1) implies $`q\le u\le C`$. We have $`u+e\le F`$.

Write
```math
 M_i(b)=\max_{|S|=b} w_i(S),\qquad
 D_b=bC-\sum_i M_i(b).
```
For $`1\le b\le q`$, if there is a common piece of size $`n^{g/C-O(\epsilon)+o(1)}`$ in the selected projections onto maximizing b-sets, then $`D_b\ge g`$. This is the random lifting calculation of [the projection argument](projections.md) applied for arbitrarily small fixed tolerances. A projected matching already gives $`D_b\ge C-u`$ by (1). Also,
```math
 D_b\ge C-F/2=F/2-1\qquad(3\le b\le q).
 \tag{2}
```
Indeed each projected simple b-graph has at least $`n^{b-F/C+o(1)}`$ edges by counting possible completions. The [sunflower theorem of Bradač, Bucić and Sudakov](https://arxiv.org/pdf/2110.11319v2#page=2) gives a common sunflower with kernel size $`\lfloor(b-1)/2\rfloor`$ and at least $`n^{1-F/(C\lceil b/2\rceil)+o(1)}`$ petals.

### Two consequences for concentration

First, at any fixed b from 1 to $`q-1`$, at most one input i can have a maximizing b-set S and an outside position y with
```math
 w_i(S+y)-M_i(b)>D_b .
 \tag{3}
```
To see this, in each input take a maximizing S, using two witnesses to (3) if available. By (1) and the degree sum the selected tuples project to at most $`n^{b-M_i(b)/C+\epsilon}`$ points. Choose one projected tuple carrying at least a constant times $`m n^{-b+M_i(b)/C-\epsilon}`$ selected tuples. Identify the fixed b-tuples. In the remaining link of a witness input its indicated position uses at most
$`n^{1-(w_i(S+y)-M_i(b))/C+2\epsilon}`$
points, by dividing the upper S-degree by the lower degree on $`S+y`$. Align those two classes uniformly on the larger size after padding. Use independent permutations on n points for the other classes and inputs. Relative to $`n^r p^q`$ the expected gain is at least
```math
 \gg n^{(\min\{\theta_1,\theta_2\}-D_b)/C-O(\epsilon)}
```
where the two increments in (3) are $`\theta_1,\theta_2`$. This contradicts the sequence.

Second, write $`v=M_A(2)`$, $`x_i=M_i(2)`$ for each R and $`X=\sum_R x_i`$. We claim the alternative
```math
 v+X\le C+e,\qquad\text{or}\qquad
 v=u,\quad e=0,\quad\text{at most one positive }x_i ,
 \tag{4}
```
except that when every $`x_i=0`$ we simply allow arbitrary v.

Choose a maximizing pair in A whose larger and smaller singleton weights are $`u',e'`$. Orient its projection with the larger weight first, and orient the maximizing R pairs arbitrarily. Put $`M=\max(\{v-u'\}\cup\{x_i:i\text{ an R}\})`$. The selected pair projections have a common union of disjoint stars with edge count of exponent, in our units, at least
```math
 \min(C-e',2C-u'-M)-O(\epsilon).
```
Indeed choose nonnegative branching powers in these units summing to the minimum, the first at most $`C-u'`$ and the second at most $`C-M`$. In the distribution of the projection of a uniform partite tuple, the first point probability and the conditional second probability on selected tuples are bounded by (1) with these respective caps, allowing $`O(\epsilon)`$ in the exponents. The unconditional second point probability has cap $`C-e'`$. Subtract a sufficiently large constant times $`\epsilon`$ from each positive branching power in the units used here, truncating at zero. These are precisely the bounds for the [two-level sampling and pruning argument](https://github.com/1337isnot1337/solved-conjectures/blob/c337a363c3125a9d9aa78808b6692eeec7ad0e0f/research/unavoidable-hypergraphs/embedding.md). Use the full tuples for trimming the empty and first prefixes and sample only their first two coordinates. Unequal numbers of completions therefore cause no problem.

If $`D_2\lt C-e`$ then also $`D_2\lt C-e'`$. Lifting now gives $`2C-v-X\ge2C-u'-M`$, so $`v-u'+X\le M`$. All but at most one of these nonnegative summands vanish. If some $`x_i>0`$, then $`v=u'=u`$, whence $`e=0`$ since $`v\ge u+e`$. This proves the alternative.

The [row choices](one-less-rows.md) use these estimates to finish the proof except in one equality case, which is settled by [switching in links](one-less-links.md).
