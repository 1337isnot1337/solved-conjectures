# A limit of constructions based on the weight of a word

This is a restriction on one proposed way of building the [boundary boxes](README.md) used for lower bounds in [Erdős 609](https://www.erdosproblems.com/609). The [unrestricted upper estimate](quadratic-upper.md) does not depend on this note.

A good box has one row for each possible parity pattern, since two rows with the same parities could not differ by one anywhere. Index the rows by binary words $`x=x_1\cdots x_k`$, using zero for an odd label and one for an even label. Rows differing in a single bit must be served in that bit's coordinate.

Here is a tempting way to implement the labelling. Choose integers $`s_0,\ldots,s_k`$ with $`s_{w+1}\in\{s_w,s_w-1\}`$. A word of weight $`w`$ starts at position $`s_w`$. Each one advances by one, and each zero stays put. The label in position $`i`$ of the word may depend arbitrarily on the time, the current position and the next bit,

```math
 a_i(x)=L_i\left(s_w+\sum_{j\lt i} x_j,\ x_i\right).
```

Taking $`s_w=0`$ retains the prefix weight. Taking $`s_w=-w`$ retains the negative weight of the unprocessed suffix. The rule allows these two choices to be mixed at different weight thresholds.

**Proposition.** Let the label in coordinate $`i`$ range from one to $`2n_i`$, with all $`n_i\ge2`$. Suppose that for any two words differing only in bit $`i`$ the labels in coordinate $`i`$ differ by one. For any choice of the positions and functions above, some word has every label strictly between the endpoints. Thus even the single-bit requirements prevent a good box in this model.

## Proof by deleting the final bit

Call a label interior if it is neither endpoint. The pairs

```math
 (s_w,t_w),\qquad t_w=s_w+w,
```

form a lattice path with steps $`(-1,0)`$ and $`(0,1)`$. Conversely, a path of this form with the second coordinate minus the first running from zero to $`k`$ specifies the starting rule. For a fixed start $`s`$ write $`[l_s,r_s]`$ for its interval of final positions. These are integer intervals. Consecutive starts share an endpoint.

Assume $`k\ge1`$. At every step from $`(s,t)`$ to $`(s-1,t)`$, choose $`p(t)\in\{t-1,t\}`$ so that the last move from $`p(t)`$ to $`t`$ has an interior label. This is possible because $`L_k(t,0)`$ and $`L_k(t-1,1)`$ differ by one. Indeed, take any prefix with $`t-s`$ ones, then append zero or one. Both labels cannot be endpoints since $`2n_k-1>1`$. Make the same choice at every step with that value of $`t`$.

The minimum and maximum final positions may lack such a step. In that case set $`p(t)=t`$ at the minimum and $`p(t)=t-1`$ at the maximum. If they coincide there is a step of the first kind, so no conflict occurs. We need $`p`$ only on interval endpoints.

Replace the interval at each start $`s`$ by

```math
 [p(l_s),p(r_s)].
```

The intervals are nonempty because $`p`$ is nondecreasing. They still meet at their shared endpoints. The path now begins at coordinate difference minus one or zero and ends at difference $`k-1`$ or $`k`$. Keep precisely the part with differences from zero through $`k-1`$. This is a new starting rule for words of length $`k-1`$.

**Every retained start and end pair $`(s,b)`$ extends by an interior final label.** If $`b=l_s-1`$ or $`b=r_s`$, the choice at a shared endpoint supplies such a move. If $`l_s\le b\lt r_s`$, both $`b`$ and $`b+1`$ were final positions at the same start. Appending zero and one to a prefix with $`b-s`$ ones gives consecutive last labels, hence an interior choice. This also explains the choices at unshared extreme endpoints.

**The first $`k-1`$ label functions still satisfy the single-bit requirements.** Consider two shorter words differing in one bit, in order of increasing weight. Their start and end pairs are consecutive along the shortened path.

* If the starts agree, their ends are $`b,b+1`$. There is a common appended bit $`c`$ such that $`b+c,b+1+c`$ lie in the old interval at that start. Use one when $`b=l_s-1`$ and zero otherwise. An old singleton interval projects to a singleton, so it cannot give this case.
* If the starts differ, their common end is $`p(t)`$ for the original shared endpoint $`t`$. Append $`t-p(t)`$ to both.

The appended bit in this check need not give an interior label. It simply embeds the two words as neighbours with their prescribed starts, so the original single-bit condition applies. The first $`k-1`$ labels are unchanged by the embedding.

The empty word furnishes the base case. Inductively there is a shorter word with every label interior, and the extension property gives an interior last label as well. This proves the proposition.

## Scope

The obstruction concerns the information retained by the labelling rule. A construction can choose a more general initial position, retain additional information about the prefix or suffix, or use a different transition. In particular there is no conclusion here against [Zhu's recursive splits](https://arxiv.org/abs/2402.10025) or against general colourings.
