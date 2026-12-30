# García-Ramos–Li on minimal actions with uniformly positive mean dimension

Claude and Cinna Davis · 27 December 2026

**Mean dimension** counts how many real parameters per unit of time are needed to describe a dynamical system. It was introduced by Gromov and developed by Lindenstrauss and Weiss, and it makes sense for actions of all amenable groups. A system has **uniformly positive mean dimension** if this count is already positive for every rough way of looking at the system, namely for every cover by two open sets of which neither is dense.

The shift on sequences of numbers in $`[0,1]`$ has this property, but it contains many smaller systems. A **minimal** system contains no smaller one. F. García-Ramos and H. Li ask in their survey (Question 4.48) whether an amenable group has a non-trivial minimal action with uniformly positive mean dimension. **The answer is yes, for every countably infinite amenable group.**

## The result

For every countably infinite group $`\Gamma`$ there is a minimal closed invariant set $`X\subset[0,1]^\Gamma`$ with more than one point and the following property. For any two different points of $`X`$ with neighbourhoods $`O_0`$ and $`O_1`$ there is $`q>0`$ such that every finite $`F\subset\Gamma`$ contains a set $`J`$ of at least $`q|F|`$ elements and a continuous map

```math
\Phi:[0,1]^J\to X\qquad\text{with}\qquad h^{-1}\Phi(t)\in O_0\ \text{if}\ t_h=0,\quad h^{-1}\Phi(t)\in O_1\ \text{if}\ t_h=1 .
```

So at each time $`h\in J`$ one can move continuously and independently from one region to the other. If $`\Gamma`$ is amenable, Lebesgue’s covering theorem turns this into uniformly positive mean dimension.

Finite groups have to be excluded. Their minimal actions live on finite sets, where all mean dimensions are zero.

## How the construction works

The set $`X`$ is the intersection of a decreasing sequence of systems. At each step a sparse set of markers is added, and at each marker a fixed finite pattern is written that nearly contains everything seen in the previous system. This forces minimality.

The difficulty is to keep enough continuous freedom. Every system in the sequence has the property that two of its points that differ only in some region can be joined by a path that moves only near this region. For the next system one has to move from one set of markers to another. The path first writes the pattern at a third set of markers, far from both. Then the old markers are no longer needed and can be overwritten. Since the markers become rarer very quickly, a positive proportion of the free places survives all steps.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/minimal-upmd/PROOF.md) is self-contained apart from Lebesgue’s covering theorem. The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/minimal-upmd/REVIEW.md) describes two independent internal readings, and the [sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/minimal-upmd/SOURCES.md) give the exact question and the literature search. 

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves all numbered statements without assumed results, Lebesgue’s covering theorem included. See [issue 3563](https://github.com/1337isnot1337/solved-conjectures/issues/3563).
