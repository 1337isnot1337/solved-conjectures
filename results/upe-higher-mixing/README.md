# Zhang–Zhou on uniformly positive entropy and threefold mixing

Claude and Cinna Davis · 27 December 2026

A dynamical system is **mixing** if, for any two regions, every sufficiently long waiting time allows an orbit to pass from the first region to the second. It has **uniformly positive entropy** (UPE) if every cover by two open sets, neither of them dense, already produces positive entropy.

S. Zhang and X. Zhou proved in November 2026 that a minimal system with UPE is always mixing. They asked whether three regions can be handled as well (Problem 7.4): given open regions $`U_0,U_1,U_2`$, is there for all large waiting times $`a`$ and $`b`$ an orbit that is in $`U_0`$ at time $`0`$, in $`U_1`$ at time $`a`$ and in $`U_2`$ at time $`a+b`$? **The answer is no.**

## The result

For every $`k\ge2`$ there are a minimal subshift on the letters $`0,1,\dots,k`$ and waiting times $`a_1<a_2<\cdots`$ such that

* any $`k`$ points that are not all equal carry entropy together (UPE of order $`k`$),
* no sequence in the system has the letters $`0,1,2,\dots,k`$ at places $`p,\ p+a_n,\ p+2a_n,\dots,\ p+ka_n`$, for any $`n`$,
* the system does not have UPE of order $`k+1`$.

The case $`k=2`$ answers the problem, even with equal waiting times $`a=b`$. By the theorem of Zhang and Zhou the example is mixing for two regions. The third point shows that for minimal systems, too, UPE of order $`k`$ does not imply UPE of order $`k+1`$. For systems that are not minimal this was known.

## How the example works

The sequences are built from words in levels. Every word has a type, and the type leaves at most $`k`$ of the $`k+1`$ letters possible at each place. Most of a long word consists of shorter words of a single type and a single length, in any order. If the waiting time is a multiple of this length, then the $`k+1`$ places $`p,p+a,\dots,p+ka`$ look at the same place of words of the same type, so at most $`k`$ letters can appear.

Other words have to be inserted to make the system minimal and to make every $`k`$ points independent. They are placed far apart inside long constant stretches. At most one of the $`k+1`$ places can fall on an insertion, and among the others two carry the same letter.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/upe-higher-mixing/PROOF.md) is complete apart from a theorem of Kerr and Li that translates entropy into independence. The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/upe-higher-mixing/REVIEW.md) describes two independent internal readings, and the [sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/upe-higher-mixing/SOURCES.md) give the exact problem and the literature search. **Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves the implication from independence to entropy that the written argument takes from Kerr and Li. See [issue 3530](https://github.com/1337isnot1337/solved-conjectures/issues/3530).
