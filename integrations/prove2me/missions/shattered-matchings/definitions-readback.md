For every nonnegative integer $`n`$, a family is a finite set of subsets of $`\{0,\ldots,n-1\}`$ without repetitions. The family may be empty or include the empty set, which is the only possible member when $`n=0`$.

For each nonnegative integer $`n`$ and finite family $`F`$ of subsets of $`\{0,\ldots,n-1\}`$, the meeting condition means $`A\cap B\ne\varnothing`$ for all $`A,B\in F`$, including $`A=B`$. Thus no member may be empty. The empty family satisfies the condition vacuously and is the only such family at $`n=0`$.

For each nonnegative integer $`n`$, a finite family $`F`$ of subsets of $`\{0,\ldots,n-1\}`$ is maximal meeting when all pairs of members, including equal members, intersect nontrivially, and every family $`G`$ on the same ground set containing $`F`$ and satisfying that same intersection condition equals $`F`$. The empty family qualifies exactly when $`n=0`$.

For nonnegative integers $`n,r`$ and a finite family $`M`$ of subsets of $`\{0,\ldots,n-1\}`$, the block condition requires $`|B|=r`$ for each $`B\in M`$ and $`A\cap B=\varnothing`$ for all distinct $`A,B\in M`$. The empty family qualifies for every $`r`$ and is forced if $`r>n`$. For $`r=0`$ the only possible member is the empty set.

For any nonnegative integer $`n`$ and finite families $`F,M`$ of subsets of $`\{0,\ldots,n-1\}`$, put $`U=\bigcup_{B\in M}B`$. The assertion that $`F`$ shatters $`M`$ means that for each $`S\subseteq U`$ satisfying $`|S\cap B|=1`$ for all $`B\in M`$, some $`A\in F`$ satisfies $`A\cap U=S`$. No disjointness or size assumption is imposed on $`M`$. If no such $`S`$ exists, in particular if $`\varnothing\in M`$, the assertion is vacuous. For $`M=\varnothing`$ the only candidate is $`S=\varnothing`$, so $`F`$ must be nonempty. These cases cover $`n=0`$.
