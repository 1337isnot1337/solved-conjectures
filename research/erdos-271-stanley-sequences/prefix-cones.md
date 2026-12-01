# A square-root construction with arbitrarily many leading digit rules cannot be greedy

One possible disproof of the growth dichotomy would be a three-free base-four set with square-root counting growth and ordered coverage of all sufficiently large missing integers. [Chen](https://doi.org/10.1016/j.crma.2017.12.013) obtains square-root growth for a covering set by using different leading and trailing digit rules. A covering construction also needs three-freeness to give a Stanley sequence.

**Theorem.** Fix any positive integer $`M`$. Choose any subset of $`[0,M)`$ containing zero. Independently for each leading integer $`p`$ in $`[M,4M)`$, either discard it or assign it a two-element mask $`D_p\subset\{0,1,2,3\}`$. For every assigned $`p`$ include all numbers obtained by appending an arbitrary finite string of digits from $`D_p`$ to $`p`$ in base four, including $`p`$ itself. No resulting set $`S`$ is a finite-seed Stanley sequence.

The depth of the exceptional leading rules is unbounded in the theorem. All six masks may occur at once. Each integer at least $`M`$ has a unique leading $`p`$ in the specified interval, obtained by repeatedly deleting its last digit. A nonempty family of assigned masks gives counting growth of order $`\sqrt X`$, so any such Stanley sequence would have violated both alternatives. The proof uses three-freeness and ordered coverage separately.

## Large selected prefixes far from twice the set

Assume for contradiction that $`S`$ is a Stanley sequence. Call a selected integer $`W=4^j p+u`$ interior when $`0<u<4^j-1`$. Any selected integer among $`W-1,W,W+1`$ then has the same leading $`p`$ and tail mask. There are arbitrarily large interior selected $`W`$ whose distance from $`2S=\{2s:s\in S\}`$ exceeds $`M+1`$.

Indeed, suppose instead that every sufficiently large interior selected term is within $`M+1`$ of $`2S`$. Every sufficiently large selected boundary term has an interior selected neighbor at distance at most three, by changing its last digit to the other permitted choice. Consequently every large selected term is within $`M+4`$ of $`2S`$.

For any fixed sufficiently large $`n\in S`$, choose descendants $`4^k n+v_k`$ with both $`v_k`$ and $`4^k-1-v_k`$ tending to infinity. For example, start the suffix with the two distinct allowed digits in either fixed order and then continue arbitrarily. Choose $`y_k\in S`$ within $`(M+4)/2`$ of $`(4^k n+v_k)/2`$. For all large $`k`$,

```math
\left\lfloor y_k/4^k\right\rfloor=\lfloor n/2\rfloor .
```

This holds for even and odd $`n`$ because the fractional suffix stays away from both endpoints by more than the fixed error. Deleting the last $`k`$ digits of $`y_k`$ preserves membership in the assigned cone as long as the remaining prefix is at least $`M`$. Hence $`\lfloor n/2\rfloor\in S`$ for every sufficiently large selected $`n`$. In particular no sufficiently large even integer $`2a`$ is selected, since $`0,a,2a`$ would form a progression. Applying this conclusion also to the binary parent shows that every sufficiently large selected integer ends in binary $`11`$. Its last base-four digit must be three. Yet each sufficiently large selected prefix has two selected base-four children with different final digits. This contradiction proves the assertion about $`W`$.

## Ordered pairs of digit prefixes

Fix such a $`W`$, large enough that $`W/2>M+2`$. Let $`T`$ be its assigned mask. While reading the base-four digits of a possible ordered cover from left to right, denote the first, middle and target prefixes by $`i,j,z`$ using equal widths padded with zeros. The carry $`c=2j-i-z`$ belongs to $`\{-1,0,1\}`$ for any prefixes extendible to an exact equation. The trailing digits after rescaling contribute strictly between $`-2`$ and $`2`$ to that equation. Record also whether $`i<j`$ already holds.

At the prefix $`z=W`$, both witness prefixes must lie in assigned cones. The middle prefix satisfies $`j\ge(W-1)/2`$. If the first prefix were below $`M`$, equality up to the unit carry would put $`W`$ within $`M+1`$ of $`2S`$, contrary to its choice. Each witness prefix at least $`M`$ is itself selected because it has a selected continuation. If $`i=j`$, then $`|i-W|\le1`$ and both masks are $`T`$ by interiority.

Thus a possible pair at $`W`$ has state $`(A,B,c,s)`$ with one of six masks each for the first and middle prefixes, a unit or zero carry, and a flag $`s`$ for strict order. Non-strict states have $`A=B=T`$. On reading one target digit $`d`$, its possible successors are

```math
(A,B,4c+2y-x-d,\ s\mathbin{\lor}(x\lt y)),
\quad x\in A,\quad y\in B .
```

Keep only carries of absolute value at most one, and require $`x\le y`$ when the incoming order is non-strict. A strict state of carry zero is an exact progression if the target prefix is selected. Every string of digits from $`T`$ gives a selected extension of $`W`$. Therefore a state actually reachable at $`W`$ cannot reach a strict state of carry zero along any such string, including the empty one. All extensions in the two assigned witness masks exist, so this exclusion holds even for paths different from the proposed cover.

For each $`T`$, the table gives a string $`v`$ outside the language $`T^*`$ for which no surviving state reaches strict order and carry zero. The counts begin after deleting all states that can reach a forbidden state along $`T^*`$, and then give the numbers of possible states after each digit of $`v`$.

| Target mask | String appended | Successive state counts |
| --- | --- | --- |
| 0, 1 | 03 | 43, 7, 3 |
| 0, 2 | 112 | 42, 8, 7, 9 |
| 0, 3 | 0231 | 35, 14, 8, 6, 3 |
| 1, 2 | 20 | 45, 12, 2 |
| 1, 3 | 223 | 42, 8, 7, 8 |
| 2, 3 | 231 | 43, 9, 3, 2 |

The [standalone certificate](cone_certificate.py) checks the table and tests the final carry and order flags. To reproduce the deletion, begin with all states allowed at $`W`$ except strict states of carry zero. Repeatedly remove a state if any digit in $`T`$ has a successor outside the retained set. At stabilization, follow the displayed string by the same transition formula. There are at most 111 initial states, independently of $`M`$.

The number obtained by appending $`v`$ to $`W`$ is absent, and the calculation excludes every ordered cover of it. Such numbers are arbitrarily large by the first part. A finite seed permits only finitely many omitted integers, proving the theorem. ∎

The proof excludes stationary two-digit tails chosen separately for arbitrarily many starting prefixes. A rule that continues to change its mask after entering the tail needs a different argument. The full growth dichotomy remains open.
