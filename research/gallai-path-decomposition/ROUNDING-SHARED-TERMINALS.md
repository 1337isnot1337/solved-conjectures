# A denominator-free shared-terminal error bound

**Partial result for [Gallai's path decomposition conjecture](README.md).** Retain the notation of [shared-terminal amplification](SHARED-TERMINALS.md). Write $`m=|E(H)\setminus E(H[S])|`$, $`e_S=|E(H[S])|`$, and $`D=1+s+\binom{s}{2}`$ for the number of piece types. The previous asymptotic identity holds with the explicit error
```math
r\lambda-e_S\ \le\ p(H_r)\ \le\
r\lambda+(D+1)((s+2)m+s+1)+2ms^2D+e_S
```
for every positive integer $`r`$. The upper bound is polynomial in $`s,m`$ and does not depend on the denominator of an optimal LP solution.

## Rounding the profiles and patterns

Choose a basic optimum of the LP. Its number of positive profile and pattern variables combined is at most $`D+1`$ by the rank bound for standard form. Equivalently, if there are more positive columns than the rank, a nonzero linear dependence allows movement in one sign or the other without violating the equations; at an optimum this move has zero cost, and can be continued until some coefficient vanishes. Call the two support sizes $`K,J`$.

For each profile $`b`$ with coefficient $`x_b`$ take $`\lfloor rx_b\rfloor`$ copies, then fill the remaining fewer than $`K`$ copies by arbitrary local partitions. Let $`n_t`$ be the resulting supply of type $`t`$. Take $`\lfloor ry_P\rfloor`$ patterns of each type $`P`$. If a piece type is in deficit, drop a pattern that uses it; repeat until all demands fit. At most $`Km`$ patterns are dropped: before the drops each type's demand is at most its exact fractional demand, and the deficit summed over all types is at most the number of pieces discarded when rounding down the profiles. Each drop decreases the total positive deficit by at least one and never increases it.

The total demand before truncating patterns was the fractional total piece count. Truncation loses at most $`J(s+1)`$ slots, and dropping patterns loses at most $`Km(s+1)`$ more. The total supply exceeds the fractional total by at most $`Km`$, since each extra local partition has at most $`m`$ pieces. Thus the number of unused pieces is at most $`K(s+2)m+J(s+1)`$. Cover those singly at the end.

## Avoiding repeated private copies

Independently for each type, match its slots uniformly without replacement to pieces of that type. If two slots in one pattern have types $`i,j`$ with $`i\ne j`$, condition on the match of the slot with smaller supply. The probability the other comes from the same original copy is at most $`m/\max(n_i,n_j)`$, since any original copy has at most $`m`$ pieces. For equal types the corresponding bound is $`m/(n_i-1)\le 2m/n_i`$, as two such slots require $`n_i\ge2`$. Charge the pair to a slot with larger supply (either if tied). Each slot is charged at most $`s`$ times, since a pattern has at most $`s+1`$ slots. Each type has at most $`n_t`$ slots, so summing the probability bound over pairs gives at most $`2msD`$.

There is therefore an assignment with at most $`2msD`$ conflicting pairs and at most that many bad patterns. A good pattern lifts to a simple path because its marks are distinct and all its private pieces come from different copies. Replace each bad pattern by its pieces separately, costing at most $`s`$ extra paths per bad pattern. Adding the unused pieces and the shared edges gives the upper bound. The lower bound is unchanged. The method is constructive given the LP and local partitions: conditional expectation can fix one matching assignment at a time while maintaining the same bound on the expected number of conflicts.

For a nonempty marked set, this error bound puts the search on a finite footing even if the LP inequality is violated by a very small amount. If $`\lambda=(h-s)/2+\epsilon`$ with $`\epsilon\gt0`$, the **lower** bound already certifies a violation for every $`r`$ satisfying
```math
r\epsilon\gt e_S+(s+1)/2.
```
The new upper estimate is useful in the other direction: it turns a fractional upper certificate into an explicit path partition with a bounded number of excess paths, without enlarging the graph to a multiple of the LP denominator. It does not remove that additive error near a tight threshold.
