# The link case near half the uniformity

In the remaining case of [the column argument](half-large.md), $`u=C`$ and every pair of one R has weight q. Thus the pair alternative (3) of [the main proof](half.md) is impossible since $`v\ge u+e`$. We have $`v=C`$ and the other R systems have zero pair weights.

Use the same centres and links as in [the earlier growing-gap case](band-links.md). Each link has q positions. Write
```math
 f_i(S)=w_i(S+\text{centre})-w_i(\text{centre}),\quad
 N_i(b)=\max_{|S|=b} f_i(S),\quad E_b=bC-\sum_i N_i(b).
```
The A link P has total $`F-C`$. The distinguished R link Q has weight $`bq`$ on b positions. This follows by successively extending the centre using pair weights q and total F. Other links have total F. All singleton weights except those of Q vanish. We have
```math
 E_1=C-q,\qquad E_b\ge D_{b+1}\quad(2\le b\le q-1)
```
since the centre weights sum to C.

Choose a row y and align the remaining columns in each link to obtain, for every set S of b columns,
```math
 f_i(S+y)+\sum_{\ell\ne i}f_\ell(S)\lt bC+q\qquad(1\le b\le q-1).
 \tag{1}
```
Mark a set T of $`b+1`$ positions when $`f_i(T)-N_i(b)\ge E_b+q`$. In Q there are no marks, since all $`E_b`$ are positive. In any other link the full set cannot be marked since
```math
 f_i(V)+\sum_{\ell\ne i}N_\ell(q-1)
 \le(k-2)F+(F-C)+(q-1)q=(q-1)C .
```

The [cost per position argument](half-small.md) applies with $`N_i,E_b`$ in place of $`M_i,D_b`$. For $`b=1`$ the cost bound is C. For $`b\ge2`$ use $`E_b\ge C-F/\lceil(b+1)/2\rceil`$, which gives at least the bounds used there. Choose rows outside the unions of small marks, of size at most $`q-3`$. No terminal increment condition is needed. The [large mark argument](half-large.md) then applies on the $`q-1`$ columns, since the largest possible index of a marked set is $`q-2`$. The same $`B_0`$ bounds its cost from below. The smallest active mark rules out every larger one by the loss in column weight. Place it by the unrestricted average over all columns to give (1). Every order in Q still works since its weights depend only on cardinalities.

Now apply [the link extraction, matching and switching proof](band-links.md) from its section on matching and switching. These steps use the strict inequalities (1), the positive $`E_b`$, the singleton bounds, $`u=v=C`$ and the specified profile estimates. They do not require a stronger lower bound on C. Explicitly, the number J of centres used in A can again be taken between one and $`n^{2\xi}`$ for sufficiently small tolerance $`\xi`$. The relative degree bound in each link is $`n^{-|S|+f_i(S)/C+6\xi}`$. Matching uses (1) for positive b. Switching from a small support in Q uses the same parameters $`q-1`$ for the column count, $`t^q=m/n`$ and $`W_J=W+2\log J`$. The density contribution from P is $`\gg np/J^2`$, from the remaining targets $`\gg p`$ each. Hence the switch ratio is again bounded by a constant times $`\exp(W_J-1)`$ when at least two hits are requested. The variance savings are $`E_b/C`$ before tolerance errors, and (1) gives the strict saving above $`1-q/C`$ for target row agreement. All fixed margins absorb the tolerance losses. The resulting piece has size $`\gg h/W`$ as required.
