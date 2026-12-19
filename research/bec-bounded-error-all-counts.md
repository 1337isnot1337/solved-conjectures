# Bollobás–Eldridge–Catlin: bounded-error pieces with mixed grid counts

**Status:** Proved exact-product packing in the bounded-error partition class, now without any condition on the signs of the two part-count offsets. It gives a local recognition corollary with no input partition. Direct written self-audit only; no independent mathematical review, Lean, priority claim, or unrestricted resolution.

Fix constant piece error w, exterior maximum degree E, and cap ratio bound J. Let A,B be sufficiently large cap-plus-one parameters comparable within factor J, and both graphs have order AB−1. Suppose H has P parts of orders $`m_i=A+s_i`$ and F has Q parts of orders $`n_j=B+t_j`$, with $`|s_i|,|t_j|\le w`$ and exterior maximum degrees at most E. Then the graphs pack.

When $`P\ge B,Q\ge A`$, use the [bounded-error oversized result](https://github.com/1337isnot1337/solved-conjectures/blob/4ac4d2a9874fb5ef90fd3903f8dd22ed31beac74/research/bec-bounded-error-recognition.md); when $`P\le B,Q\le A`$, use the [bounded-error undersized theorem](https://github.com/1337isnot1337/solved-conjectures/blob/c5ca7a173b7c04407b010d4818eabd4b03fe0442/research/bec-bounded-error-undersized.md). It remains to prove the strict mixed case, which by interchanging sides is $`P=B+p`$ and $`Q=A-q`$ with $`p,q\ge1`$. Both offsets are bounded in terms of w,J, by the total order and all piece sizes lying within w of their reference caps.

## Total deficits and orientation slack

Let $`x_i=m_i-Q=q+s_i`$ and $`y_j=n_j-P=t_j-p`$. Write $`R_H=\sum_i x_i^-`$ and $`R_F=\sum_j y_j^-`$ for below-grid deficits, and $`U_H=\sum_i s_i^+`$, $`D_H=\sum_i s_i^-`$, $`D_F=\sum_j t_j^-`$ and $`U_F=\sum_j t_j^+`$ for nominal surplus and deficit counts. As usual the superscripts ± are positive and negative parts. The exact order yields

~~~math
D_H=U_H+Ap+1,\qquad U_F=D_F+Bq-1.
~~~

The total column deletion capacity compatible with **all** later doubles being F-oriented is

~~~math
C_F=\sum_j\bigl((n_j-B)_+-y_j\bigr)=pQ+D_F.
~~~

Every individual column capacity at least meets its below-grid deficit. Let $`L_H=\sum_i\min(q,s_i^-)`$. Then $`R_H=D_H-L_H`$, so

~~~math
U_H+C_F-R_H=L_H+D_F-pq-1 .
~~~

This is linear in the caps: $`D_H\ge Ap+1`$, the individual deficiencies are bounded by w, and $`q\ge1`$ means every negative nominal source piece contributes at least one to $`L_H`$. Also

~~~math
C_F-R_F=\sum_{j:t_j>0}\min(p,t_j).
~~~

Since $`U_F\ge Bq-1`$ and individual surpluses are bounded, this last sum is linear as well. Consequently $`U_H+C_F-\max(R_H,R_F)`$ tends to infinity linearly, with constants depending on w,J. Both strict offsets matter in this argument.

## Build a bounded-degree deletion layer

Choose a fixed large constant L₀ below, and put $`R=\max(R_H,R_F)+L_0`$. Assign source deletion degrees at least $`x_i^-`$ totaling R, distributing the additional demand evenly. On the target side first distribute from $`y_j^-`$ up to the individual capacities $`p+t_j^-`$, to reach total R if possible. If $`R>C_F`$, saturate those capacities and distribute the excess evenly. This gives exact total R and ensures the sum of target residual demands in excess of their natural F-pair capacities equals

~~~math
m=\max(0,R-C_F).
~~~

All deletion degrees are bounded in terms of w,J, **independently of the fixed L₀** for sufficiently large caps, because $`L_0/\min(P,Q)`$ is then at most one. A bounded pair of desired degree sequences of total R is realizable by simple bipartite flow when R exceeds the product of their maximum degrees, using the truncated-column argument. Choose L₀ large enough for this. After these deletions the total number of double cells needed is $`M=n-PQ+R\ge L_0`$ and all individual residual demands are nonnegative and bounded.

## Orient the residual cells

In H the clipped source capacity of a piece is exactly its natural surplus $`s_i^+`$: if $`s_i>0`$ then its residual demand is $`q+s_i+d_i\ge s_i`$. If m is zero, choose no H orientation and satisfy all M residual slots on the F side. If m is positive, choose $`M_H=\max(m,L_1)`$ H-oriented slots for a fixed constant L₁ chosen large enough below. This is possible since $`U_H-m=U_H+C_F-R`$ is linear, by the slack calculations. The F capacity is $`M-m`$, so $`M-M_H`$ F-oriented slots can be selected. For m positive this latter total is at least $`U_F-L_1`$: the identity $`M-m=n-PQ+C_F=U_F`$ follows directly from the cap arithmetic. Thus the F total grows linearly in this case.

Now assign H row quotas within the natural source capacities and F column quotas within the clipped target capacities, with their chosen totals. The complementary column and row quotas are nonnegative by clipping. Use the [common grid capacity swap tests](https://github.com/1337isnot1337/solved-conjectures/blob/2709426c29d034e1ad3ac9304da573ff8deee056/research/bec-mixed-axis-grid-capacity.md). All quota maxima, deletion degrees, conflict degrees and forbidden-object bounds are constants depending only on w,E,J, independent of L₀,L₁ once the caps are sufficiently large. Choose L₀ and L₁ above the corresponding fixed swap margins. When m=0 the H orientation is empty and the F total is at least L₀. Otherwise the H total is at least L₁ and the F total grows. Thus both layouts exist. The free pools grow with the caps, carrier loads are bounded, and exterior degree E is constant, so the same permutation audit gives packing.

## Recognition corollary

Suppose instead that both graphs are specified only by their global caps, additive constant minimum-degree deficits, and a fixed linear upper bound on the number of missing pairs in every neighborhood. The [strong-component recognition calculation](https://github.com/1337isnot1337/solved-conjectures/blob/4ac4d2a9874fb5ef90fd3903f8dd22ed31beac74/research/bec-bounded-error-recognition.md) gives pieces of orders within a constant of the cap-plus-one and bounded exterior degrees. The present theorem now handles *all* four count patterns, without any count or partition supplied in the hypotheses of the packing corollary. This is not a reduction of arbitrary BEC instances to the recognizable class.

**Attribution.** Original conjecture: [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and Catlin. Strong-edge recognition is related to [Harris–Schneider–Su](https://groups.csail.mit.edu/tds/papers/Su/coloralg50.pdf), and the conflict proof uses [Lu–Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63). Compare [Kim–Liu](https://arxiv.org/abs/2612.10346) for the general asymptotic and bounded-cap exact theorems. A targeted primary-source check did not verify an unrestricted exact resolution or establish priority.
