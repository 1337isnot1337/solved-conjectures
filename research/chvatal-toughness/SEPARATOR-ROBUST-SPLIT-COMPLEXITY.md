# Complexity boundary for robust split-seat connectivity

**Scope.** A recognition result for a sufficient certificate in the separator-slot model, not a statement about unrestricted connected slot realizability or Chvátal’s toughness conjecture. No independent review or priority claim.

For prescribed nonempty disjoint seat profiles, call the system robust if every independent endpoint choice yields a connected graph on all labels. Unlike the polynomial case of [exactly q−1 slots](SEPARATOR-SPLIT-SEAT-TREES.md), with arbitrary selected-slot counts this recognition problem is coNP-complete even when each slot sees exactly three labels, one profile is a singleton, and the underlying balanced model has enough Hall reserve to permit all splits.

A certificate against robustness is a proper nonempty label family I such that every slot has an eligible endpoint pair on the same side of the cut. This is checked by testing whether both profiles hit I or both hit its complement. Independent choices then realize a disconnected graph. Conversely any disconnected realization supplies such a cut.

Reduce 3-uniform hypergraph two-colorability (monotone NAE-3SAT, from [Schaefer's satisfiability classification](https://doi.org/10.1145/800133.804350)) to nonrobustness. Use anchors z0,z1 and labels v,v' for each variable.
- For each v and v' prescribe one slot splitting that label from {z0,z1}.
- For each variable prescribe a slot splitting z0 from {v,v'} and another splitting z1 from {v,v'}.
- For each hyperedge {a,b,c}, in any deterministic ordering prescribe a slot splitting a' from {b,c}.

If a nontrivial cut can avoid being crossed, the anchors must be opposite: equal anchors force every variable label to their common side by the first slots. With anchors opposite, those first slots are automatic, while the second pair forces v,v' opposite. The clause slot can stay on one side exactly if b or c lies with a', i.e., the three unprimed values are not all equal. This gives equivalence to hypergraph two-colorability. Distinct variables in each hyperedge ensure the rank-three rule.

To obtain a balanced instance with reserve t=ceil(m/2), where m is the number of prescribed slots, add t unrestricted universal slots reference-owned by each label, choose a reference owner at any eligible label for every original slot and set quotas from the ownership counts. Every proper cut has at least t incoming gates from any omitted label's universal slots. Doubled Hall therefore permits all prescribed splits. The robustness question still concerns **arbitrary independent choices** on the chosen original slots, not only quota-feasible choices, and padding does not change it. No hardness for deciding whether there exists a connected quota realization is claimed. The replay compares all simple 3-uniform hypergraphs on five labels against literal avoidance cuts.

For precision, the at-most-three formulation of monotone NAE also suffices as the starting point. Replace a size-two inequality {x,y} by the four triples {x,y,u}, {x,y,v}, {x,y,w}, {u,v,w} on fresh variables. If x=y the first three force u,v,w all to their opposite color, contradicting the last; if x and y differ, give u,v,w any nonmonochromatic values. A size-one clause is immediately unsatisfiable and can map to the complete 3-uniform hypergraph on five labels. Thus no repeated literal within a triple is needed.
