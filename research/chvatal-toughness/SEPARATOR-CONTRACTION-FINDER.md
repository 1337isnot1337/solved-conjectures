# Finding exact tight contractions without enumerating label subsets

Scope: explicit balanced complete-boundary port system with integer proper reserve $t$. This is a reduction for that model, not a resolution of Chvátal's toughness conjecture. Written self-audit, no independent review or priority claim. Uses the contraction criterion of #2354 and the arbitrary-boundary theorem for at most $t+2$ labels in #2337.

Call a proper family $A$ with at least two labels contractible here when $s(A)=t$ and each nonempty proper $U\subset A$ satisfies $s(U)\ge t+\max(1,|A|-2)$, where $s(U)=|N(U)|-d(U)$. All such families can be found using polynomially many ordinary maxflow computations on the explicit slot incidence graph.

For each ordered pair of distinct labels $(i,j)$, minimize $s(I)$ over families containing $i$ and excluding $j$, taking the inclusion-minimal minimum family. A mincut computes this: source-to-label arcs have capacities $d_i$, label-to-eligible-slot arcs infinite capacity, and slot-to-sink arcs unit capacity; force the source/sink label anchors by infinite-capacity arcs. Finite cuts then cost $d([q])+s(I)$ when no extra slots are included. Infinity can be replaced by a finite constant exceeding the total finite capacities. The reachable source shore in the residual graph after maxflow gives the unique inclusion-minimal mincut shore, and therefore its minimal label family.

If an eligible $A$ exists, choose any $i\in A$ and $j\notin A$. The pair-anchored optimum is $t$. For any other minimizer $B$, $A\cap B$ is nonempty and $A\cup B$ is proper; submodularity of $s$ shows both $A\cap B$ and $A\cup B$ are tight. The internal gap excludes a proper tight subfamily of $A$, so $A\subseteq B$. Hence the anchored inclusion-minimal optimum equals $A$. Deduplicate the at most $q(q-1)$ candidates and certify each internal gap by the same mincut problem, now restricted to subsets of $A$ and forced to contain one inside label and omit another. Taking the minimum over all such pairs tests every nonempty proper subfamily. This is polynomial time; it does not find all possible non-tight relative-gap contractions.

There is also a useful simplification for competing reductions. If two distinct contractible tight families $A,B$ intersect, their union must be all labels by the same uncrossing argument; neither contains the other. Then with $I=A\cap B$, submodularity and $s([q])=0$ imply $s(I)\le2t$. So $|B|\le t+2$, since its internal-gap hypothesis at $I$ gives $\max(1,|B|-2)\le t$. Contract $A$; the resulting number of labels is $|B\setminus A|+1\le|B|\le t+2$. It still satisfies proper reserve, so the known arbitrary complete-boundary rule solves it. Lift through the contraction. Thus either overlapping contractible families immediately give a solution, or the current contractible families are pairwise disjoint and all can be contracted in any order (their local incidence and slack data are unchanged by contractions on disjoint labels). Each reducing stage removes at least one label, and any eventual positive decision lifts in reverse while preserving exterior endpoints.

An irreducible reduced instance can still have $q>t+2$ and arbitrary high signature excess. This procedure does not settle those cases or show that an unrestricted tough graph admits a suitable separator.

## Recovering some non-tight relative-gap families as threshold cuts

The relative-gap contraction remains valid when $A$ is not tight, but finding all such families was not established above. The following extension remains polynomial. Fix $i\in A$, $j_0\notin A$, and let $m$ be the min-surplus value for families containing $i$ and avoiding $j_0$. Write $g>0$ for the internal gap above $s(A)$. If $s(A)<m+g$, then $A$ is determined by a threshold on single-extra-anchor optima.

For each $`j\notin\{i,j_0\}`$ let $v_j$ be the minimum surplus of a family containing $i$ and avoiding both $j_0,j$. If $j\notin A$, the choice $A$ proves $v_j\le s(A)$. If $j\in A$, take a minimizer $B$. Its intersection with $A$ is nonempty and proper in $A$, and its union with $A$ satisfies the baseline anchors. Thus
```math
s(A)+v_j
\ge s(A\cap B)+s(A\cup B)
\ge s(A)+g+m.
```
So $v_j\ge g+m>s(A)$. This recovers $A$ as $`\{i\}`$ together with the labels whose values exceed threshold $s(A)$, never including $j_0$. For each anchor pair, sweep the sorted distinct values (and the threshold below all values) to enumerate at most $q$ candidates. Verify the relative gap of each by mincuts as above. Since $m\ge t$, the sufficient discoverability condition $g>s(A)-t$ follows directly. This does not guarantee recovery of every relative-gap contraction when its excess is larger.
