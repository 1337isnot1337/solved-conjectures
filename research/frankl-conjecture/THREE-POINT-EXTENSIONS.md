# Three-point extensions and erasing a block

[ProofAtlas 308](https://www.proofatlas.ai/open-problems/#problem-frankl-union-closed-sets-conjecture) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/530) · [Two-point lemma](BALANCED-ADDITIONS.md)

For any union-closed family $`F`$ on a finite set $`U`$, write $`W=\{a,b,c\}`$ and $`V=U\setminus W`$. Use concatenation for sets of letters, and $`0`$ for the empty set. Call a nonempty collection of missing sets an extension if adding it to $`F`$ preserves union closure. It **balances** $`W`$ if no point of $`W`$ occurs in more than half its sets.

**Theorem.** At least one of the following holds.

1. Erasing $`W`$ from every set in $`F`$ always gives a member of $`F`$.
2. There is an extension of size at most eight balancing $`W`$.

When erasure fails, all the added sets have outside parts that already occur in the projection of $`F`$ on $`V`$. This restriction lets us work even when the projection itself has holes.

## Proof

For $`D\subseteq V`$, write
```math
 I_D=\{T\subseteq W:D\cup T\in F\},
 \qquad Q=\{D:I_D\ne\varnothing\}.
```
The projection $`Q`$ is union-closed. Assuming erasure fails, take $`B`$ maximal in $`Q`$ subject to $`0\notin I_B`$. Put
```math
 P=\{0\}\cup\bigcup_{D\in Q,\ D\subseteq B} I_D,
 \qquad I=I_B,\qquad E=P\setminus I .
```
Here $`P`$ is union-closed and $`I`$ is a nonempty upper ideal in $`P`$. Union with a witness for a larger pattern proves the ideal property.

Adjoin $`B`$ and close under unions. This adds exactly the sets with outside part $`B`$ and pattern in $`E`$. Indeed any new outside part strictly larger than $`B`$ lies in $`Q`$ and already has the empty pattern. Union with the original witness for the pattern then supplies the desired set. In particular, after this operation **every** outside part $`D\in Q`$ containing $`B`$ has the empty pattern and all of $`P`$.

We will use the following move in this enlarged family, possibly more than once. Given a pattern $`T`$ still absent at $`B`$, take $`X\in Q`$ maximal above or equal to $`B`$ at which $`T`$ is absent. Adjoin $`X\cup T`$ and close under unions. All additions have outside part $`X`$ and patterns containing $`T`$. For a union with a current member giving outside part $`Y`$ strictly larger than $`X`$, the set $`Y\cup T`$ is already present by maximality. Union with the same member supplies the required union. The projection stays $`Q`$, so the move remains valid.

If $`E`$ already balances $`W`$ we are done. Otherwise let $`a`$ have a strict majority in $`E`$. The pattern $`abc`$ is absent from $`E`$ since $`I`$ is nonempty and upper in $`P`$. At least two of $`a,ab,ac`$ are in $`E`$ since $`0\in E`$. We distinguish the following cases.

* **Exactly two.** Then $`E`$ consists of $`0`$ and these two patterns. In the nested case name them $`a,ab`$. Some member of $`I`$ must contain $`c`$, or it would lie below $`ab`$. Hence $`abc\in I`$. In the other case $`ab,ac`$ already force $`abc\in P`$, hence in $`I`$. If $`bc`$ is absent at $`B`$ after the first operation, use the move with $`bc`$. Only this pattern is added, balancing all three points. Otherwise $`bc\in I`$. Use the move with $`b`$, which is absent since $`ab\in E`$ and $`b\notin E`$. Its strict supersets are present at every eligible outside part, so again exactly one set is added. This gives balance.
* **All three with one extra pattern.** Here $`abc\in I`$. At most one further pattern besides $`0,a,ab,ac`$ can be in $`E`$. If the extra pattern is $`bc`$, use the move with $`b`$ alone. If it is $`b`$ or $`c`$, interchange these letters if necessary to make it $`b`$, and use the move with $`c`$. This adds $`c`$ and possibly $`bc`$ at the chosen outside part. With six or seven additions in total, no letter occurs more than three times.
* **All three with no extra pattern.** Use the move first with $`b`$ and then with $`c`$. Both were absent since neither could lie in $`I`$, and the first move cannot introduce the singleton $`c`$. Each move adds the specified singleton pattern and possibly one copy of $`bc`$. If there are $`j`$ extra copies of $`bc`$, there are $`6+j`$ additions, with counts $`3,2+j,2+j`$. These are balanced since $`0\le j\le2`$.

This proves the theorem.

## Consequence for the unrestricted problem

Take an inclusion-maximal counterexample of size $`2t+1`$ on its fixed ground set. Choose $`W`$ to consist of three most frequent points. If a fourth point occurs at least $`t-3`$ times, the first conclusion below already holds. Otherwise the [maximality inequality](BALANCED-ADDITIONS.md) rules out a balanced extension of size at most eight. Indeed each point outside $`W`$ has deficit at least nine, while each point in $`W`$ has strictly positive deficit.

Thus either **four distinct points occur at least $`t-3`$ times each**, or the following reduction holds. The family $`Q`$ on $`V`$ is union-closed with positive integer weights
```math
 w(D)=|I_D|\in\{1,\ldots,8\}.
```
These weights are nondecreasing under inclusion in $`Q`$. Erasure gives $`D'\in F`$ for $`D'\in Q`$, so $`D\subseteq D'`$ gives $`I_D\subseteq I_{D'}`$. Each point of $`V`$ has weighted frequency strictly below half the total weight, exactly its former frequency. The ground cannot have size three or less since the full ground set alone with the empty set is balanced, and a singleton or a two-set gives an abundant point by the elementary union map (for a pair, map sets avoiding both into sets containing both). Here the ground is the union of $`F`$.

The reduction preserves a monotone **weighted** counterexample on three fewer points. The [weighted trace lemma](trace/README.md) gives a nonempty block meeting each member of $`Q`$ in zero or at least three points. One cannot infer a smaller ordinary counterexample by throwing away the weights. Compare [Ivers, Section 2](https://github.com/lukeivers/frankl-union-closed-4002-lean4/blob/main/PREPRINT.md) for the monotone distribution setting.

## Why the erasure case matters

The unconditional extension assertion is false even without a bound on the number of additions. Let $`V=\{s,p,q\}`$ and prescribe all fibres as follows.
```math
\begin{aligned}
 I_0 &= \{0,a,ab,ac,abc\}, & I_s &= \varnothing,
 \\ I_p=I_{sp} &= I_0\cup\{c\}, & I_q=I_{sq} &= I_0\cup\{b\},
 \\ I_{pq}=I_{spq} &= 2^W .
\end{aligned}
```
Each nonempty fibre is union-closed. Fibres increase with inclusion on $`Q`$, and $`Q`$ is union-closed, which proves closure of $`F`$.

In a balanced extension, the combined counts of $`b,c`$ cannot exceed the number of additions. Thus the number of patterns containing both, counted with multiplicity, is at most the number containing neither. The latter can only occur at $`s`$, at most twice.

Any added singleton pattern $`b`$ forces an added $`bc`$ at $`sp`$ by union with the existing $`spc`$ (the possible outside parts for this $`b`$ are $`0,s,p,sp`$). Likewise an added $`c`$ forces an added $`bc`$ at $`sq`$. Any addition at $`s`$ forces $`abc`$ there by union with the existing $`abc`$. With no additions at $`s`$, neither a pattern containing both $`b,c`$ nor either singleton is possible, exhausting all holes outside $`s`$.

If a pattern containing neither $`b,c`$ is added at $`s`$, then $`a,ab,ac,abc`$ all occur there after closure, by union with the existing sets at $`0`$. In particular $`abc`$ uses one of the at most two allowed occurrences containing both. At most one of the singleton patterns $`b,c`$ can now be added anywhere. If one is added, both $`0,a`$ must have been added at $`s`$ to offset the two occurrences containing both. The five patterns $`0,a,ab,ac,abc`$ there have two occurrences of the chosen singleton's letter. The singleton and its forced $`bc`$ bring that to four out of seven, and every further possible addition contains that letter. If neither singleton is added, the four patterns through $`a`$ at $`s`$ have at most two additions avoiding $`a`$ to offset them. Both alternatives violate balance.

This example obstructs the extension method alone. It satisfies Frankl's conjecture. The proof above is a written author argument with no independent review or formal verification.

[Finite check](check_extensions.py) using Python 3. The six-point family has 45 members. Deciding membership of missing sets in decreasing binary order examines all 1,240 proper union-closed extensions. None balances the three specified points. This check covers the example only.
