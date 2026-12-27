# Three free rectangles in a Latin square

Represent the entries by triples of labels in three classes. Any two labels from different classes occur in exactly one triple. A matching is a partial transversal. Throughout, let $M$ be a **maximum** matching of size $m$, with at least two unused labels in each class.

Mark any two unused labels in each class as free. Freeze all other unused labels. For classes $A,B,C$, the four pairs of free labels in $B,C$ determine four labels in $A$. Write these in a rectangle of size two by two, and let $r_A$ be its number of equal opposite pairs. Thus $`0\le r_A\le2`$. Define $r_B,r_C$ in the same way.

**Theorem.** By exchanges of one triple at a time, leaving all frozen labels unused, one can reach a maximum matching with
$$
r_A+r_B+r_C\le1.
$$
Thus at least two rectangles have four different entries and the third has at least three. This concerns repetition *within* each rectangle. Different rectangles may still point to the same member of the matching.

## Exchange averages

A move of type $B$ chooses a free pair in $A,C$. Its output in $B$ belongs to a matched triple, since otherwise the new triple would augment the matching. Replace that matched triple by the new one. Free the two released labels in $A,C$ and leave the free labels in $B$ unchanged. Each of the four choices has an inverse move of the same type. The other types are symmetric.

Take the finite component reached under these moves of all three types. A uniformly chosen state followed by a uniformly chosen move of type $B$ is again uniform, by reversing the directed moves.

Fix a state, its free labels $b_0,b_1$ in $B$, and one free label $z$ in $C$. For any label $x$ in $C$, write $L(b,x)$ for the output in $A$ and put

$$
f(x)=[L(b_0,x)=L(b_1,z)]+[L(b_1,x)=L(b_0,z)].
$$

The sum of $f$ over the entire class $C$ is two by the Latin property. Write $c$ for the other free label in $C$. Then $f(c)=r_A$. The two moves of type $B$ using $c$ release different labels $c',c''$ in $C$ because their outputs in $B$ are distinct. Neither is $c$. Thus
$$
f(c)+f(c')+f(c'')\le 2.
$$
The last two terms are exactly the new values of $r_A$. Applying this for both choices of $c$, the average new $r_A$ after a move of type $B$ is at most $1-r_A/2$. Averaging over states now gives
$$
\mathbb E r_A\le 2/3.
$$

Suppose the conclusion fails. Then the sum of the three counts is at least two everywhere, hence exactly two everywhere. Every preceding inequality is an equality for every state, every ordering of the classes and each choice of the fixed free label $z$.

No rectangle can then have two equal opposite pairs. Indeed, if $r_B=2$, then $r_A=r_C=0$. After any move of type $B$, one opposite pair in the $B$ rectangle remains equal. The newly freed pair supplies the output of the removed triple, equal to that at the unchanged opposite position. But the new values of $r_A$ and $r_C$ each average one by equality. This would give an average total of at least three.

## Two forced visits

Fix the same $b_0,b_1,z$ as above. The function $f$ is one at two distinct labels $u,v$ and zero elsewhere. Otherwise it takes the value two at a single label, and equality in the three-term bound would force a state with $r_A=2$.

Use only moves of type $B$ keeping $z$ free. At each state there are exactly two such moves, giving different next states, and each can be reversed. Their undirected graph is a union of cycles. Traverse one cycle without reversing, taking all indices periodically. Write $x_i$ for the free label other than $z$ in $C$ at step $i$, and $y_i$ for the label in $A$ used by that step.

At step $i$ the other free label in $A$ is $y_{i+1}$, because a move using the newly released label next would reverse the last move. Hence the label in $A$ released by step $i$ is $y_{i+2}$.

At each state the two moves lead to the preceding and following states. Consequently $`x_{i-1},x_i,x_{i+1}`$ are distinct and, by equality in the three-term bound, include both $u$ and $v$. Each of $u,v$ occurs exactly once in every three successive terms. After shifting the indices and possibly interchanging their names, we have
$$
x_{3j}=u,\qquad x_{3j+1}=v
$$
for every integer $j$.

Whenever $x_{i+3}=x_i$, the triple inserted at step $i$ is released by step $i+2$. Indeed this is the first return of $x_i$ to the free set. Looking at the released label in $A$ gives $y_{i+4}=y_i$. Applying this to the two fixed residue classes gives
$$
y_{3j+1}=y_{3j-3},\qquad y_{3j+2}=y_{3j-2}=y_{3j-6}.
$$
Every label appearing in the sequence of $y_i$ thus appears at a step with $x_i=u$.

Let $h$ be the number of distinct outputs in $B$ used on this cycle. At its start, the two free labels of $A$ occur as $y_0,y_1$. The $h$ initial matched triples with these outputs are all released, each at the first use of its output. Their $h$ different labels in $A$ also appear among the $y_i$. This gives at least $h+2$ labels. At the single input $u$ they give at least $h+2$ different outputs by the Latin property, a contradiction.

The cycle here is the two-choice pivot walk of https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ryser-brualdi-stein/PIVOTS.md . The averaging argument forces special visits on that walk without assuming that an arbitrary pivot walk terminates.

This necessary condition does not exclude a maximum matching of size $n-2$. The all-orders question at https://github.com/1337isnot1337/solved-conjectures/issues/2443 remains open.
