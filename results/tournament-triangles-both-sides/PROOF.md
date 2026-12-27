# Cyclic triangles on both sides of a vertex

For a finite tournament $`T`$ let $`\chi(T)`$ be the least number of transitive sets that partition $`V(T)`$. A set of vertices is transitive when it contains no cyclic triangle.

**Theorem.** If $`\chi(T)\ge4`$, then some vertex of $`T`$ has a cyclic triangle among its out-neighbors and a cyclic triangle among its in-neighbors.

This answers [Problem 24 of the 2024 Barbados Graph Theory Workshop](https://people.maths.ox.ac.uk/nguyent/2024bbd.pdf#page=6), posed by Nguyen, Scott and Seymour. They note that the conclusion holds when $`\chi(T)\ge5`$ and can fail when $`\chi(T)\le3`$. We prove the equivalent statement that $`\chi(T)\le3`$ whenever every vertex has a transitive out-neighborhood or a transitive in-neighborhood.

**Notation.** We write $`u\to v`$ for an arc and $`X\Rightarrow Y`$ when every arc between the disjoint sets $`X,Y`$ goes from $`X`$ to $`Y`$. A transitive set has an order in which all arcs go forward. Its first vertex is its source and its last vertex is its sink. For $`v\in S`$ we write $`N^+_S(v)`$ and $`N^-_S(v)`$ for the out-neighbors and in-neighbors of $`v`$ in $`S`$.

## 1. Tournaments with transitive out-neighborhoods

**Lemma 1.** Let $`D`$ be a tournament that is not transitive, and suppose every out-neighborhood in $`D`$ is transitive. Then $`V(D)=D_1\cup D_2`$ with $`D_1\Rightarrow D_2`$, where $`D_2`$ is transitive and possibly empty, $`D_1`$ is strongly connected with at least three vertices, and $`N^-_{D_1}(v)`$ is transitive for every $`v\in D_1`$.

*Proof.* Let $`D_1`$ be the strong component that dominates all the others, and $`D_2`$ the rest. For $`v\in D_1`$ the set $`D_2`$ lies in $`N^+(v)`$, so it is transitive. If $`D_1=\{v\}`$, then $`D`$ consists of $`v`$ followed by the transitive set $`N^+(v)`$ and is transitive, a contradiction. So $`D_1`$ has at least three vertices.

Suppose $`N^-_{D_1}(v)`$ contains a cyclic triangle $`C`$. Let $`W`$ be the set of all $`w\in D_1`$ with $`C\Rightarrow w`$. It contains $`v`$ and is disjoint from $`C`$. Take $`w\in W`$ and $`u\in N^+_{D_1}(w)`$. Then $`u\notin C`$. We show that $`u\in W`$. The case $`u\Rightarrow C`$ is impossible because $`N^+(u)`$ is transitive. If neither $`u\Rightarrow C`$ nor $`C\Rightarrow u`$, then going around $`C`$ we find an arc $`p\to q`$ of $`C`$ with $`p\to u`$ and $`u\to q`$. Then $`q\to w\to u\to q`$ is a cyclic triangle in $`N^+(p)`$, a contradiction. So $`C\Rightarrow u`$. Hence no arc of $`D_1`$ leaves $`W`$, which contradicts strong connectivity. ∎

In particular $`\chi(D)\le2`$. For any $`x\in D_1`$ the sets $`\{x\}\cup N^+_{D_1}(x)`$ and $`N^-_{D_1}(x)\cup D_2`$ are transitive.

**Lemma 2.** Let $`D`$ be a strongly connected tournament with at least three vertices in which all out-neighborhoods and all in-neighborhoods are transitive. Then $`V(D)`$ has a cyclic order, the *round order*, such that for every $`v`$ the set $`N^+(v)`$ consists of the vertices immediately following $`v`$, and $`N^-(v)`$ of those immediately preceding $`v`$. Both sets are nonempty.

This is a standard fact about locally transitive tournaments. Here is a short proof.

*Proof.* Both sets are nonempty by strong connectivity. Fix $`x_0`$. Let $`x_1,\ldots,x_k`$ be $`N^+(x_0)`$ and $`y_1,\ldots,y_l`$ be $`N^-(x_0)`$, each in its transitive order. We use the cyclic order $`x_0,x_1,\ldots,x_k,y_1,\ldots,y_l`$. Suppose $`y_a\to x_i\to y_b`$ with $`a\lt b`$. Then $`i\ge1`$, and $`x_0\to x_i\to y_b\to x_0`$ is a cyclic triangle in $`N^+(y_a)`$, a contradiction. So the out-neighbors of $`x_i`$ are $`x_{i+1},\ldots,x_k`$ and an initial segment of $`y_1,\ldots,y_l`$. Suppose $`x_a\to y_j\to x_b`$ with $`a\lt b`$. Then $`a\ge1`$, and $`x_0\to x_a\to y_j\to x_0`$ is a cyclic triangle in $`N^-(x_b)`$, a contradiction. So the out-neighbors of $`y_j`$ are $`y_{j+1},\ldots,y_l`$ and a nonempty initial segment of $`x_0,\ldots,x_k`$. ∎

In a round order let $`[u,w]`$ be the set of vertices met going forward from $`u`$ to $`w`$, both included, with $`[u,u]=\{u\}`$. We call these sets *arcs of the order*, or segments.

**(R)** If $`u\to w`$ and $`y`$ comes before $`z`$ in $`[u,w]`$, then $`y\to z`$. Indeed $`z\in N^+(u)`$, so the segment $`N^-(z)`$ immediately preceding $`z`$ contains $`u`$ and therefore $`y`$.

## 2. The two sides

Let $`T`$ be a tournament in which every vertex has a transitive out-neighborhood or a transitive in-neighborhood. Let $`A`$ be the set of vertices with transitive out-neighborhood and $`B`$ the set of all others, whose in-neighborhoods are transitive. If $`A`$ is transitive, then Lemma 1 for the reverse of $`T[B]`$ gives $`\chi(T)\le1+2`$. The same holds if $`B`$ is transitive. So assume that neither is.

Lemma 1 for $`T[A]`$ gives $`A=A_1\cup A_2`$ with $`A_1\Rightarrow A_2`$. Lemma 1 for the reverse of $`T[B]`$ gives $`B=B_2\cup B_1`$ with $`B_2\Rightarrow B_1`$. Here $`A_2,B_2`$ are transitive, and $`A_1,B_1`$ are strongly connected and have round orders by Lemma 2.

For $`a\in A`$ put $`J(a)=N^+(a)\cap B`$, and for $`b\in B`$ put $`I(b)=N^-(b)\cap A`$. Let $`a\to a'`$ in $`A`$ and $`b\to b'`$ in $`B`$.

* **(P1)** If $`a\to b`$, $`a\to b'`$ and $`a'\to b`$, then $`a'\to b'`$. Otherwise $`a'\to b\to b'\to a'`$ lies in $`N^+(a)`$.
* **(P2)** If $`a\to b'`$, $`a'\to b'`$ and $`a'\to b`$, then $`a\to b`$. Otherwise $`a\to a'\to b\to a`$ lies in $`N^-(b')`$.

**Lemma 3.** Let $`a\in A`$ and $`b\in B`$.

1. If $`b_1\to b_2`$ are in $`J(a)\cap B_1`$, then $`[b_1,b_2]\subseteq J(a)`$. The set $`J(a)\cap B_1`$ is empty or a segment of the round order of $`B_1`$.
2. If $`J(a)`$ meets $`B_1`$, then $`J(a)\subseteq B_1`$.
3. If $`a_1\to a_2`$ are in $`I(b)\cap A_1`$, then $`[a_1,a_2]\subseteq I(b)`$. The set $`I(b)\cap A_1`$ is empty or a segment $`[s,e]`$ of the round order of $`A_1`$ with $`s=e`$ or $`s\to e`$.

*Proof.* We first note the following.

**(M)** If $`b_1,b_2\in J(a)`$ and $`b_1\to b_3\to b_2`$, $`b_1\to b_2`$ with $`b_3\in B`$, then $`b_3\in J(a)`$. Otherwise $`a\to b_1\to b_3\to a`$ lies in $`N^-(b_2)`$.

With (R) this gives the first claim of part 1. The set $`J=J(a)\cap B_1`$ is transitive, being part of $`N^+(a)`$. Suppose it has at least two vertices, with source $`p`$ and sink $`t`$. Then $`[p,t]\subseteq J`$. Any other $`z\in J`$ has $`p\to z\to t`$. If $`z`$ were outside $`[p,t]`$, then $`t`$ would come before $`z`$ in $`[p,z]`$ and (R) would give $`t\to z`$. So $`J=[p,t]`$.

For part 2 let $`b'\in J(a)\cap B_1`$ and $`b_0\in J(a)\cap B_2`$. For every $`b\in N^-_{B_1}(b')`$ we have $`b_0\to b\to b'`$ and $`b_0\to b'`$, so $`b\in J(a)`$ by (M). Thus $`J(a)\cap B_1`$ contains the in-neighbors in $`B_1`$ of each of its members. By strong connectivity it is all of $`B_1`$. But $`J(a)`$ is transitive and $`B_1`$ is not.

Part 3 is part 1 for the reverse of $`T`$, with $`A`$ and $`B`$ exchanged. ∎

## 3. The three classes

Call two consecutive vertices $`d,c`$ of the round order of $`B_1`$, with $`c`$ immediately after $`d`$, a *free pair* if no $`a\in A_1`$ has $`d,c\in J(a)`$. Choose a free pair $`d,c`$ if there is one. Otherwise choose any consecutive pair $`d,c`$. Put
```math
 G=N^-_{B_1}(c)=[g,d],\qquad G'=\{c\}\cup N^+_{B_1}(c)=[c,h].
```
These are transitive sets that partition $`B_1`$, and $`g`$ comes immediately after $`h`$.

If $`I(g)\cap A_1`$ is nonempty, let $`x`$ be its sink. Otherwise let $`x`$ be any vertex of $`A_1`$. Put $`H=\{x\}\cup N^+_{A_1}(x)`$, a transitive set with source $`x`$. By the choice of $`x`$,
```math
 g\notin J(a)\quad\text{for every }a\in H\setminus\{x\}. \tag{1}
```
Let $`X'`$ be the set of all $`a\in H`$ such that $`J(a)\cap G'=\varnothing`$, or $`g\in J(a)`$ and $`c\notin J(a)`$. Let $`X=H\setminus X'`$. The three classes are
```math
 K_1=N^-_{A_1}(x)\cup A_2,\qquad K_2=X\cup B_2\cup G,\qquad K_3=X'\cup G'.
```
They partition $`V(T)`$. The class $`K_1`$ is transitive because $`N^-_{A_1}(x)`$ and $`A_2`$ are and $`A_1\Rightarrow A_2`$.

### The class K₃

By (1) every $`a\in X'\setminus\{x\}`$ has $`J(a)\cap G'=\varnothing`$, so $`G'\Rightarrow X'\setminus\{x\}`$. If $`x\notin X'`$ or $`J(x)\cap G'=\varnothing`$, then $`G'\Rightarrow X'`$ and $`K_3`$ is transitive. Otherwise $`x\in X'`$, $`g\in J(x)`$ and $`c\notin J(x)`$. Every vertex of $`X'\setminus\{x\}`$ is then dominated by $`x`$ and by $`G'`$. So a cyclic triangle in $`K_3`$ has the form $`x\to b\to b'\to x`$ with $`b,b'\in G'`$. If $`g\to b`$, then $`[g,b]\subseteq J(x)`$ by Lemma 3, and this segment contains $`c`$, a contradiction. So $`b\to g`$ and $`[b,g]\subseteq J(x)`$. This segment contains every vertex of $`G'`$ after $`b`$, in particular $`b'`$, a contradiction. So $`K_3`$ is transitive.

### The class K₂

Every $`a\in X`$ has $`J(a)\cap G'\ne\varnothing`$, so $`J(a)\subseteq B_1`$ by Lemma 3. Hence $`B_2\Rightarrow X\cup G`$, and it suffices to show that $`X\cup G`$ is transitive.

**(2)** If $`a\in X`$ and $`b\in J(a)\cap G`$, then $`d,c\in J(a)`$ and $`[b,d]\subseteq J(a)`$.

Indeed $`J(a)`$ is a segment that meets both $`G=[g,d]`$ and $`G'=[c,h]`$, so it contains both $`d,c`$ or both $`h,g`$. In the second case $`g\in J(a)`$, and then $`c\in J(a)`$ because $`a\notin X'`$. Since $`g\to c`$, Lemma 3 gives $`[g,c]\subseteq J(a)`$, so $`d\in J(a)`$. In both cases $`c\in J(a)`$. Since $`b\to c`$, Lemma 3 gives $`[b,c]\subseteq J(a)`$. This proves (2).

By (2) there is no cyclic triangle $`a\to b\to b'\to a`$ with $`a\in X`$ and $`b,b'\in G`$, because $`b'`$ would lie in $`[b,d]`$. Suppose there is a cyclic triangle
```math
 a\to a'\to b\to a,\qquad a,a'\in X,\quad b\in G.
```
By (2) for $`a'`$ we have $`d,c\in J(a')`$, so $`d,c`$ is not a free pair. By our choice there is no free pair at all.

**(3)** For any two consecutive vertices of $`B_1`$ some vertex of $`A_1`$ has both in its out-neighborhood.

*The position of* $`a`$. If $`c\in J(a)`$, then (P2) for $`a\to a'`$ and $`b\to c`$ gives $`a\to b`$, a contradiction. So $`c\notin J(a)`$, and (2) gives $`J(a)\cap G=\varnothing`$. By (3) for the pair $`h,g`$ the set $`I(g)\cap A_1`$ is nonempty, so $`g\in J(x)`$. Hence $`a\ne x`$. Since $`a\to a'`$ in $`H`$, also $`a'\ne x`$. So $`x\to a`$, $`x\to a'`$, and by (R) the vertex $`a`$ lies strictly between $`x`$ and $`a'`$ in $`[x,a']`$.

*Walking along* $`G'`$. Let $`c=c_1,c_2,\ldots,c_r=h`$ be $`G'`$ in its round order, and let $`L_i=I(c_i)\cap A_1`$. By (3) consecutive sets $`L_i,L_{i+1}`$ intersect. By Lemma 3 each $`L_i`$ is a segment. We have $`a'\in L_1`$ and $`a\notin L_1`$. Also $`x\notin L_1`$, since otherwise $`[x,a']\subseteq L_1`$ would contain $`a`$. As $`a\in X`$, some $`c_j\in J(a)`$, so $`a\in L_j`$. Let $`i`$ be the least index with $`L_i\cap\{x,a\}\ne\varnothing`$. Then $`2\le i\le j`$.

Removing $`x`$ and $`a`$ from the round order of $`A_1`$ leaves two parts. Let $`Q`$ be the part met going forward from $`a`$ to $`x`$. It contains $`a'`$. Each of $`L_1,\ldots,L_{i-1}`$ is a segment that avoids $`x`$ and $`a`$, so it lies in one part. Consecutive ones intersect and $`L_1`$ contains $`a'`$, so $`L_{i-1}\subseteq Q`$.

Let $`L_i=[s,e]`$. Then $`s\in L_{i-1}`$. To see this take $`z\in L_{i-1}\cap L_i`$. If $`z\ne s`$, then $`s\to z`$, and (P2) for $`s\to z`$ and $`c_{i-1}\to c_i`$ gives $`s\to c_{i-1}`$. So $`s\in Q`$. Going forward from $`s`$ the segment $`L_i`$ meets $`\{x,a\}`$, and the first of these two vertices that it can reach is $`x`$. So $`x\in L_i`$, that is $`c_i\in J(x)`$.

*The contradiction.* Now $`c_i`$ and $`g`$ are both in $`J(x)`$. If $`g\to c_i`$, then $`[g,c_i]\subseteq J(x)`$ contains $`c`$, so $`x\in L_1`$, a contradiction. So $`c_i\to g`$ and $`[c_i,g]\subseteq J(x)`$. This segment contains $`c_j`$ because $`i\le j`$, and $`c_j\to g`$ by (R). Now (P1) for $`x\to a`$ and $`c_j\to g`$ gives $`a\to g`$. This contradicts $`J(a)\cap G=\varnothing`$.

So $`X\cup G`$ is transitive, and $`K_1,K_2,K_3`$ are three transitive sets that partition $`V(T)`$. ∎

## 4. Three is not enough

The hypothesis $`\chi(T)\ge4`$ cannot be weakened to $`\chi(T)\ge3`$. Here is a tournament on the vertices $`0,\ldots,7`$ with $`\chi=3`$ in which every vertex has a transitive out-neighborhood or a transitive in-neighborhood. The table lists the out-neighbors.

| Vertex | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Out-neighbors | 1 3 4 5 7 | 2 4 5 | 0 6 | 1 2 5 6 7 | 2 3 6 | 2 4 7 | 0 1 5 7 | 1 2 4 |

The [checker](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tournament-triangles-both-sides/check.py) verifies this example by going through all partitions into two sets. So four is the least $`d`$ for which $`\chi(T)\ge d`$ forces a vertex with a cyclic triangle on both sides.
