# Circuits have unique representations in a circuit system

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 · [Issue 3594](https://github.com/1337isnot1337/solved-conjectures/issues/3594)

The [earlier Open Math manuscript](https://github.com/kolinhuang0427/open-math-results/blob/5697c5af6a422ea6ded896ee2808414308178443/targets/dochtermann-2609.13361-conj7.5/PROOF.md#L7-L19) states the conclusions of Theorems 1 and 2. This is a later proof. See the [comparison and review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/circuit-systems-unique-union/AUDIT.md).

We prove [Conjectures 7.4 and 7.5](https://arxiv.org/pdf/2609.13361#page=22) of Dochtermann, Huang, Mawhinney, Oh and Xu on cycle systems of matroids.

## 1. Statements

Let $`M`$ be a matroid on a finite set $`E`$ with corank $`g=|E|-r(M)`$. A *cycle* is a union of circuits. For sets $`C_1,\ldots,C_g\subseteq E`$ and $`e\in E`$ put
```math
I(e)=\{i\in[g]:e\in C_i\},\qquad C_S=\{e\in E:|I(e)\cap S|=1\}\quad(S\subseteq[g]).
```
So $`C_S`$ is the set of elements in exactly one $`C_i`$ with $`i\in S`$. It is called the *unique union*. The sets $`C_1,\ldots,C_g`$ form a *cycle system* if they are cycles and $`C_S`$ is dependent for every nonempty $`S\subseteq[g]`$. A cycle system of circuits is a *circuit system*.

**Theorem 1.** Let $`C_1,\ldots,C_g`$ be a circuit system of $`M`$ such that $`C_{[g]}`$ is a circuit. Then every element of $`M`$ lies in at most two of the circuits $`C_i`$.

This is Conjecture 7.5 in a stronger form. The conjecture says that the elements in at least three of the $`C_i`$ form an independent set. By Theorem 1 there are none.

**Theorem 2** (Conjecture 7.4)**.** Let $`C_1,\ldots,C_g`$ be a circuit system of $`M`$ and let $`D`$ be a circuit of $`M`$. Then there is exactly one $`S\subseteq[g]`$ with $`C_S=D`$.

**Theorem 3.** Let $`M`$ and $`C_1,\ldots,C_g`$ be as in Theorem 1, and suppose that $`M`$ has no coloops. Let $`G`$ be the graph with vertices $`0,1,\ldots,g`$ and edge set $`E`$ in which $`e`$ joins the two elements of $`I(e)`$, or joins $`i`$ and 0 if $`I(e)=\{i\}`$. Then $`M`$ is the cographic matroid $`M(G)^*`$, and $`C_i`$ is the set of edges at $`i`$.

So the circuit systems in Conjecture 7.5 are the standard ones that come from the vertices of a graph.

**Remark.** [Question 7.6](https://arxiv.org/pdf/2609.13361#page=22) asks whether $`S\mapsto C_S`$ is injective if $`M`$ is connected. It is not. In [Example 6.8](https://arxiv.org/pdf/2609.13361#page=20) of the same paper $`M=U_{1,6}`$ and the circuits are $`12,13,14,25,26`$. Here $`C_{\{1,2,3,4,5\}}=C_{\{2,3,4,5\}}=\{3,4,5,6\}`$.

## 2. Known facts

We use the following results of [Corry, Dochtermann, McClain, Perkinson and Yi](https://arxiv.org/abs/2509.11460). Let $`C_1,\ldots,C_g`$ be a cycle system of $`M`$.

* **(F1)** [Proposition 3.5.](https://arxiv.org/pdf/2509.11460#page=8) If $`k`$ subsets of $`E`$ have dependent unique unions for all nonempty subfamilies, then $`k\le g`$.
* **(F2)** [Proposition 3.6(1).](https://arxiv.org/pdf/2509.11460#page=10) If $`e\in C_{[g]}\cap C_i`$, then the $`C_j`$ with $`j\ne i`$ form a cycle system of $`M\setminus e`$.
* **(F3)** Proposition 3.6(2). If $`e`$ is not a loop, then $`C_1\setminus e,\ldots,C_g\setminus e`$ form a cycle system of $`M/e`$.
* **(F4)** [Proposition 3.7 and Corollary 3.8.](https://arxiv.org/pdf/2509.11460#page=10) Every circuit of $`M`$ equals $`C_S`$ for some $`S`$. An element is a coloop if and only if it lies in no $`C_i`$.
* **(F5)** [Theorem 3.10.](https://arxiv.org/pdf/2509.11460#page=11) If $`M`$ is connected, then every $`C_i`$ is a circuit.
* **(F6)** [Theorem 3.13.](https://arxiv.org/pdf/2509.11460#page=12) The connected components of $`M`$ can be ordered as $`B_1,\ldots,B_k`$ and $`[g]`$ can be partitioned into $`\rho_1,\ldots,\rho_k`$ such that for each $`s`$ the sets $`C_j\cap B_s`$ with $`j\in\rho_s`$ form a cycle system of $`B_s`$, and $`C_j\subseteq B_1\cup\cdots\cup B_s`$ for all $`j\in\rho_s`$.

In (F6) the sets $`C_j\cap B_s`$ with $`j\in\rho_s`$ are circuits by (F5). Among all $`C_j`$ only those with $`j\in\rho_k`$ meet the last component $`B_k`$.

## 3. Proof of Theorem 1

We use induction on $`g`$. Since $`D=C_{[g]}`$ is a circuit, $`g\ge1`$. The case $`g=1`$ is trivial. Let $`g\ge2`$. A coloop lies in no $`C_i`$, and we may delete it. So assume that $`M`$ has no coloops.

**Step 1. $`M`$ is connected.** Suppose that $`M=M'\oplus M''`$ with nonempty ground sets $`E'`$ and $`E''`$. Every circuit lies in $`E'`$ or in $`E''`$. Let $`D\subseteq E'`$ and $`R=\{i:C_i\subseteq E''\}`$. By (F4) every element of $`E''`$ lies in some $`C_i`$, so $`R\ne\varnothing`$ and there is $`e\in C_R`$. All $`C_i`$ that contain $`e`$ lie in $`E''`$. So $`|I(e)|=|I(e)\cap R|=1`$ and $`e\in C_{[g]}=D`$, a contradiction.

For $`e\in D`$ we have $`|I(e)|=1`$, and for $`e\notin D`$ we have $`|I(e)|\ge2`$ by (F4). Let $`P=\{i:C_i\cap D\ne\varnothing\}`$.

**Step 2. The contraction $`N=M/D`$.** Put $`A_i=C_i\setminus D`$. We claim that for every $`i\in P`$ the sets $`A_j`$ with $`j\ne i`$ form a cycle system of $`N`$. Let $`d\in C_i\cap D`$. The set $`D\setminus d`$ is independent. By (F3) the sets $`C_j\setminus(D\setminus d)`$ with $`j\in[g]`$ form a cycle system of $`M/(D\setminus d)`$. Since $`I(d)=\{i\}`$, (F2) shows that the $`A_j`$ with $`j\ne i`$ form a cycle system of $`M/(D\setminus d)\setminus d`$. This matroid is $`N`$, because $`d`$ is a loop in $`M/(D\setminus d)`$.

So $`N`$ has corank $`g-1\ge1`$. Every $`e\in E\setminus D`$ has $`|I(e)|\ge2`$ and lies in some $`A_j`$ with $`j\ne i`$. By (F4) $`N`$ has no coloops, so every connected component of $`N`$ has positive corank.

**Step 3. The last component.** Let $`i\in P`$, and apply (F6) to $`N`$ and the $`A_j`$ with $`j\ne i`$. Let $`B`$ be the last component and $`\rho`$ the last class. Let $`Y`$ be the unique union of the sets $`A_j\cap B`$ with $`j\in\rho`$. It is a dependent set of $`B`$. Let $`e\in Y`$. Only $`i`$ and elements of $`\rho`$ can belong to $`I(e)`$. As $`|I(e)\cap\rho|=1`$ and $`|I(e)|\ge2`$, we get $`I(e)=\{i,j\}`$ with $`j\in\rho`$. Hence
```math
\varnothing\ne Y\subseteq A_i\cap B,\qquad |I(e)|=2\text{ for all }e\in Y .
\tag{1}
```

**Step 4. The first component.** Fix $`i\in P`$ and apply (F6) as in Step 3. Let $`B_1`$ be the first component and $`\rho_1`$ the first class. Then $`A_j\subseteq B_1`$ is a circuit of $`N`$ for every $`j\in\rho_1`$, and $`|\rho_1|`$ is the corank of $`B_1`$. We claim that $`\rho_1\cap P\ne\varnothing`$.

Suppose not. Then $`C_j=A_j\subseteq B_1`$ for $`j\in\rho_1`$. By (F1) the corank of $`M|B_1`$ is at least $`|\rho_1|`$. So $`r_M(B_1)\le|B_1|-|\rho_1|=r_N(B_1)\le r_M(B_1)`$, and equality holds. As $`B_1`$ is a component of $`N`$,
```math
r(M)-r_M(D)=r_N(B_1)+r_N(E\setminus(D\cup B_1))=r_M(B_1)+r_M(E\setminus B_1)-r_M(D).
```
So $`r(M)=r_M(B_1)+r_M(E\setminus B_1)`$, where $`B_1`$ and $`E\setminus B_1\supseteq D`$ are nonempty. This contradicts Step 1.

**Step 5. An index $`v`$ with $`|I(e)|\le2`$ for all $`e\in C_v`$.** Let $`v\in\rho_1\cap P`$. Then $`A_v`$ is a circuit of $`N`$ and lies in $`B_1`$. Now apply Step 3 with $`v`$ in place of $`i`$. It gives an ordering of the same components and a set $`Y\subseteq A_v\cap B`$, where $`B`$ is the last component in the new ordering. The set $`Y`$ is dependent and is contained in the circuit $`A_v`$. So $`Y=A_v`$. By (1), every $`e\in A_v=C_v\setminus D`$ has $`I(e)=\{v,j\}`$ for some $`j\ne v`$.

**Step 6. $`C_{[g]\setminus v}`$ is a circuit.** Put $`X=C_{[g]\setminus v}`$. By Step 5
```math
X=(D\setminus C_v)\cup(C_v\setminus D).
```
Let $`d\in D\cap C_v`$. By (F2) the $`C_j`$ with $`j\ne v`$ form a circuit system of $`M\setminus d`$. So $`X`$ is dependent and contains a circuit $`K`$ of $`M\setminus d`$. The set $`D\setminus C_v`$ is a proper subset of $`D`$ and independent. So $`K\not\subseteq D`$. Then $`K\setminus D`$ is dependent in $`N`$, since each $`e\in K\setminus D`$ is spanned by $`K\setminus e`$ in $`M`$. It is contained in the circuit $`C_v\setminus D=A_v`$ of $`N`$. So $`K\setminus D=A_v`$.

By (F4) there is $`T\subseteq[g]\setminus v`$ with $`K=C_T`$. Every $`e\in A_v`$ lies in $`C_T`$ and has $`I(e)=\{v,j\}`$. So $`j\in T`$. We determine $`C_{T\cup v}`$. Let $`e\in C_{T\cup v}`$.

* If $`e\in C_v`$, then $`e\in D`$, because every $`e\in A_v`$ has both elements of $`I(e)`$ in $`T\cup v`$.
* If $`e\notin C_v`$, then $`|I(e)\cap T|=1`$ and $`e\in C_T=K`$. As $`K\setminus D\subseteq C_v`$, again $`e\in D`$.

So $`C_{T\cup v}\subseteq D`$. Suppose that $`K\ne X`$. Then there is $`x\in(D\setminus C_v)\setminus K`$, and $`I(x)=\{j\}`$ with $`j\ne v`$. Since $`x\notin C_T`$, we have $`j\notin T`$. So $`x\notin C_{T\cup v}`$, and $`C_{T\cup v}`$ is a proper subset of the circuit $`D`$. It is independent, a contradiction. Hence $`X=K`$ is a circuit.

**Step 7. End of the induction.** The matroid $`M\setminus d`$ of corank $`g-1`$ has the circuit system formed by the $`C_j`$ with $`j\ne v`$, and its total unique union $`X`$ is a circuit. By induction $`|I(e)\setminus v|\le2`$ for all $`e\ne d`$. This gives $`|I(e)|\le2`$ if $`e\notin C_v`$. If $`e\in C_v`$, then $`|I(e)|\le2`$ by Step 5 and because $`|I(e)|=1`$ on $`D`$. ∎

## 4. Proof of Theorem 2

A set $`S`$ with $`C_S=D`$ exists by (F4). To prove uniqueness we remove circuits as in [Lemma 6.4](https://arxiv.org/pdf/2609.13361#page=19) of the paper.

Start with $`R=[g]`$ and $`M'=M`$. The sets $`C_j`$ with $`j\in R`$ form a circuit system of $`M'`$, and $`D`$ is a circuit of $`M'`$. As long as $`C_R\cap E(M')\ne D`$, the dependent set $`C_R\cap E(M')`$ is not a proper subset of $`D`$. So it contains some $`e\notin D`$. Let $`I(e)\cap R=\{i\}`$. Replace $`M'`$ by $`M'\setminus e`$ and $`R`$ by $`R\setminus i`$. By (F2) we again have a circuit system, and $`D`$ is still a circuit. The corank drops in each step, so the process stops, and then $`C_R\cap E(M')=D`$.

An element $`e`$ that was deleted satisfies $`I(e)\cap R=\varnothing`$ for the final $`R`$. So $`C_R=D`$ in $`M`$ as well, and Theorem 1 gives
```math
|I(e)\cap R|\le2\quad\text{for all }e\in E.
\tag{2}
```
Let $`S\subseteq[g]`$ with $`C_S=D`$. Then $`S\subseteq R`$ throughout the process. Indeed, if $`S\subseteq R`$ before a step and the removed index $`i`$ belongs to $`S`$, then $`I(e)\cap S=\{i\}`$ and $`e\in C_S=D`$, a contradiction.

Suppose that $`U=R\setminus S`$ is nonempty, for the final $`R`$. Then $`C_U`$ is dependent, and there is $`e\in C_U`$. By (2), $`|I(e)\cap S|`$ is 0 or 1. If it is 0, then $`|I(e)\cap R|=1`$, so $`e\in C_R=D=C_S`$, a contradiction. If it is 1, then $`e\in C_S=D=C_R`$, but $`|I(e)\cap R|=2`$, a contradiction. So $`S=R`$. ∎

## 5. Proof of Theorem 3

By Theorem 1 and (F4), $`1\le|I(e)|\le2`$ for all $`e`$. So $`G`$ is a well-defined graph without loops. For nonempty $`S\subseteq[g]`$ the set $`C_S`$ consists of the edges of $`G`$ with exactly one end in $`S`$. In particular $`C_i`$ is the set of edges at $`i`$.

The circuits of $`M(G)^*`$ are the bonds of $`G`$, the minimal nonempty edge cuts. Every edge cut has the form $`C_S`$ with $`S\subseteq[g]`$ nonempty, and $`C_S`$ is dependent in $`M`$. So every bond contains a circuit of $`M`$. Conversely, a circuit of $`M`$ has the form $`C_S`$ by (F4), so it is a nonempty edge cut and contains a bond. If $`K`$ is a circuit of $`M`$, then it contains a bond, which contains a circuit of $`M`$, and all three are equal. In the same way every bond is a circuit of $`M`$. So $`M=M(G)^*`$. ∎
