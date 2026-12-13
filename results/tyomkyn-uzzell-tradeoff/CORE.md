# Conditioning the profile bound

This note records the common estimates for [Question 5.3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i3p9/pdf#page=22) of Tyomkyn and Uzzell. The question is [3.14 in the preprint](https://arxiv.org/pdf/1409.8665v1#page=11). The exact minimum remains the target of [issue 1659](https://github.com/1337isnot1337/solved-conjectures/issues/1659).

An $`n`$-vertex graph $`G`$ is $`(r+1)`$-saturated if it is maximal subject to having no clique of order $`r+1`$. Two distinct vertices are twins if they have equal open neighborhoods. Call a vertex **single** if it has no twin. Let

```math
 D=t_r(n)-e(G),\qquad s=s(G)=\#\{\text{single vertices}\},\qquad T=n-s,
```

where $`t_r(n)`$ counts the edges of the balanced complete $`r`$-partite graph. Thus a twin class of size three contributes three to $`T`$. Let $`T_r(n,c)`$ be the minimum of $`T`$ for such graphs subject to $`D\le cn\log_2 n`$. The parameters $`r\ge2`$ and $`c\ge0`$ are fixed and we consider large orders.

## Accounting for the core

We use [Sections 1–2 of the threshold proof](https://github.com/1337isnot1337/solved-conjectures/blob/f88295be75745c75d8817dff9e40e5f7991a7632/research/tyomkyn-uzzell-twins/PROOF.md). The input from [Popielarz, Sahasrabudhe and Snyder](https://arxiv.org/pdf/1608.04675v3#page=2) gives a complete $`r`$-partite induced core with parts $`U_i`$. Let $`u_i=|U_i|`$ and let $`Z`$ be the rest of the graph. In the range $`c\le1`$ we have

```math
 |Z|=O_r(n^{1-1/r}\log n),\qquad
 u_i=n/r+o(n/\log n).
```

Choose a uniform vertex in each $`U_i`$. Its profile $`P_i`$ is the set of its neighbors in $`Z`$. For $`z\in Z`$ write

```math
       L_z=r-1-\sum_i\Pr(z\in P_i).
```

Every $`z`$ misses an entire core part, so these costs are nonnegative. Inequality (3) of the threshold proof says $`D\ge(\min_i u_i)\sum_z L_z-o(n)`$. Hence $`\sum_z L_z=O_r(\log n)`$ and

```math
       rD/n\ge\sum_{z\in Z}L_z-o(1).                   \tag{1}
```

Let $`a_i`$ be the fraction of vertices of $`U_i`$ that are single in $`G`$. Then $`\sum_i a_i=rs/n+o(1/\log n)`$. The profiles of these single vertices are all distinct within the part.

## Arbitrary classes of vertices

Fix $`E\subseteq Z`$ and put $`Y=Z\setminus E`$. Partition each $`U_i`$ into any nonempty classes, each with a fixed neighborhood in $`E`$. Further splitting is allowed, for example by whether the vertex is single. Choose one class from each part. Until we average over classes let all distributions be uniform on the chosen class, writing $`P'_i`$ for its random profile restricted to $`Y`$. Write $`Y_i`$ for the union of its profiles.

We say the class sees a set if some profile contains that set. A clique of size $`j`$ in $`Y`$ can be seen by at most $`r-j`$ classes, since the chosen classes are from different core parts. Write $`\mathcal H_i`$ for the family of inclusion-minimal unseen cliques in $`Y_i`$ of size at most $`r`$. Its edges have at least two vertices.

**Claim.** Each set $`Y_i\setminus P'_i`$ is an inclusion-minimal cover of $`\mathcal H_i`$.

Indeed it meets every unseen clique. For any missed $`y\in Y_i`$ at a vertex $`v`$ in this class, choose a common $`(r-1)`$-clique of $`y,v`$ using saturation. Form $`Q`$ from $`y`$ and all members of that witness lying in $`Y`$. Every vertex of this class sees all witness vertices outside $`Y`$. Those in $`E`$ are fixed and those in the core are in different parts from $`v`$. Therefore $`Q`$ is unseen by the class. It meets the missed set only at $`y`$. Shrinking $`Q`$ to a minimal unseen clique proves the claim.

## Cost and entropy

For this tuple of classes put

```math
 b_z=r-1-|\{i:z\in Y_i\}|,\quad B=\sum_{z\in Y}b_z,\quad
 D_i=\mathbb E\,|Y_i\setminus P'_i|.
```

The cost on $`Y`$ for this tuple is $`B+\sum_iD_i`$. Its expectation, choosing classes independently in proportion to size, is $`\sum_{z\in Y}L_z`$. Put

```math
 W(\mathcal H;q)=\sum_C q^{|C|},
```

with the sum over inclusion-minimal covers. Write $`H_b`$ for entropy with base $`b>1`$. Concavity of the logarithm gives

```math
        D_i\ge H_b(P'_i)-\log_b W(\mathcal H_i;1/b).       \tag{2}
```

Indeed apply it to $`b^{-|C|}/p_C`$ for a random cover of law $`p_C`$. The [simultaneous cover lemma](https://github.com/1337isnot1337/solved-conjectures/blob/f88295be75745c75d8817dff9e40e5f7991a7632/research/tyomkyn-uzzell-twins/COVERS.md) gives $`\prod_i W(\mathcal H_i;1/b)\le b^B`$ at $`b=2,\sqrt 6,r-1`$ for $`r=2,3,\ge4`$, respectively. Thus

```math
           B+\sum_iD_i\ge\sum_i H_b(P'_i).                \tag{3}
```

In particular the inequality is valid after **any** fixed coordinates have been removed, provided that the classes are chosen as above. All witnesses used in proving the claim still come from the original graph.
