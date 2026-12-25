# An independent vertex cover in the strong edge coloring argument

**Research note, 25 December 2026.** OpenAI Codex and Cinna Davis. No claim of priority or formal verification.

* https://www.erdosproblems.com/149
* https://github.com/1337isnot1337/solved-conjectures/issues/339
* https://www.proofatlas.ai/open-problems/#problem-erdos-nesetril-strong-edge-coloring-conjecture

## Statement

In a finite simple graph $`G`$ of maximum degree at most $`d\ge1`$, two edges conflict if they meet or an edge of $`G`$ joins their endpoints. Let $`S`$ be a set of edges, called red. Suppose $`U`$ is independent in $`G`$ and meets every red edge. Edges entirely outside $`U`$ are allowed, and they count when testing conflicts.

**Theorem.**

1. If $`S`$ is a strong clique, meaning that every two distinct red edges conflict, then $`|S|\le d^2`$.
2. Suppose $`S`$ is partitioned into induced matchings of size at most $`2d`$, with every two red edges in different classes in conflict. Then $`|S|\le d^2+d`$.

Both bounds are sharp. In part 2, the class size condition is automatic if there are at least two classes. For any class, choose one red edge in a different class. The union of the two endpoint neighborhoods of this edge has at most $`2d`$ vertices and meets every edge of the chosen class. The same argument works if all red edges conflict with a fixed edge outside $`S`$.

The second case applies to the main set in an admissible pair of Cheng and Wang whenever it has such a cover. The result concerns local conflict sets. It does not itself supply a strong edge coloring.

## Proof

Assume $`S\ne\varnothing`$. Put $`W=V(G)\setminus U`$. For $`z\in W`$ let $`R_z`$ be its red neighbors, $`N_z=N_G(z)\cap U`$ all its host neighbors in $`U`$, and $`r_z=|R_z|`$. Choose $`w\in W`$ maximizing $`r_w`$. Write
```math
a=r_w,\quad c=|N_w|,\quad T=N_G(w)\cap W,\quad
 b_z=|N_w\cap N_z|.
```
In particular $`1\le a\le c\le d`$ and $`|T|\le d-c`$. For $`z\in W\setminus(T\cup\{w\})`$ set $`e_z=(r_z-b_z)_+`$. Counting host incidences from $`N_w`$ gives $`\sum_{z\in W} b_z\le cd`$. Each red edge has exactly one endpoint in $`W`$. Thus
```math
\begin{aligned}
|S|=\sum_{z\in W}r_z
 &\le cd+(d-c)a-(c-a)+\sum_z e_z
\\ &\le d^2-(d-a)+\sum_z e_z .
\end{aligned} \tag{1}
```
Here and below sums of $`e_z`$ use only the indicated nonneighbors of $`w`$. At $`w`$ itself the difference $`r_w-b_w`$ is $`a-c`$. For the second inequality the difference between the two constant bounds is $`(d-c)(d-a-1)`$, which is nonnegative also when $`a=d`$ since then $`c=d`$.

If $`e_z>0`$, form
```math
 A_z=R_w\setminus N_z,\qquad B_z=R_z\setminus N_w .
```
Then $`|B_z|\ge e_z`$ and $`|A_z|\ge a-r_z+e_z\ge e_z`$. For every $`x\in A_z`$ and $`y\in B_z`$, the red edges $`wx,zy`$ are disjoint and nonconflicting. Indeed $`wz,xz,wy`$ are absent by definition, and $`xy`$ is absent by independence of $`U`$. This rules out $`e_z>0`$ for a strong clique and proves part 1.

For part 2, fix $`x\in A_z`$. All the edges $`zy`$ for $`y\in B_z`$ have to be in the class of $`wx`$. Since they share $`z`$, there is at most one. Interchanging the roles shows $`|A_z|=|B_z|=1`$. Hence
```math
 e_z=1,\qquad r_z=a,\qquad |R_w\cap N_z|=a-1 .
```
If $`a\ge2`$, each such $`z`$ therefore uses $`a-1`$ incidences at the $`a`$ vertices of $`R_w`$, each of which has at most $`d-1`$ neighbors besides $`w`$. Consequently
```math
 \sum_z e_z\le\frac{a(d-1)}{a-1}
 =d+\frac{d-a}{a-1}\le d+(d-a).
```
For $`a=1`$ each exception contributes a distinct red edge in the class of the unique red edge at $`w`$, so there are at most $`2d-1=d+(d-a)`$ exceptions. Substituting in (1) proves part 2.

For equality in part 1 take all edges of $`K_{d,d}`$. For equality in part 2 give each side of $`K_{d+1,d+1}`$ the labels $`1,\ldots,d+1`$ and delete the perfect matching of equal labels. Take all remaining edges. For each unordered pair of distinct labels $`i,j`$ put the two ordered edges $`(i,j),(j,i)`$ together. These form induced matchings, and two disjoint edges miss both cross edges precisely when their ordered labels are reversed. There are $`d(d+1)`$ edges.

## Allowing edges inside the cover

There is also a quantitative form. Allow arbitrary host edges inside $`U`$, and take $`S`$ to consist only of red edges crossing from $`U`$ to $`W`$. Keep the hypotheses on the partition in part 2. Let $`m`$ be the number of host edges inside $`U`$. With $`a`$ as in the proof, put
```math
 p=|S|/d^2,\qquad \alpha=a/d,\qquad s=m/d^2 .
```
For $`p>0`$ we have
```math
 p\le1+\sqrt{ps/\alpha}+\frac{p}{\alpha d},
 \qquad p(p-2/d)\le3\alpha p+2s . \tag{2}
```

For the first bound retain (1). For every $`z`$ with $`e_z>0`$ write $`j_z=|A_z|`$ and let $`m_z`$ count host edges between $`A_z`$ and $`B_z`$. For each $`y\in B_z`$, all but at most one of the $`j_z`$ possible edges to $`A_z`$ must be present. Otherwise two incident red edges at $`w`$ would belong to the class of $`zy`$. Hence $`m_z\ge e_z(j_z-1)`$. Also
```math
 \frac{e_z}{j_z}\le\frac{r_z-b_z}{a-b_z}\le\frac{r_z}{a}.
```
It follows that
```math
 e_z=e_z(1-1/j_z)+e_z/j_z
 \le \sqrt{(r_z/a)m_z}+r_z/a .
```
Each host edge counted by some $`m_z`$ runs from $`N_w`$ to $`U\setminus N_w`$. Its endpoint outside $`N_w`$ must be a red neighbor of $`z`$, giving at most $`d`$ choices of $`z`$. Thus $`\sum_z m_z\le dm`$. Cauchy–Schwarz gives $`\sum_z e_z\le\sqrt{|S|dm/a}+|S|/a`$, proving the first bound.

For the second bound count ordered conflicting pairs of distinct red edges. There are at least $`|S|(|S|-2d)`$ of these. Every pair has adjacent endpoints, even when the red edges meet. Write $`r_v`$ for the red degree on either side. Each oriented host edge $`uv`$ accounts for at most $`r_ur_v`$ pairs. Edges inside $`U`$ contribute at most $`2md^2`$. For edges directed from $`U`$ to $`W`$ bound $`r_v\le a`$ and sum first over the at most $`d`$ neighbors of $`u`$. This gives at most $`ad|S|`$, and the reverse direction gives the same bound. For edges inside $`W`$ the bound $`ad|S|`$ applies once more, counting both orientations together. Division by $`d^4`$ proves (2).

**Example for the transfer method.** Suppose $`d\ge750`$ and a red family as in part 2, without the cover assumption, has at least $`1.14d^2`$ edges. For each red edge $`uv`$ put $`U=N_G(u)\cup N_G(v)`$. Then $`G[U]`$ has at least $`0.005d^2`$ edges. Otherwise all but at most $`2d`$ red edges meet $`U`$, so after restricting to the crossing edges we have $`p\ge1.14-2/d-s>1.132`$. The second inequality in (2) gives
```math
 p/\alpha\le3/(1-2/(dp)-2s/p^2)<3.04 .
```
The first then gives $`p<1+\sqrt{3.04\cdot0.005}+3.04/750<1.132`$, a contradiction. At initial mass at least $`1.20`$ the internal edge bound improves to $`0.0105d^2`$ by the same calculation with $`p>1.186`$ and $`p/\alpha<3.06`$.

## Context

The classical bipartite strong clique bound of Faudree, Gyárfás, Schelp and Tuza is recorded in Wouter Cames van Batenburg, Ross J. Kang and François Pirot, *Strong cliques and forbidden cycles*, Theorem 5. Their Theorem 6(ii) gives the same bound for hosts without a five-cycle. Our hypothesis is on one side of the particular edge family, and permits host edges outside it. The matching-class assumption is motivated by the exchange argument of Cheng and Wang.

* https://arxiv.org/pdf/1903.06087
* https://arxiv.org/html/2612.29989v1

The proof above is elementary and independent of numerical certificates. The literature check was targeted and does not establish novelty. OpenAI Codex derived this argument and prepared the note for Cinna Davis. If citing it, please credit the related work and cite https://itsdavis.com/ and the specific repository record used from https://github.com/1337isnot1337/solved-conjectures
