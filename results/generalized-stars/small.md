# A finite formula for all branching numbers in uniformities four and five

We use the [conditional support reduction](reduction.md). Let $`I=\{i:d_i>1\}`$ be nonempty and $`D_{ij}=d_i\cdots d_{j-1}`$. Here is a formula involving only products, minima and a maximum over a list bounded in length in terms of r. All its terms give lower bounds in general uniformity. We prove they suffice for $`r=4,5`$. The upper bound uses an [exact real arithmetic check](order.py).

## The formula

Choose $`2\le p\le r`$. For each integer $`p\le j\le r`$ choose a number $`k_j\in\{0,\ldots,p-1\}`$. Put
```math
 s_j=\begin{cases}
 1 & k_j=0,
 \\ j-p+k_j & k_j>0,
 \end{cases}
 \qquad C_j=D_{s_j,j}.
```
Use just the choices with every $`C_j>1`$. Define
```math
 q_u=\min\big(\{n\}\cup\{C_j:k_j\le u\}\big)
 \quad(0\le u\lt p),\qquad
 F_r(n,d)=\max_{p,(k_j)} n^{r-p}\prod_{u=0}^{p-1}q_u.
 \tag{1}
```
For p equal to r and $`k_r=0`$ there is always a term. In particular the answer saturates at order $`n^r`$ once $`D_{1r}\ge n`$.

**Theorem.** For fixed $`r\in\{4,5\}`$ and all positive integer degrees with I nonempty,
```math
 \mathop{\mathrm{ex}}(n,St_r(d_1,\ldots,d_{r-1}))\asymp_r F_r(n,d).
```

For example in uniformity four the following terms suffice, with $`(a,b,c)=(d_1,d_2,d_3)`$. Take the maximum of the rows that apply, capped by $`n^4`$.
```math
 \begin{array}{c|c}
 \text{condition}&\text{terms}\\ \hline
 a>1 & n^2a^2,\ n(abc)^3
 \\ b>1 & n(ab)^3,\ n^2(bc)^2
 \\ c>1 & (abc)^4,\ n^3 c
 \\ a,b>1 & n^2 a^2 b
 \end{array}
```
The last term comes from a pair of special classes. In particular the tests from individual branching levels alone do not give all the constraints.

## Proof of every lower bound

Distinguish p of the r coordinates. On these coordinates construct a relation in which specifying any u of them leaves at most $`q_u`$ possible values for any given further coordinate. The sequence $`q_0,\ldots,q_{p-1}`$ is nonincreasing. Fix a prime $`P\ge r`$. Write
```math
 L_u=\lfloor\log_P q_u\rfloor\quad(0\le u\lt p),\qquad L_p=0.
```
Use $`L_u-L_{u+1}`$ independent polynomials of degree at most u over the field of P elements for each u. Each coordinate receives the list of all evaluations at its own fixed point, with all p points distinct. The alphabet size is $`P^{L_0}\le n`$. Specifying u coordinates determines all polynomials of degree below u, giving at most $`P^{L_u}\le q_u`$ options at any other position. All polynomials are recovered from the full tuple. Thus we have
```math
 P^{\sum_{u=0}^{p-1}(u+1)(L_u-L_{u+1})}
 =P^{\sum_{u=0}^{p-1}L_u}
 \ge P^{-p}\prod_{u=0}^{p-1}q_u
```
tuples. Give each remaining coordinate all n choices independently.

In any order let j be the last position occupied by a distinguished coordinate. The first $`s_j`$ positions include at least $`k_j`$ distinguished coordinates, since for positive $`k_j`$ only $`p-k_j-1`$ positions lie strictly between $`s_j`$ and j. Thus the conditional support in position j is at most $`q_{k_j}\le C_j`$. Start the test at the first active index at or after $`s_j`$ and before j. Such an index exists because $`C_j>1`$. The conditioning only increases and the degree product stays the same. This is an obstructing relation. The reduction proves the lower bound.

## The ordering inequality

Let w be a nondecreasing supermodular function on subsets of r positions, zero at the empty set, of total at most one, with all increments at most H. Assume $`H\ge1/r`$. Take $`b_i\ge0`$ for $`i\in I`$ and zero otherwise, with sum at most H. The active set I remains fixed even if an active rate vanishes.

Use the choices of (1), deciding whether $`C_j>1`$ by whether $`[s_j,j)`$ meets I. The following are the charges corresponding to one choice.
```math
 v_u=\max\left(\{0\}\cup
 \left\{H-\sum_{i=s_j}^{j-1} b_i:k_j\le u\right\}\right).
```
Suppose that for every choice $`\sum_{u=0}^{p-1}v_u\ge1`$. Then for $`r=4,5`$ there is an order $`y_1,\ldots,y_r`$ such that with $`S_i=\{y_1,\ldots,y_i\}`$ we have
```math
 w(y_j\mid S_i)+\sum_{k=i}^{j-1} b_k\le H
 \qquad(i\in I,\ j>i).
 \tag{2}
```
Here $`w(y\mid S)=w(S+y)-w(S)`$. The [checker](order.py) proves this assertion.

## Applying the inequality

Let R be an obstructing relation. Suppose $`|R|>F_r(n,d)`$. Set $`\lambda=\log_n(n^r/|R|)`$. We have $`D_{1r}\lt n`$ by the term with p equal to r. Also $`\lambda>0`$ since a full relation cannot satisfy a test. Set $`H=1/\lambda`$ and use a uniform sample X from R. Write $`\mathcal H`$ for entropy in natural units. Put
```math
 w(S)=\frac{|S|-\mathcal H(X_S)/\log n}{\lambda},
 \qquad b_i=\frac{\log_n d_i}{\lambda}.
```
The entropy inequalities make w supermodular and its increments lie between zero and H since the alphabets have size at most n. Its total is one. We have $`H\ge1/r`$ and $`\sum b_i\lt H`$. For every choice,
```math
 \sum_{u=0}^{p-1}v_u
 =\frac{1}{\lambda}\log_n\left(\frac{n^p}{\prod_u q_u}\right)>1 .
```
Increase all active rates by a sufficiently small positive amount. The hypotheses still hold by continuity and finiteness. Thus (2) gives an order in which for every tested interval the conditional entropy of the final coordinate given the prefix is strictly above $`\log D_{ij}`$. This is impossible by the bound on conditional support for at least one test in this order. Hence $`|R|\le F_r(n,d)`$, which proves the theorem by the reduction.

## Computer-assisted step

The script chooses each nonempty I and asks for a counterexample to (2) in quantifier-free linear real arithmetic.

* Use a variable for each subset, one for H and one for each active rate. Impose the elementary supermodularity squares. Nonnegative singletons and the bound H on full increments then impose both increment bounds everywhere.
* For each i in I the choice $`p=i+1`$ with all ranks zero gives $`(i+1)(H-\sum_{k=1}^i b_k)\ge1`$. The choice $`p=r`$, $`k_r=i`$ gives $`(r-i)(H-\sum_{k=i}^{r-1}b_k)\ge1`$. Add these explicitly. Enumerate all choices in both uniformities, forming the maxima by exact comparisons.
* Relabel successive points by greatest increment over those already labelled, breaking ties by greatest increment over their full complement. Any weight can be labelled this way. Within a run with no intervening active split, permuting the points does not change the requirements. Indeed every active prefix contains that run in full or misses it, and the rate sums for endpoints in the run are identical.
* For each remaining permutation impose a strict violation of some inequality in (2). The [source and audit notes](sources.md) give the exact commands and counts. Unsatisfiability is the required assertion about real variables. The checks do not sample degree values.

## Simplifying the formula in uniformity four

Products $`D_{1r}\ge n`$ are covered by the prefix term at the last active index. Otherwise every product is below n. For any r a choice with $`k_r>0`$ is bounded by
```math
 n^{s_r}D_{s_r,r}^{r-s_r}
 \le n^i D_{i,r}^{r-i},
```
where i is the first active index at or after $`s_r`$. This follows by using just the constraint at r. Similarly $`k_p=0`$ gives at most the prefix term for the last active index before p. If $`k_r=0`$ and $`p\ge r-1`$ the term is at most $`n^{r-p} D_{1r}^p`$, bounded by the suffix term for the first active index.

In four this leaves $`p=2`$, $`k_2=1`$, $`k_4=0`$, which requires $`a>1`$. For $`k_3=0`$ we obtain $`n^2a^2b`$, already covered if $`b=1`$. For $`k_3=1`$ we have $`b>1`$ and obtain $`n^2abc\min\{a,b\}`$. When $`c=1`$ this is at most $`n^2 a^2 b`$, and otherwise it is bounded by the geometric mean of $`n^3 c`$ and $`n(abc)^3`$. This proves the short list since all its entries occur in (1).
