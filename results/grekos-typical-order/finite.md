# Checking the finite part of the gap construction

Use the labels and [choice of scales](gap.md#realizing-the-labels) of the gap construction. We prove that in $`F\cup T_J`$ we have uniqueness at every mark and no four terms avoiding $`b`$ sum to $`n`$. All equalities below are tested as formal identities. Indices in a sum can repeat.

## Before adding the prescribed elements of class $`c`$

First consider $`D\cup\{z\}\cup T_J`$. Uniqueness at each mark holds because $`O\cup T_J`$ already has it and the other elements are independent variables. Adding the mate pairs to form $`G\cup T_J`$ preserves uniqueness. Indeed, in an equality $`x+a=f+g`$ with $`x`$ a mark, occurrences of $`u_y,v_y`$ must match individually. Otherwise a whole mate pair is needed on each side to balance the coefficients of the free variables $`u_y`$ and $`n`$, which is impossible on the side with $`x`$. The independent $`t_i`$ also preserve uniqueness, giving it on $`R\cup T_J`$.

There is no four-term sum equal to $`n`$ avoiding $`b`$ in this set. Comparing the $`u_y`$ and $`n`$ coefficients forces exactly one whole mate pair. The remaining two terms must sum to $`b+y`$ without using $`b`$, contrary to uniqueness at $`b`$.

## Coefficients of the auxiliary variables

For each label, record just the coefficients of $`t_1,\ldots,t_\ell`$. They are zero on $`G\cup T_J`$, a positive unit vector on $`t_i`$, and a negative unit vector on $`k_i`$. On $`l_P`$ the coefficient vector is $`-w_P`$, where $`w_P`$ counts the auxiliary occurrences in $`H_P+Q_P`$. Its possible multisets of indices are as follows.

| Size | Multiset | What it determines |
| --- | --- | --- |
| 2 | $`i,j`$ distinct | The pair $`P`$ with no auxiliary member. These multisets are pairwise disjoint. |
| 3 | $`i,i,i`$ | The auxiliary member $`t_i`$ of $`P`$. Its other member has class $`r`$. |
| 4 | $`i,i,i+1,i+1`$ | The repeated pair $`t_i,t_i`$, since $`\ell\ge3`$. |
| 4 | $`i,j,k,k`$ all three indices distinct | The pair $`t_i,t_j`$ given by the odd multiplicities. |

We use three immediate facts.

1. A vector in the table cannot equal another plus one unit vector. A distinct pair does not fit in a constant triple, and a constant triple does not fit in either size-four form.
2. Two different size-two multisets have four distinct indices in their union, which is absent from the size-four rows.
3. If $`w_P=w_{P'}`$ then the pairs agree, except possibly for pairs $`t_i,f`$ and $`t_i,g`$ with $`f,g\in G`$ of class $`r`$.

The labels are distinct. The first independent choices and the mate pairs are distinguished by their formal variables. The new $`k_i,l_P`$ are distinguished by their negative coefficient vectors, except in the last case of fact 3, where equality gives $`f=g`$.

## No forbidden sum of four

Every $`k_i`$ is asymptotic to $`n`$, so two such terms cannot occur. With one $`k_i`$ and no $`l_P`$, coefficient balance requires $`t_i`$. The two remaining terms would have sum $`b+z`$ without $`b`$, impossible. With one $`l_P`$ and no other negative vector, we must fit $`w_P`$ into three terms.

* At size two, the two assigned elements must appear. The remaining term would equal $`H_P-b`$, contrary to uniqueness at $`b`$ since $`P`$ avoids $`b`$.
* At size three, the other three terms would all be $`t_i`$. Since $`l_P=n+b-f-3t_i`$ for $`P`$ consisting of $`t_i,f`$, this would give $`f=b`$, excluded.
* Size four cannot fit.

With two or more negative vectors, at least one of them from an $`l_P`$, there are at least three negative occurrences but at most two remaining terms. This proves the required omission.

## Uniqueness at the marks

Suppose $`x+a=f+g`$ with $`x\in C`$. Suppose neither $`f`$ nor $`g`$ is $`x`$. In particular there is no term to cancel.

If $`a\in R\cup T_J`$, its vector has no negative coefficient. The only new possibility for balancing the right side is $`k_i+t_i`$ with $`a`$ having zero vector. But $`k_i+t_i=n-b-z`$ is asymptotic to $`n`$ whereas $`x+a`$ is less than $`0.6n`$ for large $`X`$.

If $`a=k_i`$, one possibility is $`k_i`$ plus a term with zero vector, which cancels. The only other possibility is $`l_P+t_j`$ with $`w_P`$ consisting of the distinct indices $`i,j`$. Then

```math
x+k_i=l_P+t_j\quad\Longrightarrow\quad
x+H_P=2b+z.
```

The terms of $`P`$ must be small, since none can be of order $`X^2`$. The variable $`z`$ is independent of the other small entries, so one term must be $`z`$. The other $`f`$ satisfies $`x+f=2b`$. Uniqueness at $`b`$ forces $`x=f=b`$, contrary to the choice of $`P`$.

Finally let $`a=l_P`$. Consider the negative vectors on the right.

* With only one, it must be $`l_{P'}`$. The other term cannot be an auxiliary element by fact 1. For a term $`d`$ of zero vector, fact 3 leaves only $`P=(t_i,f')`$, $`P'=(t_i,g')`$ with $`f',g'`$ in class $`r`$, apart from cancellation. The equation becomes $`x+g'=f'+d`$ in $`R\cup T_J`$. Here $`f'\ne x`$ since no mark is in class $`r`$, and $`d\ne x`$ by assumption. This contradicts uniqueness.
* Two $`k`$ terms have sum asymptotic to $`2n`$, whereas $`x+l_P\le n+b+x`$. One $`k`$ and one $`l`$ are excluded by fact 1.
* Two $`l`$ terms force sizes two and two on the right and size four on the left. Fact 2 requires both right-hand terms to be the same $`l_{P'}`$. In the size-four case $`H_P`$ consists of two auxiliary elements, so the formal coefficient of $`n`$ in $`x+l_P`$ is one. The coefficient in $`2l_{P'}`$ is even, a contradiction.

This exhausts the pair equalities and completes the finite check.
