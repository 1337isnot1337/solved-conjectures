# Making a gap after one deletion

Use $`O,T,C,b,q,c,M,N`$ from the [construction](lower.md). Thus $`O`$ is finite and represents all classes, $`T`$ is rich in class $`c`$, and $`O,T`$ are disjoint. The marks $`C\subseteq O`$ have uniqueness in $`O\cup T`$. The mark $`b`$ is alone in its class. No mark has class $`c`$ or $`r=(b+c)/2`$. All congruences in this step are modulo $`q`$, a power of a prime greater than three.

We will build a finite $`F\supseteq O`$ and thin $`T`$ to a rich $`T'`$. The set $`B=F\cup T'`$ will retain uniqueness at the marks and coverage of all $`g\ge N`$ by three terms, while missing an arbitrarily large $`n\equiv b+3c`$ as a sum of four terms avoiding $`b`$.

## Why replacements are needed

A four-term representation of $`n`$ avoiding $`b`$ must use at least two elements outside class $`c`$ if $`b`$ remains alone in its class. For a pair of such elements with sum $`H\equiv b+c`$, the [thinning lemma](pairs.md#thinning-lemma) removes the pair sum $`n-H`$ from the tail. This could cost the three-term representation of

```math
g=p+n-H,\qquad p\in O.
```

For $`p\ne b`$ we add a second representative of its class. For $`p=b`$ this would defeat the residue restriction. Instead, we will represent $`b+n-H`$ using two auxiliary elements in class $`r`$ and a prescribed third element in class $`c`$. The new auxiliary elements themselves create more pairs to handle. We give a finite assignment that closes this process.

## The finite set

The number of labels below can be bounded before choosing the two cutoffs of the thinning lemma, as shown at the end of this section. Choose those cutoffs $`L,J`$ with $`L\gt 2\max(O\cup\{M,N\})`$ and $`J\gt L`$. All new labels will exceed $`J`$. Write $`T_J=T\cap[0,J]`$.

**Second representatives.** For each $`p\in O\setminus\{b\}`$ introduce a label $`s_p\equiv p`$. Let

```math
D=O\cup\{s_p:p\in O\setminus\{b\}\}.
```

Introduce one more label $`z\equiv 2c-r`$. Its class is different from $`b,c,r`$ because $`b\not\equiv c`$ and two and three are units.

**Pairs with prescribed sums.** For each $`y\in D\setminus\{b\}`$ outside class $`c`$, introduce two labels $`u_y,v_y`$ with

```math
u_y+v_y=n-b-y.
```

Choose both classes outside $`\{b,c,r\}`$ with sum $`3c-y`$. This is possible since more than half of the classes remain. Call the two labels mates. Set

```math
G=D\cup\{z\}\cup\{u_y,v_y:y\text{ as above}\}.
```

For each such $`y`$, the three numbers $`n-y,n-u_y,n-v_y`$ now have three-term representations, each using $`b`$.

**Auxiliary elements in class $`r`$.** Introduce $`t_1,\ldots,t_\ell`$ in this class and set $`R=G\cup\{t_1,\ldots,t_\ell\}`$. Take $`\ell\ge3`$ large enough to give two private indices to every unordered pair with repetition from $`G`$, for example $`\ell=|G|(|G|+1)+3`$. Add

```math
k_i=n-b-z-t_i\qquad(1\le i\le\ell).
```

These are in class $`c`$. They provide three-term representations of $`n-z`$ and each $`n-t_i`$ using $`b`$. Thus for every $`y\in R\setminus\{b\}`$ outside class $`c`$ we have $`n-y\in3(R\cup\{k_i\})`$.

**The remaining replacements.** For each unordered pair $`P`$ with repetition from $`R\setminus\{b\}`$, let $`H_P`$ be its sum. Use just those pairs satisfying

```math
H_P\equiv b+c,\qquad H_P\lt n,\qquad P\text{ is not a pair of mates}.
```

Neither member of such a pair is in class $`c`$. Assign a sum $`Q_P`$ of two auxiliary elements as follows.

| Pair $`P`$ | Assignment $`Q_P`$ |
| --- | --- |
| No $`t_i`$ | Two distinct $`t_i`$ with indices private to this pair among the pairs in this row |
| $`t_i,f`$ with $`f\in G`$ | $`2t_i`$ |
| $`t_i,t_i`$ | $`2t_{i+1}`$, reading indices cyclically |
| $`t_i,t_j`$ with $`i\ne j`$ | $`2t_k`$ for any one fixed $`k\notin\{i,j\}`$ for this pair |

For each of the indicated pairs add

```math
l_P=n+b-H_P-Q_P\equiv c.
```

This ensures $`b+n-H_P=l_P+Q_P`$. Take $`F`$ to consist of $`R`$, the $`k_i`$ and the $`l_P`$. The labels added after $`R`$ have class $`c`$, so no new eligible pair arises. All cardinalities are bounded in terms of $`|O|`$, independent of the cutoffs. For example $`|G|\le6|O|+1`$ and $`|F|\le |R|+\ell+|R|(|R|+1)/2`$. This justifies choosing the cutoffs first.

## Realizing the labels

Treat $`s_p,z,t_i,n,u_y`$ as separate formal variables. Other new labels are the indicated integer affine expressions, while elements of $`O\cup T_J`$ are ordinary fixed integers. We now ensure every equality used in a test below or in the [finite verification](finite.md) must hold as an identity in these variables.

Use a real parameter $`X`$ tending to infinity. Choose the values of $`s_p,z,t_i`$ in their classes within bounded distance of distinct multiples $`\alpha X`$, with the finitely many multipliers in $`(1,2)`$ linearly independent over the rationals. Choose $`n`$ within bounded distance of $`X^2`$ in its class. Choose $`u_y`$ in its class within bounded distance of $`\lambda_y X^2`$, with $`0.45\lt\lambda_y\lt0.49`$ and the $`\lambda_y`$ together with $`1`$ linearly independent over the rationals. The prescribed sums determine $`v_y`$. Finite choices with these independence properties exist by avoiding finitely many successive rational spans. Rounding in a fixed class costs at most $`q`$.

Every nonconstant affine expression with fixed integer coefficients then has a nonzero leading term of order $`X^2`$ or $`X`$. There are only finitely many comparisons, including all prospective pairs before imposing $`H_P\lt n`$. Thus for sufficiently large $`X`$ all equalities in question are formal identities, including equality of their constant terms.

In particular, unless the pair consists of mates, $`n-H_P`$ has nonzero coefficient at scale $`X^2`$. Indeed only two terms from the same pair $`u_y,v_y`$, one of each, can cancel the coefficient of $`n`$ and every $`u_y`$. Thus every included $`l_P`$ is positive of order $`X^2`$, and tends to infinity faster than the second representatives. The $`k_i`$ are asymptotic to $`n`$. All new elements exceed $`J`$.

## Restoring coverage

The [finite verification](finite.md) shows that $`F\cup T_J`$ has uniqueness at all marks and no forbidden sum of four. Only $`b`$ has class $`b`$. Apply the thinning lemma to obtain $`T'`$. This gives the desired uniqueness and omission, preserving $`T`$ through $`L`$.

For $`N\le g\le L`$, original representations persist. If $`g\gt L`$, choose $`p\in O`$ with $`g-p\equiv2c`$. We have $`g-p\gt L/2`$. If this is a pair sum in $`T'`$ we are done. If it equals $`x+f`$ for a mark $`x`$ and $`f\in F`$, then $`g=p+x+f`$. The only remaining possibility is

```math
g-p=n-H_P
```

for a pair $`P`$ from $`F\setminus\{b\}`$ summing to class $`b+c`$. Neither term can be in class $`c`$, so both belong to $`R`$. If they are mates then $`g=p+b+y`$. Otherwise $`P`$ is among the pairs given an $`l_P`$.

When $`p=b`$ use $`l_P+Q_P`$. For $`p\ne b`$, try $`s_p`$ in place of $`p`$. Since $`n-H_P`$ has positive leading term of order $`X^2`$, the sum $`g-s_p`$ is still greater than $`L/2`$ in class $`2c`$. Again a pair from $`T'`$ or an equality $`g-s_p=x+f`$ suffices. The last case gives a second pair $`P'`$ from $`R\setminus\{b\}`$ with

```math
H_{P'}=H_P-p+s_p.
```

At scale $`X^2`$ the occurrences of $`u_y,v_y`$ in these two pairs agree individually. Indeed equality of the $`u_y`$ coefficients forces the two multiplicity changes within each mate pair to be equal. Equality of the $`n`$ coefficients then forces any gain of a whole mate pair to be balanced by a loss of a whole mate pair. That would make $`P`$ itself a pair of mates, which was excluded.

After canceling the matching terms, independence of $`s_p`$ forces $`P'`$ to contain $`s_p`$. Its other term $`y`$ equals $`H_P-p`$. It is different from $`b`$ and outside class $`c`$ since the sum of the pair is in class $`b+c`$. Therefore $`g=n-y`$ has the three-term representation prepared above. This covers all cases and proves the gap construction.
