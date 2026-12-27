# Transversals and small covers of an even Latin square

Let $L$ be a Latin square of positive even order $n$. View each entry as a triple consisting of its row, column and symbol. A **cover** is a set of entries meeting every row, column and symbol. A cover is **minimal** if no proper subset is a cover. A transversal is a cover of size $n$, so it meets each row, column and symbol exactly once.

Write $t$ for the number of transversals, $q$ for the number of covers of size $n+1$, and $q_{\min}$ for the number of those covers that are minimal.

**Theorem 1.** For every such $L$,

```math
t \equiv 2q \equiv 2q_{\min} \pmod 4 .
```

This is Conjecture 1 of Best, Marbach, Stones and Wanless, [Covers and partial transversals of Latin squares](https://d-nb.info/1165856212/34#page=26), [DOI](https://doi.org/10.1007/s10623-018-0499-9). Their [preprint](https://arxiv.org/pdf/1712.02460#page=28) states the equivalent congruence with $q_{\min}$. They already observed the second congruence in the display.

## Proof

Denote the three classes of labels in **any** order by $A,B,C$. Each pair of labels from different classes occurs together in exactly one entry.

### A simultaneous sieve

Fix $X\subseteq A$ and $Y\subseteq B$. For $z\in C$, let $a_z$ count the entries with labels in $X,Y$ and with third label $z$. Temporarily require only that all labels in $C$ are met, restricting the first two labels to $X,Y$. The numbers of choices of $n$ and $n+1$ entries, respectively, are

```math
P=\prod_{z\in C}a_z,\qquad
Q=\sum_{z\in C}\binom{a_z}{2}\prod_{w\in C\setminus\{z\}}a_w .
```

Indeed, in the second count exactly one label in $C$ occurs twice. Put $s=\sum_{z\in C}(a_z-1)$. The identity $2Q=Ps$ holds term by term without any division by an $a_z$.

If at least two $a_z$ are even, then $4\mid P$. If exactly one is even, then $P$ and $1-s$ are even. If all are odd, the product of any two of the differences $a_z-1$ is divisible by four. In that case $P\equiv 1+s\pmod 4$ and $s$ is even. Thus

```math
P-2Q=P(1-s)\equiv
\begin{cases}
1 &\text{if all }a_z\text{ are odd},
\\ 0 &\text{otherwise}
\end{cases}
\pmod 4 .
```

By inclusion–exclusion over the missing labels of $A$ and $B$, the contribution of $X,Y$ has sign $(-1)^{2n-|X|-|Y|}=(-1)^{|X|+|Y|}$. Call a pair $X,Y$ **admissible** if all the $a_z$ are odd. We obtain

```math
t-2q\equiv
\sum_{(X,Y)\ \mathrm{admissible}}(-1)^{|X|+|Y|}
\pmod 4 . \tag{1}
```

### The surviving terms

For an admissible pair, $|X||Y|=\sum_z a_z$ is even because $n$ is even. In particular the two sizes cannot both be odd. Complementing $X$ replaces each $a_z$ by $|Y|-a_z$, and complementing $Y$ replaces it by $|X|-a_z$.

When both sizes are even, either complement preserves admissibility and the sizes remain even. The two independent complements partition these pairs into sets of four, since neither class is empty. Their contribution vanishes modulo four.

Write $N_{A,B}$ for the number of admissible pairs with $|X|$ odd and $|Y|$ even. This number is even. Complementing $X$ is a fixed-point-free involution on these pairs.

We claim that $N_{A,B}=N_{A,C}$. To see this, fix an odd-sized $X\subseteq A$. Form the binary matrix $M_X$ with rows indexed by $C$ and columns by $B$. Its entry at $(z,b)$ is one exactly when the unique entry with labels $z,b$ has its $A$-label in $X$. Each row and column has $|X|$ ones. Over $\mathbb F_2$, admissibility is the system

```math
M_X y=\mathbf 1,
```

where $y$ is the indicator vector of $Y$. The all-ones vector solves this system by the row sums. Every solution has even weight by summing the equations and using the column sums and the evenness of $n$. There are exactly $2^{n-\mathrm{rank}(M_X)}$ solutions. Interchanging $B$ and $C$ transposes the matrix, preserving the same reasoning and the rank. Summing over odd-sized $X$ proves the claim.

We can therefore write $N_A$ for this common even number, and define $N_B,N_C$ in the same way. Exchanging the first two classes identifies the remaining terms of (1), with $|X|$ even and $|Y|$ odd, with the pairs counted by $N_B$. Applying (1) in all three choices of the two sieved classes gives

```math
t-2q\equiv -N_A-N_B\equiv -N_A-N_C\equiv -N_B-N_C\pmod 4 .
```

Consequently $N_A,N_B,N_C$ are congruent modulo four. Since each is even, every displayed sum is zero modulo four.

Finally a nonminimal cover of size $n+1$ contains a transversal. It cannot contain two distinct transversals, since they would share $n-1$ entries and the missing labels uniquely determine the last entry. Conversely a transversal and any one of the other $n^2-n$ entries give such a cover. Thus $q-q_{\min}=n(n-1)t$ is even, completing the proof.

## An extension to arrays with constant line parity

The argument uses only parity information about the lines once the sieve has been applied. This yields a higher-dimensional form.

**Theorem 2.** Let $d\ge 3$ and let $V_1,\ldots,V_d$ be classes of the same positive even size $n$. Take a finite set of distinguishable objects, each assigned one label from each class. Different objects may have the same label tuple. Suppose that whenever one leaves a single class free and fixes one label from every other class, the number of objects with those fixed labels has the same parity, independent of the choices and of the free class.

Let $t,q$ count sets of $n,n+1$ objects, respectively, meeting every label of every class. Then $t\equiv 2q\pmod 4$. If distinct objects have distinct label tuples, also $2q\equiv 2q_{\min}\pmod 4$, with minimality by inclusion.

**Proof.** First take $d=3$. The sieve up to and including (1) is unchanged. If the common line parity is even, complementing either subset preserves every $a_z$ modulo two. Both complements preserve the sign since $n$ is even. All terms cancel in groups of four.

If the common line parity is odd, the identity for the total becomes $\sum_z a_z\equiv |X||Y|\pmod 2$. The two complement formulas still hold modulo two. In $M_X$ put the parity of the number of objects at $z,b$ whose first label lies in $X$. The row and column sums are $|X|$ modulo two by the line hypothesis, and interchanging the last two classes still transposes $M_X$. This gives the same proof of the first congruence as for Theorem 1.

For $d\gt 3$ apply inclusion–exclusion on the missing labels in the first $d-3$ classes. For fixed allowed subsets $X_i\subseteq V_i$ in these classes, retain the objects with those labels allowed and keep their identities while projecting to their last three labels. Each projected line count is a sum of $\prod_{i=1}^{d-3}|X_i|$ original line counts. All projected lines therefore have the same parity. Apply the three-class result in each term of inclusion–exclusion to obtain the first congruence.

When label tuples are distinct, the uniqueness argument for a subcover of size $n$ still applies. If $m$ is the total number of objects, then $q-q_{\min}=(m-n)t$, which is even by the first congruence. This proves the last assertion.

In particular the theorem applies to the graph of a Latin hypercube of even order and input dimension at least two, since fixing all but one of its input and output labels determines the last label.

## Relation to the partial-transversal question

The congruence determines the parity of the number of small covers. If there is no transversal, it allows zero covers of size $n+1$. Thus this argument by itself does not settle the existence of a partial transversal of size $n-1$ in [the general problem](https://github.com/1337isnot1337/solved-conjectures/issues/2443).
