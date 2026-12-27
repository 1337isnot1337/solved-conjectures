# Translated triples in the pairwise-sums problem

OpenAI Codex and Cinna Davis · 27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/1364>

For a set $`B\subseteq[1,n]`$ of integers define, for two integer shifts $a,b$,
```math
 \begin{aligned}
 P&=\{x:x,x+a,x+b\in B\},
 \\ C&=\{u:u+a,u+b,u+a+b\in B\},
 \\ G&=P\cap C .
 \end{aligned}
```
Write $`p(a,b)=|P|`$, $`g(a,b)=|G|`$ and $`m=|B|`$. Thus $P$ records translated triples and $G$ records completed squares.

In [Koch's argument, Section 6](https://zenodo.org/records/24543678/files/Erdos_866.pdf), the completed square bases have distinct sums on disjoint pairs, which gives $`g(a,b)=O(\sqrt n)`$ when the shifts are suitable. The [subsequent refinement](https://doi.org/10.5281/zenodo.25128830) controls overlaps of several translates of these differences. Here we can use one endpoint in $P$ instead of requiring both endpoints in $G$.

## A packing inequality

Fix a finite set $F$ of integers. Suppose that there are no five distinct integer roots
```math
 u,\quad u+2a,\quad u+2b,\quad u+2h,\quad u+2t
```
with $`u\in B`$, $`a,b,h,t\notin F`$ and all ten pairwise averages in $B$. If $a,b$ are distinct and outside $`F\cup\{0\}`$, then
```math
 p(a,b) g(a,b)\le (3|F|+11)n. \tag{1}
```

**Proof.** A more general identity will be useful. For distinct nonzero $a,b$, $`u\in C`$ and $`x,y\in P`$, the five roots
```math
 u,\quad u+2a,\quad u+2b,\quad 2x-u,\quad 2y-u
```
have all their pairwise averages in $B$ if and only if $`x+y-u\in B`$. Indeed the first three give the triple at $u$ in the definition of $C$, and their averages with each of the last two give the two translates in $P$. The remaining average is $`x+y-u`$. The roots are distinct exactly when $`x-u,y-u`$ are different from each other and outside $`\{0,a,b\}`$.

Count pairs $`(u,x)\in G\times P`$ by $`h=x-u`$. Discard $`h\in F\cup\{0,a,b\}`$ at a cost of at most $`(|F|+3)n`$ pairs. For any remaining $h$ that occurs, fix one such $u$. For every $`y\in P`$ with $`y+h\in B`$, the identity applies, so
```math
 y-u\in F\cup\{0,a,b,h\}.
```
In particular every other first coordinate in this difference class is such a $y$, since $`G\subseteq P\subseteq B`$. Hence each class has at most $`|F|+4`$ elements. There are fewer than $`2n`$ classes. This proves (1).

For $`F=\varnothing`$ the argument also shows that if $`a+b\ne0`$, any $`h\notin\{0,\pm a,\pm b\}`$ has at most one representation. For two distinct first coordinates $u,v$, both $`u-v`$ and $`v-u`$ would have to belong to $`\{a,b,h\}`$.

## The missing lower bound

Summing (1), and bounding the exceptional $`O_F(n)`$ pairs of shifts by $`n^2`$ each, gives
```math
 Q(B)=\sum_{a,b} p(a,b) g(a,b)\ll_F n^3. \tag{2}
```
Only $`|a|,|b|\lt n`$ contribute. The quantity $`Q(B)`$ counts $`(u,a,b,h)`$ with all seven labels
```math
 u,\quad u+a,\quad u+b,\quad u+a+b,\quad
 u+h,\quad u+a+h,\quad u+b+h
```
in $B$. It counts the vertices of a three-dimensional cube except the last one, allowing arbitrary coincidences in this count.

An attractive estimate would be
```math
 Q(B)\gg m^7/n^3 . \tag{3}
```
This estimate is **unproved here**. Ordinary Cauchy–Schwarz gives
```math
 Q(B)\ge \sum_{a,b}g(a,b)^2
 \gg \frac{1}{n^2}\left(\sum_{a,b}g(a,b)\right)^2
 \gg m^8/n^4 ,
```
since $`\sum g`$ is the additive energy of $B$, at least $`m^4/(2n)`$. This recovers the existing exponent. One cannot simply multiply the separate means of $p$ and $g$.

## Implication for more roots

If (3) held, (2) would give $`m\ll_F n^{6/7}`$. The same improvement would propagate. Let $`r\ge5`$ be fixed and assume $`A\subseteq[1,n]`$ has no $r$ distinct integer roots whose pairwise averages belong to $A$. Choose $`r-5`$ distinct positive shifts successively. At each step replace the current set $S$ by $`S\cap(S-w)`$ for the new shift $w$. When $`|S|\ge 4r+2`$, one can retain at least $`|S|^2/(4n)`$ elements, by counting positive differences and discarding the at most $`r|S|`$ pairs using earlier shifts. Let $B$ be the final set and $F$ the chosen shifts. Every $`x\in B`$ satisfies $`x+\sum_{w\in J}w\in A`$ for every $`J\subseteq F`$.

If the five roots of the packing inequality existed in $B$, adjoin the roots $`u+2w`$ for $`w\in F`$. They are distinct from one another and the five roots. A new pair uses $`u+w+w'`$, and a mixed pair uses a label of $B$ shifted by $w$, including $`u+w`$ since $`u\in B`$. This contradicts the assumption on $A$. Thus (2) applies. Iterating the retention inequality backwards from $`m\ll_F n^{6/7}`$ would give
```math
 |A|\ll_r n^{1-1/(7\cdot2^{r-5})}.
```
If the process stops for lack of elements the bound follows already at that stage.

For the positive convention, partition the label interval into $`[2^j,2^{j+1}-1]`$. On a single part any root is positive, since it is the sum of two of the labels minus a third. Translate a part when applying the integer bound and then translate all the roots back by the same amount. Summing the resulting geometric series preserves the exponent. The [existing threshold comparison](https://github.com/1337isnot1337/solved-conjectures/blob/89d01f7e12df1627274360a8cbe18d0b769a77fd/results/erdos-866-pairwise-sums/README.md) then transfers the estimate to $`k=r+2`$. Even with (3) this would leave a gap to the lower exponent $`2/3`$ at seven.
