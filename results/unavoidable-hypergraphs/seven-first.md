# An extra transition in uniformity seven

Here the [higher-uniformity formula](interval.md) fails even in its first phase. In the problem of [Chung and Erdős](https://people.math.ethz.ch/~sudakovb/unavoidable-hypergraphs.pdf#page=28), let $`n^4\le e\le n^{57/11}`$. Put
```math
 \lambda=\log_n(n^7/e),\quad H=1/\lambda=1/2+\delta,\quad
 K_j=\max\{1,n^{1-\lambda/(7-j)}\},\quad X=K_5 .
```
Thus $`-1/6\le\delta\le1/20`$ and $`X=n^{\lambda\max\{0,\delta\}}`$. We obtain
```math
 \mathrm{un}_7(n,e)\asymp
 \min\{\max\{K_3,n^{5/3-5\lambda/9}\},K_2\}
 =\min\{\max\{(e/n^3)^{1/4},(e/n^4)^{5/9}\},(e/n^2)^{1/5}\}.
```
In particular at $`e=n^5`$ the answer has order $`n^{5/9}`$ instead of $`n^{3/5}`$. The first transition is at $`\delta=-1/24`$, or $`e=n^{53/11}`$. The second occurs at $`\delta=1/30`$, or $`e=n^{41/8}`$. The constants are uniform. One part of the [lower bound](seven-start.md) uses computer assistance.

## Upper bound

The [interval upper bound](interval-upper.md) gives $`O(K_2)`$ from $`n^{41/8}`$ to $`n^{57/11}`$. Assume now $`\delta\le1/30`$. Put
```math
 t=\min\{1/4,2/9-2\delta/3\},\quad p=(1-t)/2,\quad
 S=n^{1-\lambda t},\quad W=S/X,\quad B=\max\{1,n^{1-\lambda p}\}.
```
Here $`S=\max\{K_3,n^{5/3-5\lambda/9}\}`$. Use the order with boundedly many earlier neighbours from that upper bound. We can put any two prescribed vertices first, and a vertex in position j of an ordered edge determines its predecessors up to bounded choice. Every j-set extends to $`O(K_j)`$ edges for $`1\le j\le5`$. For six vertices the bound is constant. For clarity, the [same polynomial argument](first.md) works whenever $`\lambda/(7-j)\ge1`$, including j equal to six. Round the field size down from $`\eta n`$ to a power of two. The $`\gg n^7(\eta n)^{j-7}`$ edges suffice with a sufficiently small fixed $`\eta`$, and a j-set determines a block of bounded size. The random graph argument for bounded backward degree applies unchanged below $`n^5`$ since its host has more than e edges.

In the inequalities below write $`\delta_{+}=\max\{0,\delta\}`$. A star forces a common vertex, which we put first. Test against a matching of $`\lceil C X^2\rceil`$ special pairs, completing each by all five-sets outside the special vertices. Throughout the proof C denotes a sufficiently large absolute constant and may change. These hosts have at least e edges and can be trimmed. If the common vertex is ordinary, partition the pattern edges by the positions of the matched pair. If the later position is at least four, there are $`O(X^2 K_4)=O(S)`$ edges since $`2\delta_{+}+t\le1/3`$. Otherwise positions two and three are mates. Within this part, a vertex at any specified position from two onwards determines the first three up to bounded choice. Test also against a clique on $`\lceil C X\rceil`$ special vertices completed in the same way. In each edge some special vertex is in position two or later. Thus there are $`O(X K_3)=O(S)`$ edges since $`\delta_{+}+t\le1/4`$.

If instead the common vertex belongs to the matching, its mate is common too. Put both first. We use three more hosts. Each consists of special triples with every completion by four ordinary vertices.

1. Use three classes of $`\lceil C W\rceil`$ vertices labelled by the cyclic group of that order. A special triple has one vertex per class and sum zero. Two special vertices of an edge determine the third. We have $`W^2\ge n^{3-\lambda}`$ since $`2t+3\delta_{+}\le1/2`$.
2. Use disjoint complete tripartite systems with $`\lceil C B\rceil`$ vertices per class, in number $`\lceil S/B\rceil`$. There are $`O(S)`$ special vertices. One special vertex limits any other in its triple to $`O(B)`$ choices.
3. Do the same with $`W`$ and $`B\sqrt X`$ in place of S and B.

Indeed $`SB^2=W(B\sqrt X)^2\ge n^{3-\lambda}`$ and $`B\sqrt X\le W\le S=o(n)`$ with a fixed power saving in the last bound. Thus ordinary vertices suffice.

Use an embedding in each host and partition edges according to the three sets of special positions. We bound each of the boundedly many parts.

* In the first or third host a special vertex at position five or later gives $`O(W K_5)=O(S)`$ edges. Otherwise in the first host the last special vertex occurs in position three or four. If three, there is only one first triple, giving $`O(K_3)`$ edges. If four, the first three determine the fourth. Henceforth a vertex in **any** given position from three onward determines the first four up to bounded choice.
* In the second host, if all special positions are among the first four, at least one common vertex is special and there is a special vertex in position three or four. Thus there are $`O(B)`$ first fours, giving $`O(B K_4)=O(S)`$ edges since $`p+1/3\ge H+t`$ and $`K_4\le S`$. A special vertex at position six or seven also suffices, by the constant six-set bound and the $`O(S)`$ special vertices.
* This leaves the second host with last special position five. Two earlier special vertices restrict the fifth to $`O(B)`$ choices per first four. In the third host the preceding argument on the first four gives $`O(B\sqrt X)`$ such fours. Thus there are $`O(B^2 X^{3/2})=O(S)`$ edges, using the five-set bound. For $`B>1`$ the inequality follows from $`2t+5\delta_{+}/2\le1/2`$. For $`B=1`$ we also have $`X=1`$.

This proves the new upper bound.

## Lower bound

Through $`e=n^{53/11}`$ the [sunflower lower bound](first.md) gives $`\gg K_3`$. It uses the balanced seven-uniform case of [Bradač, Bucić and Sudakov, Theorem 1](https://people.math.ethz.ch/~sudakovb/sunflowers-turan-number.pdf#page=3) with kernel size three. The extremal bound $`O(n^3 k^4)`$ for k petals continues throughout this range.

For $`-1/24\le\delta\le1/30`$ keep t and p as above. For $`1/30\le\delta\le1/20`$ put $`t=1/5`$ and $`p=2/5`$. In either case $`p\le H+t-1/3`$. Take the [normalized tree criterion](middle.md) with rates
```math
 (0,0,1/3-t,0,H-1/3,0,0).
```
They sum to $`H-t`$. The normalization in the [interval criterion](interval-order.md) also works here for $`2\lt\lambda\le24/11`$, since the modular increment $`\lambda/7`$ still stays bounded away from one and the rescaling changes weights by $`O(1/\log n)`$. Given a nondecreasing supermodular weight of total one starting at zero on seven positions with increments at most H, the [starting pair lemma](seven-start.md) supplies a pair Z, a disjoint triple Y and the bounds
```math
 w(x\mid Z)\le p \quad(x\notin Z),\qquad
 w(y\mid Z)\le t,\qquad w(y\mid V\setminus Y)\le1/3 \quad(y\in Y).
```
Use Z first and Y last. These bounds cover intervals starting at positions three and five. Other intervals with positive rate sum can be shortened to these by supermodularity. The zero-rate intervals use the original increment bound. The [embedding](embedding.md) now gives $`\gg n^{1-\lambda t}`$ edges, proving the claim.
