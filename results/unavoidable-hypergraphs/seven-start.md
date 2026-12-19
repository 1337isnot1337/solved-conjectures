# A starting pair and a terminal triple on seven positions

This is the selection lemma for the [extra transition in uniformity seven](seven-first.md). Let V have seven elements. Suppose w is nondecreasing and supermodular with empty value zero and total at most one. Write $`w(x\mid A)=w(A+x)-w(A)`$. Set
```math
 1/5\le t\le1/4,\qquad p=(1-t)/2,\qquad D=1/3.
```
We claim there are disjoint sets Z and Y of sizes two and three with
```math
 \begin{aligned}
 w(x\mid Z)&\le p &&(x\notin Z),
 \\ w(y\mid Z)&\le t &&(y\in Y),
 \\ w(y\mid V\setminus Y)&\le D &&(y\in Y).
 \end{aligned}
```
In particular no upper bound on the individual increments is assumed. We use $`p>D`$, $`2p+t=1`$ and $`p+3t\ge1`$.

Call a pair admissible if it satisfies the first bound. The [two-position fact](interval-select.md) supplies such a pair, also within any restriction to at least five points. From a set A grow its closure by adjoining any x with $`w(x\mid A)>t`$ and repeating until this is impossible. The result is the least closed superset by supermodularity. Intersections of closed sets are closed. The closure of a pair is proper since five additions cost above $`5t\ge1`$.

Choose a smallest closure C of an admissible pair Z. With $`|C|=2`$, apply the two-position fact at D on the five remaining points after Z to leave Y. With $`|C|=4`$, take Y to be its complement. We treat size three at the end. Suppose for now that $`|C|\ge5`$.

## When intersections contain admissible pairs

Suppose every two closures of admissible pairs have an admissible pair in their intersection. Then C lies in all of them since any smaller intersection with C would contain a smaller such closure. A pair containing all points missing from C must therefore fail admissibility. Adjoin a witness to that failure to get a triple Q containing all the missing points with $`w(Q)>p`$.

No admissible pair inside C meets Q. Otherwise begin with Q and that pair and replay the growth of the pair to C, skipping points already present. At least three additions are needed since their union has size at most four, for total cost above $`p+3t\ge1`$.

If C misses one point then $`Q\cap C`$ is an inadmissible pair and the failure has a witness inside C by closedness. Starting with Q add this witness, then any admissible pair inside C. This still misses at least one point, so replaying the growth of the pair to C costs at least one further increment above t. The total exceeds $`2p+t=1`$.

If C misses two points let a be its sole member in Q. All pairs through a inside C are inadmissible, with witnesses inside C. The [one-position fact](interval-select.md) after a gives $`w(C)-w(a)>2p`$. By supermodularity $`w(V)\ge w(Q)+w(C)-w(a)>3p>1`$. Both cases are impossible.

## An intersection with no admissible pair

Let I be such an intersection. It has size at least three since both closures have size at least five. If it had size at least five, the two-position fact inside I at p and closedness would give an admissible pair. Thus it has size three or four. Every pair in I has a witness to inadmissibility inside I.

**Four points.** For every a in I the one-position fact after a gives $`w(I)-w(a)>2p`$. Thus outside I all full increments are below t. Also every a in I satisfies $`w(a\mid V\setminus I)\lt t`$, since the rest of I must still cost more than $`2p`$. Take Z to be any two points outside I.

We seek u in I such that $`Y=I-u`$ satisfies the last bound. Write $`E=V\setminus I`$. If some distinct a and b in I have $`w(b\mid E+a)>D`$, adjoin a witness in I to inadmissibility of the pair $`\{a,b\}`$. For the last point u this gives
```math
 w(u\mid V-u)\lt1-D-p\lt p .
```
Hence whenever two points of $`I-u`$ are present the third has increment above p, since u cannot be the witness. For any y in $`I-u`$ start with $`E+u+y`$. The two remaining points each cost above p, first by inadmissibility of $`\{u,y\}`$ and then by the preceding observation. Thus $`w(y\mid E+u)\lt t`$. If there was no such a and b, any u works.

**Three points.** The intersecting closures are two five-sets with union V. In either one replay the three additions from its generating pair. When the last point of I enters it costs above p by inadmissibility within I. Thus each five-set has weight above $`p+2t\ge1-t`$. Every point outside I has full increment below t since it is missing from one of these sets.

For $`a\in I`$ and $`x\notin I`$ the pair $`\{a,x\}`$ cannot be admissible. Its closure can add no further points outside I and hence has size at most four. A witness therefore lies in $`I-a`$. Start with $`(V\setminus I)+a`$. Both remaining points cost above p, the first by this witness and the second by inadmissibility within I. Thus every $`a\in I`$ has increment below t over its complement outside I. Take any two points outside I for Z and take $`Y=I`$.

## A smallest closure of size three

All points outside C have increments at most t over C. After fixing C, if one of the remaining four points can be fixed leaving all three other increments at most D, use those three as Y. Otherwise draw arcs on the four points from x to y for $`w(y\mid C+x)>D`$. Every point has an outgoing arc. By the one-position fact $`w(C)\lt1-2D=D`$. Thus each pair in C is admissible and must generate all of C. In particular every point of C has increment above t over the other two.

**Computer-assisted step.** The [exact checker](seven_start.py) rules out failure here. Scale weights by 120. The total is at most 120, each point of C costs above 24 over the other two, C has weight below 40, and all outside increments over C are at most 30. The arc threshold is 40. We will find Z and Y with bounds 45, 24 and 40 respectively, since $`120p\ge45`$ and $`120t\ge24`$.

There are two tests.

* If there is a directed path on three distinct points, let d be the fourth outside point. Its full increment is below 16, since after C the two steps of the path cost above 80 in total. Condition on d and replace it by a zero-weight placeholder. In other words use $`w'(A)=w(A\cup\{d\})-w(d)`$. The path inequalities and lower bounds on increments inside C persist. In this new weight C still has weight below 40 by the path. The other outside increments over C are at most $`30+16=46`$. A solution lifts since the original increments away from d are at most those in the new weight and the full increment at d is smaller than all three bounds.
* Otherwise the arcs form two disjoint two-cycles. Following any arc by another must return to its tail. Every outside increment over C is below 16, since we can begin with that point and then charge an arc in each cycle. Order each cycle by decreasing singleton weight and put the larger first singleton in the first cycle.

In both tests relabel C by decreasing singleton weight in the function being tested.

Here is the counterexample test for **each** of the 21 trial pairs A. Either an outside increment over A exceeds 45, or consider the points costing above 24 over A.

* With none, the two-position fact after A at threshold 40 leaves a suitable triple.
* With just one x, fix $`F=A+x`$. Every remaining point v must have some other remaining point costing above 40 given $`F+v`$. Otherwise those three remaining after v work. In particular $`w(F)\lt40`$ in these units by the one-position fact.
* With two, one of the other three must cost above 40 over their four-point complement.
* With at least three, record any three such points.

These disjunctions are necessary for failure. They use only linear real arithmetic, the nonnegative singleton conditions and the elementary supermodular squares. The [reproduction notes](sources.md) record the checks. This finishes the last case.
