# Collective excess support and outside-component congruences

In the retained weak class, a monochromatic unselected excess core has at most seven exceptional vertices. The remaining eligible vertices lie on at most eight paths, retaining all three exterior incidences at every vertex. If there are at least thirty-two eligible vertices, one can select nonempty balanced support sets satisfying the exact demand total on every outside component and avoiding the negative pole.

This does **not** prove the singleton or proper-shore Hall inequalities needed for a relay packet. The chosen selected vertices are not yet asserted to have three available slots. Path lengths, outside component orders and the original graph order remain unbounded.

Use the [actual seven-owner source and weak class](UNIT-DEFECT-BOUNDARY-BISECTION.md#1-exact-orientation-demands-and-a-weak-witness), with five majority owners $`M`$, two minority owners $`N`$, selected set $`S=A`$ and unselected set $`U`$. Ordinary degrees are five and owner degrees are four. The [original conditional gates](PROPER-SEVEN-PATH-ELIMINATION.md#8-exact-consequence-and-the-upstream-implication-gates) remain. Fix a weak set with its extremal negative shore $`R\subseteq U`$, and put $`O=V\setminus R`$. The potential, when used, is the full-class $`\Psi`$ from the directed exchange, not TM's different minimum.

## 1. At most seven exceptions and eight paths

Write $`m_R=|M\cap R|`$ and $`n_R=|N\cap R|`$. The [minimal-shore and connectedness identities](UNIT-DEFECT-BOUNDARY-BISECTION.md#2-extremal-negative-shores-and-their-boundary-colours) give

```math
e(R)=|R|-n_R+1,\qquad
\deg_R(v)\ge2-\mathbf1_N(v).
```

Define the nonnegative integer slack $`s(v)=\deg_R(v)-(2-\mathbf1_N(v))`$. The degree sum and exact exterior degree are

```math
\sum_{v\in R}s(v)=2-n_R,\qquad
e(v,O)=3-\mathbf1_M(v)-s(v).
\tag{CP1}
```

Thus the degree-four owners have been retained. Let $`B`$ consist of the vertices of $`R`$ with fewer than three exterior incidences, and put $`L=R\setminus B`$, $`b=|B|`$ and $`D=m_R+2-n_R`$. The set $`B`$ is exactly the union of $`M\cap R`$ and the positive-slack vertices. Every member contributes at least one to $`D`$, so

```math
b\le D\le7.
\tag{CP2}
```

Every vertex of $`L`$ has exactly three physical exterior incidences. Its degree in $`R`$ is two unless it belongs to $`N`$, when it is one. Hence $`\Gamma[L]`$ has maximum degree two. A cyclic component would contain no minority owner and exhaust all its vertices' incidences in $`R`$. Connectedness would make it all of $`R`$, an uncharged cycle with residual zero, contradicting the negative residual of $`R`$.

Let $`c_L`$ count the path components, including isolated vertices, with $`c_L=0`$ if $`L`$ is empty. Put $`n_B=|N\cap B|`$ and $`n_L=|N\cap L|`$. Counting degrees in $`L`$ gives $`e(L,B)=2c_L-n_L`$. Substitute this and $`e(L)=|L|-c_L`$ in the decomposition of $`e(R)`$ to obtain

```math
c_L=b+1-n_B-e(B)\le b+1\le8.
\tag{CP3}
```

The equality also holds for empty $`L`$. All exterior-degree deficits are supported on $`B`$, so CP1 gives the sharper physical incidence bound

```math
e(B,O)=3b-D\le2D\le14.
\tag{CP4}
```

Repeated neighbors do not reduce this count. No path length has been bounded.

For the collective candidate $`P=L`$, the [outside capacity OF1](ORIENTATION-FREE-RELAY-CRITERION.md#1-fixed-data-and-the-criterion) becomes

```math
c_{P=L}(v)=d_A(v)-\mathbf1_{v=q}-e(v,B)\qquad(v\in O).
\tag{CP5}
```

These capacities differ from $`d_A`$ at at most fifteen outside vertices, with total loss $`1+e(B,O)\le15`$. The $`3|L|`$ physical incidences cancel only in this capacity expression; they remain in the outside degrees and edge-node matching problem. Moreover $`|L|`$ may exceed $`|S|`$, so choosing all of $`L`$ is not automatically a balanced-feasible choice.

## 2. The exact outside-component ledger

Write $`l=|L|`$. Let $`D_1,\ldots,D_t`$ be the connected components of $`\Gamma[O]`$, with $`t\ge1`$. Fix $`p\in R`$ and $`q\in C`$ as in OF. An orientation with outdegrees $`d_A+\mathbf1_p-\mathbf1_q`$ exists. Its restriction to $`O`$ has outdegrees $`b(v)=d_A(v)-\mathbf1_{v=q}-e(v,R)`$, whose sum on each component is its internal edge count. Therefore

```math
d_A(D)-e(D)-e(R,D)=\mathbf1_{q\in D}.
\tag{OC1}
```

For a component $`D`$ put $`s_D=|S\cap D|`$, $`u_D=|U\cap D|`$, $`m_D=|M\cap D|`$, $`n_D=|N\cap D|`$ and $`j_D=\mathbf1_{q\in D}`$. Its degree sum is $`5|D|-m_D-n_D`$, and its demand is $`|D|+3s_D-n_D`$. Substitution in OC1 gives

```math
e(D)-|D|=3u_D-m_D+j_D,
\qquad
e(R,D)=3(s_D-u_D)+m_D-n_D-2j_D.
\tag{OC2}
```

Connectedness implies $`m_D\le3u_D+j_D+1`$, so

```math
e(R,D)\le3s_D+1-j_D-n_D.
\tag{OC3}
```

Let $`D_0`$ denote the component containing $`q`$. Every other component has $`R\cup D`$ negative by OC1. This does not bound the number of components: an owner-free all-selected unicyclic component has three $`R`$ incidences per vertex, consistently with this ledger.

For any $`P\subseteq L`$, the total [OF4 outside demand](ORIENTATION-FREE-RELAY-CRITERION.md#2-all-outside-demands-and-the-exact-hall-inequalities) on a component is

```math
\sum_{v\in D}\bigl(c_P(v)-3\mathbf1_Q(v)\bigr)
=e(D)+e(P,D)-3|Q\cap D|.
\tag{OC4}
```

Thus a packet requires $`e(P,D)=3|Q\cap D|`$ on every component, not only congruence modulo three.

## 3. Bounding the number of congruence rows

A singleton component $`D=\{v\}`$ has all its incidences in $`R`$, and OC1 says $`\deg_\Gamma(v)=d_A(v)-j_D`$. At an ordinary vertex the right side is at most four; at an $`N`$ owner it is at most three. Equality is possible only at a selected $`M`$ owner different from $`q`$. Every singleton component therefore has cut four, and there are at most five.

For a nonsingleton component put $`a_D=m_D+n_D`$. It is a proper ordinary shore of the actual tip graph. The [eight-cut bound EC2](GAMMA-BOUNDARY-RIGIDITY.md#7-the-strengthened-cut-profile) gives $`e(R,D)+a_D\ge8`$. If $`a_D\ge1`$, this implies $`e(R,D)\ge9-2a_D`$. If $`a_D=0`$, OC2 makes the cut congruent to $`-2j_D`$ modulo three; the lower bound eight improves to nine when $`j_D=0`$ and ten when $`j_D=1`$. Thus $`e(R,D)\ge9-2a_D`$ holds in both cases.

A singleton $`M`$ component misses this bound by three. Sum over all components, use the seven owners and at most five singleton components, and apply CP4:

```math
\begin{aligned}
9t&\le e(R,O)+2|M\cup N|+3\#\{D:|D|=1\}
\\&\le e(R,O)+29
=3l+e(B,O)+29\le3l+43.
\end{aligned}
\tag{OC5}
```

This compares the number of component rows with the number of eligible vertices. It is not an absolute component bound.

## 4. A binary zero-sum selection

Every sequence of at least $`2r+1`$ vectors in $`\mathbb F_3^r`$ has a nonempty zero-sum subsequence of length at most $`2r+1`$, with each occurrence used zero or one times. Here is a proof including $`r=0`$. In the group algebra

```math
\mathbb F_3[\mathbb F_3^r]
=\mathbb F_3[x_1,\ldots,x_r]/(x_1^3-1,\ldots,x_r^3-1),
```

put $`y_i=x_i-1`$. The augmentation ideal is $`(y_1,\ldots,y_r)`$, with every $`y_i^3=0`$. Its $`(2r+1)`$-st power vanishes, since a monomial of that degree has an exponent at least three. For any $`2r+1`$ sequence elements $`a_i`$, the product of $`1-x^{a_i}`$ is zero. Its identity coefficient in the group basis is the sum of $`(-1)^{|I|}`$ over zero-sum subsequences $`I`$. The empty subsequence contributes one, so some nonempty subsequence occurs. For $`r=0`$, any one zero vector suffices.

For $`v\in L`$, form the actual incidence column

```math
a_v=(e(v,D_1),\ldots,e(v,D_t))\pmod3.
```

Its physical coordinate sum is three, so these columns lie in the sum-zero hyperplane of dimension $`t-1`$. Repeated physical incidences in a component are counted separately. Any $`2t-1`$ eligible columns therefore contain a nonempty subset $`P`$ with

```math
|P|\le2t-1,\qquad e(P,D)\equiv0\pmod3\quad\text{for every }D.
\tag{OC6}
```

## 5. Pole avoidance and balanced component quotas

If $`q\in S`$ and some $`v_0\in L`$ has a neighbor in $`D_0`$, remove one such $`v_0`$ from the available columns before applying OC6. Otherwise remove no column. This restricts the choice of $`P`$; it deletes no graph vertex or incidence.

For a zero-sum choice put $`r_D=e(P,D)/3`$. For $`D\ne D_0`$, OC3 gives $`r_D\le s_D`$. If $`q\notin S`$, the bound on $`D_0`$ is $`e(P,D_0)\le3s_{D_0}`$, also sufficient. If $`q\in S`$ and $`v_0`$ was omitted, then

```math
e(P,D_0)\le e(R,D_0)-1\le3s_{D_0}-1,
```

so $`r_{D_0}\le s_{D_0}-1`$. If no such $`v_0`$ exists, $`e(P,D_0)=0`$, while $`s_{D_0}\ge1`$. Thus in every component choose $`r_D`$ selected vertices avoiding $`q`$, and let $`Q`$ be their union. All component equalities in OC4 hold, and

```math
|Q|=\sum_Dr_D=e(P,O)/3=|P|.
\tag{OC7}
```

These are raw selected-vertex quotas. The chosen vertices are not yet asserted to satisfy $`c_P(v)\ge3`$, which is a singleton Hall condition.

A uniform sufficient size condition is $`l\ge32`$. OC5 gives

```math
2t-1\le\frac{2l}{3}+\frac{77}{9}\le l-2.
\tag{OC8}
```

At least $`l-1`$ columns remain available, enough for OC6. Writing $`h=|S|=(|V|-1)/2`$, the inclusion $`R\subseteq U`$ gives $`l\le h+1`$. Hence $`|P|\le l-2\le h-1`$, retaining the global cardinality guard. We have proved the claimed nonempty balanced selection for every component total. The constant is not optimized.

## 6. The internal Hall condition remains

The selected $`P,Q`$ give the correct total demand on each component of $`\Gamma[O]`$. Its singleton and other proper shores still need

```math
e(X)\le\sum_{v\in X}\bigl(c_P(v)-3\mathbf1_Q(v)\bigr).
```

The selection above does not prove these inequalities. At a $`\Psi`$ minimum, the [exact orientation-free criterion](ORIENTATION-FREE-RELAY-CRITERION.md#3-recover-a-physical-dr-packet-and-exclude-the-old-negative-pole) implies that some internal obstruction remains for every such balanced nonempty choice. No critical contraction or replacement has been constructed. All path attachments and the original boundary response remain part of that unresolved problem.

## Written-proof review

The coordinating and independent five-flow reviewers actually read and passed the complete CP1--CP5 and OC1--OC8 drafts with the saved UB, OF and EC2 dependencies. They checked the owner-aware slack and component counts, all empty and singleton cases, the group-algebra selection, both pole-colour cases and the cardinality bounds. The coordinating reviewer then read and passed the complete saved proof and both navigation diffs. No numerical test, formal verification, packet-existence or order conclusion is claimed.
