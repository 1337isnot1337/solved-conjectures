# The twelfth missing row

**Partial theorem, 12 December 2026.** Any 87 compatible full adjacency rows on 99 labels extend uniquely to a Conway graph. This uses a short [integer enumeration](twelve.py). It does not establish existence of the starting rows.

Use the [notation and identities for compatible rows](BRIDGE.md#compatible-rows-and-the-rational-completion), now with $t=12$. They come from [c9913's rational completion](https://github.com/1337isnot1337/solved-conjectures/blob/0f5fc83396118211383ef558044f360716ef914c/research/conway-99-seven-code/LIFT.md). Suppose the default block $C$ has no integral row. We show this is impossible unless switching one eigenvalue makes the entire block integral. Otherwise an integral row reduces the problem to [eleven missing positions](BRIDGE.md#eleven-missing-positions). [Uniqueness](ROWS.md) applies in either case.

Call the supports of the rows of $B$ supports, counted with multiplicity. Use $`g_j=C_{j\cdot}\bmod\mathbb Z^{12}`$. Each is nonzero and they sum to zero on every support. Group the sites by equality of $g_j$ up to sign. Every pair support stays in one class. We have

```math
\sum_i b_i(b_i-2)+\sum_j y_j(y_j-1)=96,
\qquad W_{jk}\le3\quad(j\ne k).
```

These follow from [the budget and two-column norm bound](BRIDGE.md#eleven-missing-positions). Thus $`b_i,y_j\le10`$. Write $s(U)$ for the number of supports meeting $U$ exactly once. With $`x=\mathbf1_U`$, $`u=|U|`$ and $`Y=y^{\mathsf T}x`$, the same counting bound gives

```math
\begin{aligned}
s(U)&\ge \sum_i (Bx)_i(2-(Bx)_i)
 =\tfrac{67}4u-2u^2-12+\|Dx-\mathbf1\|^2,
\\ s(U)&\ge L(u,Y):=\max\left\{
0,\ 14u-Y-3u(u-1),
\ \left\lceil\tfrac{67}4u-2u^2-12+\tfrac{(Y+u/2-12)^2}{12}\right\rceil
\right\}.
\end{aligned}
```

The middle bound subtracts twice the sum of $W$ over unordered pairs in $U$ from the total number of contacts. In particular **any nonempty set of at most seven sites has a support meeting it once**, by the first bound. We consider unions of classes below, so every support counted by $s(U)$ has size at least three.

## The class sizes

There are at most 32 supports of size at least three. For a union $U$ of six sites both halves require at least 17 such supports, with the two counts disjoint. A split into five and seven is also impossible. Summing the first bounds gives

```math
s(U)+s(U^c)\ge29+\tfrac12\|y-\tfrac32\mathbf1\|^2\ge30.5 .
```

Thus there are at least 31 supports of size at least three. All of these must be triples by the budget. Their number is even since each $`y_j(y_j-1)`$ is even. Hence there are 32 triples and all $`y_j\le1`$. The lower bounds on five and seven sites are then at least 24 and 8 respectively. Both are exact, so all triples meet both halves. On the five sites the value 24 forces $Y=5$ since $`L(5,4)=25`$ and smaller $Y$ only increases the bound. This gives 65 contacts on that side, impossible because 24 supports meet it once and the others meet it zero or two times.

It follows that either one class has at least eight sites or the classes have sizes $4,4,4$. Indeed if all classes have size at most four, combine them until reaching at least five. To avoid five through seven one must reach eight by adding a four to four. The remaining four sites cannot split, since a four together with a part of size one through three is forbidden. The same applies to the first four.

## One large class

Write $g$ for its representative and $U$ for its complement, of size $`u\le4`$. Call a site of $U$ exceptional if it belongs to no triple meeting $U$ just there. A nonexceptional site has fractional row $`\pm2g`$. For each exceptional site $j$ there are at least $`\max(0,14-y_j-3(u-1))`$ supports meeting $U$ only there. Each costs at least eight instead of three in the budget.

For $f$ designated exceptional sites minimize

```math
\sum_{j\in U}y_j(y_j-1)+3L(u,Y)
+5\sum_{j=1}^f\max(0,14-y_j-3(u-1))
```

over the integers 0 through 10 after putting these sites first. The function `lower` in [the checker](twelve.py) gives

| $u$ | $f=0$ | $f=1$ | $f=2$ |
| --- | --- | --- | --- |
| 2 | 58 | 97 | |
| 3 | 72 | 98 | |
| 4 | 78 | | 103 |

Hence for $u=2,3$ there are no exceptions. At $u=4$ a sole exception either also has row $`\pm2g`$ or cannot be in any pair. In the latter case charge three for every support through it in addition to three per support meeting $U$ once. The overlap costs at least eight per support. This requires at least $`3\cdot23+3(14-y_j)+y_j(y_j-1)\ge107`$, impossible. At $u=1$ an exceptional site occurs in some support of size four, since otherwise the cost is at least $`15(14-y_j)+y_j(y_j-1)>96`$. This gives coefficient of magnitude three, since one would belong to the large class.

Thus, just as for eleven missing positions,

```math
C=M+\tfrac aq zz^{\mathsf T},\qquad
q\mid\ell=z^{\mathsf T}z,\quad q\mid s=\sum z_j,\quad Bz\equiv0\pmod q.
```

Here $M$ is integral, $`0\lt a\lt q`$, $`\gcd(a,q)=1`$, and the absolute coefficients are one off $U$ and two on $U$, with three also allowed for a singleton. If $U$ is nonempty, $`q>\max_j|z_j|+1`$ because the other class has nonzero fractional row different from $`\pm g`$. We may negate $z$ to give $`s\ge0`$, breaking ties by a nonnegative sum on the large class.

### Enumeration of the cyclic case

The following is the entire finite test. Run `python3 twelve.py` from this directory with assertions enabled. It uses integers throughout. Let $`\kappa=a\ell/q`$. The vector $Cz$ is integral. Integrality of $`C^2+C`$ at a diagonal entry with $`|z_i|=1`$ implies $`2(Cz)_i\equiv(\kappa-1)z_i\pmod q`$, so $q$ and $`\kappa`$ cannot both be even. For $s>0$ use

```math
\tfrac{49}4\ell+2s^2
=\|Bz\|^2+\|Dz\|^2
\ge q\,\mathbf1^{\mathsf T}Bz+
\tfrac1{12}\left(\tfrac{29}2s-\mathbf1^{\mathsf T}Bz\right)^2
\ge \tfrac{29}2qs-3q^2.
```

Each entry of $Bz$ is a multiple of $q$, and $`D\mathbf1=y+\mathbf1/2`$ gives the sum in the square. The final bound fails for every unbalanced choice in the enumeration.

For $s=0$ put $`E=2qD-qJ`$. Its row at $j$ has

```math
E_{ji}\equiv2az_jz_i-q[i\ne j]\pmod{2q},
\quad
\sum_i E_{ji}^2=11q^2,
\quad
\sum_i E_{ji}=q(2y_j-11).
```

For each distinct coefficient $`z_j`$, `profiles` enumerates a superset of the possible triples $`(y_j,v_j,d_j)`$, where $`v_j=(Ez)_j/q=2(Dz)_j`$ and $`d_j=E_{jj}=2qC_{jj}`$. The state records squared norm used, sum, product with $z$ and diagonal. The entry bounds come directly from the norm.

* If $`Bz=0`$, we have $`Cz=3z`$, hence $`v_j=7z_j`$. The same diagonal congruence requires $`\kappa\equiv7\pmod q`$. Whenever these conditions survive we find $`\kappa=7`$. Switching the line of $z$ to eigenvalue $-4$ subtracts $`7zz^{\mathsf T}/\ell`$, leaving $M$ integral. The row identities then give a graph.
* Suppose $`Bz\ne0`$. When all coefficients are signs and $q$ is even we impose $`Cz\equiv r z\pmod q`$ for one residue $r$. Indeed the diagonal congruences first give this modulo $`q/2`$. The two choices of lift give complementary binary vectors $`2(Cz-rz)/q\bmod2`$. Both belong to the binary kernel of $B$, since $`BCz=-(I+H)Bz`$. Every nonzero vector there has weight at least eight by the support bound, so one lift is zero modulo two.

For the second case `known_cost` examines possible supports by the counts of each coefficient they contain. Put $`R_i=(Bz)_i/q`$ and let $m$ be the minimum, rounded down, of

```math
\frac{b_i(b_i-2)-3[(B\mathbf1_U)_i=1]}{R_i^2}
```

over supports with nonzero $R_i$. If none exist this case is impossible. The budget gives

```math
96\ge\sum_j y_j(y_j-1)+3L(u,Y)+m h,\qquad
h=\sum_i R_i^2=\frac{49\ell-\sum_j v_j^2}{4q^2}\in\mathbb Z_{>0}.
```

Also $`\sum d_j\equiv0\pmod{14q}`$. Indeed the rational full adjacency matrix has eigenvalue 14 on constants and eigenvalues 3 and $-4$ on the 98-dimensional complement. Its trace, which equals the trace of $C$, is a multiple of seven.

The function `check_energy` chooses one profile per site, even allowing repeated choices with no symmetry check. After each choice it retains the smallest cost $`\sum y_j(y_j-1)`$ for each triple consisting of the trace residue, the partial $`\sum v_j^2`$ and the partial $Y$. A higher cost cannot improve the bound for any remaining choices. No terminal state satisfies all the conditions. The replay checks 68 unbalanced parameter tuples, four surviving switch cases and 26 energy tests, including separate lifts for even denominators. These counts are checks on the enumeration, not graph counts.

## Three classes of four

Denote the classes by $A_1,A_2,A_3$. There are at least 30 pair supports. Indeed the total number of contacts is $`168-\sum y_j`$ and the number used by supports of size at least three is at most $`96-\sum y_j(y_j-1)`$. The difference is at least 60.

There are at least 23 triples meeting all three classes. To see this, put $`S=\sum s(A_i)`$, $`T=\sum y_j(y_j-1)`$ and let $N$ count these triples. The table with $u=4$ gives $`3S+T\ge234`$. A support of size $b$ contributes at most $`b(b-2)/3`$ to $S$, except that each of the indicated triples contributes two more. Hence $`3S+T\le96+6N`$.

Choose representatives $a_1,a_2,a_3$ using one such triple, so $`a_1+a_2+a_3=0`$ in the fractional group. If all three have order greater than two, every such triple uses the same signs relative to these representatives or reverses all three. Indeed reversing just one sign would force order two. Take $`z_j=\pm1`$ according to the representative used, with class sums $s_i$ and total $s$. Pair supports require opposite signs in one class. They number at most

```math
3\sum_i(4-s_i^2/4)\le36-s^2/4.
```

Thus $`s^2\le24`$. But $`207\le9N\le\|Bz\|^2\le147+2s^2`$, a contradiction.

Suppose $a_1$ has order two. For any row in its class the fractional entries are zero or halves and constant on each class by symmetry. The representative relation requires exactly two of the three classes to have halves, since the row is nonzero. The diagonal cannot be a half. In fact in the identity $`C_{jj}^2+\sum_{k\ne j} C_{jk}(C_{jk}-1)=0`$, multiply by four and reduce modulo four. A diagonal half would give $`1-7`$ modulo four. Thus this row has halves precisely on the other two classes.

Let $`U=A_2\cup A_3`$. For $`h=B\mathbf1_U`$ the singles calculation gives

```math
\sum_i h_i(h_i-2)=6-\|D\mathbf1_U-\mathbf1\|^2 .
```

No $h_i$ is one since the fractional rows sum to zero on every support, even after quotienting by the subgroup generated by $a_1$. Thus $`h_i\le3`$.

### Only one order-two class

In the quotient the remaining representatives are opposite of order $r$ greater than two. Indeed order two there would imply $`2a_2=a_1`$ and $`a_3=\pm a_2`$. Order three there is also impossible. It would imply $`6C`$ integral and $`(6C)^2\equiv0\pmod3`$. The reduction of $`6C`$ is nonzero, vanishes on the first class and has all rows on the other two classes equal up to sign. A nonzero column would then have squared norm eight modulo three, contradicting symmetry and square zero.

Thus all nonzero $h_i$ are two, with opposite signs in the quotient. Assign these signs to $z$ on $U$ and put zeros elsewhere. We have $`Bz=0`$. With $Y$ the degree sum on $U$, there are $`(112-Y)/2`$ opposite pairs, at most $`3\cdot16=48`$. On the other hand $`(Y-8)^2/12\le6`$ by the displayed norm, so $`Y\le16`$. Equality follows, forcing four of each sign. Thus $`Dz=7z/2`$. Every row of $D$ on $U$ has four half-integral entries on the first class, and by projection onto $z$ its squared norm on $U$ is at least $`49/32`$. This gives $`y_j+1/4\ge1+49/32`$, or $`y_j\ge3`$ throughout $U$, impossible.

### Three order-two classes

The relation forces the third representative to have order two if two do. Now the preceding eight-site bound applies to all three unions, with even $h_i$ each time. A nonempty support is either a pair within a class or a triple meeting all three. Each row of $D$ has eight off-diagonal halves modulo one and a half-integral diagonal, so $`y_j\ge2`$. The budget reads $`3N+T=96`$, with $`T\ge24`$ even and $`N\ge23`$. Therefore $N=24$ and every $y_j=2$.

For each class $A_i$, its supports have intersection sizes at most two, giving the exact equality $`24=23+\|D\mathbf1_{A_i}-\mathbf1\|^2`$. The four entries on $A_i$ are half-integral so they use up the entire squared norm one. The other eight entries of $`D\mathbf1_{A_i}`$ are one and the sum of all twelve is ten. Hence the four entries on $A_i$ equal $1/2$. The row norms of $D$ are at their minimum $`9/4`$. It follows that $C$ vanishes inside each class and each cross block is $`J/2-P`$ for a permutation matrix $P$ of order four. The product of two such blocks is integral, since the two cross terms cancel the $J$ term. Therefore $C^2$ is integral on cross blocks but $C$ is not. This contradicts integrality of $`C^2+C`$.

These alternatives exhaust the possible class sizes and orders. This completes the additional extension step.
