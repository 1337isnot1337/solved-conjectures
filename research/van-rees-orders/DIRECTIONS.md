# A design on the lines through a point

**Theorem.** A finite nontrivial van Rees Steiner quasigroup has order $`n\equiv 3`$ or $`9\pmod{24}`$. In combination with [the line count](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/van-rees-orders/LINES.md) this gives

```math
n\equiv3,9,27,57\pmod{72}.
```

In particular, a Steiner counterexample to van Rees's order conjecture would have at least 57 points.

## A second operation

Write the original operation by juxtaposition. Recall $xy=yx$, $xx=x$, $x(xy)=y$ and the [van Rees identity in the Steiner case](https://arxiv.org/pdf/1103.0054v2#page=10)

```math
x(y(xz))=y(x(yz)).
```

Choose a point $o$. Write $`\bar x=ox`$ and introduce the operation

```math
x+y=x(\bar x\,y).
```

This is commutative by the identity at $z=o$. If $`L_x`$ denotes multiplication by $x$ in the original quasigroup then the translation $`D_x:y\mapsto x+y`$ equals $`L_x L_{\bar x}`$. We have $`D_o=1`$ and

```math
D_x^3=1,\qquad D_{\bar x}=D_x^{-1},\qquad D_x x=\bar x .
```

Indeed the first equality is the braid identity above for the involutions $`L_x,L_{\bar x}`$. The others follow from the Steiner laws. Thus $+$ is a commutative loop with identity $o$ and inverse $`-x=\bar x`$. We have

```math
x+(x+y)=(-x)+y,\qquad -(x+y)=(-x)+(-y).
```

The first equality follows from $`D_x^2=D_{\bar x}`$. For the second, $`L_o`$ conjugates $`D_x`$ to $`D_x^{-1}`$. For $`x\ne o`$ this follows from the line calculation in [the first note](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/van-rees-orders/LINES.md) applied to $`o,x,\bar x`$. Namely $`L_o`$ inverts the commuting generators $`L_oL_x,L_oL_{\bar x}`$, hence also their quotient $`L_x L_{\bar x}`$. For $x=o$ it is immediate.

## Four directions

The nonzero points occur in pairs $`[x]=\{x,-x\}`$, since $ox=x$ implies $o=x$. These pairs are precisely the original lines through $o$ with $o$ removed. For two different pairs $[x],[y]$, put $u=x+y$ and $v=x+(-y)$. We will show that

```math
\{[x],[y],[u],[v]\}
```

is a block of four distinct pairs determined by **any** two of them.

In fact $`D_x`$ cycles $o,x,-x$ and cycles $y,u,y+(-x)=-v$. It has no fixed point since $x+t=t$ would imply $x=o$. Its second displayed orbit and its negative are distinct, since negation inverts $`D_x`$ and preserves no odd set of nonzero points. Thus the four pairs are distinct.

The set of pairs is unchanged by exchanging $x,y$ or negating either. The $`D_x`$-cycle just given shows that using $[x],[u]$ or $[x],[v]$ also gives the same set. Exchanging $x,y$ gives the same conclusion for $[y],[u]$ and $[y],[v]$. Finally,

```math
u+(-x)=y,\qquad u+y=v,\qquad u+v=-x .
```

Here the second identity follows from $y+(y+x)=(-y)+x$ and the third follows by cycling $`D_u`$. Consequently $(-u)+v=y$ as well, so $[u],[v]$ recover the other two pairs. This proves the assertion without any associativity assumption.

## Divisibility

There are $m=(n-1)/2$ pairs. Every two belong to exactly one block, so each pair as a point of this design lies in $(m-1)/3$ blocks, and the total number of blocks is $m(m-1)/12$. This also holds at $m=1$ with no blocks. Thus $`m\equiv1\pmod3`$ and $`m\equiv0`$ or $`1\pmod4`$. Hence $`m\equiv1`$ or $`4\pmod{12}`$, proving the first assertion. The exclusion of $`n\equiv 15\pmod{18}`$ then leaves the four stated residues modulo 72.

The design is obtained from the original Steiner system without any assumption that a Steiner system associated to a general van Rees loop is itself van Rees. This remains a restriction on the Steiner case alone.
