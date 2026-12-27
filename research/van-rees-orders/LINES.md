# An excluded residue class for van Rees Steiner quasigroups

**Theorem.** A finite van Rees Steiner quasigroup never has order $`n\equiv15\pmod{18}`$. In particular, order $33$ is impossible in the Steiner case.

A Steiner quasigroup is commutative and satisfies $xx=x$ and $x(xy)=y$. A *line* is a triple $`\{a,b,ab\}`$ with $`a\ne b`$. Every two distinct points lie on exactly one line. A subsystem is a nonempty subset closed under multiplication. By [Kinyon and Wanless, Section 6, immediately before Theorem 10](https://arxiv.org/pdf/1103.0054v2#page=10), the van Rees condition for Steiner quasigroups is

```math
x(y(xz))=y(x(yz)). \tag{1}
```

The same theorem on excluded orders therefore applies to Steiner triple systems whose cycle graphs consist entirely of hexagons. Indeed $`L_a:x\mapsto ax`$ is an involution fixing just $a$. For distinct $a,b$, the product $`L_aL_b`$ is a 3-cycle on their line. Off that line the two involutions give disjoint matchings in the sense that they share no edges. On each alternating cycle of length $2d$ their product induces two $d$-cycles. Thus every alternating cycle has length six exactly when $`(L_aL_b)^3=1`$ for all $a,b$, equivalent to (1) by the involution relations.

## A line acts in blocks of six and eighteen

Fix a line $`\ell=\{a,b,c\}`$, with $c=ab$. Put $`A=L_a`$, $`B=L_b`$ and $`C=L_c`$. We compose maps from right to left. These involutions preserve the complement of $`\ell`$. The key identity, valid on the entire quasigroup, is

```math
x\cdot ABx=ACx. \tag{2}
```

Indeed, (1) gives $x(a(xb))=a(x(ab))$. Applying the same calculation with $a,b$ exchanged at $y=ABx$ gives $`y\cdot BAy=BCy`$. Since $BAy=x$, commutativity gives

```math
AC=BCAB.
```

Writing $R=AB$ and $S=AC$ yields $`S=R^{-1}SR`$, since $`BC=R^{-1}S`$. Thus $R$ and $S$ commute. They have order three by (1), so $`H=\langle R,S\rangle`$ is abelian of order dividing nine.

Every $H$-orbit outside $`\ell`$ has size three or nine. Size one is impossible since $ABx=x$ would imply $bx=ax$. Also $A$ inverts both generators of $H$, hence permutes its orbits. It cannot preserve an outside orbit because the orbit has odd size and $A$ has no fixed point there. As $B=AR$ and $C=AS$, every orbit of $`\langle A,B,C\rangle`$ outside the line is the union of two such $H$-orbits interchanged by $A$. Its size is six or eighteen.

## The small blocks count subsystems exactly

Let a six-point orbit be $`U\cup V`$, where $U,V$ are the two three-point $H$-orbits. Each of $A,B,C$ exchanges $U,V$. For $`x\in U`$, the points $Ax,Bx,Cx$ are distinct, so they exhaust $V$. By the Steiner identities, all products between $U$ and $V$ lie in $`\ell`$.

For $x$ in either $U$ or $V$, the three distinct points $x,ABx,ACx$ exhaust its $H$-orbit. By (2) they form a line. This proves closure of $`\ell\cup U\cup V`$. Conversely, any nine-point subsystem containing $`\ell`$ has its other six points invariant under $A,B,C$. Hence they form exactly one six-point orbit. There is no multiplicity in this correspondence.

## The congruence

For each line $`\ell`$, let $`u_\ell`$ count nine-point subsystems containing it and let $`v_\ell`$ count the eighteen-point orbits just obtained. Then

```math
n=3+6u_\ell+18v_\ell.
```

If $n=18t+15$, this gives $`u_\ell\equiv2\pmod3`$ for every line. There are $`n(n-1)/6=(6t+5)(9t+7)\equiv2\pmod3`$ lines. Counting incidences between lines and nine-point subsystems, the total is therefore $`2\cdot2\equiv1\pmod3`$. But every nine-point subsystem has $`9\cdot8/6=12`$ lines, a contradiction.

This is a partial result on [van Rees's order conjecture](https://arxiv.org/pdf/1103.0054v2#page=5). The argument uses both the Steiner law and commutativity. In particular, it does not exclude a general van Rees Latin square of order $33$, or settle the remaining Steiner orders.
