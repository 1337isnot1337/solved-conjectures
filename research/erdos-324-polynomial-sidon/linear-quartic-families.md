# Affine collision families for perturbed powers

[Erdős #324 research](README.md) · [issue #1202](https://github.com/1337isnot1337/solved-conjectures/issues/1202)

**Proposition.** Fix a real number $`\lambda\gt 0`$ and put $`f(X)=X^4+\lambda X`$. Suppose that four affine functions $`x_i(t)=u_it+v_i`$ with real coefficients are eventually nonnegative as $`t\to+\infty`$ and that at least one has positive slope. If $`f(x_1)+f(x_2)=f(x_3)+f(x_4)`$ identically, then the two unordered pairs of affine functions agree.

This covers the quartic $`X^4+2X`$ suggested in the [problem discussion](https://www.erdosproblems.com/forum/thread/324) at the level of affine families. It leaves isolated collisions and nonlinear families open. The proof includes the cases with constant coordinates.

## Four positive slopes

Write $`\Delta z=z_1+z_2-z_3-z_4`$ for any coordinate tuple. Powers and products of tuples in this notation are coordinatewise. Comparing the three highest coefficients gives

```math
\Delta u^4=\Delta(u^3v)=\Delta(u^2v^2)=0.
```

Put $`u=(a,b,c,d)`$ and let $`J(s,t)=(-t,s)`$. The two vectors $`(a^2,b^2)`$ and $`(c^2,d^2)`$ have the same squared norm $`N`$. Split the two pairs of the vector $`uv`$ in the bases consisting of the corresponding squared slope vector and its image under $`J`$. The condition $`\Delta(u^3v)=0`$ makes the two coefficients along the squared slope vectors equal. The condition $`\Delta(u^2v^2)=0`$ makes the perpendicular coefficients equal in magnitude. It follows that $`v=\alpha u+\beta w`$ where, for one sign $`\delta\in\{-1,1\}`$,

```math
w=(-b^2/a, a^2/b, -\delta d^2/c, \delta c^2/d).
```

Translate the line parameter by $`\alpha`$ and put $`S=\Delta(uw^3)`$, $`T=\Delta w`$, $`Q=\Delta w^4`$, and $`s=\Delta u`$. The remaining two coefficients of the collision identity are

```math
4\beta^3 S+\lambda s=0,\qquad
\beta^4 Q+\lambda\beta T=0.
```

If the slope pairs differ, their common fourth-power sum lets us relabel the outer pair as $`(a,b)`$ with $`a\lt c\leq d\lt b`$. Strict convexity gives $`b-d\lt c-a`$, so $`s\lt 0`$ and $`ab\lt cd`$. In particular $`\beta\ne0`$. The two coefficient equations imply $`4TS-sQ=0`$.

For either sign $`\delta`$, both $`T`$ and $`S`$ are negative. For $`T`$, the positive quantity $`b^2/a-a^2/b`$ is greater than $`d^2/c-c^2/d`$. For $`S`$, use

```math
S=N\left(\frac{a^4-b^4}{a^2b^2}-\delta\frac{c^4-d^4}{c^2d^2}\right).
```

The first term in parentheses is negative and its magnitude is larger, since $`b/a\gt d/c\geq1`$. Finally, the identity $`a^{12}+b^{12}=N^3-3Na^4b^4`$ gives $`Q=N^3((ab)^{-4}-(cd)^{-4})\gt0`$. Consequently $`4TS-sQ\gt0`$, a contradiction.

If the slopes agree in pairs, relabel to arrange $`(a,b)=(c,d)`$. The branch $`\delta=1`$ has equal matching intercepts. In the branch $`\delta=-1`$, if $`a\ne b`$ then $`S=2N(a^4-b^4)/(a^2b^2)\ne0`$. Since $`s=0`$, the first coefficient forces $`\beta=0`$, again giving the same pairs. If $`a=b`$, the displayed formula for $`w`$ in each branch already gives the same unordered intercept pair.

## Zero slopes

If there are two positive slopes, there must be one in each pair and they must agree. The cubic coefficient forces their intercepts to agree too. The two remaining affine functions are constants, and strict increase of $`f`$ on nonnegative inputs forces them to agree. Exactly one positive slope is impossible by the leading coefficient.

If three slopes are positive, we may put the lone positive slope on one side and write its line as $`z`$, with the two competing positive-slope lines $`x,y`$. Let $`w`$ be the constant on the same side as $`z`$. Write their slopes as $`p,q,r\gt0`$, with $`r^4=p^4+q^4`$. Let their intercepts be $`h,k,l`$. The cubic and quadratic coefficients give

```math
p^3h+q^3k=r^3l,\qquad
p^2h^2+q^2k^2=r^2l^2.
```

Equality in Cauchy–Schwarz for $`(p^2,q^2)`$ and $`(ph,qk)`$ follows from the two relations and $`p^4+q^4=r^4`$. Hence the three intercepts are all the same multiple of their slopes. After translating the parameter the constant on the other line stays $`w`$, and the coefficient of $`t`$ gives $`\lambda(p+q-r)=0`$. But $`(p+q)^4\gt p^4+q^4`$, so $`p+q\gt r`$. This rules out three positive slopes over the reals too.

The two perpendicular branches and signs were cross-checked by exact rational substitution on a classical nontrivial quartic slope vector and on the two matching slope types.

## Higher powers with a separated lower term

**Proposition.** Let $`f(X)=X^e+g(X)`$ with $`1\leq m=\deg g\leq e-4`$ and real coefficients. Take a nonnegative threshold $`N`$ beyond which $`f`$ is strictly increasing. Suppose four affine functions are eventually in $`[N,\infty)`$, at least one grows, and their $`f`$-values satisfy a pair-sum identity. Then the two unordered pairs of functions agree.

Indeed, for each positive slope set $`r_i=v_i/u_i`$ and keep the sign attached to that line. The four highest coefficients, of degrees $`e,e-1,e-2,e-3`$, come only from $`X^e`$. They give the first four moments of a signed weighted measure:

```math
\sum_{i:u_i>0}\varepsilon_i u_i^e r_i^j=0\qquad (0\leq j\leq 3),
\quad (\varepsilon_1,\varepsilon_2,\varepsilon_3,\varepsilon_4)=(1,1,-1,-1).
```

The moment equations form a Vandermonde system on the at most four distinct values of $`r_i`$. Therefore the total signed weight at each such value is zero. Each group of moving lines with equal $`r_i`$ has at least two members and has both signs. Within each group the full pure-power contribution cancels identically.

If there are two groups, each consists of two moving lines with opposite signs and the same slope, so the lines agree in pairs. For a single group of moving lines, the coefficient of $`t^m`$ of the lower-term identity gives $`\sum_i\varepsilon_i u_i^m=0`$ on the moving lines. With four moving lines, this and equality of the $`e`$-th power sums imply the same pair of slopes. To see this, view the $`m`$-th powers of the slopes as the variables and use strict convexity of $`X^{e/m}`$ at their fixed pair sum. With three moving lines, strict superadditivity of $`X^{e/m}`$ gives a contradiction. With two, the two moving lines agree, and strict increase of $`f`$ on $`[N,\infty)`$ makes the remaining constants equal. A single moving line cannot have zero signed weight.

In particular, adding a positive linear term destroys all nontrivial affine collision identities for every exponent $`e\geq 4`$. The absence of affine identities still allows individual integer collisions and nonlinear families.
