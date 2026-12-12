# Linear cost of the repair

We strengthen the [answer to Question 16.7](PROOF.md). Write $`\kappa=d_{\mathbf N}(A+B)-\alpha-\beta\ge0`$ under the same assumptions.

**Theorem.** For each fixed admissible pair $`\alpha,\beta`$ there is $`\delta_0>0`$ such that whenever $`\kappa\le\delta_0`$, both symmetric-difference densities in the conclusion can be bounded by $`C\kappa`$, where
```math
 C=\begin{cases}
 2/(1-h\alpha) & \text{if }\beta=1-1/h\text{ for an integer }h\ge2,
 \\ 2 & \text{otherwise}.
 \end{cases}
```
In the rotation case the bound $`2\kappa`$ always suffices. The two replacement densities are unchanged and the sum of the replacements has ordinary density $`\alpha+\beta`$. The threshold $`\delta_0`$ is qualitative.

We first prove an inequality that handles the sparse case. We then use the structural information inside the proof of the main theorem, before it makes the replacements.

## 1. A prefix inequality

Suppose $`X,Y\subseteq\mathbb N`$, $`d(X)=u\in(0,1)`$, and $`Y`$ meets every residue class. Then
```math
 d_M(X+Y)\ \ge\ u+(1-u)d_M(Y)-o(1)\qquad(M\to\infty).
 \qquad (1)
```
This has the form of Schnirelmann's sum inequality. It uses the density of $`Y`$ at the same endpoint on the right. There is no assumption that $`Y`$ has natural density.

Apply the [finite comparison](COMPARISON.md) to $`1_Y`$ with auxiliary set $`X\cap[H]`$. Choose the lower scale above the largest prefix discrepancy of $`X`$ up to $`2M`$ by using one plus that discrepancy as $`K_M`$. Thus $`X`$ has density $`u+o(1)`$ in every window of the chosen length $`H`$ inside $`[2M]`$.

At a good start $`n`$ put $`b=|(Y-n)\cap W_H|/H`$. In the cyclic comparison let $`T`$ be the sum of the two retained sets modulo $`Q`$. Their densities are $`b+o(1)`$ and $`u+o(1)`$. Fix a positive integer $`D`$.

* If the retained local set from $`Y`$ is empty then $`b=o(1)`$. A fixed element of $`Y`$ translates the local $`X`$ into the actual sum, giving local density at least $`u-o(1)`$.
* If $`T`$ is nonempty and its stabilizer has index greater than $`D`$, finite Kneser gives density at least $`u+b-1/D-o(1)`$. The actual local sum loses only $`o(1)`$ in density since $`Q/H\to1`$ and the comparison costs $`o(H)`$ points.
* Otherwise, for nonempty $`T`$, write $`q\le D`$ for the index and $`t=|T|/Q`$. Then $`T`$ is a union of full classes modulo $`q`$ with $`t\ge b-o(1)`$. The actual sum fills those classes up to $`o(H)`$ errors. Among the $`q`$ classes of $`(X-n)\cap W_H`$ one has at least $`(u-o(1))H/q`$ members. Translate that class into each of the remaining classes using representatives in $`Y`$ modulo $`q`$. Only bounded end losses occur since we fixed $`D`$ first. The local density is at least
```math
 t+(1-t)u-o(1)\ \ge\ u+(1-u)b-o(1).
```

Average over all starts in $`[M]`$. The exceptional starts have vanishing proportion, and shifting endpoints costs $`O(H/M)`$. Let $`M`$ tend to infinity and then $`D`$ tend to infinity. This proves (1).

## 2. Information before the repair

If the linear assertion fails, take counterexamples with $`\kappa_i\to0`$. The selections and estimates in Sections 1–4 of the [main proof](PROOF.md) use only this convergence until the last repair in each case. Apply them with $`\kappa_i\le1/i`$, retaining their inner subsequences. The index $`h`$ is fixed after extraction. As there, put $`u=h\alpha`$, $`v=h\beta-h+1`$.

* If $`v>0`$, formula (4) in Section 3 of the proof gives literal containment of the first set in one class $`r\bmod h`$ and in a rotation arc of length $`u+o(1)`$. Inside one class $`y\bmod h`$ the second set lies in a parallel arc of length $`v+o(1)`$. The rotation is irrational in each sufficiently late row.
* If $`v=0`$, Section 4 gives literal containment of the first set in one class $`r\bmod h`$. At lengths $`H=o_s(N_s)`$ from the proof, the prefix of $`B`$ misses $`o(H)`$ elements outside $`y\bmod h`$ in the two-limit sense. In particular for each sufficiently late row, eventually in that row the number missed is below $`\alpha H/2`$. The discrepancy of $`A`$ on intervals in $`[2N_s]`$ is $`o_s(H)`$.

Fix a sufficiently late row and suppress its index. In the remaining arguments all limits are within this single pair.

## 3. The sparse case

When $`v=0`$, all $`H\lt n\le N_s`$ outside the class $`r+y\bmod h`$ are represented for sufficiently large $`s`$. Indeed more than $`\alpha H/2`$ choices of $`a\in A\cap[n-H,n-1]`$ give distinct candidates $`n-a`$ in $`[H]`$ outside $`y\bmod h`$. The missing elements cannot cover them.

Write $`B_y=B\cap(y\bmod h)`$. Rescale $`A`$ and $`B_y`$ from their respective classes to positive integers by adding fixed offsets in $`\{0,\ldots,h-1\}`$ and dividing by $`h`$. The resulting sets satisfy (1) since the first has density $`u`$ and the second meets every residue class. Use $`M=\lfloor N_s/h\rfloor`$. The offsets change counts by at most a constant. Returning to the original coordinates gives
```math
 d_{N_s}(A+B_y)\ge \alpha+(1-u)d_{N_s}(B_y)-o_s(1).
```
The other classes contribute $`\beta-o_s(1)`$. Consequently $`\limsup_s d_{N_s}(B_y)\le\kappa/(1-u)`$. Keep $`A`$ and use the second repair in the main proof. The symmetric difference for $`B`$ has density $`2d_{N_s}(B_y)+o_s(1)`$ at these endpoints because $`d(B)=1-1/h`$. Take a subsequence where it converges.

## 4. The interval case

Inside the two containing arcs, take the closed interval hulls of the actual phases of $`A`$ and $`B_y`$ by lifting each arc to the real line. Let their lengths be $`U`$ and $`V`$. Define the excess lengths
```math
 p=U-u,\qquad q=V-v.
```
Irrational equidistribution on each class gives $`p,q\ge0`$. In $`[M]`$ there are $`pM/h+o(M)`$ integers allowed by the first interval template but absent from $`A`$. The template consisting of the second hull in class $`y`$ and all the other classes similarly has $`qM/h+o(M)`$ positions unoccupied by $`B`$. Both errors in length are arbitrarily small in late rows. Thus we may assume
```math
 U+V\lt 1,\qquad q\lt u,\qquad
 p+q\lt \lambda\lt \tfrac12\min(U,V)
```
for some $`\lambda`$.

Every large integer $`n`$ outside $`r+y\bmod h`$ is represented, since all $`\alpha n+o(n)`$ candidates from $`A`$ face at most $`qn/h+o(n)`$ omissions in the second template. Inside the sum class use phase coordinate $`t`$ starting at the sum of the two left endpoints. For $`\lambda\le t\le U+V-\lambda`$ the overlap of $`[0,U]`$ with $`[t-V,t]`$ has length at least $`\lambda`$. This gives at least $`\lambda n/h-o(n)`$ template representations with $`1\le a\lt n`$, uniformly in $`t`$ by interval discrepancy of the irrational rotation. At most $`(p+q)n/h+o(n)`$ fail. Hence only the two end strips of length $`\lambda`$ can have large missing sums inside the template.

For any sufficiently small $`\rho>0`$ choose two fixed elements of $`B_y`$ with phases within $`\rho`$ of the respective endpoints of its hull. In the left strip use the first as a summand, and in the right strip use the second. Discard outer margins of width $`\rho`$ at the two ends. Subtraction then lands in the first hull, within its left or right strip of length $`\lambda`$, respectively. These strips are disjoint because $`2\lambda\lt U`$. Thus each remaining missing sum, apart from finitely many small integers, gives a **different** omission from the first template. Up to $`M`$ there are at most $`(p+2\rho)M/h+o(M)`$ such missing sums including the margins. The same argument using fixed endpoints from $`A`$ bounds the losses by $`(q+2\rho)M/h+o(M)`$. Let $`\rho`$ decrease to zero. We conclude
```math
 \alpha+\beta+\kappa
 \ge\frac{h-1+U+V-\min(p,q)}{h}
 =\alpha+\beta+\frac{\max(p,q)}h.
```

Choose subarcs of lengths $`u,v`$ inside the two hulls and use the corresponding first repair of the main proof. At most $`p/h`$ and $`q/h`$ in upper density are removed from the respective inputs. The densities are unchanged, so each upper symmetric-difference density is at most $`2\kappa`$. As before pass to a subsequence where both differences converge. This contradicts the assumed failures and finishes the linear estimate.
