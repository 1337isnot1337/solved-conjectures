# The endpoint recurrence admits persistent discrepancies

The [criterion](criterion.md) requires information beyond the recurrence. Here is a separation statement in the standard natural numbers. It applies even if one uses the full two-component identity, retains the polynomial bounds for the tags and allows induction for all formulas involving the unknown functions.

Consider arbitrary natural-valued sequences $`a_x,b_x,A_x`$ with $`A_x\ge1`$. With the same map

```math
F_{a,b}(u,v)=(u^2+v^2+a^2+b^2,\ 2uv+2ab),
```

there exist symmetric functions $`G_x`$ from pairs of naturals to pairs of naturals such that

```math
G_x(F_{A_x,A_x}(u,v))=F_{a_x,b_x}(G_{x+1}(u,v)).
```

Their first output is always at least their second, and in fact the difference is at least $`(a_x-b_x)^2`$. One may require that every output belongs to the image of $`F_{a_x,b_x}`$.

**Construction.** Given an input pair at index $`x`$, sort its components in nonincreasing order to obtain $`(p,r)`$. If it lies outside the image of $`F_{A_x,A_x}`$, return $`F_{a_x,b_x}(0,0)`$. Otherwise there is a unique unordered preimage $`(u,v)`$. Indeed

```math
p+r=(u+v)^2+4 A_x^2,\qquad p-r=(u-v)^2
```

determine the sum and absolute difference. The preimage has strictly smaller component sum since $`A_x\ge1`$. Return

```math
F_{a_x,b_x}(G_{x+1}(u,v)).
```

This recursion terminates by strict decrease of the sum, irrespective of the increasing index. Sorting makes the answer symmetric, so either order of the preimage works. All outputs of the inner map on the left of the desired recurrence are already sorted. The recursion proves the identity on every input, and the difference formula proves the bounds. If the tag sequences are primitive recursive then so are the functions jointly in index and inputs. Search for a preimage up to the current sum, store the successive indices for at most the original sum many steps and fold back in reverse order.

For example set $`H=x+1`$ and use

```math
a_x=H^2(x+3),\qquad b_x=H^2(x+2),\qquad A_x=(x+2)^3.
```

These have separation $`H^2`$ and $`A_x\le8H^3`$. The difference $`g_x`$ of the two outputs must violate every initial estimate

```math
\forall t\quad g_0(t,t)^2\le K(t+1).
```

Indeed, enlarging $`K`$ to at least $`3+2\cdot8^2`$, the recurrence would propagate this bound to $`g_x(t,t)^2\le K H^6(t+1)`$ by exactly the fourth-power inequality in the criterion. At $`x=K`$ and $`t=0`$ the outer difference lower bound contradicts it. Induction is valid in this expansion of the standard naturals.

These abstract tags preserve the endpoint inequalities only. We do not assert that they arise from the specific numeral terms of the criterion, or that $`G_x`$ has a representation by the required finite compositions. In particular this construction supplies no model of false numeral arithmetic and no lower bound on PA proof lengths. It rules out deriving the desired growth estimate solely from the displayed endpoint data.
