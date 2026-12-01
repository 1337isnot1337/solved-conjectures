# Uniform collision bounds for prescribed Dickson squareclasses

[Erdős #324 research](README.md) · [issue #1202](https://github.com/1337isnot1337/solved-conjectures/issues/1202)

Define $`D_0(X)=2`$, $`D_1(X)=X`$, and $`D_{j+1}(X)=XD_j(X)+D_{j-1}(X)`$. For odd $`n\geq3`$, we bound the number of collision tuples for $`D_n`$ uniformly in $`n`$ and in any prescribed four input squareclasses. The same bound controls the distinct powered-unit tuples over all odd degrees together. In particular, for any fixed finite set of squareclasses, all sufficiently large odd degrees are collision-free on the inputs from that set. The squareclasses still vary over the full domain of #324.

## Units and vanishing subsums

For an integer $`x\gt0`$, write $`x^2+4=D_x s_x^2`$ with $`D_x`$ positive squarefree. In fact $`D_x\gt1`$, since a positive integer square $`y^2=x^2+4`$ would give two positive integers $`y-x,y+x`$ of equal parity and product 4, forcing $`x=0`$. Put

```math
t_x=\frac{x+\sqrt{x^2+4}}2\in K_x=\mathbb Q(\sqrt{D_x}).
```

It is a positive algebraic integer of norm $`-1`$, with $`t_x\geq\phi=(1+\sqrt5)/2`$. The two roots of $`T^2-xT-1=0`$ are $`t_x`$ and $`-t_x^{-1}`$. Their power sums satisfy the recurrence defining $`D_j`$. In particular,

```math
D_n(x)=t_x^n-t_x^{-n}
```

for odd $`n`$, and $`D_n(0)=0`$. Its value increases strictly with $`x`$ on the nonnegative integers. Thus any nontrivial collision uses four distinct indices. When one index is zero, omit its two unit terms and retain the other three indices.

If $`x\lt y`$ and $`K_x=K_y`$, then $`R=t_y/t_x`$ is an algebraic integer of norm 1 and $`R\gt1`$. Its trace is the integer $`R+R^{-1}\gt2`$, so $`R\geq\phi^2`$. It follows that, for $`n\geq3`$,

```math
\frac{t_y^n+t_y^{-n}}{t_x^n+t_x^{-n}}
\geq\frac{\phi^{2n}}{1+\phi^{-2n}}>3.
```

Write a putative collision as a signed sum of six or eight positive unit values $`t_x^n,t_x^{-n}`$, each with its own sign. The signs on the terms belonging to a single input are opposite. Conjugation over $`\mathbb Q`$ in $`K_x`$ sends $`t_x^n`$ to $`-t_x^{-n}`$ and $`t_x^{-n}`$ to $`-t_x^n`$. Consequently both terms, before applying their signs, have the same positive irrational coefficient $`(t_x^n+t_x^{-n})/(2\sqrt{D_x})`$ on $`\sqrt{D_x}`$.

Every zero subsum must vanish separately in each irrational coefficient. To see this, the distinct square roots $`\sqrt{D_x}`$ and 1 have distinct characters under the Galois group of the compositum of the $`K_x`$, and averaging against a character isolates its coefficient. Within one squareclass, inputs contributing both terms cancel in the irrational coefficient. If any input contributes just one term, the largest remaining coefficient exceeds three times every other there, and there are at most three others. That coefficient cannot cancel. Hence a zero subsum consists entirely of both terms from some set of inputs.

The whole collision is therefore a minimal vanishing sum. A proper nonempty vanishing subsum would leave a complementary nonempty vanishing subsum. Each would use at least two inputs, since all remaining $`D_n(x)`$ are positive. For three inputs this is impossible. For four inputs both parts would have exactly two inputs, requiring equal values at distinct indices.

## Uniform finiteness

Prescribe the ordered squareclasses, including the location of 0 if it occurs. They determine a fixed compositum $`K`$ of at most four real quadratic fields. The positive unit groups of these fields have rank one, so together they generate a subgroup $`U\subset K^\times`$ of rank at most four. This holds across all odd degrees.

Divide the minimal unit sum by its last signed term. The equation takes the form $`a_1 z_1+\dots+a_m z_m=1`$, where $`m`$ is 5 or 7, each $`a_i=\pm1`$, and $`z\in U^m`$, of rank at most $`4m`$. It has no vanishing proper subsum. The number of possible ratio tuples is at most $`\exp((6m)^{3m}(4m+1))`$. [Evertse–Schlickewei–Schmidt, Theorem 1.1](https://annals.math.princeton.edu/2002/155-3/p04).

If two solutions have the same ratio tuple, all their powered-unit terms differ by a common positive scale. At any single input its two unsigned terms have product 1 in both solutions, so the scale is 1. Thus each ratio tuple recovers all powered terms. For fixed $`n`$ these determine the original integer inputs. Even with varying $`n`$, a fixed tuple of powered terms only allows $`n\leq\log(t_x^n)/\log\phi`$, where $`t_x^n`$ is the known positive-power term at any positive input. This proves the bound on powered tuples across all odd degrees and the finiteness of collision degrees for the prescribed squareclasses.

To use this approach on all nonnegative inputs, the remaining step is to control the largest collision degree independently of the squareclasses, which can involve arbitrarily many different fields.
