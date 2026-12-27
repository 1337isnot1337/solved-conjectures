# Counting bodies in the two coordinate partitions

This note continues https://github.com/1337isnot1337/solved-conjectures/issues/3048 for the normalized signed complex planar equations. We consider four individual masses, with the other masses free.

**Theorem.** For $`4\le N\le8`$ the signed planar equations have a finite geometric generic fibre on

```math
 m_1m_2=m_3m_4.
```

The generic finiteness implication for physical planar configurations follows by clearing denominators as in https://github.com/1337isnot1337/solved-conjectures/blob/research/research/central-configurations/three-prescribed.md . The theorem leaves arbitrary fixed mass vectors open.

## The contact path

Suppose there is an integral solution curve over the algebraic closure of the mass function field. Call the four labels the core and all remaining labels outsiders. By https://github.com/1337isnot1337/solved-conjectures/blob/research/research/central-configurations/rectangle-inertia.md there is an active point $`P`$ on the projective model where one of the pairs in the mass equation is a contact. In fact each pair has contact probability $`1/3`$. The two contacts at this point have a common body. Call it $`B`$ and name the other labels so that the mass equation is $`m_A m_B=m_C m_D`$ and the contacts are $`AB,BC`$. Exchange the two coordinate columns if necessary, so $`AB`$ is a left contact.

Let $`g\gt0`$ be the maximum pole order of the weights at $`P`$. At all four labels the orders of $`z_i,w_i`$ are $`a,b`$ respectively, with $`a+b=-g`$. The orders of the two coordinate differences on each contact are

```math
 AB:\ (a+3g,b),\qquad BC:\ (a,b+3g).
```

On every other core pair the orders are $`a,b`$.

Use order at $`P`$ followed by the valuation in https://github.com/1337isnot1337/solved-conjectures/blob/research/research/central-configurations/four-label-relations.md . Give the outsiders the successive positive independent mass values there, ahead of the core block. In that block choose a first row on $`A,B,C,D`$ of $`(0,2,1,1)`$, then complete as in that proof. Thus $`d_B`$ is the largest of the core mass values $`d_i=v(m_i)`$.

The selected graph is a simple cycle containing exactly the four core auxiliary edges among the auxiliary edges. Signs alternate, and at each depth vertex the two edges use the same unordered pair of coordinate subclasses. The auxiliary edges at $`A,B`$ meet at the left depth vertex of $`B`$, and those at $`B,C`$ at its right depth vertex, by the contacts. Give $`A,C`$ sign plus. Then $`B,D`$ have sign minus. With $`\Delta_i`$ the signed ordinary incidence count at label $`i`$, the four-label relation gives

```math
 (\Delta_A,\Delta_B,\Delta_C,\Delta_D)
 =\tfrac12(j+1,j-1,1-j,-1-j)
```

for an odd integer $`j`$ of either sign, and $`\Delta_i=0`$ at each outsider. In particular at least two core labels have nonzero counts. There are ordinary edges.

No ordinary edge on the core is selected. Only $`AB,BC`$ have distance order $`g`$. Since $`v(z_A)=v(z_B)`$ and the auxiliary depth sums are $`-\gamma-d_i`$, we have $`v(w_B)\lt v(w_A)`$. Thus a selected ordinary $`AB`$ would meet the auxiliary edge of $`B`$ on the right, where both places are occupied. Likewise $`v(z_B)\lt v(z_C)`$ excludes $`BC`$ on the left.

## The two stretches

The ordinary edges make up two stretches, one going between the left ends of the auxiliary edges of $`C,D`$, the other between the right ends of those of $`A,D`$. Each has even length, allowing zero for now. On the first stretch the two orders of every edge difference are $`a,b+3g`$, and on the second they are $`a+3g,b`$, by the ordinary depth sum $`2g`$ in first coordinates.

Let $`H`$ be the earliest outsider in the mass order among the labels of selected edges. Then $`H`$ occurs on both stretches. Indeed its signed count is zero. In a single stretch it cannot occur with both signs. Otherwise take consecutive occurrences of opposite signs. Project the valuation through $`H`$, so only $`d_H`$ is nonzero among the projected mass values in the cycle. Every intervening edge has projected depth sum $`2\gamma`$, using the same symbols for projections. An even number of such intervening edges makes the two $`H`$ edges agree in one projected depth, hence in both since they have the same sum $`2\gamma+2d_H`$. Their two other endpoints then have depth sum at least this large between them, exceeding their ordinary upper bound $`2\gamma`$. In particular both stretches are nonempty.

Use the following two partitions of all the bodies, defined just at $`P`$.

- The $`X`$ partition uses $`\mathop{\mathrm{ord}}_P w_{ij}\ge b+3g`$. Call the class containing $`B,C`$ the distinguished $`X`$ class.
- The $`Y`$ partition uses $`\mathop{\mathrm{ord}}_P z_{ij}\ge a+3g`$. Call the class containing $`A,B`$ the distinguished $`Y`$ class.

An $`X`$ and a $`Y`$ class meet in at most one body. A shared pair would have distance order at least $`5g/2`$, which is impossible. Both distinguished classes contain outsiders. For example at the ordinary valuation given by order at $`P`$ alone, $`BC`$ is selected and must have another edge at its right depth in the same coordinate class by the depth balance. No other core label is in that class. The origin is absent since $`b\lt b+3g`$. The argument at $`AB`$ is the same.

Call a class used when it contains a selected ordinary edge for the full valuation on its corresponding stretch, the first for $`X`$, the second for $`Y`$. Each used class has at least three bodies including at least two outsiders. Indeed pair the edges on a stretch in order from its start. Each pair meets at the finer order $`b+3g`$ or $`a+3g`$ in the respective column, in the same coordinate class, so lies in a single class of the partition. The two distinct edges cannot both use the only outsider of a class. Their other endpoints would be core labels, and a common depth at a shared body of strictly largest mass value is impossible by the third-side bound in the four-label argument.

## Four outsiders do not suffice

There are at most four outsiders. We may pad to four with unused singleton labels for the count. We use $`X,Y`$ also for particular used classes. The used classes containing $`H`$ meet at $`H`$ alone.

There cannot be two used $`X`$ classes. Otherwise each contains exactly two outsiders. The distinguished $`X`$ class is one of them, since every outsider is used on that side. Every used $`Y`$ class meets each of them in one outsider. Thus the distinguished $`Y`$ class is unused, or it would also share $`B`$ with the distinguished $`X`$ class. It has an outsider, necessarily in the other used $`X`$ class. Any used $`Y`$ class has two outsiders and needs a core label, necessarily $`D`$, since $`A,B`$ are in the distinguished $`Y`$ class and $`C`$ is in the distinguished $`X`$ class. But then the other used $`X`$ class cannot contain $`A`$ or $`D`$, as it already meets both of those $`Y`$ classes. This leaves it without a core label, impossible. The same argument interchanging the partitions and $`A,C`$ excludes two used $`Y`$ classes.

There is now just one used class of each kind, $`X,Y`$. Neither can have three outsiders. Suppose $`Y`$ has three, so $`X`$ has two, $`H`$ and the one outsider off $`Y`$. The distinguished $`X`$ class has to meet $`Y`$ in an outsider, since otherwise it would have to be $`X`$ and would still meet $`Y`$ at $`H`$. Thus $`Y`$ is not the distinguished $`Y`$ class. The latter must contain the one outsider off $`Y`$, so it meets $`X`$ in an outsider. This excludes $`A,B`$ from $`X`$ and excludes $`B,C`$ from $`Y`$. As $`B,C`$ occur together in the $`X`$ partition and $`A,B`$ together in the $`Y`$ partition, the only core label available to either used class is $`D`$. This contradicts the two nonzero core counts. The same holds with the two kinds exchanged.

Write the outsider sets of $`X,Y`$ as $`\{H,J\},\{H,K\}`$ respectively. Call the unused fourth outsider $`L`$.

If $`X`$ is distinguished then $`Y`$ is not, and the latter has only $`D`$ available as a core label. In that case $`A`$ occurs in neither used class, so $`j=-1`$. If $`Y`$ is distinguished, $`X`$ has only $`D`$ available, and $`C`$ occurs in neither, so $`j=1`$. If neither is distinguished then $`B`$ is absent and $`j=1`$. In this last case $`\Delta_D=-1`$ ensures that one of the classes contains $`D`$. It cannot also contain another core label, since the other core labels in the same class would be in contact with $`D`$.

In every case take the stretch with used class consisting of $`D,H`$ and one further outsider $`I`$, where $`I`$ is $`J`$ or $`K`$. There are exactly two selected edges in this stretch, by even positive length and the three available pairs. Since $`I`$ occurs nowhere else and $`\Delta_I=0`$, the edges are $`DI,HI`$. This makes $`\Delta_D`$ nonzero, leaving only $`j=1`$ and $`\Delta_D=-1`$.

Follow this stretch toward the auxiliary edge of $`D`$. The initial auxiliary edge, at $`A`$ or $`C`$, has sign plus, so the edges in order are $`DI,HI`$. Denote by $`x`$ the coordinate in which this stretch starts and ends, and call the corresponding initial and final full depths $`t,t'`$. The two ordinary edges share their depth in the other coordinate. Subtracting their ordinary depth sums gives

```math
 t'-t=2(d_H-d_D)\gt0.
```

But $`t'=v(x_D)`$, and $`HI`$ at the final depth pairs its endpoints with $`D,0`$ in the subclasses for that full valuation. Thus $`v(x_I)\ge t'`$ as well. This contradicts $`v(x_D-x_I)=t`$. The proof uses the subclass pairing at its actual valuation depth here, without inferring equality of leading coefficients for the first order alone. This proves the theorem.
