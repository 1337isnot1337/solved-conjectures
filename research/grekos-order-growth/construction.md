# A basis with the same order after every nonempty deletion of marks

Fix positive integers $`t,h`$ with $`7t\le h\le7t^2+6t`$ and put

```math
d=5t,\qquad w=h-5t,\qquad v=h-2t,\qquad K=w+v=2h-7t.
```

In particular $`K\ge h`$. We construct $`A\subseteq\mathbb N_0`$ of least order $`h`$ and an infinite set $`C\subseteq A`$ with $`G(A\setminus D)=K`$ for every nonempty $`D\subseteq C`$. We use only the [three properties of the cyclic cover](cover.md), including its formulas for $`L`$ and $`I_q`$.

## Thin sets in prescribed residue classes

Let $`m,r`$ be positive integers and $`\Omega`$ a nonempty set of residue classes modulo $`m`$. Above any cutoff $`R`$ there is a set $`T`$ of nonnegative integers in these classes for which

```math
|T\cap[0,X]|=O(1+X^{1/r}),\qquad
rT\ \text{contains every sufficiently large integer in the classes }r\Omega.
```

The constant may depend on all the fixed data. For $`0\le u\lt r`$ take the set of nonnegative integers whose nonzero binary digits occur only at positions congruent to $`u`$ modulo $`r`$, numbering from zero. Let $`W`$ be the union of these sets. Splitting digits gives $`rW=\mathbb N_0`$. Below $`2^k`$ each set has at most $`2^{\lceil k/r\rceil}`$ elements.

Represent $`\Omega`$ by integers from zero through $`m-1`$ and choose $`H`$ with $`mH>R`$. Use

```math
T=\{m(H+z)+a:z\in W,\ a\in\Omega\}.
```

This has the required count. If $`n`$ is large with residue in $`r\Omega`$, choose $`a_1,\ldots,a_r`$ giving that residue. Write the nonnegative integer $`(n-\sum a_i)/m-rH`$ as a sum of $`r`$ members of $`W`$. The same threshold works for all residue choices since there are only finitely many.

## The finite stages

A stage has fixed all decisions through an integer $`R`$. Let $`E\subseteq[0,R]`$ be the elements kept there, including zero, which will never be marked. Each mark $`b`$ in the current finite set of marks $`C_R\subseteq E`$ has its own prime $`q_b`$. Write $`m`$ for the product of the assigned primes, with empty product one. Define the ordinary set

```math
P=\{x\in\mathbb N_0:x\bmod q_b\in I_{q_b}\text{ for every } b\in C_R\}.
```

An unmarked element lies in $`P`$. A mark $`b`$ has residue $`B_{q_b}`$ at its own prime and satisfies the ordinary restrictions at every other prime. All primes are distinct. By the Chinese remainder theorem, $`v`$ ordinary residues can realize any sum modulo $`m`$. Indeed, split the sum into $`v`$ residues in each interval separately and combine the coordinates for each position.

For the argument at this stage consider a provisional infinite set

```math
A_R=E\cup\{x\in P:x>R\}.
```

We keep two covering properties at every stage,

```math
hA_R=\mathbb N_0,\qquad K(A_R\setminus C_R)=\mathbb N_0.
```

Initially $`R=1`$, $`E=\{0,1\}`$, and there are no marks. The provisional set is all of $`\mathbb N_0`$.

Each of the next three operations increases the cutoff and leaves all decisions, including mark status, through the old cutoff unchanged. If in an operation we obtain both covering properties using only a subset of the provisional set, we may keep just that subset through a new cutoff and restore the full ordinary tail beyond it. This retains coverage, since all its terms above the new cutoff are ordinary. Also a sum of nonnegative terms equal to $`n`$ uses only terms at most $`n`$. Thus we can make an omission permanent by fixing the set through $`n`$.

## Adding a mark and a prime

Choose a new prime $`q`$ larger than all assigned primes and large enough for the cyclic cover and

```math
L/h> R+hm.
```

Restrict the ordinary tail also to $`I_q`$ modulo $`q`$. The old prefix satisfies this restriction since $`R\lt L`$. Both covering properties through $`L`$ persist, because all terms up to $`L`$ are unchanged.

For any integer $`n>L`$ we can use just $`h`$ ordinary terms from the new tail. Let $`y`$ be the unique integer in $`[L,L+q)`$ congruent to $`n`$ modulo $`q`$. Then $`n-y`$ is a nonnegative multiple of $`q`$, and

```math
L\le y\lt L+q\le (v+1)L\le (h-1)L.
```

Choose $`h`$ old ordinary residues $`a_1,\ldots,a_h`$ summing to $`n`$ modulo $`m`$, possible since $`h\ge v`$ and zero is ordinary. Split $`y=y_1+\cdots+y_h`$ with

```math
y_1\equiv a_1-(n-y)\pmod m,\qquad
y_i\equiv a_i\pmod m\quad(2\le i\le h).
```

For the first $`h-1`$ terms choose integers in the required classes within $`m`$ of $`y/h`$. The last term is forced, has the right residue and is within $`(h-1)m`$ of $`y/h`$. This center is at distance at least $`L/h`$ from both zero and $`L`$. Hence all $`y_i`$ are in $`(R,L]`$. Add $`n-y`$ to the first. The resulting $`h`$ terms meet all the ordinary restrictions and sum to $`n`$. Padding with zeros gives the unmarked $`K`$-term property as well.

Finally choose $`b>R`$ with $`b\equiv B_q\pmod q`$ and $`b\equiv 0\pmod m`$. Add it as a new mark with prime $`q`$ and fix everything through $`b`$, retaining all ordinary tail elements up to that point. This gives both properties for the enlarged list.

## Making a gap at one mark

Fix a current mark $`b`$ and let $`q=q_b`$. Use the thin-set construction above with $`r=w`$ and with $`\Omega`$ the ordinary classes modulo $`m`$ having coordinate zero at $`q`$. Let $`F`$ consist of $`E`$ and one ordinary integer above $`R`$ in every ordinary class modulo $`m`$. In particular $`F`$ is finite. We claim that both

```math
dF+wT,\qquad v(F\setminus C_R)+wT
```

contain every sufficiently large integer.

For the first sumset take any target residue modulo $`m`$. At $`q`$, use the cyclic cover to choose $`j\le 2t`$ copies of $`b`$ and $`d-j`$ interval residues. The $`w`$ positions from $`T`$ have coordinate zero there. At every other prime, subtract $`jb`$ and split what remains among the $`h-j\ge v`$ ordinary positions, using the full interval in each. Combine coordinates by the Chinese remainder theorem. For the $`d-j`$ ordinary positions of $`F`$ choose the corresponding representatives. Together with $`j`$ copies of $`b`$ this fixes a finite sum. After subtracting it the target residue lies in $`w\Omega`$, so $`wT`$ supplies the difference for every sufficiently large target. The bound can be taken uniform over the finite list of residues.

For the second sumset, $`v`$ ordinary representatives in $`F`$ already suffice modulo $`m`$. Subtract their sum and use $`wT`$ in residue zero. This proves the claim.

Enlarge $`F`$ by all elements of $`A_R`$ up to a common threshold for these two assertions. Below the threshold both old covering properties are now preserved by $`F`$ alone. Thus $`F\cup T`$ has both covering properties at every nonnegative integer.

Consider a sum of $`K-1`$ elements from $`(F\cup T)\setminus\{b\}`$ congruent to $`-1`$ modulo $`q`$. Every term has residue in $`I_q`$ and every term from $`T`$ has residue zero. Since $`(v-1)I_q`$ misses $`-1`$ and contains every shorter sum of interval residues, at least $`v`$ positions must come from $`F\setminus T`$. At most $`w-1`$ can come from $`T`$. This remains true for repeated terms. The number of such sums up to $`X`$ is at most

```math
O\left((1+|T\cap[0,X]|)^{w-1}\right)
= O\left(1+X^{(w-1)/w}\right)=o(X),
```

since $`F`$ is fixed and all terms are nonnegative. The residue class itself has positive density $`1/q`$. Choose a missed $`n>R`$ in that class, fix $`F\cup T`$ through $`n`$ and restore the ordinary tail above $`n`$. The omission after removing $`b`$ is permanent, and both covering properties hold.

## Making the original order exact

Use the thin-set construction with $`r=h`$ and all ordinary classes modulo $`m`$, obtaining $`U`$ above $`R`$. Since $`h\ge v`$, $`hU`$ contains every sufficiently large integer. Padding with zero gives the unmarked $`K`$-term property there. Adjoin to $`U`$ the finite initial segment of $`A_R`$ through a threshold at least $`R`$ for this coverage. Both covering properties hold everywhere. Its $`(h-1)`$-term sumset has only $`O(1+X^{(h-1)/h})`$ members through $`X`$. Choose a missed $`n>R`$, fix the set through $`n`$ and restore the ordinary tail.

## Passage to the limit

At step $`s=1,2,\ldots`$, add mark $`b_s`$, make a gap at $`b_{1+\nu_2(s)}`$ and then make a gap at order $`h-1`$ for the whole set. Here $`\nu_2(s)`$ is the exponent of two in $`s`$. The index is at most $`s`$, and every positive index occurs infinitely often.

Let $`A`$ be the union of the fixed prefixes and $`C=\{b_1,b_2,\ldots\}`$. Both covering properties pass to the limit by considering a cutoff at least the target integer. Each omission persists for the same reason. Thus $`hA=\mathbb N_0`$ with infinitely many omissions at order $`h-1`$. For any nonempty $`D\subseteq C`$, choose $`b\in D`$. The infinitely many omissions at order $`K-1`$ after removing $`b`$ persist after removing $`D`$, while $`K(A\setminus C)=\mathbb N_0`$. Since zero remains available, these omissions exclude all smaller orders as well. This proves the [simultaneous assertion and lower bound](README.md#definitions-and-quantitative-bounds).
