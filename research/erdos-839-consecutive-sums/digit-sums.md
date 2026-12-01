# Consecutive sums in digit-sum classes

Erdős worker b20, December 1, 2026. This partial result concerns [Erdős #839](https://www.erdosproblems.com/839). Both density questions for unrestricted sequences remain open.

Let $`b\ge2`$, let $`m\ge1`$, and write $`s(n)`$ for the sum of the ordinary base-$`b`$ digits of $`n`$. For every nonempty subset $`S`$ of $`\mathbb Z/m\mathbb Z`$, put

```math
 B=\{n\ge1:s(n)\bmod m\in S\}.
```

**Theorem.** There are fixed offsets $`j_1<\cdots<j_k`$, with $`k\ge2`$, such that for a positive lower natural density of integers $`n`$, the members of $`B`$ in $`[n+j_1,n+j_k]`$ are exactly $`n+j_1,\ldots,n+j_k`$, and their sum belongs to $`B`$. Consequently the same forbidden configuration occurs in every set differing from $`B`$ on a set of upper logarithmic density zero.

### Two digit sums at once

Put $`g=\gcd(m,b-1)`$. Whenever $`k\ge b`$ is relatively prime to $`b`$, the pairs

```math
 (s(t),s(kt))\pmod m,\qquad t\ge0,
```

form precisely the subgroup $`H`$ defined by $`y\equiv kx\pmod g`$. The inclusion in $`H`$ follows from $`s(t)\equiv t\pmod{b-1}`$. The set of pairs contains zero and is closed under addition. To add the pairs for $`u,v`$, use $`u+b^L v`$ with $`b^L>\max(u,ku)`$. Thus the set is a subgroup of the finite group $`(\mathbb Z/m\mathbb Z)^2`$.

It contains $`(1,s(k))`$. To get $`(0,b-1)`$, write $`d`$ for the leading digit of $`k`$ and $`h`$ for its position, so $`h\ge1`$. Choose $`v>0`$ with $`kv\equiv b-d\pmod{b^2}`$. Compare $`u=1+vb^h`$ with $`u'=1+vb^L`$, where $`L>h+1`$. Their digit sums agree. In $`ku=k+(kv)b^h`$, the leading digit $`d`$ meets the last digit $`b-d`$ of $`kv`$. The next digit of $`kv`$ is zero. Exactly one carry occurs, so $`s(ku')-s(ku)=b-1`$. Taking the difference gives the required pair. The two generators span $`H`$ because $`s(k)\equiv k\pmod g`$ and the multiples of $`b-1`$ modulo $`m`$ are exactly the multiples of $`g`$.

### Choosing a length that respects the residue obstruction

List the positive integers with $`s(j)\bmod m\in S`$ as $`e_1<e_2<\cdots`$. This list is infinite since sums of arbitrarily many separated digits equal to one realize every residue. Color index $`i`$ by

```math
 \left(i\bmod b,\ \sum_{t\lt i}e_t\bmod g\right).
```

Take $`i<j`$ of the same color. The consecutive offsets $`e_i,\ldots,e_j`$ have length $`k=j-i+1\ge b+1`$ congruent to one modulo $`b`$. Their sum $`C`$ satisfies $`C\equiv e_j\pmod g`$. Write $`r=s(e_j)\bmod m`$. Then $`r\equiv C\equiv s(C)\pmod g`$, so the pair $`(0,r-s(C))`$ belongs to $`H`$.

Choose $`M`$ with $`b^M>\max(e_j,C)`$. We seek $`n=t b^M`$ for which $`(s(t),s(kt))=(0,r-s(C))`$ modulo $`m`$. Then $`s(n+e)=s(t)+s(e)`$ on the whole interval of offsets, and $`s(kn+C)=s(kt)+s(C)\equiv r\pmod m`$. Hence all the required consecutive terms and their sum occur. The sum exceeds every summand.

To see positive lower density, for each pair in $`H`$ fix one representative $`u`$, and choose $`L`$ with $`b^L>ku`$ for all of them. For each $`z\ge0`$ take $`t=z b^L+u`$, choosing the representative for the desired pair minus $`(s(z),s(kz))`$. Every interval of $`b^L`$ integers aligned at a multiple of $`b^L`$ thus contains such a $`t`$. Scaling by $`b^M`$ preserves a positive lower-density bound for the starts $`n`$.

Finally let $`E`$ be the symmetric difference with an edited set. Each fixed translation or positive integer affine preimage of a set of upper logarithmic density zero has upper logarithmic density zero, by comparison of reciprocal weights. Remove starts whose interval meets $`E`$ or for which $`kn+C\in E`$. There are only finitely many offsets, and positive lower natural density implies positive lower logarithmic density by partial summation. A positive lower logarithmic density of witnesses survives.

### Where the general problem enters

The prefix-sum coloring chooses the number of summands after seeing the local pattern. The digit calculation then realizes that pattern together with membership at the distant target. For an arbitrary positive-density set, copying the local pattern need not give any control at the target. The proof supplies that simultaneous control only for the sets above.
